module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Katić, Darko Milinković,
   "Shadowing property on hyperspace of continua induced by Morse gradient system",
   arXiv:2503.09745v3, https://arxiv.org/abs/2503.09745v3, DOI:
   https://doi.org/10.1016/j.topol.2025.109693. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09745.MorseFlow
public import Papers.arxiv_2503_09745.SubcontinuumMetric
import PaperLib.Topology.Circle.Classification
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Instances.AddCircle.Defs
import Papers.arxiv_2503_09745.TrajectorySubcontinua
import TauCeti.Geometry.Manifold.Morse.Index
import TauCeti.Geometry.Manifold.Morse.NormalizedChart
import TauCeti.Geometry.Manifold.Morse.Trajectory
import TauCeti.Topology.Circle.AddCircle

/-!
# Non-Shadowing on Closed Connected 1-Manifolds

This module proves that for any closed connected smooth Riemannian 1-manifold `M`
(`Module.finrank ℝ E = 1`) and any Morse function `F : M → ℝ`, the induced homeomorphism `C(φ¹)`
on `TopologicalSpace.Subcontinuum M` does not have the two-sided shadowing property.

Rather than invoking an external axiom for Arbieto–Bohorquez (2023), this module gives a direct
proof under standard Lean axioms covering every closed connected 1-manifold (with arbitrary even
number of critical points):
1. `TopologicalSpace.homeomorph_circle_of_compact_connected_openArcCover` identifies `M ≃ₜ Circle`.
2. Choosing a critical point `p` of index `1` and an orbit `γ` in `W^u(p) \ {p}` landing at an
   index-`0` critical point `q` splits `M \ {p, q}` into two disjoint nonempty open arcs `A = γ(ℝ)`
   and `B = M \ \overline{A}`.
3. For any `δ > 0`, choosing small connected invariant Morse neighborhoods `U_p ∋ p` and `V_q ∋ q`
   yields a `δ`-pseudo-orbit with `X_0 = M`, `X_1 = M \ U_p` pushing points out of a fixed
   neighborhood of `p` in forward time, and `X_{-1} = (φ¹)⁻¹(M \ V_q)` pushing points out of a
   fixed neighborhood of `q` in backward time. Any `ε`-shadowing subcontinuum `K` avoids both `p`
   and `q` yet meets both `A` and `B`, contradicting connectedness of `K`.

## Main declarations

- `Papers.arxiv_2503_09745.not_hasTwoSidedShadowing_negGradientFlow_timeOne_of_finrank_eq_one`:
  non-shadowing for the time-one map of any negative Morse gradient flow in dimension 1.

## Source correspondence

Corresponds to `katic-milinkovic-2nd-revision.tex`:
- Section 3, beginning of proof of Theorem 5 (Theorem 1; `dim M = 1`, `M = S¹` case).
-/

public section

namespace Papers.arxiv_2503_09745

open Bundle Filter Metric Set Topology
open scoped ContDiff Manifold

section CircleTopology

private lemma nonempty_homeomorph_circle_of_finrank_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] (hE : Module.finrank ℝ E = 1) :
    Nonempty (M ≃ₜ Circle) := by
  let eE : E ≃L[ℝ] ℝ :=
    (LinearEquiv.ofFinrankEq E ℝ (by rw [hE, Module.finrank_self])).toContinuousLinearEquiv
  have he1_pos : 0 < ‖eE.symm 1‖ := norm_pos_iff.mpr (by simp)
  refine TopologicalSpace.homeomorph_circle_of_compact_connected_openArcCover fun x ↦ ?_
  let φ : OpenPartialHomeomorph M E := (chartAt H x).transHomeomorph I.toHomeomorph
  have hxφ : x ∈ φ.source := mem_chart_source H x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp φ.open_target (φ x) (φ.map_source hxφ)
  let c := r / ‖eE.symm 1‖
  have hc : 0 < c := div_pos hr he1_pos
  let g : ℝ → E := fun t ↦ φ x + eE.symm (c * (orderIsoIooNegOneOne ℝ t : ℝ))
  have hg_emb : IsOpenEmbedding g :=
    (Homeomorph.addLeft (φ x)).isOpenEmbedding.comp
      (eE.symm.toHomeomorph.isOpenEmbedding.comp
        ((Homeomorph.mulLeft₀ c hc.ne').isOpenEmbedding.comp
          (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
            (orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenEmbedding)))
  have hg_sub : Set.range g ⊆ φ.symm.source := by
    rintro _ ⟨t, rfl⟩
    rw [φ.symm_source]
    apply hball
    rw [Metric.mem_ball, dist_self_add_left]
    have ht_mem : (orderIsoIooNegOneOne ℝ t : ℝ) ∈ Ioo (-1 : ℝ) 1 :=
      (orderIsoIooNegOneOne ℝ t).2
    have habs : |(orderIsoIooNegOneOne ℝ t : ℝ)| < 1 := abs_lt.mpr ht_mem
    have hsmul : eE.symm (c * (orderIsoIooNegOneOne ℝ t : ℝ)) =
        (c * (orderIsoIooNegOneOne ℝ t : ℝ)) • eE.symm 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [hsmul, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hc]
    calc c * |(orderIsoIooNegOneOne ℝ t : ℝ)| * ‖eE.symm 1‖ < c * 1 * ‖eE.symm 1‖ := by gcongr
      _ = r := by dsimp [c]; field_simp [he1_pos.ne']
  let g_res : ℝ → φ.symm.source := Set.codRestrict g φ.symm.source fun t ↦ hg_sub ⟨t, rfl⟩
  have hg_res_emb : IsOpenEmbedding g_res :=
    (φ.symm.open_source.isOpenEmbedding_subtypeVal.of_comp_iff g_res).mp hg_emb
  refine ⟨(φ.symm.source.domRestrict φ.symm) ∘ g_res,
    φ.symm.isOpenEmbedding_restrict.comp hg_res_emb, ?_⟩
  refine ⟨(orderIsoIooNegOneOne ℝ).symm ⟨0, by norm_num⟩, ?_⟩
  simp only [Function.comp_apply, Set.domRestrict_apply, g_res, Set.val_codRestrict_apply, g]
  rw [OrderIso.apply_symm_apply]
  simp [φ.left_inv hxφ]

private lemma isOpen_Ioo_of_isConnected_bdd {S : Set ℝ} (hSne : S.Nonempty)
    (hSopen : IsOpen S) (hSconn : IsConnected S) (hSbdd : BddBelow S ∧ BddAbove S) :
    S = Ioo (sInf S) (sSup S) := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hSopen x hx
    have hx_sub : x - δ / 2 ∈ S := hball (by
      rw [Metric.mem_ball, Real.dist_eq, show x - δ / 2 - x = -(δ / 2) by ring, abs_neg,
        abs_of_pos (half_pos hδ)]
      linarith)
    have hx_add : x + δ / 2 ∈ S := hball (by
      rw [Metric.mem_ball, Real.dist_eq, show x + δ / 2 - x = δ / 2 by ring,
        abs_of_pos (half_pos hδ)]
      linarith)
    refine ⟨?_, ?_⟩
    · exact (csInf_le hSbdd.1 hx_sub).trans_lt (by linarith)
    · exact (by linarith : x < x + δ / 2).trans_le (le_csSup hSbdd.2 hx_add)
  · intro y ⟨hy₁, hy₂⟩
    obtain ⟨u, huS, huy⟩ := (csInf_lt_iff hSbdd.1 hSne).mp hy₁
    obtain ⟨v, hvS, hyv⟩ := (lt_csSup_iff hSbdd.2 hSne).mp hy₂
    exact hSconn.isPreconnected.ordConnected.out huS hvS ⟨huy.le, hyv.le⟩

private lemma compl_isContinuum_of_connected_open_arc {M : Type*} [TopologicalSpace M]
    [CompactSpace M] (e₀ : M ≃ₜ Circle) {U : Set M} (hU_ne : U.Nonempty)
    (hU_open : IsOpen U) (hU_conn : IsConnected U) {q : M} (hq_not_cl : q ∉ closure U) :
    TopologicalSpace.IsContinuum Uᶜ := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let e : M ≃ₜ AddCircle (1 : ℝ) :=
    e₀.trans ((Homeomorph.mulLeft (e₀ q)⁻¹).trans (AddCircle.homeomorphCircle one_ne_zero).symm)
  have heq : e q = 0 := by
    simp only [e, Homeomorph.trans_apply, Homeomorph.coe_mulLeft]
    rw [inv_mul_cancel]
    exact AddCircle.homeomorphCircle_symm_one one_ne_zero
  let oe := AddCircle.openPartialHomeomorphCoe (1 : ℝ) (0 : ℝ)
  have hcl_sub : e '' closure U ⊆ oe.target := by
    rintro _ ⟨x, hxcl, rfl⟩
    simp only [oe, AddCircle.openPartialHomeomorphCoe_target, QuotientAddGroup.mk_zero,
      mem_compl_iff, mem_singleton_iff, ← heq, e.injective.eq_iff]
    rintro rfl
    exact hq_not_cl hxcl
  have hU_sub : e '' U ⊆ oe.target := (image_mono subset_closure).trans hcl_sub
  let K : Set ℝ := oe.symm '' (e '' closure U)
  have hK_comp : IsCompact K :=
    (isClosed_closure.isCompact.image e.continuous).image_of_continuousOn
      (oe.continuousOn_invFun.mono hcl_sub)
  have hK_sub_Ioo : K ⊆ Ioo (0 : ℝ) 1 := by
    rintro _ ⟨y, hy, rfl⟩
    simpa [oe] using oe.map_target (hcl_sub hy)
  let S : Set ℝ := oe.symm '' (e '' U)
  have hS_sub_K : S ⊆ K := image_mono (image_mono subset_closure)
  have hS_ne : S.Nonempty := (hU_ne.image e).image oe.symm
  have hK_ne : K.Nonempty := hS_ne.mono hS_sub_K
  have hS_open : IsOpen S := by
    have hpre : S = oe.source ∩ oe ⁻¹' (e '' U) := by
      ext t
      refine ⟨?_, fun ⟨ht_src, ht_im⟩ ↦ ⟨oe t, ht_im, oe.left_inv ht_src⟩⟩
      rintro ⟨y, hy, rfl⟩
      refine ⟨oe.map_target (hU_sub hy), ?_⟩
      rw [mem_preimage, oe.right_inv (hU_sub hy)]
      exact hy
    rw [hpre]
    exact oe.isOpen_inter_preimage (e.isOpen_image.mpr hU_open)
  have hS_conn : IsConnected S :=
    (hU_conn.image e e.continuous.continuousOn).image oe.symm
      (oe.continuousOn_invFun.mono hU_sub)
  have hK_bdd : BddBelow K ∧ BddAbove K :=
    ⟨⟨0, fun t ht ↦ (hK_sub_Ioo ht).1.le⟩, ⟨1, fun t ht ↦ (hK_sub_Ioo ht).2.le⟩⟩
  have hS_bdd : BddBelow S ∧ BddAbove S :=
    ⟨hK_bdd.1.mono hS_sub_K, hK_bdd.2.mono hS_sub_K⟩
  set a := sInf S
  set b := sSup S
  have hS_eq : S = Ioo a b := isOpen_Ioo_of_isConnected_bdd hS_ne hS_open hS_conn hS_bdd
  have hS_min_mem : a < b := by
    obtain ⟨x, hx⟩ := hS_ne
    rw [hS_eq] at hx
    exact hx.1.trans hx.2
  have ha_pos : 0 < a := by
    have hsK := hK_comp.sInf_mem hK_ne
    exact (hK_sub_Ioo hsK).1.trans_le (csInf_le_csInf hK_bdd.1 hS_ne hS_sub_K)
  have hb_lt_one : b < 1 := by
    have hsK := hK_comp.sSup_mem hK_ne
    exact (csSup_le_csSup hK_bdd.2 hS_ne hS_sub_K).trans_lt (hK_sub_Ioo hsK).2
  let L : Set (AddCircle (1 : ℝ)) := ((↑) : ℝ → AddCircle (1 : ℝ)) '' Icc 0 a
  let R : Set (AddCircle (1 : ℝ)) := ((↑) : ℝ → AddCircle (1 : ℝ)) '' Icc b 1
  have hL_conn : IsConnected L :=
    (isConnected_Icc ha_pos.le).image _ (AddCircle.continuous_mk' (p := (1 : ℝ))).continuousOn
  have hR_conn : IsConnected R :=
    (isConnected_Icc hb_lt_one.le).image _ (AddCircle.continuous_mk' (p := (1 : ℝ))).continuousOn
  have h0_inter : ((0 : AddCircle (1 : ℝ)) ∈ L ∩ R) := by
    refine ⟨⟨0, ⟨le_rfl, ha_pos.le⟩, AddCircle.coe_zero (p := (1 : ℝ))⟩,
      ⟨1, ⟨hb_lt_one.le, le_rfl⟩, AddCircle.coe_period (p := (1 : ℝ))⟩⟩
  have hLR_conn : IsConnected (L ∪ R) := hL_conn.union ⟨0, h0_inter⟩ hR_conn
  have hcompl_eq : (e '' U)ᶜ = L ∪ R := by
    ext y
    constructor
    · intro hy
      obtain ⟨t, ht_Ico, rfl⟩ := AddCircle.eq_coe_Ico y
      rcases eq_or_lt_of_le ht_Ico.1 with rfl | ht_pos
      · exact Or.inl ⟨0, ⟨le_rfl, ha_pos.le⟩, rfl⟩
      · have ht_src : t ∈ oe.source := by
          simpa [oe] using ⟨ht_pos, ht_Ico.2⟩
        have ht_not_S : t ∉ S := by
          intro htS
          rcases htS with ⟨y', hy', hy't⟩
          have h_eq : oe t = y' := by
            rw [← hy't]
            exact oe.right_inv (hU_sub hy')
          have hoe_eq : oe t = (t : AddCircle (1 : ℝ)) := rfl
          rw [hoe_eq] at h_eq
          exact hy (h_eq ▸ hy')
        rw [hS_eq, mem_Ioo, not_and_or, not_lt, not_lt] at ht_not_S
        rcases ht_not_S with hta | hbt
        · exact Or.inl ⟨t, ⟨ht_pos.le, hta⟩, rfl⟩
        · exact Or.inr ⟨t, ⟨hbt, ht_Ico.2.le⟩, rfl⟩
    · rintro (⟨t, ⟨ht0, hta⟩, rfl⟩ | ⟨t, ⟨hbt, ht1⟩, rfl⟩)
      · rcases eq_or_lt_of_le ht0 with rfl | ht_pos
        · rintro ⟨x, hxU, hxe⟩
          have hxq : x = q := e.injective (by simpa [heq] using hxe)
          exact hq_not_cl (subset_closure (hxq ▸ hxU))
        · intro hmem
          have ht_src : t ∈ oe.source := by
            simpa [oe] using ⟨ht_pos, (hta.trans_lt hS_min_mem).trans hb_lt_one⟩
          have htS : t ∈ S := ⟨(t : AddCircle (1 : ℝ)), hmem, oe.left_inv ht_src⟩
          rw [hS_eq] at htS
          linarith [htS.1]
      · rcases eq_or_lt_of_le ht1 with rfl | ht_lt
        · rintro ⟨x, hxU, hxe⟩
          have hxe' : e x = 0 := by simpa [AddCircle.coe_period] using hxe
          have hxq : x = q := e.injective (hxe'.trans heq.symm)
          exact hq_not_cl (subset_closure (hxq ▸ hxU))
        · intro hmem
          have ht_src : t ∈ oe.source := by
            simpa [oe] using ⟨ha_pos.trans (hS_min_mem.trans_le hbt), ht_lt⟩
          have htS : t ∈ S := ⟨(t : AddCircle (1 : ℝ)), hmem, oe.left_inv ht_src⟩
          rw [hS_eq] at htS
          linarith [htS.2]
  have hUc_conn : IsConnected Uᶜ := by
    have hpre : Uᶜ = e.symm '' (e '' U)ᶜ := by
      ext x
      constructor
      · intro hx
        exact ⟨e x, fun ⟨y, hyU, hye⟩ ↦ hx (e.injective hye ▸ hyU), e.symm_apply_apply x⟩
      · rintro ⟨y, hy, rfl⟩ hxU
        exact hy ⟨e.symm y, hxU, e.apply_symm_apply y⟩
    rw [hpre, hcompl_eq]
    exact hLR_conn.image e.symm e.symm.continuous.continuousOn
  exact ⟨⟨q, fun hqU ↦ hq_not_cl (subset_closure hqU)⟩, hU_open.isClosed_compl.isCompact, hUc_conn⟩

private lemma isOpen_range_of_continuous_injective_real {h : ℝ → ℝ} (hc : Continuous h)
    (hinj : Function.Injective h) : IsOpen (Set.range h) := by
  rw [Metric.isOpen_iff]
  rintro _ ⟨t₀, rfl⟩
  set a := t₀ - 1
  set b := t₀ + 1
  have ha0 : a < t₀ := by dsimp [a]; linarith
  have h0b : t₀ < b := by dsimp [b]; linarith
  have hab : a ≤ b := by linarith
  rcases lt_trichotomy (h a) (h b) with hlt | heq | hgt
  · have hat0 : h a < h t₀ := by
      by_contra hle
      have hle' : h t₀ ≤ h a := le_of_not_gt hle
      have hmem : h a ∈ Icc (h t₀) (h b) := ⟨hle', hlt.le⟩
      obtain ⟨s, hs, hhs⟩ := intermediate_value_Icc h0b.le hc.continuousOn hmem
      have hsa : s = a := hinj hhs
      linarith [hs.1]
    have ht0b : h t₀ < h b := by
      by_contra hle
      have hle' : h b ≤ h t₀ := le_of_not_gt hle
      have hmem : h b ∈ Icc (h a) (h t₀) := ⟨hlt.le, hle'⟩
      obtain ⟨s, hs, hhs⟩ := intermediate_value_Icc ha0.le hc.continuousOn hmem
      have hsb : s = b := hinj hhs
      linarith [hs.2]
    refine ⟨min (h t₀ - h a) (h b - h t₀), lt_min (by linarith) (by linarith), fun y hy ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    have hmin1 : h t₀ - h a ≥ min (h t₀ - h a) (h b - h t₀) := min_le_left _ _
    have hmin2 : h b - h t₀ ≥ min (h t₀ - h a) (h b - h t₀) := min_le_right _ _
    have hy_mem : y ∈ Icc (h a) (h b) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    obtain ⟨s, _, rfl⟩ := intermediate_value_Icc hab hc.continuousOn hy_mem
    exact mem_range_self s
  · exact absurd (hinj heq) (by linarith)
  · have hbt0 : h b < h t₀ := by
      by_contra hle
      have hle' : h t₀ ≤ h b := le_of_not_gt hle
      have hmem : h b ∈ Icc (h t₀) (h a) := ⟨hle', hgt.le⟩
      obtain ⟨s, hs, hhs⟩ := intermediate_value_Icc' ha0.le hc.continuousOn hmem
      have hsb : s = b := hinj hhs
      linarith [hs.2]
    have ht0a : h t₀ < h a := by
      by_contra hle
      have hle' : h a ≤ h t₀ := le_of_not_gt hle
      have hmem : h a ∈ Icc (h b) (h t₀) := ⟨hgt.le, hle'⟩
      obtain ⟨s, hs, hhs⟩ := intermediate_value_Icc' h0b.le hc.continuousOn hmem
      have hsa : s = a := hinj hhs
      linarith [hs.1]
    refine ⟨min (h t₀ - h b) (h a - h t₀), lt_min (by linarith) (by linarith), fun y hy ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    have hmin1 : h t₀ - h b ≥ min (h t₀ - h b) (h a - h t₀) := min_le_left _ _
    have hmin2 : h a - h t₀ ≥ min (h t₀ - h b) (h a - h t₀) := min_le_right _ _
    have hy_mem : y ∈ Icc (h b) (h a) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    obtain ⟨s, _, rfl⟩ := intermediate_value_Icc' hab hc.continuousOn hy_mem
    exact mem_range_self s

end CircleTopology

section DimOneInvariantNbhds

private lemma locallyConnectedSpace_of_chart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] :
    LocallyConnectedSpace M := by
  let _ : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  exact ChartedSpace.locallyConnectedSpace H M

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [I.Boundaryless] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
private lemma frontier_nonempty_of_open_ne_univ {U : Set M} (hU_open : IsOpen U)
    (hU_ne : U.Nonempty) {q : M} (hqU : q ∉ U) : (frontier U).Nonempty := by
  by_contra hfr
  rw [not_nonempty_iff_eq_empty] at hfr
  have hU_closed : IsClosed U := by
    rw [← frontier_subset_iff_isClosed, hfr]
    exact empty_subset _
  rcases isClopen_iff.mp ⟨hU_closed, hU_open⟩ with h0 | h1
  · obtain ⟨x, hx⟩ := hU_ne
    rw [h0] at hx
    exact hx
  · apply hqU
    rw [h1]
    trivial

private lemma exists_backwardInvariant_open_connected_nhds {F : M → ℝ}
    (hF : TauCeti.IsMorse I F) {p q : M} {U₀ : Set M} (hU₀_open : IsOpen U₀) (hpU₀ : p ∈ U₀)
    (hqU₀ : q ∉ closure U₀) (hmax : ∀ y ∈ closure U₀ \ {p}, F y < F p) :
    ∃ U : Set M, IsOpen U ∧ IsConnected U ∧ p ∈ U ∧ U ⊆ U₀ ∧
      ∀ x ∈ U, ∀ t : ℝ, t ≤ 0 →
        negGradientFlow I (hF.contMDiff.of_le (by norm_cast)) t x ∈ U := by
  let _ : LocallyConnectedSpace M := locallyConnectedSpace_of_chart I
  have hF2 : ContMDiff I 𝓘(ℝ) 2 F := hF.contMDiff.of_le (by norm_cast)
  set φ := negGradientFlow I hF2
  have hfr_ne : (frontier U₀).Nonempty :=
    frontier_nonempty_of_open_ne_univ hU₀_open ⟨p, hpU₀⟩ fun hq ↦ hqU₀ (subset_closure hq)
  obtain ⟨z, hz_fr, hz_max⟩ :=
    isClosed_frontier.isCompact.exists_isMaxOn hfr_ne hF2.continuous.continuousOn
  have hzp : z ≠ p := fun h ↦ by
    have hzp' : p ∈ closure U₀ \ interior U₀ := h ▸ hz_fr
    rw [hU₀_open.interior_eq] at hzp'
    exact hzp'.2 hpU₀
  have hFz_lt : F z < F p := hmax z ⟨frontier_subset_closure hz_fr, hzp⟩
  let V : Set M := U₀ ∩ {y : M | F z < F y}
  have hV_open : IsOpen V := hU₀_open.inter (isOpen_lt continuous_const hF2.continuous)
  have hpV : p ∈ V := ⟨hpU₀, hFz_lt⟩
  have hV_bwd : ∀ x ∈ V, ∀ t : ℝ, t ≤ 0 → φ t x ∈ V := by
    intro x hx t ht
    let O : Set ℝ := (fun s : ℝ ↦ φ s x) ⁻¹' U₀
    let D : Set ℝ := ((fun s : ℝ ↦ φ s x) ⁻¹' closure U₀)ᶜ
    have hO_open : IsOpen O :=
      hU₀_open.preimage (φ.continuous continuous_id continuous_const)
    have hD_open : IsOpen D :=
      (isClosed_closure.preimage (φ.continuous continuous_id continuous_const)).isOpen_compl
    have hOD_disj : Disjoint O D :=
      Set.disjoint_left.mpr fun _ hsO hsD ↦ hsD (subset_closure hsO)
    have hIic_sub : Iic (0 : ℝ) ⊆ O ∪ D := by
      intro s hs0
      by_cases hscl : φ s x ∈ closure U₀
      · refine Or.inl ?_
        by_contra hnot
        have hs_fr : φ s x ∈ frontier U₀ := ⟨hscl, by rwa [hU₀_open.interior_eq]⟩
        have hle1 : F (φ s x) ≤ F z := hz_max hs_fr
        have hle2 : F x ≤ F (φ s x) :=
          le_of_eq_of_le (by simp) (antitone_comp_negGradientFlow hF2 x hs0)
        exact not_lt_of_ge (hle2.trans hle1) hx.2
      · exact Or.inr hscl
    have h0_mem : (0 : ℝ) ∈ Iic (0 : ℝ) ∩ O := ⟨le_rfl, by simpa [O, φ] using hx.1⟩
    have hsub := isPreconnected_Iic.subset_left_of_subset_union hO_open hD_open hOD_disj
      hIic_sub ⟨0, h0_mem⟩
    have hF_gt : F z < F (φ t x) :=
      lt_of_lt_of_le hx.2
        (le_of_eq_of_le (by simp) (antitone_comp_negGradientFlow hF2 x ht))
    exact ⟨hsub ht, hF_gt⟩
  refine ⟨connectedComponentIn V p, hV_open.connectedComponentIn,
    ⟨⟨p, mem_connectedComponentIn hpV⟩, isPreconnected_connectedComponentIn⟩,
    mem_connectedComponentIn hpV, (connectedComponentIn_subset V p).trans inter_subset_left,
    fun x hx t ht ↦ ?_⟩
  have hxV : x ∈ V := connectedComponentIn_subset V p hx
  have h_img_conn : IsPreconnected ((fun s : ℝ ↦ φ s x) '' Iic 0) :=
    isPreconnected_Iic.image (fun s ↦ φ s x)
      (φ.continuous continuous_id continuous_const).continuousOn
  have h_img_sub : (fun s : ℝ ↦ φ s x) '' Iic 0 ⊆ V := by
    rintro _ ⟨s, hs, rfl⟩
    exact hV_bwd x hxV s hs
  have hx_mem : x ∈ (fun s : ℝ ↦ φ s x) '' Iic 0 := ⟨0, le_rfl, by simp⟩
  have hsub := h_img_conn.subset_connectedComponentIn hx_mem h_img_sub
  rw [← connectedComponentIn_eq hx] at hsub
  exact hsub ⟨t, ht, rfl⟩

private lemma exists_forwardInvariant_open_connected_nhds {F : M → ℝ}
    (hF : TauCeti.IsMorse I F) {p q : M} {V₀ : Set M} (hV₀_open : IsOpen V₀) (hqV₀ : q ∈ V₀)
    (hpV₀ : p ∉ closure V₀) (hmin : ∀ y ∈ closure V₀ \ {q}, F q < F y) :
    ∃ V : Set M, IsOpen V ∧ IsConnected V ∧ q ∈ V ∧ V ⊆ V₀ ∧
      ∀ x ∈ V, ∀ t : ℝ, 0 ≤ t →
        negGradientFlow I (hF.contMDiff.of_le (by norm_cast)) t x ∈ V := by
  have hF2 : ContMDiff I 𝓘(ℝ) 2 F := hF.contMDiff.of_le (by norm_cast)
  obtain ⟨V, hVo, hVc, hqV, hVV₀, hV_bwd⟩ :=
    exists_backwardInvariant_open_connected_nhds hF.neg hV₀_open hqV₀ hpV₀
      fun y hy ↦ by simpa [Pi.neg_apply, neg_lt_neg_iff] using hmin y hy
  refine ⟨V, hVo, hVc, hqV, hVV₀, fun x hx t ht ↦ ?_⟩
  have hneg := hV_bwd x hx (-t) (neg_nonpos.mpr ht)
  have heq : negGradientFlow I (hF.neg.contMDiff.of_le (by norm_cast)) (-t) x =
      negGradientFlow I hF2 t x := by
    change negGradientFlow I hF2.neg (-t) x = negGradientFlow I hF2 t x
    rw [negGradientFlow_neg_eq_reverse hF2, Flow.reverse_apply, neg_neg]
  rwa [heq] at hneg

omit [ConnectedSpace M] in
private lemma exists_exit_time_of_backwardInvariant {F : M → ℝ}
    (hF : TauCeti.IsMorse I F) {p : M} (hp : p ∈ TauCeti.criticalPoints I F)
    {U_fix U : Set M} (hUfix_open : IsOpen U_fix) (hpUfix : p ∈ U_fix)
    (hUfix_bwd : ∀ x ∈ U_fix, ∀ t : ℝ, t ≤ 0 →
      negGradientFlow I (hF.contMDiff.of_le (by norm_cast)) t x ∈ U_fix)
    (hcrit_cl : closure U_fix ∩ TauCeti.criticalPoints I F ⊆ {p})
    (hmax_cl : ∀ y ∈ closure U_fix \ {p}, F y < F p)
    (hU_open : IsOpen U) (hpU : p ∈ U) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ x ∈ Uᶜ, ∀ n : ℕ, N ≤ n →
      negGradientFlow I (hF.contMDiff.of_le (by norm_cast)) (n : ℝ) x ∉ U_fix := by
  have hF2 : ContMDiff I 𝓘(ℝ) 2 F := hF.contMDiff.of_le (by norm_cast)
  set φ := negGradientFlow I hF2
  have hstable : φ.stableSet p = {p} := by
    ext y
    refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · by_contra hyp
      rw [Flow.mem_stableSet] at hy
      obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (hy (hUfix_open.mem_nhds hpUfix))
      have hneq : φ T y ≠ p := fun h ↦ by
        have hy_eq : y = p := by
          calc y = φ (-T) (φ T y) := by rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]
            _ = φ (-T) p := by rw [h]
            _ = p := (forall_negGradientFlow_eq_self_iff hF2 p).mpr hp (-T)
        exact hyp hy_eq
      have hlt : F (φ T y) < F p := hmax_cl (φ T y) ⟨subset_closure (hT T le_rfl), hneq⟩
      have hle : F p ≤ F (φ T y) := by
        have hanti := antitone_comp_negGradientFlow hF2 y
        exact le_of_tendsto ((hF2.continuous.continuousAt (x := p)).tendsto.comp hy)
          ((eventually_ge_atTop T).mono fun s hs ↦ hanti hs)
      linarith
    · rw [mem_singleton_iff] at hy
      rw [hy, Flow.mem_stableSet]
      have hconst : ∀ t : ℝ, φ t p = p := (forall_negGradientFlow_eq_self_iff hF2 p).mpr hp
      simp only [hconst]
      exact tendsto_const_nhds
  let K₀ : Set M := closure U_fix ∩ Uᶜ
  have hK₀_comp : IsCompact K₀ := (isClosed_closure.inter hU_open.isClosed_compl).isCompact
  let O : {t : ℝ // 0 ≤ t} → Set M := fun t ↦ (fun x ↦ φ t.1 x) ⁻¹' (closure U_fix)ᶜ
  have hO_open : ∀ t, IsOpen (O t) := fun t ↦
    isClosed_closure.isOpen_compl.preimage (φ.continuous continuous_const continuous_id)
  have hcover : K₀ ⊆ ⋃ t : {t : ℝ // 0 ≤ t}, O t := by
    intro y hy
    by_contra hnot
    simp only [mem_iUnion, not_exists, Subtype.exists] at hnot
    have hmaps : MapsTo (fun t ↦ φ t y) (Ici 0) (closure U_fix) := fun t ht ↦ by
      by_contra hmem
      exact hnot t ht hmem
    obtain ⟨r, ⟨hr_crit, hr_cl⟩, htend⟩ :=
      TauCeti.IsMorse.exists_tendsto_of_isMIntegralCurveOn_neg_mgradient hF
        ((isMIntegralCurve_negGradientFlow hF2 y).isMIntegralCurveOn (Ici 0))
        isClosed_closure.isCompact hmaps
    have hr_eq : r = p := hcrit_cl ⟨hr_cl, hr_crit⟩
    have hy_stable : y ∈ φ.stableSet p := by
      rw [Flow.mem_stableSet]
      simpa [hr_eq] using htend
    rw [hstable, mem_singleton_iff] at hy_stable
    exact hy.2 (hy_stable ▸ hpU)
  obtain ⟨S, hS⟩ := hK₀_comp.elim_finite_subcover O hO_open hcover
  set N : ℕ := 1 + ∑ t ∈ S, Nat.ceil t.1
  refine ⟨N, by omega, fun x hxU n hn hn_mem ↦ ?_⟩
  have hx_Ufix : x ∈ U_fix := by
    have hback := hUfix_bwd (φ (n : ℝ) x) hn_mem (-(n : ℝ)) (by linarith)
    simpa [φ, ← Flow.map_add] using hback
  have hx_K₀ : x ∈ K₀ := ⟨subset_closure hx_Ufix, hxU⟩
  obtain ⟨t, htS, htx⟩ := mem_iUnion₂.mp (hS hx_K₀)
  have ht_le_N : t.1 ≤ (N : ℝ) := by
    have h1 : t.1 ≤ (Nat.ceil t.1 : ℝ) := Nat.le_ceil t.1
    have h2 : Nat.ceil t.1 ≤ ∑ s ∈ S, Nat.ceil s.1 :=
      Finset.single_le_sum (f := fun s : {t : ℝ // 0 ≤ t} ↦ Nat.ceil s.1)
        (fun _ _ ↦ Nat.zero_le _) htS
    have h3 : (∑ s ∈ S, Nat.ceil s.1 : ℝ) ≤ (N : ℝ) := by
      dsimp only [N]
      exact_mod_cast Nat.le_add_left (∑ s ∈ S, Nat.ceil s.1) 1
    exact h1.trans ((by exact_mod_cast h2 : (Nat.ceil t.1 : ℝ) ≤ _).trans h3)
  have ht_sub_n : t.1 - (n : ℝ) ≤ 0 := by
    have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hmem_t : φ t.1 x ∈ U_fix := by
    have hback := hUfix_bwd (φ (n : ℝ) x) hn_mem (t.1 - (n : ℝ)) ht_sub_n
    have hadd : (t.1 - (n : ℝ)) + (n : ℝ) = t.1 := by ring
    simpa [φ, ← Flow.map_add, hadd] using hback
  exact htx (subset_closure hmem_t)

omit [ConnectedSpace M] in
private lemma exists_exit_time_of_forwardInvariant {F : M → ℝ}
    (hF : TauCeti.IsMorse I F) {q : M} (hq : q ∈ TauCeti.criticalPoints I F)
    {V_fix V : Set M} (hVfix_open : IsOpen V_fix) (hqVfix : q ∈ V_fix)
    (hVfix_fwd : ∀ x ∈ V_fix, ∀ t : ℝ, 0 ≤ t →
      negGradientFlow I (hF.contMDiff.of_le (by norm_cast)) t x ∈ V_fix)
    (hcrit_cl : closure V_fix ∩ TauCeti.criticalPoints I F ⊆ {q})
    (hmin_cl : ∀ y ∈ closure V_fix \ {q}, F q < F y)
    (hV_open : IsOpen V) (hqV : q ∈ V) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ x ∈ Vᶜ, ∀ n : ℕ, N ≤ n →
      negGradientFlow I (hF.contMDiff.of_le (by norm_cast)) (-(n : ℝ)) x ∉ V_fix := by
  have hF2 : ContMDiff I 𝓘(ℝ) 2 F := hF.contMDiff.of_le (by norm_cast)
  have heq : ∀ (t : ℝ) (x : M),
      negGradientFlow I (hF.neg.contMDiff.of_le (by norm_cast)) t x =
        negGradientFlow I hF2 (-t) x := by
    intro t x
    change negGradientFlow I hF2.neg t x = negGradientFlow I hF2 (-t) x
    rw [negGradientFlow_neg_eq_reverse hF2, Flow.reverse_apply]
  obtain ⟨N, hN1, hN⟩ := exists_exit_time_of_backwardInvariant hF.neg
    (by rwa [TauCeti.criticalPoints_neg]) hVfix_open hqVfix
    (fun x hx t ht ↦ by rw [heq]; exact hVfix_fwd x hx (-t) (neg_nonneg.mpr ht))
    (by simpa [TauCeti.criticalPoints_neg] using hcrit_cl)
    (fun y hy ↦ by simpa [Pi.neg_apply, neg_lt_neg_iff] using hmin_cl y hy)
    hV_open hqV
  refine ⟨N, hN1, fun x hx n hn ↦ ?_⟩
  simpa [heq] using hN x hx n hn

end DimOneInvariantNbhds

section MainDimOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [CompactSpace M] [ConnectedSpace M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

omit [ConnectedSpace M] in
private lemma negGradientFlow_timeOne_zpow_apply {F : M → ℝ} (hF2 : ContMDiff I 𝓘(ℝ) 2 F)
    (n : ℤ) (x : M) :
    (negGradientFlow_timeOne I hF2 ^ n) x = negGradientFlow I hF2 (n : ℝ) x := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Homeomorph.mul_apply, negGradientFlow_timeOne_apply,
      ih, ← Flow.map_add]
    congr 1
    push_cast
    ring
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm (-(k : ℤ)) (-1), zpow_add, zpow_neg_one, Homeomorph.mul_apply]
    have hinv : (negGradientFlow_timeOne I hF2)⁻¹ = (negGradientFlow I hF2).toHomeomorph (-1) := by
      ext y
      apply (negGradientFlow_timeOne I hF2).injective
      change (negGradientFlow_timeOne I hF2) ((negGradientFlow_timeOne I hF2).symm y) = _
      rw [Homeomorph.apply_symm_apply, negGradientFlow_timeOne_apply, Flow.toHomeomorph_apply,
        ← Flow.map_add, add_neg_cancel, Flow.map_zero_apply]
    rw [hinv, Flow.toHomeomorph_apply, ih, ← Flow.map_add]
    congr 1
    push_cast
    ring

private lemma dist_univ_compl_lt_of_subset_ball {U : Set M}
    (hU_open : IsOpen U) {p q : M} (hpU : p ∈ U) (hqU : q ∉ U) {δ : ℝ} (hδ : 0 < δ)
    (hU_ball : U ⊆ Metric.ball p (δ / 2))
    (hUc : TopologicalSpace.IsContinuum Uᶜ) :
    dist (TopologicalSpace.Subcontinuum.univ : TopologicalSpace.Subcontinuum M)
      (TopologicalSpace.Subcontinuum.ofIsContinuum hUc) < δ := by
  rw [dist_subcontinuum_lt_iff, TopologicalSpace.Subcontinuum.coe_univ,
    TopologicalSpace.Subcontinuum.coe_ofIsContinuum]
  refine ⟨fun x _ ↦ ?_, fun x _ ↦ Metric.self_subset_thickening hδ _ (mem_univ x)⟩
  by_cases hxU : x ∈ U
  · obtain ⟨z, hz_fr⟩ := frontier_nonempty_of_open_ne_univ hU_open ⟨p, hpU⟩ hqU
    have hz_compl : z ∈ Uᶜ := by
      have hz' : z ∈ closure U \ interior U := hz_fr
      rw [hU_open.interior_eq] at hz'
      exact hz'.2
    have hcl_ball : closure U ⊆ Metric.closedBall p (δ / 2) :=
      Metric.isClosed_closedBall.closure_subset_iff.mpr
        (hU_ball.trans Metric.ball_subset_closedBall)
    have hzp : dist z p ≤ δ / 2 :=
      Metric.mem_closedBall.mp (hcl_ball (frontier_subset_closure hz_fr))
    have hxp : dist x p < δ / 2 := Metric.mem_ball.mp (hU_ball hxU)
    have hxz : dist x z < δ := by
      calc dist x z ≤ dist x p + dist p z := dist_triangle _ _ _
        _ = dist x p + dist z p := by rw [dist_comm p z]
        _ < δ / 2 + δ / 2 := add_lt_add_of_lt_of_le hxp hzp
        _ = δ := add_halves δ
    exact Metric.mem_thickening_iff.mpr ⟨z, hz_compl, hxz⟩
  · exact Metric.self_subset_thickening hδ _ hxU

/-- On any closed connected boundaryless smooth manifold `M` of dimension `1` equipped with a
compatible metric and a `C¹` Riemannian metric, for every smooth Morse function `F : M → ℝ`, the
induced homeomorphism `C(φ¹)` of the time-one map of the negative gradient flow on
`TopologicalSpace.Subcontinuum M` does not have the two-sided shadowing property. -/
theorem not_hasTwoSidedShadowing_negGradientFlow_timeOne_of_finrank_eq_one
    (hE : Module.finrank ℝ E = 1) {F : M → ℝ} (hF : TauCeti.IsMorse I F) :
    ¬ Dynamics.HasTwoSidedShadowing
      (TopologicalSpace.Subcontinuum.mapHomeomorph
        (negGradientFlow_timeOne I (hF.contMDiff.of_le (by norm_cast)))) := by
  classical
  have hF2 : ContMDiff I 𝓘(ℝ) 2 F := hF.contMDiff.of_le (by norm_cast)
  set φ := negGradientFlow I hF2
  set f := negGradientFlow_timeOne I hF2
  obtain ⟨e₀⟩ := nonempty_homeomorph_circle_of_finrank_one (I := I) (M := M) hE
  have h1_ne_neg1 : (1 : Circle) ≠ -1 := by
    intro h
    have hre := congrArg (fun z : Circle ↦ (z : ℂ).re) h
    norm_num at hre
  have hM_nontriv : Nontrivial M :=
    ⟨⟨e₀.symm 1, e₀.symm (-1), fun h ↦ h1_ne_neg1 (e₀.symm.injective h)⟩⟩
  -- Step 1: pick a critical point p of index 1 and a non-critical orbit γ in W^u(p) \ {p}.
  have hp_cnt := hF.criticalCount_finrank_ne_zero
  rw [TauCeti.criticalCount_def, hE, Set.encard_ne_zero] at hp_cnt
  obtain ⟨p, hp_crit, hp_idx⟩ := hp_cnt
  have hp_idx_dim : TauCeti.manifoldMorseIndex I F p = Module.finrank ℝ E := hp_idx.trans hE.symm
  have hWu_open := isOpen_unstableSet_of_manifoldMorseIndex_eq_finrank hF hp_crit hp_idx_dim
  have hp_Wu : p ∈ φ.unstableSet p := by
    rw [Flow.mem_unstableSet]
    have hconst : ∀ t : ℝ, φ t p = p := (forall_negGradientFlow_eq_self_iff hF2 p).mpr hp_crit
    simp only [hconst]
    exact tendsto_const_nhds
  have hp_iso := hF.eventually_eq_of_mem_criticalPoints p
  have hWu_nhds : φ.unstableSet p ∩ {y : M | y ∈ TauCeti.criticalPoints I F → y = p} ∈ 𝓝 p :=
    Filter.inter_mem (hWu_open.mem_nhds hp_Wu) hp_iso
  have hx₀_ex : ∃ x₀ ∈ φ.unstableSet p, x₀ ≠ p ∧ x₀ ∉ TauCeti.criticalPoints I F := by
    by_contra hnone
    push Not at hnone
    obtain ⟨U, hU_sub, hU_open, hpU⟩ := _root_.mem_nhds_iff.mp hWu_nhds
    have hU_eq : U = {p} := by
      ext y
      refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ hpU⟩
      by_contra hyp
      have hyU := hU_sub hy
      exact hyp (hyU.2 (hnone y hyU.1 hyp))
    have hp_open : IsOpen ({p} : Set M) := hU_eq ▸ hU_open
    rcases isClopen_iff.mp ⟨isClosed_singleton, hp_open⟩ with h0 | h1
    · exact (Set.ext_iff.mp h0 p).mp rfl
    · obtain ⟨y, z, hyz⟩ := exists_pair_ne M
      have hy1 : y ∈ ({p} : Set M) := h1 ▸ mem_univ y
      have hz1 : z ∈ ({p} : Set M) := h1 ▸ mem_univ z
      exact hyz (hy1.trans hz1.symm)
  obtain ⟨x₀, hx₀_Wu, hx₀_ne, hx₀_ncrit⟩ := hx₀_ex
  -- Step 2: γ t = φ t x₀ runs from p (index 1) to q (index 0) and A = range γ is open.
  let γ : ℝ → M := fun t ↦ φ t x₀
  have hγ_cont : Continuous γ := φ.continuous continuous_id continuous_const
  have hγ_bot : Tendsto γ atBot (𝓝 p) := Flow.mem_unstableSet.mp hx₀_Wu
  obtain ⟨q, hq_crit, hγ_top⟩ := exists_tendsto_atTop_negGradientFlow hF x₀
  have hγ_anti : StrictAnti (F ∘ γ) :=
    strictAnti_comp_negGradientFlow_of_notMem_criticalPoints hF2 hx₀_ncrit
  have hF_bounds : ∀ t : ℝ, F q < F (γ t) ∧ F (γ t) < F p := fun t ↦
    ⟨lt_of_le_of_ne (le_of_tendsto ((hF2.continuous.continuousAt (x := q)).tendsto.comp hγ_top)
        ((eventually_ge_atTop t).mono fun _ hs ↦ hγ_anti.antitone hs)) (fun h ↦ by
        have h1 : F (γ (t + 1)) < F (γ t) := hγ_anti (lt_add_one t)
        have h2 : F q ≤ F (γ (t + 1)) :=
          le_of_tendsto ((hF2.continuous.continuousAt (x := q)).tendsto.comp hγ_top)
            ((eventually_ge_atTop (t + 1)).mono fun _ hs ↦ hγ_anti.antitone hs)
        linarith),
      lt_of_le_of_ne (ge_of_tendsto ((hF2.continuous.continuousAt (x := p)).tendsto.comp hγ_bot)
        ((eventually_le_atBot t).mono fun _ hs ↦ hγ_anti.antitone hs)) (fun h ↦ by
        have h1 : F (γ t) < F (γ (t - 1)) := hγ_anti (sub_one_lt t)
        have h2 : F (γ (t - 1)) ≤ F p :=
          ge_of_tendsto ((hF2.continuous.continuousAt (x := p)).tendsto.comp hγ_bot)
            ((eventually_le_atBot (t - 1)).mono fun _ hs ↦ hγ_anti.antitone hs)
        linarith)⟩
  have hpq : p ≠ q := fun h ↦ by
    have := hF_bounds 0
    rw [h] at this
    linarith
  have hq_idx : TauCeti.manifoldMorseIndex I F q = 0 := by
    have hle : TauCeti.manifoldMorseIndex I F q ≤ 1 :=
      hE ▸ TauCeti.manifoldMorseIndex_le_finrank (I := I) (f := F) (x := q)
    by_contra hne0
    have hq_dim : TauCeti.manifoldMorseIndex I F q = Module.finrank ℝ E := by omega
    have hlt_q := (hF.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hq_crit)
      |>.eventually_lt_of_manifoldMorseIndex_eq_finrank
        (Filter.Eventually.of_forall fun z ↦ hF.contMDiff z) hq_dim
    have hne_q : ∀ t : ℝ, γ t ≠ q := fun t h ↦ by
      have := (hF_bounds t).1
      rw [h] at this
      exact lt_irrefl _ this
    have htend := tendsto_nhdsWithin_iff.mpr
      ⟨hγ_top, Filter.Eventually.of_forall fun t ↦ mem_compl_singleton_iff.mpr (hne_q t)⟩
    obtain ⟨t, ht⟩ := (htend.eventually hlt_q).exists
    linarith [(hF_bounds t).1]
  have hγ_inj : Function.Injective γ := fun t₁ t₂ h ↦ by
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact absurd (congrArg F h) (ne_of_gt (hγ_anti hlt))
    · rfl
    · exact absurd (congrArg F h) (ne_of_lt (hγ_anti hgt))
  let A : Set M := Set.range γ
  have hA_conn : IsConnected A := by
    simpa [A] using isConnected_univ.image γ hγ_cont.continuousOn
  have hA_sub : A ⊆ ({p, q} : Set M)ᶜ := by
    rintro _ ⟨t, rfl⟩
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨fun h ↦ by have := (hF_bounds t).2; rw [h] at this; exact lt_irrefl _ this,
      fun h ↦ by have := (hF_bounds t).1; rw [h] at this; exact lt_irrefl _ this⟩
  have hA_open : IsOpen A := by
    have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    let e : M ≃ₜ AddCircle (1 : ℝ) :=
      e₀.trans ((Homeomorph.mulLeft (e₀ q)⁻¹).trans (AddCircle.homeomorphCircle one_ne_zero).symm)
    have heq : e q = 0 := by
      simp only [e, Homeomorph.trans_apply, Homeomorph.coe_mulLeft]
      rw [inv_mul_cancel]
      exact AddCircle.homeomorphCircle_symm_one one_ne_zero
    let oe := AddCircle.openPartialHomeomorphCoe (1 : ℝ) (0 : ℝ)
    have hA_target : e '' A ⊆ oe.target := by
      rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      simp only [oe, AddCircle.openPartialHomeomorphCoe_target, QuotientAddGroup.mk_zero,
        mem_compl_iff, mem_singleton_iff, ← heq, e.injective.eq_iff]
      intro h
      have := (hF_bounds t).1
      rw [h] at this
      exact lt_irrefl _ this
    let h : ℝ → ℝ := fun t ↦ oe.symm (e (γ t))
    have hh_cont : Continuous h := by
      have h_sub : Continuous (fun t ↦ (⟨e (γ t), hA_target ⟨γ t, ⟨t, rfl⟩, rfl⟩⟩ : oe.target)) :=
        (e.continuous.comp hγ_cont).subtype_mk _
      exact (continuousOn_iff_continuous_domRestrict.mp oe.continuousOn_invFun).comp h_sub
    have hh_inj : Function.Injective h := fun t₁ t₂ ht ↦ by
      have h1 := oe.right_inv (hA_target ⟨γ t₁, ⟨t₁, rfl⟩, rfl⟩)
      have h2 := oe.right_inv (hA_target ⟨γ t₂, ⟨t₂, rfl⟩, rfl⟩)
      have h3 : oe (h t₁) = oe (h t₂) := congrArg oe ht
      rw [h1, h2] at h3
      exact hγ_inj (e.injective h3)
    have hrange_open : IsOpen (Set.range h) :=
      isOpen_range_of_continuous_injective_real hh_cont hh_inj
    have himg_eq : e '' A = oe.target ∩ oe.symm ⁻¹' Set.range h := by
      ext y
      constructor
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
        exact ⟨hA_target ⟨γ t, ⟨t, rfl⟩, rfl⟩, ⟨t, rfl⟩⟩
      · rintro ⟨hy_t, ⟨t, ht⟩⟩
        have h1 : oe (h t) = e (γ t) := oe.right_inv (hA_target ⟨γ t, ⟨t, rfl⟩, rfl⟩)
        have h2 : oe (oe.symm y) = y := oe.right_inv hy_t
        rw [ht] at h1
        rw [h2] at h1
        exact ⟨γ t, ⟨t, rfl⟩, h1.symm⟩
    have heA_open : IsOpen (e '' A) := by
      rw [himg_eq]
      exact oe.isOpen_inter_preimage_symm hrange_open
    have hpre : A = e ⁻¹' (e '' A) := (e.preimage_image A).symm
    rw [hpre]
    exact heA_open.preimage e.continuous
  have hcl_A_eq : closure A = A ∪ {p, q} := by
    have hcomp : IsClosed (A ∪ {p, q}) := by
      rw [← coe_trajectoryClosureSubcontinuum hγ_cont hγ_bot hγ_top]
      exact (trajectoryClosureSubcontinuum hγ_cont hγ_bot hγ_top).isClosed
    apply Subset.antisymm
    · exact hcomp.closure_subset_iff.mpr subset_union_left
    · rintro x (hxA | rfl | rfl)
      · exact subset_closure hxA
      · exact mem_closure_of_tendsto hγ_bot (Filter.Eventually.of_forall fun t ↦ ⟨t, rfl⟩)
      · exact mem_closure_of_tendsto hγ_top (Filter.Eventually.of_forall fun t ↦ ⟨t, rfl⟩)
  let B : Set M := (closure A)ᶜ
  have hB_open : IsOpen B := isClosed_closure.isOpen_compl
  have hB_ne : B.Nonempty := by
    by_contra hB_empty
    rw [not_nonempty_iff_eq_empty] at hB_empty
    have hcompl_eq : ({p, q} : Set M)ᶜ = A := by
      ext x
      constructor
      · intro hx
        by_contra hxA
        have hx_cl : x ∉ closure A := by
          rw [hcl_A_eq]
          rintro (h1 | h2)
          · exact hxA h1
          · exact hx h2
        have hxB : x ∈ B := hx_cl
        rw [hB_empty] at hxB
        exact hxB
      · exact fun hxA ↦ hA_sub hxA
    have hconn_M : IsPreconnected ({p, q} : Set M)ᶜ := hcompl_eq ▸ hA_conn.isPreconnected
    have hconn_C : IsPreconnected ({e₀ p, e₀ q} : Set Circle)ᶜ := by
      have himg : e₀ '' ({p, q} : Set M)ᶜ = ({e₀ p, e₀ q} : Set Circle)ᶜ := by
        ext z
        constructor
        · rintro ⟨x, hx, rfl⟩
          simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hx ⊢
          exact ⟨fun h ↦ hx.1 (e₀.injective h), fun h ↦ hx.2 (e₀.injective h)⟩
        · intro hz
          refine ⟨e₀.symm z, ?_, e₀.apply_symm_apply z⟩
          simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz ⊢
          exact ⟨fun h ↦ hz.1 (by rw [← h, e₀.apply_symm_apply]),
            fun h ↦ hz.2 (by rw [← h, e₀.apply_symm_apply])⟩
      rw [← himg]
      exact hconn_M.image e₀ e₀.continuous.continuousOn
    exact Circle.not_isPreconnected_compl_pair (fun h ↦ hpq (e₀.injective h)) hconn_C
  -- Step 3: construct fixed Morse neighborhoods U_fix ∋ p, V_fix ∋ q and choose ε > 0.
  let a₀ : M := γ 0
  have ha₀_A : a₀ ∈ A := ⟨0, rfl⟩
  obtain ⟨b₀, hb₀_B⟩ := hB_ne
  have ha₀_ne_p : a₀ ≠ p := fun h ↦ by
    have ha := hA_sub ha₀_A
    rw [h] at ha
    exact ha (mem_insert _ _)
  have ha₀_ne_q : a₀ ≠ q := fun h ↦ by
    have ha := hA_sub ha₀_A
    rw [h] at ha
    exact ha (mem_insert_of_mem _ (mem_singleton _))
  have hb₀_ne_p : b₀ ≠ p := fun h ↦ hb₀_B (hcl_A_eq ▸ Or.inr (Or.inl h))
  have hb₀_ne_q : b₀ ≠ q := fun h ↦ hb₀_B (hcl_A_eq ▸ Or.inr (Or.inr h))
  have hWp_ex : ∃ Wp : Set M, IsOpen Wp ∧ p ∈ Wp ∧ q ∉ closure Wp ∧ a₀ ∉ closure Wp ∧
      b₀ ∉ closure Wp ∧ closure Wp ∩ TauCeti.criticalPoints I F ⊆ {p} ∧
      ∀ y ∈ closure Wp \ {p}, F y < F p := by
    have hlt_p := (hF.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hp_crit)
      |>.eventually_lt_of_manifoldMorseIndex_eq_finrank
        (Filter.Eventually.of_forall fun z ↦ hF.contMDiff z) hp_idx_dim
    rw [eventually_nhdsWithin_iff] at hlt_p
    have hS_nhds : {y : M | (y ≠ p → F y < F p) ∧ (y ∈ TauCeti.criticalPoints I F → y = p) ∧
        y ≠ q ∧ y ≠ a₀ ∧ y ≠ b₀} ∈ 𝓝 p := by
      filter_upwards [hlt_p, hp_iso, isOpen_compl_singleton.mem_nhds hpq,
        isOpen_compl_singleton.mem_nhds ha₀_ne_p.symm,
        isOpen_compl_singleton.mem_nhds hb₀_ne_p.symm] with y hy1 hy2 hyq hya hyb
      exact ⟨hy1, hy2, hyq, hya, hyb⟩
    obtain ⟨Kp, hKp_nhds, hKp_cl, hKp_sub⟩ := exists_mem_nhds_isClosed_subset hS_nhds
    obtain ⟨Wp, hWp_sub, hWp_open, hpWp⟩ := _root_.mem_nhds_iff.mp hKp_nhds
    have hcl_sub : closure Wp ⊆ Kp := hKp_cl.closure_subset_iff.mpr hWp_sub
    refine ⟨Wp, hWp_open, hpWp,
      fun hq ↦ (hKp_sub (hcl_sub hq)).2.2.1 rfl,
      fun ha ↦ (hKp_sub (hcl_sub ha)).2.2.2.1 rfl,
      fun hb ↦ (hKp_sub (hcl_sub hb)).2.2.2.2 rfl,
      fun y ⟨hy_cl, hy_cr⟩ ↦ (hKp_sub (hcl_sub hy_cl)).2.1 hy_cr,
      fun y ⟨hy_cl, hyp⟩ ↦ (hKp_sub (hcl_sub hy_cl)).1 hyp⟩
  obtain ⟨Wp, hWp_open, hpWp, hqWp, _, _, hWp_crit, hWp_max⟩ := hWp_ex
  obtain ⟨U_fix, hUfix_open, _, hpUfix, hUfix_sub, hUfix_bwd⟩ :=
    exists_backwardInvariant_open_connected_nhds hF hWp_open hpWp hqWp hWp_max
  have hWq_ex : ∃ Wq : Set M, IsOpen Wq ∧ q ∈ Wq ∧ p ∉ closure Wq ∧ a₀ ∉ closure Wq ∧
      b₀ ∉ closure Wq ∧ closure Wq ∩ TauCeti.criticalPoints I F ⊆ {q} ∧
      ∀ y ∈ closure Wq \ {q}, F q < F y := by
    have hlt_q := (hF.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hq_crit)
      |>.eventually_lt_of_manifoldMorseIndex_eq_zero
        (Filter.Eventually.of_forall fun z ↦ hF.contMDiff z) hq_idx
    rw [eventually_nhdsWithin_iff] at hlt_q
    have hS_nhds : {y : M | (y ≠ q → F q < F y) ∧ (y ∈ TauCeti.criticalPoints I F → y = q) ∧
        y ≠ p ∧ y ≠ a₀ ∧ y ≠ b₀} ∈ 𝓝 q := by
      filter_upwards [hlt_q, hF.eventually_eq_of_mem_criticalPoints q,
        isOpen_compl_singleton.mem_nhds hpq.symm,
        isOpen_compl_singleton.mem_nhds ha₀_ne_q.symm,
        isOpen_compl_singleton.mem_nhds hb₀_ne_q.symm] with y hy1 hy2 hyp hya hyb
      exact ⟨hy1, hy2, hyp, hya, hyb⟩
    obtain ⟨Kq, hKq_nhds, hKq_cl, hKq_sub⟩ := exists_mem_nhds_isClosed_subset hS_nhds
    obtain ⟨Wq, hWq_sub, hWq_open, hqWq⟩ := _root_.mem_nhds_iff.mp hKq_nhds
    have hcl_sub : closure Wq ⊆ Kq := hKq_cl.closure_subset_iff.mpr hWq_sub
    refine ⟨Wq, hWq_open, hqWq,
      fun hp ↦ (hKq_sub (hcl_sub hp)).2.2.1 rfl,
      fun ha ↦ (hKq_sub (hcl_sub ha)).2.2.2.1 rfl,
      fun hb ↦ (hKq_sub (hcl_sub hb)).2.2.2.2 rfl,
      fun y ⟨hy_cl, hy_cr⟩ ↦ (hKq_sub (hcl_sub hy_cl)).2.1 hy_cr,
      fun y ⟨hy_cl, hyq⟩ ↦ (hKq_sub (hcl_sub hy_cl)).1 hyq⟩
  obtain ⟨Wq, hWq_open, hqWq, hpWq, _, _, hWq_crit, hWq_min⟩ := hWq_ex
  obtain ⟨V_fix, hVfix_open, _, hqVfix, hVfix_sub, hVfix_fwd⟩ :=
    exists_forwardInvariant_open_connected_nhds hF hWq_open hqWq hpWq hWq_min
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp hUfix_open p hpUfix
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.isOpen_iff.mp hVfix_open q hqVfix
  obtain ⟨r₃, hr₃, hr₃_sub⟩ := Metric.isOpen_iff.mp hA_open a₀ ha₀_A
  obtain ⟨r₄, hr₄, hr₄_sub⟩ := Metric.isOpen_iff.mp hB_open b₀ hb₀_B
  set ε : ℝ := min (min (r₁ / 2) (r₂ / 2)) (min r₃ r₄)
  have hε : 0 < ε := lt_min (lt_min (half_pos hr₁) (half_pos hr₂)) (lt_min hr₃ hr₄)
  have hball_p : Metric.closedBall p ε ⊆ U_fix :=
    (Metric.closedBall_subset_ball (by
      calc ε ≤ min (r₁ / 2) (r₂ / 2) := min_le_left _ _
        _ ≤ r₁ / 2 := min_le_left _ _
        _ < r₁ := half_lt_self hr₁)).trans hr₁_sub
  have hball_q : Metric.closedBall q ε ⊆ V_fix :=
    (Metric.closedBall_subset_ball (by
      calc ε ≤ min (r₁ / 2) (r₂ / 2) := min_le_left _ _
        _ ≤ r₂ / 2 := min_le_right _ _
        _ < r₂ := half_lt_self hr₂)).trans hr₂_sub
  have hball_a : Metric.ball a₀ ε ⊆ A :=
    (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))).trans hr₃_sub
  have hball_b : Metric.ball b₀ ε ⊆ B :=
    (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))).trans hr₄_sub
  -- Step 4: assume two-sided shadowing, construct U_p, V_q and pseudo-orbit X_n, get contradiction.
  change ¬ Dynamics.HasTwoSidedShadowing (TopologicalSpace.Subcontinuum.mapHomeomorph f)
  rw [Dynamics.hasTwoSidedShadowing_iff]
  intro hshad
  obtain ⟨δ, hδ, hshad_δ⟩ := hshad ε hε
  obtain ⟨Up, hUp_open, hUp_conn, hpUp, hUp_sub, hUp_bwd⟩ :=
    exists_backwardInvariant_open_connected_nhds hF
      (hUfix_open.inter Metric.isOpen_ball) ⟨hpUfix, Metric.mem_ball_self (half_pos hδ)⟩
      (fun hq ↦ hqWp ((closure_mono (inter_subset_left.trans hUfix_sub)) hq))
      (fun y hy ↦ hWp_max y ⟨(closure_mono (inter_subset_left.trans hUfix_sub)) hy.1, hy.2⟩)
  obtain ⟨Vq, hVq_open, hVq_conn, hqVq, hVq_sub, hVq_fwd⟩ :=
    exists_forwardInvariant_open_connected_nhds hF
      (hVfix_open.inter Metric.isOpen_ball) ⟨hqVfix, Metric.mem_ball_self (half_pos hδ)⟩
      (fun hp ↦ hpWq ((closure_mono (inter_subset_left.trans hVfix_sub)) hp))
      (fun y hy ↦ hWq_min y ⟨(closure_mono (inter_subset_left.trans hVfix_sub)) hy.1, hy.2⟩)
  have hUp_not_cl_q : q ∉ closure Up := fun hq ↦
    hqWp ((closure_mono ((hUp_sub.trans inter_subset_left).trans hUfix_sub)) hq)
  have hVq_not_cl_p : p ∉ closure Vq := fun hp ↦
    hpWq ((closure_mono ((hVq_sub.trans inter_subset_left).trans hVfix_sub)) hp)
  have hUp_cont : TopologicalSpace.IsContinuum Upᶜ :=
    compl_isContinuum_of_connected_open_arc e₀ ⟨p, hpUp⟩ hUp_open hUp_conn hUp_not_cl_q
  have hVq_cont : TopologicalSpace.IsContinuum Vqᶜ :=
    compl_isContinuum_of_connected_open_arc e₀ ⟨q, hqVq⟩ hVq_open hVq_conn hVq_not_cl_p
  let X₁ : TopologicalSpace.Subcontinuum M :=
    TopologicalSpace.Subcontinuum.ofIsContinuum hUp_cont
  let Y₁ : TopologicalSpace.Subcontinuum M :=
    TopologicalSpace.Subcontinuum.ofIsContinuum hVq_cont
  let X_neg1 : TopologicalSpace.Subcontinuum M :=
    (TopologicalSpace.Subcontinuum.mapHomeomorph f).symm Y₁
  let X₀ : TopologicalSpace.Subcontinuum M := TopologicalSpace.Subcontinuum.univ
  let C_f := TopologicalSpace.Subcontinuum.mapHomeomorph f
  let X : ℤ → TopologicalSpace.Subcontinuum M := fun n ↦
    if 0 < n then (C_f ^ (n - 1)) X₁
    else if n = 0 then X₀
    else (C_f ^ (n + 1)) X_neg1
  have hX0_dist : dist X₀ X₁ < δ :=
    dist_univ_compl_lt_of_subset_ball hUp_open hpUp
      (fun hq ↦ hUp_not_cl_q (subset_closure hq)) hδ (hUp_sub.trans inter_subset_right) hUp_cont
  have hY1_dist : dist Y₁ X₀ < δ := by
    rw [dist_comm]
    exact dist_univ_compl_lt_of_subset_ball hVq_open hqVq
      (fun hp ↦ hVq_not_cl_p (subset_closure hp)) hδ (hVq_sub.trans inter_subset_right) hVq_cont
  have hX_pseudo : Dynamics.IsTwoSidedPseudoOrbit C_f δ X := by
    rw [Dynamics.isTwoSidedPseudoOrbit_iff]
    refine ⟨hδ, fun n ↦ ?_⟩
    by_cases hn_pos : 0 < n
    · have hn1 : 0 < n + 1 := by omega
      have hLHS : C_f (X n) = (C_f ^ n) X₁ := by
        dsimp [X]
        simp only [hn_pos, ↓reduceIte, ← Homeomorph.mul_apply, ← zpow_one_add]
        ring_nf
      have hRHS : X (n + 1) = (C_f ^ n) X₁ := by
        dsimp [X]
        simp only [hn1, ↓reduceIte]
        ring_nf
      rw [hLHS, hRHS, dist_self]
      exact hδ
    · by_cases hn0 : n = 0
      · subst hn0
        have hLHS : C_f (X 0) = X₀ := by
          dsimp [X]
          apply SetLike.coe_injective
          rw [TopologicalSpace.Subcontinuum.mapHomeomorph_apply,
            TopologicalSpace.Subcontinuum.coe_map, TopologicalSpace.Subcontinuum.coe_univ,
            Set.image_univ]
          exact f.surjective.range_eq
        have hRHS : X (0 + 1) = X₁ := by
          rw [zero_add]
          dsimp [X]
          simp only [zpow_zero, Homeomorph.one_apply]
        rw [hLHS, hRHS]
        exact hX0_dist
      · have hn_lt : n < 0 := lt_of_le_of_ne (le_of_not_gt hn_pos) hn0
        by_cases hn_neg1 : n = -1
        · subst hn_neg1
          have hLHS : C_f (X (-1)) = Y₁ := by
            dsimp [X]
            rw [zpow_zero, Homeomorph.one_apply]
            exact C_f.apply_symm_apply Y₁
          have hRHS : X 0 = X₀ := by
            dsimp [X]
          simpa only [neg_add_cancel, hLHS, hRHS] using hY1_dist
        · have hn1_neg : n + 1 < 0 := by omega
          have hLHS : C_f (X n) = (C_f ^ (n + 2)) X_neg1 := by
            dsimp [X]
            have h1 : ¬ (0 < n) := hn_pos
            simp only [h1, hn0, ↓reduceIte, ← Homeomorph.mul_apply, ← zpow_one_add]
            ring_nf
          have hRHS : X (n + 1) = (C_f ^ (n + 2)) X_neg1 := by
            dsimp [X]
            have h1 : ¬ (0 < n + 1) := by omega
            have h2 : n + 1 ≠ 0 := by omega
            simp only [h1, h2, ↓reduceIte]
            ring_nf
          rw [hLHS, hRHS, dist_self]
          exact hδ
  obtain ⟨K, hK_shad⟩ := hshad_δ X hX_pseudo
  rw [Dynamics.twoSidedShadows_iff] at hK_shad
  -- Step 5: K hits A and B, yet avoids p and q, contradicting connectedness of K.
  have hK0 : dist K X₀ < ε := by
    have h := hK_shad.2 0
    simpa [X, C_f] using h
  rw [dist_subcontinuum_lt_iff] at hK0
  have ha₀_hit : ((K : Set M) ∩ A).Nonempty := by
    have ha_mem := hK0.2 (by rw [TopologicalSpace.Subcontinuum.coe_univ]; exact mem_univ a₀)
    obtain ⟨y, hyK, hya⟩ := Metric.mem_thickening_iff.mp ha_mem
    exact ⟨y, hyK, hball_a (by simpa [Metric.mem_ball, dist_comm] using hya)⟩
  have hb₀_hit : ((K : Set M) ∩ B).Nonempty := by
    have hb_mem := hK0.2 (by rw [TopologicalSpace.Subcontinuum.coe_univ]; exact mem_univ b₀)
    obtain ⟨y, hyK, hyb⟩ := Metric.mem_thickening_iff.mp hb_mem
    exact ⟨y, hyK, hball_b (by simpa [Metric.mem_ball, dist_comm] using hyb)⟩
  obtain ⟨N₁, hN1_pos, hN1⟩ := exists_exit_time_of_backwardInvariant hF hp_crit hUfix_open hpUfix
    hUfix_bwd ((Set.inter_subset_inter_left _ (closure_mono hUfix_sub)).trans hWp_crit)
    (fun y hy ↦ hWp_max y ⟨closure_mono hUfix_sub hy.1, hy.2⟩) hUp_open hpUp
  obtain ⟨N₂, hN2_pos, hN2⟩ := exists_exit_time_of_forwardInvariant hF hq_crit hVfix_open hqVfix
    hVfix_fwd ((Set.inter_subset_inter_left _ (closure_mono hVfix_sub)).trans hWq_crit)
    (fun y hy ↦ hWq_min y ⟨closure_mono hVfix_sub hy.1, hy.2⟩) hVq_open hqVq
  have hp_not_K : p ∉ (K : Set M) := by
    intro hpK
    set m : ℤ := (N₁ : ℤ) + 1
    have hshad_m : dist ((C_f ^ m) K) (X m) < ε := hK_shad.2 m
    rw [dist_subcontinuum_lt_iff] at hshad_m
    have hp_mem_Km : p ∈ (((C_f ^ m) K : TopologicalSpace.Subcontinuum M) : Set M) := by
      rw [coe_subcontinuum_mapHomeomorph_zpow]
      refine ⟨p, hpK, ?_⟩
      rw [negGradientFlow_timeOne_zpow_apply]
      exact (forall_negGradientFlow_eq_self_iff hF2 p).mpr hp_crit _
    have hp_thick := hshad_m.1 hp_mem_Km
    obtain ⟨z, hz_mem, hpz⟩ := Metric.mem_thickening_iff.mp hp_thick
    have hXm_eq : X m = (C_f ^ (N₁ : ℤ)) X₁ := by
      dsimp [X, m]
      have hm_pos : 0 < (N₁ : ℤ) + 1 := by omega
      simp only [hm_pos, ↓reduceIte]
      ring_nf
    rw [hXm_eq, coe_subcontinuum_mapHomeomorph_zpow] at hz_mem
    obtain ⟨x, hxX₁, rfl⟩ := hz_mem
    have hxUp : x ∈ Upᶜ := by
      simpa [X₁, TopologicalSpace.Subcontinuum.coe_ofIsContinuum] using hxX₁
    have hz_not_Ufix : (f ^ (N₁ : ℤ)) x ∉ U_fix := by
      rw [negGradientFlow_timeOne_zpow_apply]
      exact hN1 x hxUp N₁ le_rfl
    exact hz_not_Ufix (hball_p (Metric.mem_closedBall.mpr (by rw [dist_comm]; exact hpz.le)))
  have hq_not_K : q ∉ (K : Set M) := by
    intro hqK
    set m : ℤ := -(N₂ : ℤ)
    have hshad_m : dist ((C_f ^ m) K) (X m) < ε := hK_shad.2 m
    rw [dist_subcontinuum_lt_iff] at hshad_m
    have hq_mem_Km : q ∈ (((C_f ^ m) K : TopologicalSpace.Subcontinuum M) : Set M) := by
      rw [coe_subcontinuum_mapHomeomorph_zpow]
      refine ⟨q, hqK, ?_⟩
      rw [negGradientFlow_timeOne_zpow_apply]
      exact (forall_negGradientFlow_eq_self_iff hF2 q).mpr hq_crit _
    have hq_thick := hshad_m.1 hq_mem_Km
    obtain ⟨z, hz_mem, hqz⟩ := Metric.mem_thickening_iff.mp hq_thick
    have hXm_eq : X m = (C_f ^ m) Y₁ := by
      dsimp [X, m]
      have h1 : ¬ (0 < -(N₂ : ℤ)) := by omega
      have h2 : (-(N₂ : ℤ)) ≠ 0 := by omega
      simp only [h1, h2, ↓reduceIte]
      have hsymm : X_neg1 = (C_f ^ (-1 : ℤ)) Y₁ := by
        rw [zpow_neg_one]
        rfl
      rw [hsymm, ← Homeomorph.mul_apply, ← zpow_add]
      congr 2
      ring
    rw [hXm_eq, coe_subcontinuum_mapHomeomorph_zpow] at hz_mem
    obtain ⟨x, hxY₁, rfl⟩ := hz_mem
    have hxVq : x ∈ Vqᶜ := by
      simpa [Y₁, TopologicalSpace.Subcontinuum.coe_ofIsContinuum] using hxY₁
    have hz_not_Vfix : (f ^ m) x ∉ V_fix := by
      rw [negGradientFlow_timeOne_zpow_apply]
      simpa [m] using hN2 x hxVq N₂ le_rfl
    exact hz_not_Vfix (hball_q (Metric.mem_closedBall.mpr (by rw [dist_comm]; exact hqz.le)))
  have hK_sub_AB : (K : Set M) ⊆ A ∪ B := by
    intro x hxK
    by_cases hxcl : x ∈ closure A
    · rw [hcl_A_eq] at hxcl
      rcases hxcl with hxA | rfl | rfl
      · exact Or.inl hxA
      · exact (hp_not_K hxK).elim
      · exact (hq_not_K hxK).elim
    · exact Or.inr hxcl
  have hAB_disj : Disjoint A B :=
    Set.disjoint_left.mpr fun _ hxA hxB ↦ hxB (subset_closure hxA)
  have hK_sub_A : (K : Set M) ⊆ A :=
    K.isConnected.isPreconnected.subset_left_of_subset_union hA_open hB_open hAB_disj hK_sub_AB
      ha₀_hit
  obtain ⟨b_hit, hbK, hbB⟩ := hb₀_hit
  exact Set.disjoint_left.mp hAB_disj (hK_sub_A hbK) hbB

end MainDimOne

end Papers.arxiv_2503_09745

