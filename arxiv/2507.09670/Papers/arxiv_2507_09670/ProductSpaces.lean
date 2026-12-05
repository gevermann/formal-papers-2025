module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saak Gabriyelyan, Evgenii Reznichenko,
   "Functions on products $X \times Y$ with applications to Ascoli spaces,
   $k_{\mathbb{R}}$-spaces and $s_{\mathbb{R}}$-spaces", arXiv:2507.09670,
   https://arxiv.org/abs/2507.09670. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Compactification.DieudonneCompletion
public import PaperLib.Topology.Compactification.Realcompact
public import PaperLib.Topology.Compactness.CountablyParacompact
public import PaperLib.Topology.Compactness.SelectiveCompactness
public import PaperLib.Topology.ContinuousMap.AscoliSpace
public import PaperLib.Topology.ContinuousMap.FunctionallyCountable
public import PaperLib.Topology.ContinuousMap.SupportIdeal
public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.Order
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.Sequences
import Mathlib.Data.Nat.Nth
import Mathlib.SetTheory.Ordinal.Topology
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.UniformSpace.OfCompactT2

/-!
# Functions on Products $X \times Y$ for $k_{\mathbb{R}}$-Spaces and $s_{\mathbb{R}}$-Spaces

This module formalizes the product theorems and counterexamples for Ascoli spaces,
$k_{\mathbb{R}}$-spaces, and $s_{\mathbb{R}}$-spaces proved unconditionally under standard Lean
axioms:

* Preservation of $k_{\mathbb{R}}$-spaces under products with locally compact spaces
  (`p_lc_kR_eq_kR`) and with all compact Hausdorff spaces (`t_kR_prod_compact`).
* Construction of a Fréchet--Urysohn fan $Y$ such that $X \times Y$ is not an Ascoli space
  whenever $X$ fails to be locally functionally bounded (`p_product_Ascoli`), together with the
  equivalence of local pseudocompactness and local functional boundedness (`l_lpc_eq_lfb`).
* Hušek's characterization of Tychonoff spaces $Y$ whose product $X \times Y$ with every
  $k_{\mathbb{R}}$-space (or every Fréchet--Urysohn space) $X$ is a $k_{\mathbb{R}}$-space
  (`t_kR_product_mu`), proved via the locally compact locus in the Dieudonné completion.
* Counterexample $\omega_1 + 1$: compact Hausdorff, closed-embeddable into $\mathbb{R}^{\omega_1}$,
  yet not an $s_{\mathbb{R}}$-space (`rem_sR_perman_omega1Succ_not_sR`,
  `rem_sR_perman_omega1Succ_embeds_pi_real`).
* Preservation of $s_{\mathbb{R}}$-spaces under products with locally compact
  $s_{\mathbb{R}}$-spaces (`t_lc_sR_eq_sR`), the $s_{\mathbb{R}}$-product characterization
  (`p_sR_product`), and products with locally compact sequential spaces (`t_sR_prod_compact`).
-/

public section

namespace Papers.arxiv_2507_09670

open TopologicalSpace Filter Topology
open scoped Cardinal

universe u v

/-! ### Auxiliary Product, Extension, and Compact-Open Helpers -/

private theorem isRQuotientMap_id_prod_of_weaklyLocallyCompactSpace
    {Z Q Y : Type*} [TopologicalSpace Z] [TopologicalSpace Q] [TopologicalSpace Y]
    [WeaklyLocallyCompactSpace Z] {q : Q → Y} (hq : IsRQuotientMap q) :
    IsRQuotientMap (Prod.map (_root_.id : Z → Z) q) := by
  have h1 : IsRQuotientMap (Prod.map q (_root_.id : Z → Z)) :=
    hq.prod_id_of_weaklyLocallyCompactSpace
  have h2 : Prod.map (_root_.id : Z → Z) q =
      (Homeomorph.prodComm Y Z) ∘ Prod.map q (_root_.id : Z → Z) ∘
        (Homeomorph.prodComm Z Q) := by
    ext ⟨z, a⟩ <;> rfl
  rw [h2]
  exact (Homeomorph.prodComm Y Z).isQuotientMap.isRQuotientMap.comp
    (h1.comp (Homeomorph.prodComm Z Q).isQuotientMap.isRQuotientMap)

private theorem isBoundedSubset_closure {X : Type*} [TopologicalSpace X] {W : Set X}
    (hW : IsBoundedSubset W) : IsBoundedSubset (closure W) := by
  intro f
  exact (hW f).closure.subset (image_closure_subset_closure_image f.continuous)

private theorem isKRSpace_of_isSRSpace {X : Type*} [TopologicalSpace X] (hX : IsSRSpace X) :
    IsKRSpace X := by
  rw [isKRSpace_iff]
  intro _ hf
  exact hX.continuous_of_seqContinuous hf.seqContinuous

private theorem isKRSpace_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsKRSpace X) (e : X ≃ₜ Y) : IsKRSpace Y :=
  hX.of_isRQuotientMap e.isQuotientMap.isRQuotientMap

private theorem isSRSpace_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsSRSpace X) (e : X ≃ₜ Y) : IsSRSpace Y :=
  hX.of_isRQuotientMap e.isQuotientMap.isRQuotientMap

private theorem isAscoliSpace_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsAscoliSpace X) (e : X ≃ₜ Y) : IsAscoliSpace Y := by
  obtain ⟨hT35X, hX_eq⟩ := isAscoliSpace_iff.mp hX
  have hT35Y : T35Space Y := by
    have : T35Space X := hT35X
    exact e.symm.isEmbedding.t35Space
  refine isAscoliSpace_iff.mpr ⟨hT35Y, fun K hK ↦ ?_⟩
  let ec : C(X, Y) := ⟨e, e.continuous⟩
  let pre : C(Y, ℝ) → C(X, ℝ) := fun f ↦ f.comp ec
  have hpre_cont : Continuous pre :=
    ContinuousMap.continuous_precomp ec
  have hK' : @IsCompact C(X, ℝ) ContinuousMap.compactOpen (pre '' K) := hK.image hpre_cont
  have heq : Set.Equicontinuous ((⇑) '' (pre '' K)) := hX_eq (pre '' K) hK'
  intro y
  have heq_x := heq (e.symm y)
  rw [Metric.uniformity_basis_dist.equicontinuousAt_iff_right] at heq_x ⊢
  intro ε hε
  have hev := e.symm.continuous.continuousAt (heq_x ε hε)
  filter_upwards [hev] with y' hy'
  rintro ⟨_, ⟨f, hfK, rfl⟩⟩
  have h1 := hy' ⟨_, ⟨f.comp ec, ⟨f, hfK, rfl⟩, rfl⟩⟩
  simpa [ec] using h1

private theorem ext_prod_compact_dieudonneCompletion
    {K : Type*} {Y : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [TopologicalSpace Y] [T35Space Y] {f : K × Y → ℝ} (hf : Continuous f) :
    ∃ g : K × dieudonneCompletion Y → ℝ, Continuous g ∧
      ∀ (k : K) (y : Y),
        g (k, ⟨stoneCechUnit y, stoneCechUnit_mem_dieudonneCompletion y⟩) = f (k, y) := by
  let φ : Y → C(K, ℝ) := fun y ↦
    ⟨fun k ↦ f (k, y), hf.comp (continuous_id.prodMk continuous_const)⟩
  have hφ_cont : Continuous φ := by
    refine ContinuousMap.continuous_of_continuous_uncurry φ ?_
    exact hf.comp continuous_swap
  obtain ⟨φhat, ⟨hφhat_cont, hφhat_ext⟩, _⟩ :=
    existsUnique_continuous_extension_dieudonneCompletion hφ_cont
  refine ⟨fun kp ↦ φhat kp.2 kp.1, ?_, fun k y ↦ ?_⟩
  · exact continuous_eval.comp ((hφhat_cont.comp continuous_snd).prodMk continuous_fst)
  · exact congrFun (congrArg DFunLike.coe (hφhat_ext y)) k

private def dieudonneLocallyCompactLocus (Y : Type u) [TopologicalSpace Y] [T35Space Y] :
    Set (dieudonneCompletion Y) :=
  {p : dieudonneCompletion Y | ∃ K ∈ 𝓝 p, IsCompact K}

private theorem isOpen_dieudonneLocallyCompactLocus (Y : Type u) [TopologicalSpace Y] [T35Space Y] :
    IsOpen (dieudonneLocallyCompactLocus Y) := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨K, hKp, hKc⟩
  obtain ⟨V, hVK, hVo, hpV⟩ := mem_nhds_iff.mp hKp
  exact Filter.mem_of_superset (hVo.mem_nhds hpV) fun q hqV ↦
    ⟨K, Filter.mem_of_superset (hVo.mem_nhds hqV) hVK, hKc⟩

private theorem weaklyLocallyCompactSpace_dieudonneLocallyCompactLocus
    (Y : Type u) [TopologicalSpace Y] [T35Space Y] :
    WeaklyLocallyCompactSpace (dieudonneLocallyCompactLocus Y) := by
  refine ⟨fun p ↦ ?_⟩
  obtain ⟨K, hKp, hKc⟩ := p.2
  obtain ⟨V, hVK, hVo, hpV⟩ := mem_nhds_iff.mp hKp
  obtain ⟨C, hpC, hCc, hCV⟩ := exists_mem_nhds_isClosed_subset (hVo.mem_nhds hpV)
  have hcl_sub : C ⊆ dieudonneLocallyCompactLocus Y := fun q hq ↦
    ⟨K, Filter.mem_of_superset (hVo.mem_nhds (hCV hq)) hVK, hKc⟩
  refine ⟨Subtype.val ⁻¹' C, ?_, ?_⟩
  · refine IsEmbedding.subtypeVal.isCompact_iff.mpr ?_
    rw [Set.image_preimage_eq_inter_range, Subtype.range_val, Set.inter_eq_left.mpr hcl_sub]
    exact hKc.of_isClosed_subset hCc (hCV.trans hVK)
  · exact continuous_subtype_val.continuousAt.preimage_mem_nhds hpC

private theorem stoneCechUnit_mem_dieudonneLocallyCompactLocus
    {Y : Type u} [TopologicalSpace Y] [T35Space Y] (hY : IsLocallyPseudocompact Y) (y : Y) :
    (⟨stoneCechUnit y, stoneCechUnit_mem_dieudonneCompletion y⟩ : dieudonneCompletion Y) ∈
      dieudonneLocallyCompactLocus Y := by
  obtain ⟨W, hWo, hyW, hWps⟩ := isLocallyPseudocompact_iff.mp hY y
  have hWb : IsBoundedSubset W :=
    (IsBoundedSubset.of_isPseudocompact hWps).mono subset_closure
  let U : Set (dieudonneCompletion Y) :=
    Subtype.val ⁻¹' (stoneCechOpenExt W ∩ dieudonneCompletion Y)
  have hUo : IsOpen U := by
    have hU_eq : U = Subtype.val ⁻¹' stoneCechOpenExt W := by
      ext p; simp [U]
    rw [hU_eq]
    exact (isOpen_stoneCechOpenExt W).preimage continuous_subtype_val
  have hyU :
      (⟨stoneCechUnit y, stoneCechUnit_mem_dieudonneCompletion y⟩ : dieudonneCompletion Y) ∈ U := by
    refine ⟨?_, stoneCechUnit_mem_dieudonneCompletion y⟩
    have hy' : y ∈ stoneCechUnit ⁻¹' stoneCechOpenExt W := by
      rwa [preimage_stoneCechUnit_stoneCechOpenExt hWo]
    exact hy'
  refine ⟨closure U, Filter.mem_of_superset (hUo.mem_nhds hyU) subset_closure, ?_⟩
  exact isCompact_closure_stoneCechOpenExt_inter_dieudonneCompletion hWo hWb

private noncomputable def toDieudonneLocallyCompactLocus
    {Y : Type u} [TopologicalSpace Y] [T35Space Y] (hY : IsLocallyPseudocompact Y) (y : Y) :
    dieudonneLocallyCompactLocus Y :=
  ⟨⟨stoneCechUnit y, stoneCechUnit_mem_dieudonneCompletion y⟩,
    stoneCechUnit_mem_dieudonneLocallyCompactLocus hY y⟩

private theorem denseRange_toDieudonneLocallyCompactLocus
    {Y : Type u} [TopologicalSpace Y] [T35Space Y] (hY : IsLocallyPseudocompact Y) :
    DenseRange (toDieudonneLocallyCompactLocus hY) := by
  have hcomp : (Subtype.val : dieudonneLocallyCompactLocus Y → dieudonneCompletion Y) ∘
      toDieudonneLocallyCompactLocus hY =
      fun y : Y ↦
        (⟨stoneCechUnit y, stoneCechUnit_mem_dieudonneCompletion y⟩ : dieudonneCompletion Y) :=
    rfl
  rw [denseRange_iff_closure_range]
  ext p
  simp only [Set.mem_univ, iff_true]
  have hp_cl : p.1 ∈ closure (Set.range (fun y : Y ↦
      (⟨stoneCechUnit y, stoneCechUnit_mem_dieudonneCompletion y⟩ : dieudonneCompletion Y))) :=
    (denseRange_stoneCechUnit_dieudonneCompletion Y) p.1
  rw [← hcomp, Set.range_comp] at hp_cl
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  exact hp_cl

private theorem exists_continuous_extension_dieudonneLocallyCompactLocus
    {Y : Type u} [TopologicalSpace Y] [T35Space Y] (hY : IsLocallyPseudocompact Y)
    {φ : Y → ℝ} (hφ : Continuous φ) :
    ∃ φL : dieudonneLocallyCompactLocus Y → ℝ, Continuous φL ∧
      ∀ y : Y, φL (toDieudonneLocallyCompactLocus hY y) = φ y := by
  obtain ⟨φhat, ⟨hφhat_cont, hφhat_ext⟩, _⟩ :=
    existsUnique_continuous_extension_dieudonneCompletion hφ
  exact ⟨fun p ↦ φhat p.1, hφhat_cont.comp continuous_subtype_val, fun y ↦ hφhat_ext y⟩

private theorem frechetUrysohnSpace_punit : FrechetUrysohnSpace PUnit.{u + 1} := by
  refine ⟨fun A ↦ ?_⟩
  by_cases hA : A.Nonempty
  · obtain ⟨a, ha⟩ := hA
    have hA_eq : A = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true]
      exact Subsingleton.elim x a ▸ ha
    rw [hA_eq, closure_univ]
    intro x _
    exact ⟨fun _ ↦ a, fun _ ↦ Set.mem_univ _,
      by rw [Subsingleton.elim a x]; exact tendsto_const_nhds⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hA
    simp [hA]

private theorem metrizableSpace_of_countable_compact_t2
    (K : Type*) [τ₀ : TopologicalSpace K] [Countable K] [CompactSpace K] [T2Space K] :
    MetrizableSpace K := by
  have hsec : SecondCountableTopology K := by
    let P := {p : K × K // p.1 ≠ p.2}
    have hsep : ∀ p : P, ∃ U V : Set K, IsOpen U ∧ IsOpen V ∧
        p.1.1 ∈ U ∧ p.1.2 ∈ V ∧ Disjoint U V :=
      fun p ↦ t2_separation p.2
    choose U V hUo hVo hp1U hp2V hUV using hsep
    let ℬ : Set (Set K) := {Set.univ} ∪ Set.range U ∪ Set.range V
    have hℬ_count : ℬ.Countable :=
      ((Set.countable_singleton _).union (Set.countable_range U)).union (Set.countable_range V)
    have hℬ_open : ∀ B ∈ ℬ, @IsOpen K τ₀ B := by
      rintro B ((rfl | ⟨p, rfl⟩) | ⟨p, rfl⟩)
      · exact isOpen_univ
      · exact hUo p
      · exact hVo p
    let τ' : TopologicalSpace K := generateFrom ℬ
    have hle : τ₀ ≤ τ' :=
      @le_generateFrom K τ₀ ℬ hℬ_open
    have ht2' : @T2Space K τ' := by
      refine (@t2Space_iff_disjoint_nhds K τ').mpr fun a b hab ↦ ?_
      let p : P := ⟨(a, b), hab⟩
      have hU_open' : @IsOpen K τ' (U p) :=
        isOpen_generateFrom_of_mem (Or.inl (Or.inr ⟨p, rfl⟩))
      have hV_open' : @IsOpen K τ' (V p) :=
        isOpen_generateFrom_of_mem (Or.inr ⟨p, rfl⟩)
      exact disjoint_of_disjoint_of_mem (hUV p)
        (@IsOpen.mem_nhds K τ' _ _ hU_open' (hp1U p))
        (@IsOpen.mem_nhds K τ' _ _ hV_open' (hp2V p))
    have hid_cont : @Continuous K K τ₀ τ' id :=
      continuous_id_of_le hle
    have hcomp₀ : @CompactSpace K τ₀ := ‹_›
    have hid_closed : @Topology.IsClosedEmbedding K K τ₀ τ' id :=
      @Continuous.isClosedEmbedding K K τ₀ τ' hcomp₀ ht2' (f := id)
        hid_cont Function.injective_id
    obtain ⟨hind, -⟩ := @Topology.IsClosedEmbedding.isEmbedding K K τ₀ τ' (f := id) hid_closed
    let hid_homeo : @Homeomorph K K τ₀ τ' :=
      @Homeomorph.mk K K τ₀ τ' (Equiv.refl K) hid_cont
        ((@Topology.IsInducing.continuous_iff K K K id id τ₀ τ' τ' hind).mpr
          (@continuous_id K τ'))
    have hcount_ℬ : Countable ℬ := hℬ_count.to_subtype
    let 𝒞 : Set (Set K) := {S : Set K | ∃ F : Finset ℬ, S = ⋂ B ∈ F, (B.1 : Set K)}
    have h𝒞_count : 𝒞.Countable := by
      refine (Set.countable_range fun F : Finset ℬ ↦ ⋂ B ∈ F, (B.1 : Set K)).mono ?_
      rintro S ⟨F, rfl⟩
      exact ⟨F, rfl⟩
    have h𝒞_basis : @IsTopologicalBasis K τ' 𝒞 := by
      refine @isTopologicalBasis_of_isOpen_of_nhds K τ' 𝒞 (fun S hS ↦ ?_) (fun x W hxW hWo ↦ ?_)
      · rcases hS with ⟨F, rfl⟩
        induction F using Finset.induction_on with
        | empty =>
          simp
        | insert B F _ ih =>
          have hset : (⋂ B' ∈ insert B F, (B'.1 : Set K)) =
              (B.1 : Set K) ∩ (⋂ B' ∈ F, (B'.1 : Set K)) := by
            simp
          rw [hset]
          exact @IsOpen.inter K τ' _ _ (isOpen_generateFrom_of_mem B.2) ih
      · change GenerateOpen ℬ W at hWo
        induction hWo with
        | basic s hs =>
          let B₀ : ℬ := ⟨s, hs⟩
          refine ⟨⋂ B ∈ ({B₀} : Finset ℬ), (B.1 : Set K), ⟨{B₀}, rfl⟩, ?_, ?_⟩
          · simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left]
            exact hxW
          · intro y hy
            simpa [B₀] using hy
        | univ =>
          refine ⟨⋂ B ∈ (∅ : Finset ℬ), (B.1 : Set K), ⟨∅, rfl⟩, by simp, fun _ _ ↦ trivial⟩
        | inter s t _ _ ihs iht =>
          obtain ⟨_, ⟨F₁, rfl⟩, hx₁, hsub₁⟩ := ihs hxW.1
          obtain ⟨_, ⟨F₂, rfl⟩, hx₂, hsub₂⟩ := iht hxW.2
          classical
          refine ⟨⋂ B ∈ F₁ ∪ F₂, (B.1 : Set K), ⟨F₁ ∪ F₂, rfl⟩, ?_, ?_⟩
          · simp only [Set.mem_iInter, Finset.mem_union] at hx₁ hx₂ ⊢
            rintro B (hB | hB)
            · exact hx₁ B hB
            · exact hx₂ B hB
          · intro y hy
            simp only [Set.mem_iInter, Finset.mem_union] at hy
            exact ⟨hsub₁ (Set.mem_iInter.mpr fun B ↦ Set.mem_iInter.mpr fun hB ↦ hy B (Or.inl hB)),
              hsub₂ (Set.mem_iInter.mpr fun B ↦ Set.mem_iInter.mpr fun hB ↦ hy B (Or.inr hB))⟩
        | sUnion 𝒮 _ ih =>
          obtain ⟨S, hS𝒮, hxS⟩ := hxW
          obtain ⟨U₀, hU₀𝒞, hxU₀, hU₀S⟩ := ih S hS𝒮 hxS
          exact ⟨U₀, hU₀𝒞, hxU₀, Set.Subset.trans hU₀S (Set.subset_sUnion_of_mem hS𝒮)⟩
    have hsec' : @SecondCountableTopology K τ' :=
      ⟨⟨𝒞, h𝒞_count, h𝒞_basis.eq_generateFrom⟩⟩
    exact @Homeomorph.secondCountableTopology K K τ₀ τ' hsec' hid_homeo
  exact TopologicalSpace.metrizableSpace_of_t3_secondCountable K

/-! ### 1. Products of $k_{\mathbb{R}}$-spaces with Locally Compact Spaces -/

/-- **Theorem (`p:lc-kR=kR`).** If $X$ is a Tychonoff $k_{\mathbb{R}}$-space and $Y$ is a Tychonoff
weakly locally compact space, then $X \times Y$ is a $k_{\mathbb{R}}$-space. -/
theorem p_lc_kR_eq_kR {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [T35Space X] [T35Space Y] [WeaklyLocallyCompactSpace Y]
    (hX : IsKRSpace X) : IsKRSpace (X × Y) := by
  obtain ⟨ι, K, _, _, _, p, hp⟩ := isKRSpace_iff_exists_rQuotient_sigma_compact.mp hX
  have hpY : IsRQuotientMap (Prod.map p (_root_.id : Y → Y)) :=
    hp.prod_id_of_weaklyLocallyCompactSpace
  let e : (Σ i, K i × Y) ≃ₜ (Σ i, K i) × Y :=
    Homeomorph.sigmaProdDistrib.symm
  have hcomp : IsRQuotientMap (Prod.map p (_root_.id : Y → Y) ∘ e) :=
    hpY.comp e.isQuotientMap.isRQuotientMap
  refine IsKRSpace.of_isRQuotientMap (IsKRSpace.sigma fun i ↦ ?_) hcomp
  have : WeaklyLocallyCompactSpace (K i × Y) := inferInstance
  have : T2Space (K i × Y) := inferInstance
  have : LocallyCompactSpace (K i × Y) := inferInstance
  have : CompactlyGeneratedSpace (K i × Y) := inferInstance
  exact IsKRSpace.of_compactlyGeneratedSpace

/-- **Theorem (`t:kR-prod-compact`).** For a Tychonoff space $X$, the following are equivalent:
(i) $X$ is a $k_{\mathbb{R}}$-space;
(ii) $X \times K$ is a $k_{\mathbb{R}}$-space for every compact Hausdorff space $K$;
(iii) every $k$-continuous function $f : X \times K \to \mathbb{R}$ is continuous for every
compact Hausdorff space $K$. -/
theorem t_kR_prod_compact {X : Type u} [TopologicalSpace X] [T35Space X] :
    List.TFAE [
      IsKRSpace X,
      ∀ (K : Type v) [TopologicalSpace K] [CompactSpace K] [T2Space K], IsKRSpace (X × K),
      ∀ (K : Type v) [TopologicalSpace K] [CompactSpace K] [T2Space K] (f : X × K → ℝ),
        IsKContinuous f → Continuous f
    ] := by
  tfae_have 1 → 2 := fun hX K _ _ _ ↦ by
    have : WeaklyLocallyCompactSpace K := inferInstance
    exact p_lc_kR_eq_kR hX
  tfae_have 2 ↔ 3 := by
    refine ⟨fun h K _ _ _ f hf ↦ (h K).continuous_of_isKContinuous hf, fun h K _ _ _ ↦ ?_⟩
    rw [isKRSpace_iff]
    exact h K
  tfae_have 2 → 1 := fun h ↦ by
    have hprod : IsKRSpace (X × PUnit.{v + 1}) := h PUnit.{v + 1}
    exact isKRSpace_of_homeomorph hprod (Homeomorph.prodPUnit X)
  tfae_finish

/-! ### 2. Non-Ascoli Products with Fréchet--Urysohn Fans and Local Pseudocompactness -/

/-- **Proposition (`p:product-Ascoli`).** If a Tychonoff space $X$ is not locally functionally
bounded, then there exists a Fréchet--Urysohn fan $Y$ such that $X \times Y$ is not an Ascoli
space. -/
theorem p_product_Ascoli {X : Type u} [TopologicalSpace X]
    (hX : ¬ IsLocallyFunctionallyBounded X) :
    ∃ (ι : Type u), ¬ IsAscoliSpace (X × FrechetUrysohnFan ι) := by
  classical
  rw [isLocallyFunctionallyBounded_iff] at hX
  push Not at hX
  obtain ⟨x₀, hx₀⟩ := hX
  let ι : Type u := {U : Set X // IsOpen U ∧ x₀ ∈ U}
  have hub : ∀ U : ι, ∃ g : C(X, ℝ), ∀ n : ℕ, ∃ x ∈ U.1, (n : ℝ) + 1 < |g x - g x₀| := by
    intro U
    have hnotb : ¬ IsBoundedSubset U.1 := hx₀ U.1 (U.2.1.mem_nhds U.2.2)
    rw [isBoundedSubset_iff] at hnotb
    push Not at hnotb
    obtain ⟨g, hg⟩ := hnotb
    refine ⟨g, fun n ↦ ?_⟩
    by_contra hall
    push Not at hall
    rw [Metric.isBounded_iff_subset_closedBall (g x₀)] at hg
    refine hg ⟨(n : ℝ) + 1, ?_⟩
    rintro _ ⟨x, hxU, rfl⟩
    simpa [Real.dist_eq] using hall x hxU
  choose g xg hxg_mem hxg_gt using hub
  let φ : ι → ℕ → C(X, ℝ) := fun U n ↦
    ⟨fun x ↦ max 0 (min 1 (|g U x - g U x₀| - (n : ℝ))),
      continuous_const.max (continuous_const.min
        (((g U).continuous.sub continuous_const).abs.sub continuous_const))⟩
  have hφ_x₀ : ∀ U n, φ U n x₀ = 0 := fun U n ↦ by
    simp [φ]
  have hφ_xg : ∀ U n, φ U n (xg U n) = 1 := fun U n ↦ by
    have hgt : (1 : ℝ) ≤ |g U (xg U n) - g U x₀| - (n : ℝ) := by
      linarith [hxg_gt U n]
    simp [φ, min_eq_left hgt]
  let Y := FrechetUrysohnFan ι
  let Φ : ι → ℕ → C(X × Y, ℝ) := fun U n ↦
    ⟨fun xy ↦ if xy.2 = .leaf U n then φ U n xy.1 else 0, by
      have hclopen : IsClopen ({.leaf U n} : Set Y) :=
        FrechetUrysohnFan.isClopen_singleton U n
      have hpre : {xy : X × Y | xy.2 = .leaf U n} =
          Set.univ ×ˢ ({.leaf U n} : Set Y) := by
        ext xy; simp
      have hcl : IsClopen (Set.univ ×ˢ ({.leaf U n} : Set Y)) :=
        (isClopen_univ (X := X)).prod hclopen
      refine Continuous.if (fun xy hfr ↦ ?_)
        ((φ U n).continuous.comp continuous_fst) continuous_const
      rw [hpre, hcl.frontier_eq] at hfr
      exact False.elim hfr⟩
  let 𝒦 : Set C(X × Y, ℝ) := insert 0 (Set.range fun p : ι × ℕ ↦ Φ p.1 p.2)
  have h𝒦_compact : @IsCompact C(X × Y, ℝ) ContinuousMap.compactOpen 𝒦 := by
    rw [isCompact_iff_finite_subcover]
    intro I 𝒰 h𝒰o hcov
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcov (Set.mem_insert 0 _))
    have hex_Lε : ∀ W : Set C(X × Y, ℝ), @IsOpen C(X × Y, ℝ) ContinuousMap.compactOpen W →
        (0 : C(X × Y, ℝ)) ∈ W → ∃ (L : Set (X × Y)) (ε : ℝ),
          IsCompact L ∧ 0 < ε ∧ ∀ f : C(X × Y, ℝ), (∀ z ∈ L, |f z| < ε) → f ∈ W := by
      intro W hWo h0W
      change GenerateOpen _ W at hWo
      induction hWo with
      | basic S hS =>
        obtain ⟨L, hLc, V, hVo, rfl⟩ := hS
        by_cases hL : L.Nonempty
        · obtain ⟨z₀, hz₀⟩ := hL
          have h0V : (0 : ℝ) ∈ V := h0W hz₀
          obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hVo 0 h0V
          refine ⟨L, ε, hLc, hε, fun f hf z hzL ↦ ?_⟩
          exact hεV (by simpa [Real.dist_eq] using hf z hzL)
        · rw [Set.not_nonempty_iff_eq_empty] at hL
          subst hL
          refine ⟨∅, 1, isCompact_empty, zero_lt_one, fun _ _ _ hz ↦ False.elim hz⟩
      | univ =>
        refine ⟨∅, 1, isCompact_empty, zero_lt_one, fun _ _ ↦ trivial⟩
      | inter W₁ W₂ _ _ ih₁ ih₂ =>
        obtain ⟨L₁, ε₁, hL₁c, hε₁, h₁⟩ := ih₁ h0W.1
        obtain ⟨L₂, ε₂, hL₂c, hε₂, h₂⟩ := ih₂ h0W.2
        refine ⟨L₁ ∪ L₂, min ε₁ ε₂, hL₁c.union hL₂c, lt_min hε₁ hε₂, fun f hf ↦ ?_⟩
        exact ⟨h₁ f fun z hz ↦ lt_of_lt_of_le (hf z (Or.inl hz)) (min_le_left _ _),
          h₂ f fun z hz ↦ lt_of_lt_of_le (hf z (Or.inr hz)) (min_le_right _ _)⟩
      | sUnion 𝒮 _ ih =>
        obtain ⟨W', hW'𝒮, h0W'⟩ := h0W
        obtain ⟨L, ε, hLc, hε, hmem⟩ := ih W' hW'𝒮 h0W'
        exact ⟨L, ε, hLc, hε, fun f hf ↦ Set.mem_sUnion.mpr ⟨W', hW'𝒮, hmem f hf⟩⟩
    obtain ⟨L, ε, hL_c, hε_pos, hLε_mem⟩ := hex_Lε (𝒰 i₀) (h𝒰o i₀) hi₀
    let LX : Set X := Prod.fst '' L
    let LY : Set Y := Prod.snd '' L
    have hLX_c : IsCompact LX := hL_c.image continuous_fst
    have hLY_c : IsCompact LY := hL_c.image continuous_snd
    let F : Set ι := {U : ι | ∃ n : ℕ, .leaf U n ∈ LY}
    have hF_fin : F.Finite := FrechetUrysohnFan.isCompact_finite_fibers hLY_c
    have hex_N : ∀ U : ι, ∃ N : ℕ, ∀ x ∈ LX, ∀ n ≥ N, φ U n x = 0 := by
      intro U
      by_cases hLX : LX.Nonempty
      · have himg_b : Bornology.IsBounded ((fun x ↦ |g U x - g U x₀|) '' LX) :=
          (hLX_c.image ((g U).continuous.sub continuous_const).abs).isBounded
        obtain ⟨M, hM⟩ := himg_b.subset_closedBall 0
        refine ⟨Nat.ceil (max M 0) + 1, fun x hx n hn ↦ ?_⟩
        have hle1 : |g U x - g U x₀| ≤ M := by
          have := hM ⟨x, hx, rfl⟩
          simpa [Real.dist_eq] using this
        have hle2 : |g U x - g U x₀| ≤ max M 0 := le_trans hle1 (le_max_left _ _)
        have hlt : max M 0 < (n : ℝ) := by
          have : (Nat.ceil (max M 0) : ℝ) < (n : ℝ) := by exact_mod_cast hn
          exact lt_of_le_of_lt (Nat.le_ceil _) this
        have hsub_neg : |g U x - g U x₀| - (n : ℝ) ≤ 0 := by linarith
        simp [φ, min_eq_right (le_trans hsub_neg zero_le_one), max_eq_left hsub_neg]
      · rw [Set.not_nonempty_iff_eq_empty] at hLX
        exact ⟨0, fun x hx _ _ ↦ by simp [hLX] at hx⟩
    choose NU hNU using hex_N
    let finPairs : Finset (ι × ℕ) :=
      hF_fin.toFinset.biUnion fun U ↦ (Finset.range (NU U)).image fun n ↦ (U, n)
    have houtside : ∀ p : ι × ℕ, p ∉ finPairs → Φ p.1 p.2 ∈ 𝒰 i₀ := by
      intro ⟨U, n⟩ hp
      refine hLε_mem (Φ U n) fun z hzL ↦ ?_
      have hval0 : Φ U n z = 0 := by
        simp only [Φ, ContinuousMap.coe_mk]
        split_ifs with heq
        · by_cases hn_lt : n < NU U
          · exfalso
            have hUF : U ∈ F := ⟨n, ⟨z, hzL, heq⟩⟩
            exact hp (Finset.mem_biUnion.mpr
              ⟨U, hF_fin.mem_toFinset.mpr hUF,
                Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn_lt, rfl⟩⟩)
          · exact hNU U z.1 ⟨z, hzL, rfl⟩ n (Nat.not_lt.mp hn_lt)
        · rfl
      rw [hval0, abs_zero]
      exact hε_pos
    have hex_cov : ∀ p : finPairs, ∃ i : I, Φ p.1.1 p.1.2 ∈ 𝒰 i := by
      intro p
      exact Set.mem_iUnion.mp (hcov (Set.mem_insert_of_mem _ ⟨p.1, rfl⟩))
    choose covI hcovI_in using hex_cov
    classical
    refine ⟨insert i₀ (finPairs.attach.image covI), fun f hf𝒦 ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hf𝒦 with rfl | ⟨p, rfl⟩
    · exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hi₀⟩
    · by_cases hp : p ∈ finPairs
      · refine Set.mem_iUnion₂.mpr ⟨covI ⟨p, hp⟩, ?_, hcovI_in ⟨p, hp⟩⟩
        exact Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩)
      · exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, houtside p hp⟩
  refine ⟨ι, fun hAsc ↦ ?_⟩
  have heq := (isAscoliSpace_iff.mp hAsc).2 𝒦 h𝒦_compact (x₀, .apex)
  rw [Metric.uniformity_basis_dist.equicontinuousAt_iff_right] at heq
  have hev := heq (1 / 2) (by norm_num)
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := hev
  obtain ⟨U₁, hU₁_sub, hU₁_open, hx₀_U₁⟩ := mem_nhds_iff.mp hP
  obtain ⟨V₁, hV₁_sub, hV₁_open, hapex_V₁⟩ := mem_nhds_iff.mp hQ
  rw [FrechetUrysohnFan.isOpen_iff] at hV₁_open
  obtain ⟨ψ, hψ⟩ := hV₁_open hapex_V₁
  let U : ι := ⟨U₁, hU₁_open, hx₀_U₁⟩
  let n : ℕ := ψ U
  have hdist := hPQ (hU₁_sub (hxg_mem U n)) (hV₁_sub (hψ U n le_rfl))
    ⟨Φ U n, Φ U n, Set.mem_insert_of_mem _ ⟨(U, n), rfl⟩, rfl⟩
  dsimp only at hdist
  have hval1 : Φ U n (xg U n, .leaf U n) = 1 := by
    simp [Φ, hφ_xg U n]
  have hval0 : Φ U n (x₀, .apex) = 0 := by
    simp [Φ]
  change dist ((Φ U n) (x₀, .apex)) ((Φ U n) (xg U n, .leaf U n)) < 1 / 2 at hdist
  rw [hval1, hval0, Real.dist_eq] at hdist
  norm_num at hdist

/-- **Lemma (`l:lpc=lfb`).** A Tychonoff space $X$ is locally pseudocompact if and only if it is
locally functionally bounded. -/
theorem l_lpc_eq_lfb {X : Type u} [TopologicalSpace X] [T35Space X] :
    IsLocallyPseudocompact X ↔ IsLocallyFunctionallyBounded X := by
  refine ⟨IsLocallyFunctionallyBounded.of_isLocallyPseudocompact, fun hX ↦ ?_⟩
  rw [isLocallyPseudocompact_iff]
  intro x
  obtain ⟨U₀, hU₀_nhds, hU₀_b⟩ := isLocallyFunctionallyBounded_iff.mp hX x
  obtain ⟨W, hWU₀, hWo, hxW⟩ := mem_nhds_iff.mp hU₀_nhds
  refine ⟨W, hWo, hxW, ?_⟩
  have hclW_b : IsBoundedSubset (closure W) := isBoundedSubset_closure (hU₀_b.mono hWU₀)
  by_contra hnot_ps
  have : T35Space (closure W) := inferInstance
  have : CompletelyRegularSpace (closure W) := inferInstance
  rw [← feeblyCompactSpace_iff_isPseudocompact, feeblyCompactSpace_iff] at hnot_ps
  push Not at hnot_ps
  obtain ⟨V, hVo, hVlf, hVinf⟩ := hnot_ps
  let φ : ℕ → ℕ := Nat.nth (fun n ↦ (V n).Nonempty)
  have hφ_mono : StrictMono φ := Nat.nth_strictMono hVinf
  have hφ_ne : ∀ k : ℕ, (V (φ k)).Nonempty := fun k ↦ Nat.nth_mem_of_infinite hVinf k
  have hex_O : ∀ k : ℕ, ∃ O : Set X, IsOpen O ∧ Subtype.val ⁻¹' O = V (φ k) := fun k ↦
    isOpen_induced_iff.mp (hVo (φ k))
  choose O hOo hVO using hex_O
  let U : ℕ → Set X := fun k ↦ W ∩ O k
  have hUo : ∀ k, IsOpen (U k) := fun k ↦ hWo.inter (hOo k)
  have hUne : ∀ k, (U k).Nonempty := by
    intro k
    obtain ⟨⟨y, hycl⟩, hyV⟩ := hφ_ne k
    rw [← hVO k] at hyV
    have hOW : (O k ∩ W).Nonempty := mem_closure_iff.mp hycl (O k) (hOo k) hyV
    rwa [Set.inter_comm] at hOW
  choose xu hxu using hUne
  have hUlf : LocallyFinite U := by
    intro z
    by_cases hz : z ∈ closure W
    · obtain ⟨G₀, hG₀_nhds, hG₀_fin⟩ := hVlf ⟨z, hz⟩
      rw [nhds_subtype_eq_comap, Filter.mem_comap] at hG₀_nhds
      obtain ⟨G, hG_nhds, hG_sub⟩ := hG₀_nhds
      refine ⟨G, hG_nhds, ?_⟩
      refine (hG₀_fin.preimage hφ_mono.injective.injOn).subset fun k hk ↦ ?_
      obtain ⟨w, hwU, hwG⟩ := hk
      have hw_mem : (⟨w, subset_closure hwU.1⟩ : closure W) ∈ V (φ k) ∩ G₀ := by
        refine ⟨?_, hG_sub hwG⟩
        rw [← hVO k]
        exact hwU.2
      exact ⟨⟨w, subset_closure hwU.1⟩, hw_mem⟩
    · refine ⟨(closure W)ᶜ, isClosed_closure.isOpen_compl.mem_nhds hz, ?_⟩
      have hemp : {k : ℕ | (U k ∩ (closure W)ᶜ).Nonempty} = ∅ := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          Set.not_nonempty_iff_eq_empty]
        ext y
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro hyU hnotcl
        exact hnotcl (subset_closure hyU.1)
      rw [hemp]
      exact Set.finite_empty
  have hex_g : ∀ k : ℕ, ∃ g : X → unitInterval,
      Continuous g ∧ g (xu k) = 0 ∧ ∀ y ∉ U k, g y = 1 :=
    fun k ↦ CompletelyRegularSpace.completely_regular_isOpen (xu k) (U k) (hUo k) (hxu k)
  choose g hg_cont hg_zero hg_one using hex_g
  let fn : ℕ → X → ℝ := fun k y ↦ (k : ℝ) * (1 - (g k y : ℝ))
  have hfn_cont : ∀ k, Continuous (fn k) := fun k ↦
    continuous_const.mul (continuous_const.sub (continuous_subtype_val.comp (hg_cont k)))
  have hfn_nonneg : ∀ k y, 0 ≤ fn k y := fun k y ↦ by
    have hle : (g k y : ℝ) ≤ 1 := (g k y).2.2
    exact mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hle)
  have hfn_supp : ∀ k y, y ∉ U k → fn k y = 0 := fun k y hy ↦ by
    simp [fn, hg_one k y hy]
  have hfn_peak : ∀ k, fn k (xu k) = (k : ℝ) := fun k ↦ by
    simp [fn, hg_zero k]
  let f : X → ℝ := fun y ↦ ∑' k, fn k y
  have hf_loc_sum : ∀ z : X, ∃ N ∈ 𝓝 z, ∃ S : Finset ℕ, ∀ y ∈ N, f y = ∑ k ∈ S, fn k y := by
    intro z
    obtain ⟨N, hN_nhds, hN_fin⟩ := hUlf z
    refine ⟨N, hN_nhds, hN_fin.toFinset, fun y hyN ↦ ?_⟩
    refine tsum_eq_sum fun k hk ↦ hfn_supp k y fun hyU ↦ hk ?_
    exact hN_fin.mem_toFinset.mpr ⟨y, hyU, hyN⟩
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro z
    obtain ⟨N, hN_nhds, S, hS⟩ := hf_loc_sum z
    have hsum_cont : Continuous fun y : X ↦ ∑ k ∈ S, fn k y := by
      clear hS
      induction S using Finset.induction_on with
      | empty => simp [continuous_const]
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hfn_cont a).add ih
    exact hsum_cont.continuousAt.congr (Filter.EventuallyEq.symm
      (Filter.eventuallyEq_of_mem hN_nhds hS))
  have hnot_bdd : ¬ Bornology.IsBounded ((⟨f, hf_cont⟩ : C(X, ℝ)) '' closure W) := by
    intro hbdd
    obtain ⟨M, hM⟩ := hbdd.subset_closedBall 0
    let k : ℕ := Nat.ceil (max M 0) + 1
    have hxk_cl : xu k ∈ closure W := subset_closure (hxu k).1
    have hge_k : (k : ℝ) ≤ f (xu k) := by
      obtain ⟨N, hN_nhds, hN_fin⟩ := hUlf (xu k)
      have hf_ins : f (xu k) = ∑ m ∈ insert k hN_fin.toFinset, fn m (xu k) := by
        refine tsum_eq_sum fun m hm ↦ hfn_supp m (xu k) fun hxmU ↦ hm ?_
        exact Finset.mem_insert_of_mem
          (hN_fin.mem_toFinset.mpr ⟨xu k, hxmU, mem_of_mem_nhds hN_nhds⟩)
      rw [hf_ins, ← hfn_peak k]
      exact Finset.single_le_sum (fun m _ ↦ hfn_nonneg m (xu k)) (Finset.mem_insert_self k _)
    have hle_M : f (xu k) ≤ M := by
      have := hM ⟨xu k, hxk_cl, rfl⟩
      have habs : |f (xu k)| ≤ M := by simpa [Real.dist_eq] using this
      exact le_trans (le_abs_self _) habs
    have hlt_k : max M 0 < (k : ℝ) := by
      have : (Nat.ceil (max M 0) : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_succ_self _
      exact lt_of_le_of_lt (Nat.le_ceil _) this
    linarith [le_max_left M 0]
  exact hnot_bdd (hclW_b ⟨f, hf_cont⟩)

/-! ### 3. Hušek's Product Theorem for $k_{\mathbb{R}}$-Spaces -/

/-- **Theorem (`t:kR-product-mu`, Hušek's theorem).** For a Tychonoff space $Y$, the following are
equivalent:
(i) $Y$ is a locally pseudocompact $k_{\mathbb{R}}$-space;
(ii) $X \times Y$ is a $k_{\mathbb{R}}$-space for every Tychonoff $k_{\mathbb{R}}$-space $X$;
(iii) $X \times Y$ is a $k_{\mathbb{R}}$-space for every Tychonoff Fréchet--Urysohn space $X$. -/
theorem t_kR_product_mu {Y : Type u} [TopologicalSpace Y] [T35Space Y] :
    List.TFAE [
      IsLocallyPseudocompact Y ∧ IsKRSpace Y,
      ∀ (X : Type u) [TopologicalSpace X] [T35Space X], IsKRSpace X → IsKRSpace (X × Y),
      ∀ (X : Type u) [TopologicalSpace X] [T35Space X] [FrechetUrysohnSpace X],
        IsKRSpace (X × Y)
    ] := by
  tfae_have 1 → 2 := by
    rintro ⟨hlpc, hkR⟩ X _ _ hX
    rw [isKRSpace_iff]
    intro f hf
    let L := dieudonneLocallyCompactLocus Y
    have : T35Space L := inferInstance
    have : WeaklyLocallyCompactSpace L := weaklyLocallyCompactSpace_dieudonneLocallyCompactLocus Y
    let ιL : Y → L := toDieudonneLocallyCompactLocus hlpc
    have hιL_dense : DenseRange ιL := denseRange_toDieudonneLocallyCompactLocus hlpc
    have hf_snd : ∀ x : X, Continuous fun y : Y ↦ f (x, y) := by
      intro x
      refine hkR.continuous_of_isKContinuous ?_
      rw [isKContinuous_iff]
      intro C hCc
      have hCx : IsCompact ({x} ×ˢ C) := isCompact_singleton.prod hCc
      exact (isKContinuous_iff.mp hf _ hCx).comp
        (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨rfl, hy⟩
    choose fL hfL_cont hfL_ext using
      fun x : X ↦ exists_continuous_extension_dieudonneLocallyCompactLocus hlpc (hf_snd x)
    let fhat : X × L → ℝ := fun xz ↦ fL xz.1 xz.2
    have hfhat_kcont : IsKContinuous fhat := by
      rw [isKContinuous_iff]
      intro M hMc
      let K : Set X := Prod.fst '' M
      have hKc : IsCompact K := hMc.image continuous_fst
      have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
      have : T2Space K := inferInstance
      have hkR_YK : IsKRSpace (Y × K) := p_lc_kR_eq_kR hkR
      have hkR_KY : IsKRSpace (K × Y) := isKRSpace_of_homeomorph hkR_YK (Homeomorph.prodComm Y K)
      have hfK_cont : Continuous fun ky : K × Y ↦ f (ky.1.1, ky.2) := by
        refine hkR_KY.continuous_of_isKContinuous ?_
        rw [isKContinuous_iff]
        intro C hCc
        let C' : Set (X × Y) := (fun ky : K × Y ↦ (ky.1.1, ky.2)) '' C
        have hC'c : IsCompact C' :=
          hCc.image ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        exact (isKContinuous_iff.mp hf C' hC'c).comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn
          (Set.mapsTo_image _ C)
      obtain ⟨g, hg_cont, hg_ext⟩ := ext_prod_compact_dieudonneCompletion hfK_cont
      have hag : ∀ (k : K) (z : L), fhat (k.1, z) = g (k, z.1) := by
        intro k
        have heq_fun : (fun z : L ↦ fhat (k.1, z)) = (fun z : L ↦ g (k, z.1)) := by
          refine hιL_dense.equalizer (hfL_cont k.1)
            (hg_cont.comp (continuous_const.prodMk continuous_subtype_val)) (funext fun y ↦ ?_)
          change fL k.1 (ιL y) =
            g (k, ⟨stoneCechUnit y, stoneCechUnit_mem_dieudonneCompletion y⟩)
          rw [hfL_ext k.1 y, hg_ext k y]
        exact congrFun heq_fun
      have hcont_KL : Continuous fun kz : K × L ↦ fhat (kz.1.1, kz.2) := by
        have : (fun kz : K × L ↦ fhat (kz.1.1, kz.2)) =
            (fun kz : K × L ↦ g (kz.1, kz.2.1)) := by
          ext ⟨k, z⟩; exact hag k z
        rw [this]
        exact hg_cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      rw [continuousOn_iff_continuous_domRestrict]
      let emb : M → K × L := fun m ↦ ⟨⟨m.1.1, ⟨m.1, m.2, rfl⟩⟩, m.1.2⟩
      have hemb_cont : Continuous emb :=
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
          (continuous_snd.comp continuous_subtype_val)
      exact hcont_KL.comp hemb_cont
    have hkR_XL : IsKRSpace (X × L) := p_lc_kR_eq_kR hX
    have hfhat_cont : Continuous fhat := hkR_XL.continuous_of_isKContinuous hfhat_kcont
    have hιL_cont : Continuous ιL :=
      ((isOpen_dieudonneLocallyCompactLocus
        Y).isOpenEmbedding_subtypeVal.isInducing).continuous_iff.mpr
          (continuous_stoneCechUnit.subtype_mk _)
    have hcomp_eq : f = fhat ∘ fun xy : X × Y ↦ (xy.1, ιL xy.2) := by
      ext ⟨x, y⟩
      exact (hfL_ext x y).symm
    rw [hcomp_eq]
    exact hfhat_cont.comp (continuous_fst.prodMk (hιL_cont.comp continuous_snd))
  tfae_have 2 → 3 := fun h X _ _ _ ↦
    h X IsKRSpace.of_sequentialSpace
  tfae_have 3 → 1 := fun h ↦ by
    have : FrechetUrysohnSpace PUnit.{u + 1} := frechetUrysohnSpace_punit
    have hkR_Y : IsKRSpace Y :=
      isKRSpace_of_homeomorph (h PUnit.{u + 1}) (Homeomorph.punitProd Y)
    refine ⟨?_, hkR_Y⟩
    rw [l_lpc_eq_lfb]
    by_contra hnot_lfb
    obtain ⟨ι, hnot_Asc⟩ := p_product_Ascoli hnot_lfb
    have hkR_prod : IsKRSpace (FrechetUrysohnFan ι × Y) := h (FrechetUrysohnFan ι)
    have hAsc_prod : IsAscoliSpace (FrechetUrysohnFan ι × Y) := hkR_prod.isAscoliSpace
    exact hnot_Asc (isAscoliSpace_of_homeomorph hAsc_prod (Homeomorph.prodComm _ _))
  tfae_finish

/-! ### 4. The Compact Ordinal Space $\omega_1 + 1$ (`rem:sR-perman`) -/

private theorem isCompact_Iic_ordinal (α : Ordinal.{0}) : IsCompact (Set.Iic α) := by
  have heq : Set.Iic α = Set.Icc (0 : Ordinal.{0}) α := by
    ext x
    simp [zero_le]
  rw [heq]
  exact isCompact_Icc

/-- **Remark (`rem:sR-perman` (ii)).** The ordinal interval $K = \omega_1 + 1 = [0, \omega_1]$ is a
compact Hausdorff space that is not an $s_{\mathbb{R}}$-space. -/
theorem rem_sR_perman_omega1Succ_not_sR :
    CompactSpace (Set.Iic (Cardinal.aleph.{0} 1).ord) ∧
    T2Space (Set.Iic (Cardinal.aleph.{0} 1).ord) ∧
    ¬ IsSRSpace (Set.Iic (Cardinal.aleph.{0} 1).ord) := by
  let ω₁ : Ordinal.{0} := (Cardinal.aleph.{0} 1).ord
  let K := Set.Iic ω₁
  have hcomp : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_Iic_ordinal ω₁)
  have ht2 : T2Space K := inferInstance
  refine ⟨hcomp, ht2, fun hsR ↦ ?_⟩
  let f : K → ℝ := fun x ↦ if x.1 = ω₁ then 1 else 0
  have hlim : Order.IsSuccLimit ω₁ := Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)
  have hseq : SeqContinuous f := by
    intro u x hu
    by_cases hx : x.1 = ω₁
    · have hfin : {n : ℕ | (u n).1 < ω₁}.Finite := by
        by_contra hinf
        let φ : ℕ → ℕ := Nat.nth (fun n ↦ (u n).1 < ω₁)
        have hφ_mono : StrictMono φ := Nat.nth_strictMono hinf
        have hφ_lt : ∀ k : ℕ, (u (φ k)).1 < ω₁ := fun k ↦ Nat.nth_mem_of_infinite hinf k
        let b : Ordinal.{0} := ⨆ k : ℕ, (u (φ k)).1
        have hb_lt : b < ω₁ := by
          rw [show ω₁ = (Cardinal.aleph.{0} 1).ord from rfl, Cardinal.ord_aleph]
          refine Ordinal.iSup_lt_omega_one fun k ↦ ?_
          rw [← Cardinal.ord_aleph]
          exact hφ_lt k
        have hcl : IsClosed {y : K | y.1 ≤ b} :=
          isClosed_Iic.preimage continuous_subtype_val
        have hmem_sub : ∀ k : ℕ, u (φ k) ∈ {y : K | y.1 ≤ b} :=
          fun k ↦ le_ciSup Ordinal.bddAbove_of_small k
        have hxlim : x ∈ {y : K | y.1 ≤ b} :=
          hcl.mem_of_tendsto (hu.comp hφ_mono.tendsto_atTop) (Filter.Eventually.of_forall hmem_sub)
        have hxle : x.1 ≤ b := hxlim
        rw [hx] at hxle
        exact not_lt_of_ge hxle hb_lt
      have hev : ∀ᶠ n : ℕ in atTop, f (u n) = f x := by
        rw [← Nat.cofinite_eq_atTop]
        have hfin' : {n : ℕ | ¬¬(u n).1 < ω₁}.Finite := by simpa using hfin
        filter_upwards [Filter.eventually_cofinite.mpr hfin'] with n hn
        have heq_n : (u n).1 = ω₁ := le_antisymm (u n).2 (not_lt.mp hn)
        simp [f, heq_n, hx]
      exact tendsto_nhds_of_eventually_eq hev
    · have hx_lt : x.1 < ω₁ := lt_of_le_of_ne x.2 hx
      have hopen : IsOpen {y : K | y.1 < ω₁} := isOpen_Iio.preimage continuous_subtype_val
      have hev : ∀ᶠ n : ℕ in atTop, f (u n) = f x := by
        filter_upwards [hu (hopen.mem_nhds hx_lt)] with n hn
        have hn_lt : (u n).1 < ω₁ := hn
        simp [f, ne_of_lt hn_lt, hx]
      exact tendsto_nhds_of_eventually_eq hev
  have hf_cont : Continuous f := hsR.continuous_of_seqContinuous hseq
  have hpos : (0 : Ordinal.{0}) < ω₁ := by
    rw [show ω₁ = (Cardinal.aleph.{0} 1).ord from rfl, Cardinal.ord_aleph]
    exact Ordinal.omega_pos 1
  let xω : K := ⟨ω₁, show ω₁ ≤ ω₁ from le_rfl⟩
  have hnhds : f ⁻¹' Metric.ball (f xω) (1 / 2) ∈
      Filter.comap (Subtype.val : K → Ordinal.{0}) (𝓝 ω₁) := by
    rw [← nhds_subtype_eq_comap]
    exact hf_cont.continuousAt (x := xω)
      (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨U, hU_nhds, hU_sub⟩ := Filter.mem_comap.mp hnhds
  obtain ⟨a, b, ⟨haω, hωb⟩, habU⟩ :=
    (mem_nhds_iff_exists_Ioo_subset' ⟨(0 : Ordinal.{0}), hpos⟩
      ⟨Order.succ ω₁, Order.lt_succ ω₁⟩).mp hU_nhds
  let c : Ordinal.{0} := Order.succ a
  have hc_lt : c < ω₁ := hlim.succ_lt haω
  have hc_mem : c ∈ Set.Ioo a b := ⟨Order.lt_succ a, lt_trans hc_lt hωb⟩
  have hdist := hU_sub
    (show (⟨c, show c ≤ ω₁ from le_of_lt hc_lt⟩ : K) ∈ Subtype.val ⁻¹' U from @habU c hc_mem)
  have hf_c : f ⟨c, show c ≤ ω₁ from le_of_lt hc_lt⟩ = 0 := by
    simp [f, ne_of_lt hc_lt]
  have hf_ω : f xω = 1 := by
    simp [f, xω]
  change dist (f ⟨c, show c ≤ ω₁ from le_of_lt hc_lt⟩) (f xω) < 1 / 2 at hdist
  rw [hf_c, hf_ω, Real.dist_eq] at hdist
  norm_num at hdist

/-- **Remark (`rem:sR-perman` (iii)).** The compact ordinal space $\omega_1 + 1$ admits a closed
topological embedding into $\mathbb{R}^{\omega_1}$. -/
theorem rem_sR_perman_omega1Succ_embeds_pi_real :
    ∃ e : Set.Iic (Cardinal.aleph.{0} 1).ord → ((Cardinal.aleph.{0} 1).out → ℝ),
      Topology.IsClosedEmbedding e := by
  let ω₁ : Ordinal.{0} := (Cardinal.aleph.{0} 1).ord
  let K := Set.Iic ω₁
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_Iic_ordinal ω₁)
  have : T2Space K := inferInstance
  have hlim : Order.IsSuccLimit ω₁ := Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)
  have hpos : (0 : Ordinal.{0}) < ω₁ := by
    rw [show ω₁ = (Cardinal.aleph.{0} 1).ord from rfl, Cardinal.ord_aleph]
    exact Ordinal.omega_pos 1
  let B₁ : FirstUncountableOrdinal → Set K :=
    fun β ↦ Set.Iio ⟨β.1, show β.1 ≤ ω₁ from le_of_lt β.2⟩
  let B₂ : FirstUncountableOrdinal → Set K :=
    fun α ↦ Set.Ioi ⟨α.1, show α.1 ≤ ω₁ from le_of_lt α.2⟩
  let B₃ : FirstUncountableOrdinal × FirstUncountableOrdinal → Set K := fun p ↦
    Set.Ioo ⟨p.1.1, show p.1.1 ≤ ω₁ from le_of_lt p.1.2⟩
      ⟨p.2.1, show p.2.1 ≤ ω₁ from le_of_lt p.2.2⟩
  let S₁ : Set (Set K) := Set.range B₁
  let S₂ : Set (Set K) := Set.range B₂
  let S₃ : Set (Set K) := Set.range B₃
  let S₁₂ : Set (Set K) := S₁ ∪ S₂
  let ℬ : Set (Set K) := S₁₂ ∪ S₃
  have hℬ_basis : IsTopologicalBasis ℬ := by
    refine isTopologicalBasis_of_isOpen_of_nhds (fun S hS ↦ ?_) (fun x W hxW hWo ↦ ?_)
    · rcases hS with (⟨β, rfl⟩ | ⟨α, rfl⟩) | ⟨p, rfl⟩
      · exact isOpen_Iio
      · exact isOpen_Ioi
      · exact isOpen_Ioo
    · obtain ⟨U, hUo, hUW⟩ := isOpen_induced_iff.mp hWo
      have hxU : x.1 ∈ U := by
        rw [← hUW] at hxW
        exact hxW
      by_cases hx0 : x.1 = 0
      · have h1_lt : (1 : Ordinal.{0}) < ω₁ := by
          simpa only [Order.succ_eq_add_one, zero_add] using hlim.succ_lt hpos
        let β₁ : FirstUncountableOrdinal := ⟨1, h1_lt⟩
        refine ⟨B₁ β₁, Or.inl (Or.inl ⟨β₁, rfl⟩), ?_, fun y hy ↦ ?_⟩
        · change x.1 < (1 : Ordinal.{0})
          rw [hx0]
          exact zero_lt_one
        · rw [← hUW]
          change y.1 ∈ U
          have hy_lt1 : y.1 < Order.succ (0 : Ordinal.{0}) := by
            simpa only [Order.succ_eq_add_one, zero_add] using
              (show y.1 < (1 : Ordinal.{0}) from hy)
          have hy0 : y.1 = 0 := le_antisymm (Order.lt_succ_iff.mp hy_lt1) zero_le
          rw [hy0, ← hx0]
          exact hxU
      · by_cases hxω : x.1 = ω₁
        · obtain ⟨a, b, ⟨haω, hωb⟩, habU⟩ :=
            (mem_nhds_iff_exists_Ioo_subset' ⟨(0 : Ordinal.{0}), hpos⟩
              ⟨Order.succ ω₁, Order.lt_succ ω₁⟩).mp (hUo.mem_nhds (hxω ▸ hxU))
          let α : FirstUncountableOrdinal := ⟨a, haω⟩
          refine ⟨B₂ α, Or.inl (Or.inr ⟨α, rfl⟩), ?_, fun y hy ↦ ?_⟩
          · change a < x.1
            rw [hxω]
            exact haω
          · rw [← hUW]
            change y.1 ∈ U
            exact habU ⟨hy, lt_of_le_of_lt y.2 hωb⟩
        · have hx_lt : x.1 < ω₁ := lt_of_le_of_ne x.2 hxω
          have hx_pos : (0 : Ordinal.{0}) < x.1 := pos_iff_ne_zero.mpr hx0
          obtain ⟨a, b, ⟨hax, hxb⟩, habU⟩ :=
            (mem_nhds_iff_exists_Ioo_subset' ⟨(0 : Ordinal.{0}), hx_pos⟩
              ⟨Order.succ x.1, Order.lt_succ x.1⟩).mp (hUo.mem_nhds hxU)
          let α : FirstUncountableOrdinal := ⟨a, lt_trans hax hx_lt⟩
          let β : FirstUncountableOrdinal := ⟨Order.succ x.1, hlim.succ_lt hx_lt⟩
          refine ⟨B₃ (α, β), Or.inr ⟨(α, β), rfl⟩, ⟨hax, Order.lt_succ x.1⟩, fun y hy ↦ ?_⟩
          rw [← hUW]
          change y.1 ∈ U
          exact habU ⟨hy.1, lt_of_lt_of_le hy.2 (Order.succ_le_of_lt hxb)⟩
  have hcard_F : #FirstUncountableOrdinal = Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 1) := by
    rw [Ordinal.cardinalMk_Iio, Cardinal.card_ord]
  have hinf1 : (Cardinal.aleph0 : Cardinal.{1}) ≤ Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 1) := by
    rw [← Cardinal.lift_aleph0.{1, 0}, Cardinal.lift_le]
    exact Cardinal.aleph0_le_aleph 1
  have hw_le : topologicalWeight K ≤ Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 1) := by
    calc topologicalWeight K
        ≤ #ℬ := topologicalWeight_le_card_of_isTopologicalBasis hℬ_basis
      _ ≤ #S₁₂ + #S₃ := Cardinal.mk_union_le S₁₂ S₃
      _ ≤ (#S₁ + #S₂) + #S₃ := add_le_add (Cardinal.mk_union_le S₁ S₂) le_rfl
      _ ≤ (#FirstUncountableOrdinal + #FirstUncountableOrdinal) +
            #(FirstUncountableOrdinal × FirstUncountableOrdinal) := by
          refine add_le_add (add_le_add Cardinal.mk_range_le Cardinal.mk_range_le) ?_
          exact Cardinal.mk_range_le
      _ = Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 1) := by
          rw [Cardinal.mk_prod, Cardinal.lift_id.{1}, hcard_F]
          rw [Cardinal.add_eq_self hinf1, Cardinal.mul_eq_self hinf1, Cardinal.add_eq_self hinf1]
  obtain ⟨ι, e₀, hι_card, _, he₀_closed_imp⟩ := exists_isEmbedding_pi_unitInterval_card_le K
  have he₀ : Topology.IsClosedEmbedding e₀ := he₀_closed_imp inferInstance
  let κ := (Cardinal.aleph.{0} 1).out
  have hι_le_κ : #ι ≤ Cardinal.lift.{1, 0} #κ := by
    have hmax : max (Cardinal.aleph0 : Cardinal.{1}) (topologicalWeight K) ≤
        Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 1) :=
      max_le hinf1 hw_le
    calc #ι ≤ max (Cardinal.aleph0 : Cardinal.{1}) (topologicalWeight K) := hι_card
      _ ≤ Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 1) := hmax
      _ = Cardinal.lift.{1, 0} #κ := by simp [κ]
  have hι_le_κ' : Cardinal.lift.{0, 1} #ι ≤ Cardinal.lift.{1, 0} #κ := by
    simpa using hι_le_κ
  obtain ⟨j⟩ := Cardinal.lift_mk_le'.mp hι_le_κ'
  classical
  let πj : (ι → unitInterval) → (κ → ℝ) := fun f k ↦
    if h : ∃ i : ι, j i = k then (f (Classical.choose h) : ℝ) else 0
  have hπj_cont : Continuous πj := by
    refine continuous_pi fun k ↦ ?_
    by_cases h : ∃ i : ι, j i = k
    · simp only [πj, h, ↓reduceDIte]
      exact continuous_subtype_val.comp
        (@continuous_apply ι (fun _ ↦ unitInterval) _ (Classical.choose h))
    · simp only [πj, h, ↓reduceDIte]
      exact continuous_const
  have hπj_inj : Function.Injective πj := by
    intro f₁ f₂ hfeq
    ext i
    have hk := congrFun hfeq (j i)
    have hex : ∃ i' : ι, j i' = j i := ⟨i, rfl⟩
    simp only [πj, hex, ↓reduceDIte] at hk
    have hchoose : Classical.choose hex = i := j.injective (Classical.choose_spec hex)
    rw [hchoose] at hk
    exact hk
  have hπj_closed : Topology.IsClosedEmbedding πj := hπj_cont.isClosedEmbedding hπj_inj
  exact ⟨πj ∘ e₀, hπj_closed.comp he₀⟩

/-! ### 5. Products of $s_{\mathbb{R}}$-Spaces -/

private theorem firstCountableTopology_onePoint_nat : FirstCountableTopology (OnePoint ℕ) := by
  refine ⟨fun x ↦ ?_⟩
  induction x using OnePoint.rec with
  | infty =>
    rw [OnePoint.nhds_infty_eq, coclosedCompact_eq_cocompact]
    have : (cocompact ℕ).IsCountablyGenerated := by
      rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
      infer_instance
    infer_instance
  | coe n =>
    rw [OnePoint.nhds_coe_eq, nhds_discrete]
    infer_instance

/-- **Theorem (`t:lc-sR=sR`).** If $X$ is a Tychonoff $s_{\mathbb{R}}$-space and $Y$ is a Tychonoff
locally compact $s_{\mathbb{R}}$-space, then $X \times Y$ is an $s_{\mathbb{R}}$-space. -/
theorem t_lc_sR_eq_sR {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [WeaklyLocallyCompactSpace Y]
    (hX : IsSRSpace X) (hY : IsSRSpace Y) : IsSRSpace (X × Y) := by
  obtain ⟨ι, p, hp⟩ := isSRSpace_iff_exists_rQuotient_sigma_onePointNat.mp hX
  obtain ⟨κ, q, hq⟩ := isSRSpace_iff_exists_rQuotient_sigma_onePointNat.mp hY
  let Z := Σ _ : ι, OnePoint ℕ
  let Q := Σ _ : κ, OnePoint ℕ
  have : WeaklyLocallyCompactSpace Z := by
    refine ⟨fun ⟨i, a⟩ ↦ ?_⟩
    refine ⟨Set.range (Sigma.mk i), isCompact_range continuous_sigmaMk, ?_⟩
    exact isOpen_range_sigmaMk.mem_nhds ⟨a, rfl⟩
  let eZQ : (Σ ik : ι × κ, OnePoint ℕ × OnePoint ℕ) ≃ₜ Z × Q :=
    { toFun := fun ⟨⟨i, k⟩, a, b⟩ ↦ (⟨i, a⟩, ⟨k, b⟩)
      invFun := fun ⟨⟨i, a⟩, ⟨k, b⟩⟩ ↦ ⟨⟨i, k⟩, a, b⟩
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      continuous_toFun := by
        refine continuous_sigma fun ⟨i, k⟩ ↦ ?_
        have h1 : Continuous fun ab : OnePoint ℕ × OnePoint ℕ ↦ (⟨i, ab.1⟩ : Z) :=
          (continuous_sigmaMk (i := i)).comp continuous_fst
        have h2 : Continuous fun ab : OnePoint ℕ × OnePoint ℕ ↦ (⟨k, ab.2⟩ : Q) :=
          (continuous_sigmaMk (i := k)).comp continuous_snd
        exact h1.prodMk h2
      continuous_invFun := by
        rw [continuous_iff_continuousAt]
        rintro ⟨⟨i, a⟩, ⟨k, b⟩⟩
        let Ui : Set Z := Set.range (Sigma.mk i)
        let Vk : Set Q := Set.range (Sigma.mk k)
        have hopen : IsOpen (Ui ×ˢ Vk) := isOpen_range_sigmaMk.prod isOpen_range_sigmaMk
        have hmem : (⟨i, a⟩, ⟨k, b⟩) ∈ Ui ×ˢ Vk := ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
        let ei : OnePoint ℕ ≃ₜ Ui :=
          (Topology.IsEmbedding.mk
            (isInducing_iff_nhds.mpr fun x ↦
              (@comap_sigmaMk_nhds ι (fun _ ↦ OnePoint ℕ) _ i x).symm)
            sigma_mk_injective).toHomeomorph
        let ek : OnePoint ℕ ≃ₜ Vk :=
          (Topology.IsEmbedding.mk
            (isInducing_iff_nhds.mpr fun x ↦
              (@comap_sigmaMk_nhds κ (fun _ ↦ OnePoint ℕ) _ k x).symm)
            sigma_mk_injective).toHomeomorph
        let g : Ui ×ˢ Vk → Σ ik : ι × κ, OnePoint ℕ × OnePoint ℕ := fun zq ↦
          ⟨(i, k), (ei.symm ⟨zq.1.1, zq.2.1⟩, ek.symm ⟨zq.1.2, zq.2.2⟩)⟩
        have hg_cont : Continuous g := by
          have hpair : Continuous fun zq : Ui ×ˢ Vk ↦
              (ei.symm ⟨zq.1.1, zq.2.1⟩, ek.symm ⟨zq.1.2, zq.2.2⟩) :=
            (ei.symm.continuous.comp
              ((continuous_fst.comp continuous_subtype_val).subtype_mk _)).prodMk
                (ek.symm.continuous.comp
                  ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
          exact (continuous_sigmaMk (i := (i, k))).comp hpair
        rw [← hopen.isOpenEmbedding_subtypeVal.continuousAt_iff
          (x := ⟨(⟨i, a⟩, ⟨k, b⟩), hmem⟩)]
        refine hg_cont.continuousAt.congr (Filter.Eventually.of_forall fun zq ↦ ?_)
        rcases zq with ⟨⟨z, q⟩, ⟨a', ha'⟩, ⟨b', hb'⟩⟩
        dsimp at ha' hb'
        subst ha' hb'
        dsimp [g]
        congr 1
        exact Prod.ext (ei.symm_apply_apply a') (ek.symm_apply_apply b') }
  have hsR_ZQ : IsSRSpace (Z × Q) := by
    refine isSRSpace_of_homeomorph (IsSRSpace.sigma fun _ ↦ ?_) eZQ
    have : FirstCountableTopology (OnePoint ℕ) := firstCountableTopology_onePoint_nat
    have : FirstCountableTopology (OnePoint ℕ × OnePoint ℕ) := inferInstance
    exact IsSRSpace.of_sequentialSpace
  have hqZ : IsRQuotientMap (Prod.map (_root_.id : Z → Z) q) :=
    isRQuotientMap_id_prod_of_weaklyLocallyCompactSpace hq
  have hsR_ZY : IsSRSpace (Z × Y) := IsSRSpace.of_isRQuotientMap hsR_ZQ hqZ
  have hpY : IsRQuotientMap (Prod.map p (_root_.id : Y → Y)) :=
    hp.prod_id_of_weaklyLocallyCompactSpace
  exact IsSRSpace.of_isRQuotientMap hsR_ZY hpY

/-- **Theorem (`p:sR-product`).** For a Tychonoff space $Y$, the following are equivalent:
(i) $Y$ is a locally pseudocompact $s_{\mathbb{R}}$-space;
(ii) $X \times Y$ is an $s_{\mathbb{R}}$-space for every Tychonoff $s_{\mathbb{R}}$-space $X$;
(iii) $X \times Y$ is an $s_{\mathbb{R}}$-space for every Tychonoff Fréchet--Urysohn space $X$. -/
theorem p_sR_product {Y : Type u} [TopologicalSpace Y] [T35Space Y] :
    List.TFAE [
      IsLocallyPseudocompact Y ∧ IsSRSpace Y,
      ∀ (X : Type u) [TopologicalSpace X] [T35Space X], IsSRSpace X → IsSRSpace (X × Y),
      ∀ (X : Type u) [TopologicalSpace X] [T35Space X] [FrechetUrysohnSpace X],
        IsSRSpace (X × Y)
    ] := by
  tfae_have 1 → 2 := by
    rintro ⟨hlpc, hsR⟩ X _ _ hX
    rw [isSRSpace_iff]
    intro f hf
    let L := dieudonneLocallyCompactLocus Y
    have : T35Space L := inferInstance
    have : WeaklyLocallyCompactSpace L :=
      weaklyLocallyCompactSpace_dieudonneLocallyCompactLocus Y
    let ιL : Y → L := toDieudonneLocallyCompactLocus hlpc
    have hιL_dense : DenseRange ιL := denseRange_toDieudonneLocallyCompactLocus hlpc
    have hf_snd : ∀ x : X, Continuous fun y : Y ↦ f (x, y) := fun x ↦
      hsR.continuous_of_seqContinuous fun u y hu ↦
        hf ((continuous_const.prodMk continuous_id).continuousAt.tendsto.comp hu)
    choose fL hfL_cont hfL_ext using
      fun x : X ↦ exists_continuous_extension_dieudonneLocallyCompactLocus hlpc (hf_snd x)
    let fhat : X × L → ℝ := fun xz ↦ fL xz.1 xz.2
    have hfhat_metrizable : ∀ (K : Set X), IsCompact K → MetrizableSpace K →
        Continuous fun kz : K × L ↦ fhat (kz.1.1, kz.2) := by
      intro K hKc hKmet
      have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
      have : T2Space K := inferInstance
      have : MetrizableSpace K := hKmet
      have : FirstCountableTopology K := inferInstance
      have hsR_K : IsSRSpace K := IsSRSpace.of_sequentialSpace
      have hsR_YK : IsSRSpace (Y × K) := t_lc_sR_eq_sR hsR hsR_K
      have hsR_KY : IsSRSpace (K × Y) := isSRSpace_of_homeomorph hsR_YK (Homeomorph.prodComm Y K)
      have hfK_cont : Continuous fun ky : K × Y ↦ f (ky.1.1, ky.2) :=
        hsR_KY.continuous_of_seqContinuous fun u ky hu ↦
          hf (((continuous_subtype_val.comp continuous_fst).prodMk
            continuous_snd).continuousAt.tendsto.comp hu)
      obtain ⟨g, hg_cont, hg_ext⟩ := ext_prod_compact_dieudonneCompletion hfK_cont
      have hag : ∀ (k : K) (z : L), fhat (k.1, z) = g (k, z.1) := by
        intro k
        have heq_fun : (fun z : L ↦ fhat (k.1, z)) = (fun z : L ↦ g (k, z.1)) := by
          refine hιL_dense.equalizer (hfL_cont k.1)
            (hg_cont.comp (continuous_const.prodMk continuous_subtype_val)) (funext fun y ↦ ?_)
          change fL k.1 (ιL y) =
            g (k, ⟨stoneCechUnit y, stoneCechUnit_mem_dieudonneCompletion y⟩)
          rw [hfL_ext k.1 y, hg_ext k y]
        exact congrFun heq_fun
      have : (fun kz : K × L ↦ fhat (kz.1.1, kz.2)) =
          (fun kz : K × L ↦ g (kz.1, kz.2.1)) := by
        ext ⟨k, z⟩; exact hag k z
      rw [this]
      exact hg_cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    have hfhat_cont : Continuous fhat := by
      rw [continuous_iff_continuousAt]
      rintro ⟨x₀, y₀⟩
      obtain ⟨S₀, hS₀_comp, hS₀_nhds⟩ :=
        (weaklyLocallyCompactSpace_dieudonneLocallyCompactLocus Y).1 y₀
      obtain ⟨U, hUS₀, hUo, hy₀U⟩ := mem_nhds_iff.mp hS₀_nhds
      let S : Set L := closure U
      have hSc : IsCompact S :=
        hS₀_comp.of_isClosed_subset isClosed_closure (closure_minimal hUS₀ hS₀_comp.isClosed)
      have : CompactSpace S := isCompact_iff_compactSpace.mp hSc
      have : T2Space S := inferInstance
      let φ : X → C(S, ℝ) := fun x ↦
        ⟨fun s : S ↦ fhat (x, s.1), (hfL_cont x).comp continuous_subtype_val⟩
      have hφ_seq : SeqContinuous φ := by
        intro u x hu
        let K : Set X := insert x (Set.range u)
        have hKc : IsCompact K := hu.isCompact_insert_range
        have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
        have : T2Space K := inferInstance
        have : Countable K := ((Set.countable_range u).insert x).to_subtype
        have hKmet : MetrizableSpace K := metrizableSpace_of_countable_compact_t2 K
        have hKL_cont := hfhat_metrizable K hKc hKmet
        let φK : K → C(S, ℝ) := fun k ↦ φ k.1
        have hφK_cont : Continuous φK := by
          refine ContinuousMap.continuous_of_continuous_uncurry φK ?_
          exact hKL_cont.comp
            (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
        let uK : ℕ → K := fun n ↦ ⟨u n, Set.mem_insert_of_mem _ ⟨n, rfl⟩⟩
        let xK : K := ⟨x, Set.mem_insert x _⟩
        have huK : Tendsto uK atTop (𝓝 xK) := tendsto_subtype_rng.mpr hu
        exact hφK_cont.continuousAt.tendsto.comp huK
      let ψ : X → BoundedContinuousFunction S ℝ :=
        fun x ↦ ContinuousMap.equivBoundedOfCompact S ℝ (φ x)
      have hψ_cont_equiv : Continuous (ContinuousMap.equivBoundedOfCompact S ℝ) :=
        (ContinuousMap.isUniformEmbedding_equivBoundedOfCompact S ℝ).isEmbedding.continuous
      have hψ_seq : SeqContinuous ψ := fun u x hu ↦
        hψ_cont_equiv.continuousAt.tendsto.comp (hφ_seq hu)
      let d : X → ℝ := fun x ↦ dist (ψ x) (ψ x₀)
      have hd_seq : SeqContinuous d := fun u x hu ↦
        (continuous_id.dist continuous_const).continuousAt.tendsto.comp (hψ_seq hu)
      have hd_cont : Continuous d := hX.continuous_of_seqContinuous hd_seq
      have hψ_at : ContinuousAt ψ x₀ := by
        rw [ContinuousAt, Metric.tendsto_nhds]
        intro ε hε
        have hopen : IsOpen {x : X | d x < ε} := isOpen_lt hd_cont continuous_const
        have hx₀_mem : x₀ ∈ {x : X | d x < ε} := by
          change dist (ψ x₀) (ψ x₀) < ε
          simpa using hε
        filter_upwards [hopen.mem_nhds hx₀_mem] with x hx
        exact hx
      have hφ_at : ContinuousAt φ x₀ :=
        ((ContinuousMap.isUniformEmbedding_equivBoundedOfCompact S
          ℝ).isUniformInducing.isInducing.continuousAt_iff).mpr hψ_at
      have heval_at :
          ContinuousAt (fun xs : X × S ↦ φ xs.1 xs.2) (x₀, ⟨y₀, subset_closure hy₀U⟩) := by
        change ContinuousAt ((fun q : C(S, ℝ) × S ↦ q.1 q.2) ∘ Prod.map φ id)
          (x₀, ⟨y₀, subset_closure hy₀U⟩)
        exact continuous_eval.continuousAt.comp (hφ_at.prodMap continuousAt_id)
      let embU : (Set.univ ×ˢ U : Set (X × L)) → X × S := fun xy ↦
        ⟨xy.1.1, ⟨xy.1.2, subset_closure xy.2.2⟩⟩
      have hembU_cont : Continuous embU :=
        (continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
      have hU_open : IsOpen (Set.univ ×ˢ U : Set (X × L)) := isOpen_univ.prod hUo
      have hxy₀_mem : (x₀, y₀) ∈ (Set.univ ×ˢ U : Set (X × L)) := ⟨Set.mem_univ _, hy₀U⟩
      have hcomp_at : ContinuousAt ((fun xs : X × S ↦ φ xs.1 xs.2) ∘ embU)
          ⟨(x₀, y₀), hxy₀_mem⟩ :=
        ContinuousAt.comp (g := fun xs : X × S ↦ φ xs.1 xs.2) (f := embU)
          heval_at (hembU_cont.continuousAt (x := ⟨(x₀, y₀), hxy₀_mem⟩))
      exact (hU_open.isOpenEmbedding_subtypeVal.continuousAt_iff
        (x := ⟨(x₀, y₀), hxy₀_mem⟩)).mp hcomp_at
    have hιL_cont : Continuous ιL :=
      ((isOpen_dieudonneLocallyCompactLocus
        Y).isOpenEmbedding_subtypeVal.isInducing).continuous_iff.mpr
          (continuous_stoneCechUnit.subtype_mk _)
    have hcomp_eq : f = fhat ∘ fun xy : X × Y ↦ (xy.1, ιL xy.2) := by
      ext ⟨x, y⟩
      exact (hfL_ext x y).symm
    rw [hcomp_eq]
    exact hfhat_cont.comp (continuous_fst.prodMk (hιL_cont.comp continuous_snd))
  tfae_have 2 → 3 := fun h X _ _ _ ↦
    h X IsSRSpace.of_sequentialSpace
  tfae_have 3 → 1 := fun h ↦ by
    have : FrechetUrysohnSpace PUnit.{u + 1} := frechetUrysohnSpace_punit
    have hsR_Y : IsSRSpace Y :=
      isSRSpace_of_homeomorph (h PUnit.{u + 1}) (Homeomorph.punitProd Y)
    refine ⟨?_, hsR_Y⟩
    have hmu : IsLocallyPseudocompact Y ∧ IsKRSpace Y :=
      ((t_kR_product_mu (Y := Y)).out 3 1).mp fun (X : Type u) [TopologicalSpace X] [T35Space X]
        [FrechetUrysohnSpace X] ↦ isKRSpace_of_isSRSpace (h X)
    exact hmu.1
  tfae_finish

/-- **Theorem (`t:sR-prod-compact`).** For a Tychonoff space $X$, the following are equivalent:
(i) $X$ is an $s_{\mathbb{R}}$-space;
(ii) $X \times K$ is an $s_{\mathbb{R}}$-space for every Tychonoff locally compact sequential space
$K$;
(iii) every sequentially continuous function $f : X \times K \to \mathbb{R}$ is continuous for
every Tychonoff locally compact sequential space $K$. -/
theorem t_sR_prod_compact {X : Type u} [TopologicalSpace X] :
    List.TFAE [
      IsSRSpace X,
      ∀ (K : Type v) [TopologicalSpace K] [T35Space K] [WeaklyLocallyCompactSpace K]
        [SequentialSpace K], IsSRSpace (X × K),
      ∀ (K : Type v) [TopologicalSpace K] [T35Space K] [WeaklyLocallyCompactSpace K]
        [SequentialSpace K] (f : X × K → ℝ), SeqContinuous f → Continuous f
    ] := by
  tfae_have 1 → 2 := fun hX K _ _ _ _ ↦
    t_lc_sR_eq_sR hX IsSRSpace.of_sequentialSpace
  tfae_have 2 ↔ 3 := by
    refine ⟨fun h K _ _ _ _ f hf ↦ (h K).continuous_of_seqContinuous hf,
      fun h K _ _ _ _ ↦ ?_⟩
    rw [isSRSpace_iff]
    exact h K
  tfae_have 2 → 1 := fun h ↦ by
    have hprod : IsSRSpace (X × PUnit.{v + 1}) := h PUnit.{v + 1}
    exact isSRSpace_of_homeomorph hprod (Homeomorph.prodPUnit X)
  tfae_finish

end Papers.arxiv_2507_09670
