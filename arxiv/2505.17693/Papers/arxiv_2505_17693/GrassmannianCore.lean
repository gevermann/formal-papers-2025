module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gian Maria Dall'Ara, Samuele Mongodi, John
   N. Treuer, "The Levi $q$-core and Property ($P_q$)", arXiv:2505.17693 (v1),
   https://arxiv.org/abs/2505.17693. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.SmoothZariskiTangent
public import PaperLib.Topology.Grassmannian.SubspaceBundle
public import Mathlib.Analysis.Normed.Module.RCLike.Extend

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Ordinal.FixedPointApproximants
import TauCeti.Topology.Grassmannian.Orthonormal

/-!
# The Grassmannian $q$-Core of Tangent Distributions

This module formalizes Section 2 of Gian Maria Dall'Ara, Samuele Mongodi, and John N. Treuer,
*The Levi $q$-core and Property ($P_q$)* (`arXiv:2505.17693`), constructing the Grassmannian
$q$-core $\mathfrak{C}_q(\mathcal{D})$ of a closed distribution of subspaces of the tangent bundle
of a smooth manifold, proving its transfinite decomposition into locally closed strata, and
establishing the local submanifold dimension bound on each stratum (both in the real tangent
bundle $TM$ and for complex distributions in the ambient complexified bundle).

## Main declarations

- `Papers.arxiv_2505_17693.grassmannianFiber`,
  `Papers.arxiv_2505_17693.isClosed_support_of_isClosed`,
  `Papers.arxiv_2505_17693.isClosed_inducedGrassmannian_of_isClosed`,
  `Papers.arxiv_2505_17693.notMem_support_inducedGrassmannian_tangent_iff`: fibers, base support,
  closedness preservation, and low-rank open neighborhood criterion.
- `Papers.arxiv_2505_17693.grassmannianDerived`,
  `Papers.arxiv_2505_17693.grassmannianDerivedIter`,
  `Papers.arxiv_2505_17693.grassmannianDerivedIter_succ_eq_inter`,
  `Papers.arxiv_2505_17693.grassmannianDerivedIter_limit_eq_iInter`: Grassmannian derived set,
  transfinite iteration, and the back-to-the-roots intersection formulas.
- `Papers.arxiv_2505_17693.exists_countable_ordinal_stabilize_grassmannianDerivedIter`,
  `Papers.arxiv_2505_17693.grassmannianCore`,
  `Papers.arxiv_2505_17693.grassmannianQCore`,
  `Papers.arxiv_2505_17693.grassmannianQCore_one_eq_inducedGrassmannian`: countable-ordinal
  stabilization, canonical Grassmannian $q$-core, and $q = 1$ comparison with the distribution
  core.
- `Papers.arxiv_2505_17693.supportLevel`, `Papers.arxiv_2505_17693.diffOrdinals`,
  `Papers.arxiv_2505_17693.univ_eq_union_supportDiff_union_support_grassmannianQCore`,
  `Papers.arxiv_2505_17693.exists_local_submanifold_finrank_inter_lt`: transfinite stratification
  of the base manifold and local submanifold dimension bounds.
-/

@[expose] public section

open Bundle Filter Function Module PaperLib Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2505_17693

/-! ### 1. Grassmannian fibers, base support, and induced distributions -/

section FibersAndSupport

/-- The fiber `ℱ_p = {v ∈ ℱ | v.proj = p}` of a subset `ℱ` of `Grassmannian.SubspaceBundle` over a
base point `p`. -/
def grassmannianFiber {𝕜 : Type*} [Ring 𝕜] {q : ℕ} {F : Type*} {B : Type*}
    {E : B → Type*} [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)]
    (ℱ : Set (Grassmannian.SubspaceBundle 𝕜 q F E)) (p : B) :
    Set (Grassmannian.SubspaceBundle 𝕜 q F E) :=
  {v ∈ ℱ | v.proj = p}

/-- Defining formula for `grassmannianFiber`. -/
theorem grassmannianFiber_def {𝕜 : Type*} [Ring 𝕜] {q : ℕ} {F : Type*} {B : Type*}
    {E : B → Type*} [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)]
    (ℱ : Set (Grassmannian.SubspaceBundle 𝕜 q F E)) (p : B) :
    grassmannianFiber ℱ p = {v ∈ ℱ | v.proj = p} :=
  rfl

/-- Membership characterization for `grassmannianFiber`. -/
@[simp, grind =]
theorem mem_grassmannianFiber_iff {𝕜 : Type*} [Ring 𝕜] {q : ℕ} {F : Type*} {B : Type*}
    {E : B → Type*} [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)]
    (ℱ : Set (Grassmannian.SubspaceBundle 𝕜 q F E)) (p : B)
    (v : Grassmannian.SubspaceBundle 𝕜 q F E) :
    v ∈ grassmannianFiber ℱ p ↔ v ∈ ℱ ∧ v.proj = p :=
  Iff.rfl

/-- A base point `p` belongs to `Grassmannian.SubspaceBundle.support ℱ` if and only if the fiber
`grassmannianFiber ℱ p` is nonempty. -/
theorem mem_support_iff_grassmannianFiber_nonempty {𝕜 : Type*} [Ring 𝕜] {q : ℕ} {F : Type*}
    {B : Type*} {E : B → Type*} [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)]
    (ℱ : Set (Grassmannian.SubspaceBundle 𝕜 q F E)) (p : B) :
    p ∈ Grassmannian.SubspaceBundle.support ℱ ↔ (grassmannianFiber ℱ p).Nonempty := by
  simp only [Grassmannian.SubspaceBundle.mem_support_iff, grassmannianFiber, Set.Nonempty,
    mem_ofPred_eq]

/-- Every full fiber `grassmannianFiber Set.univ x` of a locally trivial Grassmannian subspace
bundle is compact. -/
theorem isCompact_grassmannianFiber_univ {𝕜 : Type*} [RCLike 𝕜] {q : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    {B : Type*} [TopologicalSpace B] {E : B → Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle F E] [VectorBundle 𝕜 F E] (x : B) :
    IsCompact (grassmannianFiber (Set.univ : Set (Grassmannian.SubspaceBundle 𝕜 q F E)) x) := by
  set e := trivializationAt F E x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let φ : TauCeti.finiteGrassmannian 𝕜 q (Module.finrank 𝕜 F) →
      Grassmannian.SubspaceBundle 𝕜 q F E :=
    fun W ↦ (Grassmannian.SubspaceBundle.chart 𝕜 q e).symm (x, W)
  have hφ_cont : Continuous φ :=
    (Grassmannian.SubspaceBundle.chart 𝕜 q e).continuousOn_symm.comp_continuous
      (continuous_const.prodMk continuous_id) fun W ↦ by
        rw [Grassmannian.SubspaceBundle.chart_target]; exact ⟨hx, mem_univ W⟩
  have hrange : Set.range φ =
      grassmannianFiber (Set.univ : Set (Grassmannian.SubspaceBundle 𝕜 q F E)) x := by
    ext v; simp only [mem_range, mem_grassmannianFiber_iff, mem_univ, true_and]
    refine ⟨by rintro ⟨W, rfl⟩; exact Grassmannian.SubspaceBundle.proj_chart_symm e (x, W),
      fun hv ↦ ⟨((Grassmannian.SubspaceBundle.chart 𝕜 q e) v).2, ?_⟩⟩
    have hv_src : v ∈ (Grassmannian.SubspaceBundle.chart 𝕜 q e).source := by
      rw [Grassmannian.SubspaceBundle.chart_source, mem_preimage, hv]; exact hx
    have hp_eq : (x, ((Grassmannian.SubspaceBundle.chart 𝕜 q e) v).2) =
        (Grassmannian.SubspaceBundle.chart 𝕜 q e) v := Prod.ext hv.symm rfl
    dsimp only [φ]; rw [hp_eq]; exact (Grassmannian.SubspaceBundle.chart 𝕜 q e).left_inv hv_src
  rw [← hrange]; exact isCompact_range hφ_cont

/-- The zero section `{z : TotalSpace F E | z.2 = 0}` is closed in the total space of any normed
vector bundle. -/
theorem isClosed_zeroSection_totalSpace {𝕜 : Type*} [RCLike 𝕜] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {B : Type*} [TopologicalSpace B] {E : B → Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle F E] [VectorBundle 𝕜 F E] :
    IsClosed {z : TotalSpace F E | z.2 = 0} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro z₀ hz₀
  set e := trivializationAt F E z₀.proj
  have hz₀U : z₀.proj ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' z₀.proj
  let U : Set (TotalSpace F E) := e.source ∩ (fun z : TotalSpace F E ↦ (e z).2) ⁻¹' ({0}ᶜ)
  have hU_open : IsOpen U :=
    (continuous_snd.comp_continuousOn e.continuousOn).isOpen_inter_preimage
      e.open_source isClosed_singleton.isOpen_compl
  have hz₀_mem : z₀ ∈ U := by
    refine ⟨by rw [e.source_eq, mem_preimage]; exact hz₀U, ?_⟩
    simp only [mem_preimage, mem_compl_iff, mem_singleton_iff]
    rw [← e.linearEquivAt_apply (R := 𝕜) z₀.proj hz₀U]
    exact fun h0 ↦ hz₀ ((e.linearEquivAt 𝕜 z₀.proj hz₀U).injective
      (h0.trans (map_zero (e.linearEquivAt 𝕜 z₀.proj hz₀U)).symm))
  refine Filter.mem_of_superset (hU_open.mem_nhds hz₀_mem) fun z hz hz0 ↦ ?_
  have hzU : z.proj ∈ e.baseSet := by have hsrc := hz.1; rwa [e.source_eq, mem_preimage] at hsrc
  have hsnd : (e z).2 ≠ 0 := hz.2
  rw [← e.linearEquivAt_apply (R := 𝕜) z.proj hzU, hz0, map_zero] at hsnd; exact hsnd rfl

section RealTangent

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- If `ℱ` is closed in `Gr_q(TM)`, then its base support `SubspaceBundle.support ℱ` is closed in
`M` (Remark `rmk:support_closed`). -/
theorem isClosed_support_of_isClosed [FiniteDimensional ℝ E] [IsManifold I 1 M] {q : ℕ}
    {ℱ : Set (Grassmannian.SubspaceBundle ℝ q E (TangentSpace I (M := M)))} (hℱ : IsClosed ℱ) :
    IsClosed (Grassmannian.SubspaceBundle.support ℱ) :=
  Grassmannian.SubspaceBundle.isClosed_support hℱ

/-- Over a point `p ∈ M`, the fiber of `Grassmannian.inducedGrassmannian ℝ q E 𝒟` is nonempty if
and only if `q ≤ Module.finrank ℝ (𝒟 p)`. -/
theorem grassmannianFiber_inducedGrassmannian_nonempty_iff [FiniteDimensional ℝ E]
    [IsManifold I 1 M] {q : ℕ} (𝒟 : ∀ x : M, Submodule ℝ (TangentSpace I x)) (p : M) :
    (grassmannianFiber (Grassmannian.inducedGrassmannian ℝ q E 𝒟) p).Nonempty ↔
      q ≤ Module.finrank ℝ (𝒟 p) :=
  Grassmannian.exists_mem_inducedGrassmannian_proj_eq_iff (E := TangentSpace I (M := M)) 𝒟 p

/-- Over a point `p ∈ M`, the fiber of `Grassmannian.inducedGrassmannian ℝ q E 𝒟` is empty if and
only if `Module.finrank ℝ (𝒟 p) < q`. -/
theorem grassmannianFiber_inducedGrassmannian_eq_empty_iff [FiniteDimensional ℝ E]
    [IsManifold I 1 M] {q : ℕ} (𝒟 : ∀ x : M, Submodule ℝ (TangentSpace I x)) (p : M) :
    grassmannianFiber (Grassmannian.inducedGrassmannian ℝ q E 𝒟) p = ∅ ↔
      Module.finrank ℝ (𝒟 p) < q := by
  rw [← Set.not_nonempty_iff_eq_empty, grassmannianFiber_inducedGrassmannian_nonempty_iff, not_le]

/-- If `𝒟` is closed in `TM`, then `Grassmannian.inducedGrassmannian ℝ q E 𝒟` is closed in
`Gr_q(TM)`. -/
theorem isClosed_inducedGrassmannian_of_isClosed [FiniteDimensional ℝ E] [IsManifold I 1 M] {q : ℕ}
    {𝒟 : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (h𝒟 : IsClosed {z : TangentBundle I M | z.2 ∈ 𝒟 z.proj}) :
    IsClosed (Grassmannian.inducedGrassmannian ℝ q E 𝒟) :=
  Grassmannian.isClosed_inducedGrassmannian (E := TangentSpace I (M := M)) h𝒟

/-- For a closed tangent distribution `𝒟`, a point `p ∈ M` lies outside the support of
`Gr_q(𝒟)` if and only if `Module.finrank ℝ (𝒟 p') < q` on a neighborhood of `p`
(Remark `rem_dimlessk`). -/
theorem notMem_support_inducedGrassmannian_tangent_iff [FiniteDimensional ℝ E] [IsManifold I 1 M]
    {q : ℕ} {𝒟 : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (h𝒟 : IsClosed {z : TangentBundle I M | z.2 ∈ 𝒟 z.proj}) (p : M) :
    p ∉ Grassmannian.SubspaceBundle.support (Grassmannian.inducedGrassmannian ℝ q E 𝒟) ↔
      ∃ U ∈ nhds p, ∀ p' ∈ U, Module.finrank ℝ (𝒟 p') < q :=
  Grassmannian.notMem_support_inducedGrassmannian_iff (E := TangentSpace I (M := M)) h𝒟 p

end RealTangent

end FibersAndSupport

section SubspaceBundleCoreEngine

variable {𝕜 : Type*} [RCLike 𝕜] {q : ℕ} {F : Type*}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {B : Type*} [TopologicalSpace B] {E : B → Type*}
  [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]

omit [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [TopologicalSpace B] [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle 𝕜 F E] in
/-- Limit-ordinal intersection formula for `OrdinalApprox.gfpApprox`. -/
theorem gfpApprox_of_isSuccLimit_eq_iInter
    (Φ : Set (Grassmannian.SubspaceBundle 𝕜 q F E) →o Set (Grassmannian.SubspaceBundle 𝕜 q F E))
    (ℱ : Set (Grassmannian.SubspaceBundle 𝕜 q F E)) {α : Ordinal} (hα : Order.IsSuccLimit α) :
    OrdinalApprox.gfpApprox Φ ℱ α = ⋂ β < α, OrdinalApprox.gfpApprox Φ ℱ β := by
  have h := OrdinalApprox.gfpApprox_of_isSuccLimit Φ (x := ℱ) hα
  change OrdinalApprox.gfpApprox Φ ℱ α = ⨅ β : Set.Iio α, OrdinalApprox.gfpApprox Φ ℱ β at h
  rw [h]; ext v; simp only [iInf_eq_iInter, mem_iInter, Subtype.forall, mem_Iio]

/-- Closedness preservation along `OrdinalApprox.gfpApprox`. -/
theorem gfpApprox_isClosed
    (Φ : Set (Grassmannian.SubspaceBundle 𝕜 q F E) →o Set (Grassmannian.SubspaceBundle 𝕜 q F E))
    (hΦ_sub : ∀ 𝒢, Φ 𝒢 ⊆ 𝒢) (hΦ_closed : ∀ 𝒢, IsClosed 𝒢 → IsClosed (Φ 𝒢))
    {ℱ : Set (Grassmannian.SubspaceBundle 𝕜 q F E)} (hℱ : IsClosed ℱ) (α : Ordinal) :
    IsClosed (OrdinalApprox.gfpApprox Φ ℱ α) := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨β, rfl⟩ | hlim
    · simpa only [OrdinalApprox.gfpApprox_zero] using hℱ
    · rw [Order.succ_eq_add_one, OrdinalApprox.gfpApprox_add_one Φ (hΦ_sub _)]
      exact hΦ_closed _ (ih β (Order.lt_succ β))
    · rw [gfpApprox_of_isSuccLimit_eq_iInter Φ ℱ hlim]
      exact isClosed_iInter fun β ↦ isClosed_iInter fun hβ ↦ ih β hβ

omit [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [TopologicalSpace B] [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle 𝕜 F E] in
/-- Back-to-the-roots characterization of `OrdinalApprox.gfpApprox` at successor ordinals. -/
theorem gfpApprox_succ_eq_inter
    (Φ : Set (Grassmannian.SubspaceBundle 𝕜 q F E) →o Set (Grassmannian.SubspaceBundle 𝕜 q F E))
    (Ψ : Set B → Set (Grassmannian.SubspaceBundle 𝕜 q F E)) (hΨ_mono : Monotone Ψ)
    (hΦ_eq : ∀ 𝒢, Φ 𝒢 = 𝒢 ∩ Ψ (Grassmannian.SubspaceBundle.support 𝒢))
    (ℱ : Set (Grassmannian.SubspaceBundle 𝕜 q F E)) (β : Ordinal) :
    OrdinalApprox.gfpApprox Φ ℱ (β + 1) =
      Ψ (Grassmannian.SubspaceBundle.support (OrdinalApprox.gfpApprox Φ ℱ β)) ∩ ℱ := by
  have hΦ_sub : ∀ 𝒢, Φ 𝒢 ⊆ 𝒢 := fun 𝒢 ↦ (hΦ_eq 𝒢).symm ▸ inter_subset_left
  rw [OrdinalApprox.gfpApprox_add_one Φ (hΦ_sub _), hΦ_eq]; ext v; simp only [mem_inter_iff]
  refine ⟨fun ⟨hvβ, hvΨ⟩ ↦ ⟨hvΨ, OrdinalApprox.gfpApprox_le Φ hvβ⟩, fun ⟨hvΨ, hvℱ⟩ ↦ ⟨?_, hvΨ⟩⟩
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    rcases Ordinal.zero_or_succ_or_isSuccLimit β with rfl | ⟨γ, rfl⟩ | hlim
    · simpa only [OrdinalApprox.gfpApprox_zero] using hvℱ
    · rw [Order.succ_eq_add_one] at *
      have hvΨγ := hΨ_mono (image_mono (OrdinalApprox.gfpApprox_anti_right Φ (Order.le_succ γ))) hvΨ
      rw [OrdinalApprox.gfpApprox_add_one Φ (hΦ_sub _), hΦ_eq]
      exact ⟨ih γ (Order.lt_succ γ) ⟨hvΨγ, hvℱ⟩ hvΨγ, hvΨγ⟩
    · rw [gfpApprox_of_isSuccLimit_eq_iInter Φ ℱ hlim, mem_iInter]; intro γ
      rw [mem_iInter]; intro hγ
      have hvΨγ := hΨ_mono (image_mono (OrdinalApprox.gfpApprox_anti_right Φ (le_of_lt hγ))) hvΨ
      exact ih γ hγ ⟨hvΨγ, hvℱ⟩ hvΨγ

omit [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [TopologicalSpace B] [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle 𝕜 F E] in
/-- Back-to-the-roots characterization of `OrdinalApprox.gfpApprox` at limit ordinals. -/
theorem gfpApprox_limit_eq_iInter
    (Φ : Set (Grassmannian.SubspaceBundle 𝕜 q F E) →o Set (Grassmannian.SubspaceBundle 𝕜 q F E))
    (Ψ : Set B → Set (Grassmannian.SubspaceBundle 𝕜 q F E)) (hΨ_mono : Monotone Ψ)
    (hΦ_eq : ∀ 𝒢, Φ 𝒢 = 𝒢 ∩ Ψ (Grassmannian.SubspaceBundle.support 𝒢))
    (ℱ : Set (Grassmannian.SubspaceBundle 𝕜 q F E)) {α : Ordinal} (hα : Order.IsSuccLimit α) :
    OrdinalApprox.gfpApprox Φ ℱ α =
      (⋂ β < α, Ψ (Grassmannian.SubspaceBundle.support (OrdinalApprox.gfpApprox Φ ℱ β))) ∩ ℱ := by
  rw [gfpApprox_of_isSuccLimit_eq_iInter Φ ℱ hα]; ext v; simp only [mem_iInter, mem_inter_iff]
  refine ⟨fun h ↦ ⟨fun β hβ ↦ ?_, OrdinalApprox.gfpApprox_le Φ (h 0 hα.bot_lt)⟩,
    fun ⟨hΨ, hvℱ⟩ β hβ ↦ ?_⟩
  · have hsucc := h (β + 1) (hα.succ_lt hβ)
    rw [gfpApprox_succ_eq_inter Φ Ψ hΨ_mono hΦ_eq] at hsucc; exact hsucc.1
  · have hsucc : v ∈ OrdinalApprox.gfpApprox Φ ℱ (β + 1) := by
      rw [gfpApprox_succ_eq_inter Φ Ψ hΨ_mono hΦ_eq]; exact ⟨hΨ β hβ, hvℱ⟩
    exact OrdinalApprox.gfpApprox_anti_right Φ (Order.le_succ β) hsucc

/-- Countability of ordinal indices where support of `OrdinalApprox.gfpApprox` strictly
shrinks. -/
theorem countable_gfpApprox_supportDiff [SecondCountableTopology B]
    (Φ : Set (Grassmannian.SubspaceBundle 𝕜 q F E) →o Set (Grassmannian.SubspaceBundle 𝕜 q F E))
    (hΦ_sub : ∀ 𝒢, Φ 𝒢 ⊆ 𝒢) (hΦ_closed : ∀ 𝒢, IsClosed 𝒢 → IsClosed (Φ 𝒢))
    {ℱ : Set (Grassmannian.SubspaceBundle 𝕜 q F E)} (hℱ : IsClosed ℱ) :
    {α < Ordinal.omega 1 |
      Grassmannian.SubspaceBundle.support (OrdinalApprox.gfpApprox Φ ℱ α) ≠
        Grassmannian.SubspaceBundle.support (OrdinalApprox.gfpApprox Φ ℱ (α + 1))}.Countable := by
  obtain ⟨γ, hγ, hstab⟩ := Grassmannian.exists_countable_ordinal_stabilize_subspaceBundle
    Φ ℱ (hΦ_sub _) (gfpApprox_isClosed Φ hΦ_sub hΦ_closed hℱ)
  refine (Cardinal.countable_Iio_of_lt_omega_one hγ).mono fun α hα ↦ ?_
  rw [mem_Iio]; by_contra hle; rw [not_lt] at hle; apply hα.2
  rw [hstab (α + 1) (hle.trans (Order.le_succ α)), hstab α hle]

/-- Transfinite decomposition of the base space via `OrdinalApprox.gfpApprox` support strata. -/
theorem univ_eq_union_gfpApprox_supportDiff_union_support_core
    [T2Space B] [SecondCountableTopology B]
    (Φ : Set (Grassmannian.SubspaceBundle 𝕜 q F E) →o Set (Grassmannian.SubspaceBundle 𝕜 q F E))
    (hΦ_sub : ∀ 𝒢, Φ 𝒢 ⊆ 𝒢) (hΦ_closed : ∀ 𝒢, IsClosed 𝒢 → IsClosed (Φ 𝒢))
    {ℱ : Set (Grassmannian.SubspaceBundle 𝕜 q F E)} (hℱ : IsClosed ℱ) :
    (Set.univ : Set B) =
      (Set.univ \ Grassmannian.SubspaceBundle.support ℱ) ∪
        (⋃ α ∈ {α < Ordinal.omega 1 |
            Grassmannian.SubspaceBundle.support (OrdinalApprox.gfpApprox Φ ℱ α) ≠
              Grassmannian.SubspaceBundle.support (OrdinalApprox.gfpApprox Φ ℱ (α + 1))},
          Grassmannian.SubspaceBundle.support (OrdinalApprox.gfpApprox Φ ℱ α) \
            Grassmannian.SubspaceBundle.support (OrdinalApprox.gfpApprox Φ ℱ (α + 1))) ∪
        Grassmannian.SubspaceBundle.support (⋂ α : Ordinal, OrdinalApprox.gfpApprox Φ ℱ α) := by
  let S : Ordinal → Set B :=
    fun α ↦ Grassmannian.SubspaceBundle.support (OrdinalApprox.gfpApprox Φ ℱ α)
  let core : Set (Grassmannian.SubspaceBundle 𝕜 q F E) :=
    ⋂ α : Ordinal, OrdinalApprox.gfpApprox Φ ℱ α
  apply Subset.antisymm _ (subset_univ _); intro x _
  by_cases hx0 : x ∈ S 0
  · by_cases hxc : x ∈ Grassmannian.SubspaceBundle.support core
    · exact Or.inr hxc
    · left; right
      obtain ⟨γ, hγ, hstab⟩ := Grassmannian.exists_countable_ordinal_stabilize_subspaceBundle
        Φ ℱ (hΦ_sub _) (gfpApprox_isClosed Φ hΦ_sub hΦ_closed hℱ)
      have hcore : core = OrdinalApprox.gfpApprox Φ ℱ γ := by
        apply Subset.antisymm (iInter_subset (fun α ↦ OrdinalApprox.gfpApprox Φ ℱ α) γ)
        intro v hv; rw [mem_iInter]; intro α
        rcases le_total α γ with hαγ | hγα
        · exact OrdinalApprox.gfpApprox_anti_right Φ hαγ hv
        · exact (hstab α hγα).symm ▸ hv
      let S_bad : Set Ordinal := {β : Ordinal | x ∉ S β}
      have hγ_bad : γ ∈ S_bad := by
        change x ∉ Grassmannian.SubspaceBundle.support (OrdinalApprox.gfpApprox Φ ℱ γ)
        rwa [← hcore]
      let α₀ : Ordinal := sInf S_bad
      have hα₀_mem : α₀ ∈ S_bad := csInf_mem ⟨γ, hγ_bad⟩
      have hα₀_le_γ : α₀ ≤ γ := csInf_le' hγ_bad
      have hα₀_ne_zero : α₀ ≠ 0 := fun h0 ↦ hα₀_mem (h0 ▸ hx0)
      have hα₀_not_lim : ¬ Order.IsSuccLimit α₀ := by
        intro hlim; apply hα₀_mem
        change x ∈ Grassmannian.SubspaceBundle.support (OrdinalApprox.gfpApprox Φ ℱ α₀)
        rw [mem_support_iff_grassmannianFiber_nonempty]
        let K : Set.Iio α₀ → Set (Grassmannian.SubspaceBundle 𝕜 q F E) :=
          fun β ↦ grassmannianFiber (OrdinalApprox.gfpApprox Φ ℱ β.1) x
        have hK_closed : ∀ β : Set.Iio α₀, IsClosed (K β) := fun β ↦
          (gfpApprox_isClosed Φ hΦ_sub hΦ_closed hℱ β.1).inter
            (isClosed_singleton.preimage Grassmannian.SubspaceBundle.continuous_proj)
        have hK_compact : ∀ β : Set.Iio α₀, IsCompact (K β) := fun β ↦
          (isCompact_grassmannianFiber_univ (E := E) x).of_isClosed_subset
            (hK_closed β) fun _ hv ↦ ⟨mem_univ _, hv.2⟩
        have hK_ne : ∀ β : Set.Iio α₀, (K β).Nonempty := fun β ↦ by
          rw [← mem_support_iff_grassmannianFiber_nonempty]; by_contra hnot
          have hbad : β.1 ∈ S_bad := hnot; exact not_le_of_gt β.2 (csInf_le' hbad)
        have hdir : Directed (· ⊇ ·) K := fun β₁ β₂ ↦
          ⟨⟨max β₁.1 β₂.1, mem_Iio.mpr (max_lt β₁.2 β₂.2)⟩,
            fun _ hv ↦ ⟨OrdinalApprox.gfpApprox_anti_right Φ (le_max_left _ _) hv.1, hv.2⟩,
            fun _ hv ↦ ⟨OrdinalApprox.gfpApprox_anti_right Φ (le_max_right _ _) hv.1, hv.2⟩⟩
        have : Nonempty (Set.Iio α₀) := ⟨⟨0, hlim.bot_lt⟩⟩
        obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
          K hdir hK_ne hK_compact hK_closed
        rw [mem_iInter] at hv; refine ⟨v, ?_, (hv ⟨0, hlim.bot_lt⟩).2⟩
        rw [gfpApprox_of_isSuccLimit_eq_iInter Φ ℱ hlim, mem_iInter]; intro β
        rw [mem_iInter]; intro hβ; exact (hv ⟨β, hβ⟩).1
      rcases Ordinal.zero_or_succ_or_isSuccLimit α₀ with h0 | ⟨α, hsucc⟩ | hlim
      · exact absurd h0 hα₀_ne_zero
      · have hα₀_eq : α₀ = α + 1 := by rw [← hsucc, Order.succ_eq_add_one]
        have hxα : x ∈ S α := by
          by_contra hnot; have hbad : α ∈ S_bad := hnot
          have hle : α₀ ≤ α := csInf_le' hbad; rw [hα₀_eq] at hle
          exact not_le_of_gt (Order.lt_succ α) hle
        have hxα1 : x ∉ S (α + 1) := hα₀_eq ▸ hα₀_mem
        have hα_lt : α < Ordinal.omega 1 := by
          rw [hα₀_eq] at hα₀_le_γ
          exact lt_of_lt_of_le (by rw [← Order.succ_eq_add_one]; exact Order.lt_succ α)
            (hα₀_le_γ.trans (le_of_lt hγ))
        refine mem_biUnion ⟨hα_lt, fun hsupp_eq ↦ hxα1 ?_⟩ ⟨hxα, hxα1⟩
        change x ∈ Grassmannian.SubspaceBundle.support (OrdinalApprox.gfpApprox Φ ℱ (α + 1))
        rw [← hsupp_eq]; exact hxα
      · exact absurd hlim hα₀_not_lim
  · left; left; refine ⟨mem_univ x, ?_⟩; simpa only [S, OrdinalApprox.gfpApprox_zero] using hx0

omit [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle 𝕜 F E] in
/-- Continuity of the fiber projection on a trivial topological bundle. -/
theorem continuous_snd_trivial_totalSpace {X : Type*} [TopologicalSpace X]
    {G : Type*} [TopologicalSpace G] :
    Continuous (fun z : TotalSpace G (Bundle.Trivial X G) ↦ z.2) := by
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX; let eTriv := trivializationAt G (Bundle.Trivial X G) x₀
    exact continuous_snd.comp (continuous_iff_continuousAt.mpr fun z ↦
      eTriv.continuousOn.continuousAt (isOpen_univ.mem_nhds (mem_univ z)))
  · rw [not_nonempty_iff] at hX; rw [continuous_iff_continuousAt]; intro z; exact hX.elim z.proj

end SubspaceBundleCoreEngine

/-! ### 2. Grassmannian derived set, transfinite iteration, and back-to-the-roots lemma -/

section DerivedAndIteration

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]

/-- The **Grassmannian derived set** `ℱ' = ℱ ∩ Gr_q(T S_ℱ)` of a subset
`ℱ ⊆ Gr_q(TM)`. -/
def grassmannianDerived {q : ℕ}
    (ℱ : Set (Grassmannian.SubspaceBundle ℝ q E (TangentSpace I (M := M)))) :
    Set (Grassmannian.SubspaceBundle ℝ q E (TangentSpace I (M := M))) :=
  ℱ ∩ Grassmannian.inducedGrassmannian ℝ q E
    (Manifold.smoothZariskiTangentSubspace I (Grassmannian.SubspaceBundle.support ℱ))

/-- Defining formula for `grassmannianDerived`. -/
theorem grassmannianDerived_def {q : ℕ}
    (ℱ : Set (Grassmannian.SubspaceBundle ℝ q E (TangentSpace I (M := M)))) :
    grassmannianDerived I ℱ =
      ℱ ∩ Grassmannian.inducedGrassmannian ℝ q E
        (Manifold.smoothZariskiTangentSubspace I (Grassmannian.SubspaceBundle.support ℱ)) :=
  rfl

/-- Membership characterization for `grassmannianDerived`. -/
@[simp, grind =]
theorem mem_grassmannianDerived_iff {q : ℕ}
    (ℱ : Set (Grassmannian.SubspaceBundle ℝ q E (TangentSpace I (M := M))))
    (v : Grassmannian.SubspaceBundle ℝ q E (TangentSpace I (M := M))) :
    v ∈ grassmannianDerived I ℱ ↔
      v ∈ ℱ ∧ v.subspace ≤
        Manifold.smoothZariskiTangentSubspace I (Grassmannian.SubspaceBundle.support ℱ) v.proj :=
  Iff.rfl

/-- The Grassmannian derived set is contained in the original set. -/
theorem grassmannianDerived_subset {q : ℕ}
    (ℱ : Set (Grassmannian.SubspaceBundle ℝ q E (TangentSpace I (M := M)))) :
    grassmannianDerived I ℱ ⊆ ℱ :=
  inter_subset_left

/-- Monotonicity of `grassmannianDerived` with respect to subset inclusion. -/
theorem grassmannianDerived_mono {q : ℕ} :
    Monotone (grassmannianDerived (M := M) (q := q) I) := fun _ _ hℱ _ hv ↦
  ⟨hℱ hv.1, hv.2.trans (Manifold.smoothZariskiTangentSubspace_mono (image_mono hℱ) _)⟩

/-- Order endomorphism corresponding to `grassmannianDerived`. -/
def grassmannianDerivedHom (q : ℕ) :
    Set (Grassmannian.SubspaceBundle ℝ q E (TangentSpace I (M := M))) →o
      Set (Grassmannian.SubspaceBundle ℝ q E (TangentSpace I (M := M))) where
  toFun := grassmannianDerived I
  monotone' := grassmannianDerived_mono I

/-- If `S ⊆ M` is closed, the total space of `Manifold.smoothZariskiTangentSubspace I S` is
closed in `TangentBundle I M`. -/
theorem isClosed_totalSpace_smoothZariskiTangentSubspace [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] [T2Space M] {S : Set M} (hS : IsClosed S) :
    IsClosed {z : TangentBundle I M | z.2 ∈ Manifold.smoothZariskiTangentSubspace I S z.proj} := by
  have heq : {z : TangentBundle I M | z.2 ∈ Manifold.smoothZariskiTangentSubspace I S z.proj} =
      Manifold.smoothZariskiTangentSet I S ∪ {z : TangentBundle I M | z.2 = 0} := by
    ext z; simp only [Manifold.mem_smoothZariskiTangentSet_iff, mem_union, mem_ofPred_eq]
    by_cases hzS : z.proj ∈ S
    · exact ⟨fun hz ↦ Or.inl ⟨hzS, hz⟩,
        fun h ↦ h.elim (fun ⟨_, hz⟩ ↦ hz) (fun hz0 ↦ hz0 ▸ Submodule.zero_mem _)⟩
    · rw [Manifold.smoothZariskiTangentSubspace_eq_bot_of_isClosed_notMem hS hzS,
        Submodule.mem_bot]
      exact ⟨fun hz0 ↦ Or.inr hz0, fun h ↦ h.elim (fun ⟨hm, _⟩ ↦ absurd hm hzS) id⟩
  rw [heq]; exact (Manifold.isClosed_smoothZariskiTangentSet hS).union
    (isClosed_zeroSection_totalSpace (𝕜 := ℝ) (E := TangentSpace I (M := M)))

/-- If `ℱ` is closed in `Gr_q(TM)`, then its Grassmannian derived set `grassmannianDerived I ℱ` is
closed in `Gr_q(TM)`. -/
theorem isClosed_grassmannianDerived [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    {q : ℕ} {ℱ : Set (Grassmannian.SubspaceBundle ℝ q E (TangentSpace I (M := M)))}
    (hℱ : IsClosed ℱ) :
    IsClosed (grassmannianDerived I ℱ) :=
  hℱ.inter (isClosed_inducedGrassmannian_of_isClosed
    (isClosed_totalSpace_smoothZariskiTangentSubspace I (isClosed_support_of_isClosed hℱ)))

/-- The transfinite sequence `ℱ^α` of Grassmannian derived sets indexed by ordinals `α`, defined via
`OrdinalApprox.gfpApprox`. -/
def grassmannianDerivedIter {q : ℕ}
    (ℱ : Set (Grassmannian.SubspaceBundle ℝ q E (TangentSpace I (M := M)))) (α : Ordinal) :
    Set (Grassmannian.SubspaceBundle ℝ q E (TangentSpace I (M := M))) :=
  OrdinalApprox.gfpApprox (grassmannianDerivedHom I q) ℱ α

/-- At `α = 0`, `grassmannianDerivedIter I ℱ 0 = ℱ`. -/
@[simp]
theorem grassmannianDerivedIter_zero {q : ℕ}
    (ℱ : Set (Grassmannian.SubspaceBundle ℝ q E (TangentSpace I (M := M)))) :
    grassmannianDerivedIter I ℱ 0 = ℱ :=
  OrdinalApprox.gfpApprox_zero (grassmannianDerivedHom I q)

/-- At a successor ordinal `β + 1`, `grassmannianDerivedIter I ℱ (β + 1)` is the derived set of
`grassmannianDerivedIter I ℱ β`. -/
@[simp]
theorem grassmannianDerivedIter_succ {q : ℕ}
    (ℱ : Set (Grassmannian.SubspaceBundle ℝ q E (TangentSpace I (M := M)))) (β : Ordinal) :
    grassmannianDerivedIter I ℱ (β + 1) =
      grassmannianDerived I (grassmannianDerivedIter I ℱ β) :=
  OrdinalApprox.gfpApprox_add_one (grassmannianDerivedHom I q) (grassmannianDerived_subset I ℱ) β

/-- At a limit ordinal `α`, `grassmannianDerivedIter I ℱ α` is the intersection over all `β < α`. -/
theorem grassmannianDerivedIter_of_isSuccLimit {q : ℕ}
    (ℱ : Set (Grassmannian.SubspaceBundle ℝ q E (TangentSpace I (M := M)))) {α : Ordinal}
    (hα : Order.IsSuccLimit α) :
    grassmannianDerivedIter I ℱ α = ⋂ β < α, grassmannianDerivedIter I ℱ β :=
  gfpApprox_of_isSuccLimit_eq_iInter (grassmannianDerivedHom I q) ℱ hα

/-- The transfinite sequence `grassmannianDerivedIter I ℱ` is antitone in `α`. -/
theorem grassmannianDerivedIter_anti {q : ℕ}
    (ℱ : Set (Grassmannian.SubspaceBundle ℝ q E (TangentSpace I (M := M)))) :
    Antitone (grassmannianDerivedIter I ℱ) :=
  OrdinalApprox.gfpApprox_anti_right (grassmannianDerivedHom I q)

/-- Every iterate `grassmannianDerivedIter I ℱ α` is contained in `ℱ`. -/
theorem grassmannianDerivedIter_subset {q : ℕ}
    (ℱ : Set (Grassmannian.SubspaceBundle ℝ q E (TangentSpace I (M := M)))) (α : Ordinal) :
    grassmannianDerivedIter I ℱ α ⊆ ℱ :=
  OrdinalApprox.gfpApprox_le (grassmannianDerivedHom I q)

/-- Every iterate `grassmannianDerivedIter I ℱ α` of a closed subset `ℱ` is closed in `Gr_q(TM)`. -/
theorem isClosed_grassmannianDerivedIter [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    {q : ℕ} {ℱ : Set (Grassmannian.SubspaceBundle ℝ q E (TangentSpace I (M := M)))}
    (hℱ : IsClosed ℱ) (α : Ordinal) :
    IsClosed (grassmannianDerivedIter I ℱ α) :=
  gfpApprox_isClosed (grassmannianDerivedHom I q) (grassmannianDerived_subset I)
    (fun _ ↦ isClosed_grassmannianDerived I) hℱ α

/-- **Back-to-the-roots lemma, successor case (`lem_backtotheroots`)**:
`ℱ^(β + 1) = Gr_q(T S_{ℱ^β}) ∩ ℱ`. -/
theorem grassmannianDerivedIter_succ_eq_inter {q : ℕ}
    (ℱ : Set (Grassmannian.SubspaceBundle ℝ q E (TangentSpace I (M := M)))) (β : Ordinal) :
    grassmannianDerivedIter I ℱ (β + 1) =
      Grassmannian.inducedGrassmannian ℝ q E
        (Manifold.smoothZariskiTangentSubspace I
          (Grassmannian.SubspaceBundle.support (grassmannianDerivedIter I ℱ β))) ∩ ℱ :=
  gfpApprox_succ_eq_inter (grassmannianDerivedHom I q)
    (fun S ↦ Grassmannian.inducedGrassmannian ℝ q E (Manifold.smoothZariskiTangentSubspace I S))
    (fun _ _ hS _ hv _ hw ↦ Manifold.smoothZariskiTangentSubspace_mono hS _ (hv hw))
    (fun _ ↦ rfl) ℱ β

/-- **Back-to-the-roots lemma, limit case (`lem_backtotheroots`)**:
for a limit ordinal `α`, `ℱ^α = (⋂ β < α, Gr_q(T S_{ℱ^β})) ∩ ℱ`. -/
theorem grassmannianDerivedIter_limit_eq_iInter {q : ℕ}
    (ℱ : Set (Grassmannian.SubspaceBundle ℝ q E (TangentSpace I (M := M)))) {α : Ordinal}
    (hα : Order.IsSuccLimit α) :
    grassmannianDerivedIter I ℱ α =
      (⋂ β < α, Grassmannian.inducedGrassmannian ℝ q E
        (Manifold.smoothZariskiTangentSubspace I
          (Grassmannian.SubspaceBundle.support (grassmannianDerivedIter I ℱ β)))) ∩ ℱ :=
  gfpApprox_limit_eq_iInter (grassmannianDerivedHom I q)
    (fun S ↦ Grassmannian.inducedGrassmannian ℝ q E (Manifold.smoothZariskiTangentSubspace I S))
    (fun _ _ hS _ hv _ hw ↦ Manifold.smoothZariskiTangentSubspace_mono hS _ (hv hw))
    (fun _ ↦ rfl) ℱ hα

end DerivedAndIteration

/-! ### 3. Countable-ordinal stabilization, Grassmannian $q$-core, and $q = 1$ comparison -/

section CoreAndRankOne

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]

/-- Countable-ordinal stabilization: for any closed subset `ℱ` of `Gr_q(TM)` over a
second-countable smooth manifold `M`, there exists a countable ordinal `γ < Ordinal.omega 1`
such that `ℱ^(γ') = ℱ^γ` for all `γ' ≥ γ`. -/
theorem exists_countable_ordinal_stabilize_grassmannianDerivedIter [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M] {q : ℕ}
    {ℱ : Set (Grassmannian.SubspaceBundle ℝ q E (TangentSpace I (M := M)))}
    (hℱ : IsClosed ℱ) :
    ∃ γ < Ordinal.omega 1, ∀ γ' ≥ γ,
      grassmannianDerivedIter I ℱ γ' = grassmannianDerivedIter I ℱ γ :=
  Grassmannian.exists_countable_ordinal_stabilize_subspaceBundle
    (grassmannianDerivedHom I q) ℱ (grassmannianDerived_subset I ℱ)
    (isClosed_grassmannianDerivedIter I hℱ)

/-- The **Grassmannian $q$-core** `ℭ(ℱ) = ⋂ α, ℱ^α` of a subset `ℱ ⊆ Gr_q(TM)`, which coincides
with `ℱ^γ` at every stabilizing ordinal `γ`. -/
def grassmannianCore {q : ℕ}
    (ℱ : Set (Grassmannian.SubspaceBundle ℝ q E (TangentSpace I (M := M)))) :
    Set (Grassmannian.SubspaceBundle ℝ q E (TangentSpace I (M := M))) :=
  ⋂ α : Ordinal, grassmannianDerivedIter I ℱ α

/-- Defining formula for `grassmannianCore`. -/
theorem grassmannianCore_def {q : ℕ}
    (ℱ : Set (Grassmannian.SubspaceBundle ℝ q E (TangentSpace I (M := M)))) :
    grassmannianCore I ℱ = ⋂ α : Ordinal, grassmannianDerivedIter I ℱ α :=
  rfl

/-- Membership characterization for `grassmannianCore`. -/
@[simp, grind =]
theorem mem_grassmannianCore_iff {q : ℕ}
    (ℱ : Set (Grassmannian.SubspaceBundle ℝ q E (TangentSpace I (M := M))))
    (v : Grassmannian.SubspaceBundle ℝ q E (TangentSpace I (M := M))) :
    v ∈ grassmannianCore I ℱ ↔ ∀ α : Ordinal, v ∈ grassmannianDerivedIter I ℱ α :=
  mem_iInter

/-- If the transfinite derived sequence stabilizes at `γ`, then `grassmannianCore I ℱ = ℱ^γ`. -/
theorem grassmannianCore_eq_of_stabilize {q : ℕ}
    {ℱ : Set (Grassmannian.SubspaceBundle ℝ q E (TangentSpace I (M := M)))} {γ : Ordinal}
    (hstab : ∀ γ' ≥ γ, grassmannianDerivedIter I ℱ γ' = grassmannianDerivedIter I ℱ γ) :
    grassmannianCore I ℱ = grassmannianDerivedIter I ℱ γ := by
  apply Subset.antisymm (iInter_subset (fun α ↦ grassmannianDerivedIter I ℱ α) γ)
  intro v hv; rw [mem_iInter]; intro α
  rcases le_total α γ with hαγ | hγα
  · exact grassmannianDerivedIter_anti I ℱ hαγ hv
  · rwa [hstab α hγα]

/-- For a closed subset `ℱ`, `grassmannianCore I ℱ = ℱ^γ` for some countable ordinal
`γ < Ordinal.omega 1`. -/
theorem exists_countable_ordinal_grassmannianCore_eq [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M] {q : ℕ}
    {ℱ : Set (Grassmannian.SubspaceBundle ℝ q E (TangentSpace I (M := M)))}
    (hℱ : IsClosed ℱ) :
    ∃ γ < Ordinal.omega 1, grassmannianCore I ℱ = grassmannianDerivedIter I ℱ γ := by
  obtain ⟨γ, hγ, hstab⟩ := exists_countable_ordinal_stabilize_grassmannianDerivedIter I hℱ
  exact ⟨γ, hγ, grassmannianCore_eq_of_stabilize I hstab⟩

/-- For a closed subset `ℱ` over a second-countable manifold, `grassmannianCore I ℱ` equals the
iterate at the first uncountable ordinal `Ordinal.omega 1`. -/
theorem grassmannianCore_eq_omega_one [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M] {q : ℕ}
    {ℱ : Set (Grassmannian.SubspaceBundle ℝ q E (TangentSpace I (M := M)))}
    (hℱ : IsClosed ℱ) :
    grassmannianCore I ℱ = grassmannianDerivedIter I ℱ (Ordinal.omega 1) := by
  obtain ⟨γ, hγ, hstab⟩ := exists_countable_ordinal_stabilize_grassmannianDerivedIter I hℱ
  rw [grassmannianCore_eq_of_stabilize I hstab, hstab (Ordinal.omega 1) (le_of_lt hγ)]

/-- The Grassmannian $q$-core of a closed subset `ℱ` is fixed by the derived operator. -/
theorem grassmannianDerived_grassmannianCore [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M] {q : ℕ}
    {ℱ : Set (Grassmannian.SubspaceBundle ℝ q E (TangentSpace I (M := M)))}
    (hℱ : IsClosed ℱ) :
    grassmannianDerived I (grassmannianCore I ℱ) = grassmannianCore I ℱ := by
  obtain ⟨γ, _, hstab⟩ := exists_countable_ordinal_stabilize_grassmannianDerivedIter I hℱ
  rw [grassmannianCore_eq_of_stabilize I hstab, ← grassmannianDerivedIter_succ,
    hstab (γ + 1) (Order.le_succ γ)]

/-- The Grassmannian $q$-core of a closed subset `ℱ` is closed in `Gr_q(TM)`. -/
theorem isClosed_grassmannianCore [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    {q : ℕ} {ℱ : Set (Grassmannian.SubspaceBundle ℝ q E (TangentSpace I (M := M)))}
    (hℱ : IsClosed ℱ) :
    IsClosed (grassmannianCore I ℱ) :=
  isClosed_iInter fun α ↦ isClosed_grassmannianDerivedIter I hℱ α

/-- The **Grassmannian $q$-core of a distribution** `𝒟` on `TM`, defined as
`ℭ_q(𝒟) := ℭ(Gr_q(𝒟))`. -/
def grassmannianQCore {q : ℕ} (𝒟 : ∀ x : M, Submodule ℝ (TangentSpace I x)) :
    Set (Grassmannian.SubspaceBundle ℝ q E (TangentSpace I (M := M))) :=
  grassmannianCore I (Grassmannian.inducedGrassmannian ℝ q E 𝒟)

/-- Defining formula for `grassmannianQCore`. -/
theorem grassmannianQCore_def {q : ℕ} (𝒟 : ∀ x : M, Submodule ℝ (TangentSpace I x)) :
    grassmannianQCore (q := q) I 𝒟 =
      grassmannianCore I (Grassmannian.inducedGrassmannian ℝ q E 𝒟) :=
  rfl

/-- Membership characterization for `grassmannianQCore`. -/
@[simp, grind =]
theorem mem_grassmannianQCore_iff {q : ℕ} (𝒟 : ∀ x : M, Submodule ℝ (TangentSpace I x))
    (v : Grassmannian.SubspaceBundle ℝ q E (TangentSpace I (M := M))) :
    v ∈ grassmannianQCore (q := q) I 𝒟 ↔
      ∀ α : Ordinal,
        v ∈ grassmannianDerivedIter I (Grassmannian.inducedGrassmannian ℝ q E 𝒟) α :=
  mem_grassmannianCore_iff I (Grassmannian.inducedGrassmannian ℝ q E 𝒟) v

/-! #### Remark 2.6: Comparison with the $q = 1$ core of a tangent distribution -/

/-- The support `{y : M | 𝒟 y ≠ ⊥}` of a distribution of tangent subspaces. -/
def distributionSupport (𝒟 : ∀ x : M, Submodule ℝ (TangentSpace I x)) : Set M :=
  {y : M | 𝒟 y ≠ ⊥}

/-- The derived distribution `𝒟' x = 𝒟 x ⊓ T_x(supp 𝒟)` of a tangent distribution `𝒟`. -/
def distributionDerived (𝒟 : ∀ x : M, Submodule ℝ (TangentSpace I x)) (x : M) :
    Submodule ℝ (TangentSpace I x) :=
  𝒟 x ⊓ Manifold.smoothZariskiTangentSubspace I (distributionSupport I 𝒟) x

/-- Defining formula for `distributionDerived`. -/
theorem distributionDerived_def (𝒟 : ∀ x : M, Submodule ℝ (TangentSpace I x)) (x : M) :
    distributionDerived I 𝒟 x =
      𝒟 x ⊓ Manifold.smoothZariskiTangentSubspace I (distributionSupport I 𝒟) x :=
  rfl

/-- Order endomorphism corresponding to `distributionDerived`. -/
def distributionDerivedHom :
    (∀ x : M, Submodule ℝ (TangentSpace I x)) →o
      (∀ x : M, Submodule ℝ (TangentSpace I x)) where
  toFun := distributionDerived I
  monotone' 𝒟₁ 𝒟₂ h𝒟 x :=
    inf_le_inf (h𝒟 x)
      (Manifold.smoothZariskiTangentSubspace_mono (I := I)
        (S₁ := distributionSupport I 𝒟₁) (S₂ := distributionSupport I 𝒟₂)
        (fun y (hy : 𝒟₁ y ≠ ⊥) (hbot : 𝒟₂ y = ⊥) ↦
          hy (le_bot_iff.mp ((h𝒟 y).trans_eq hbot))) x)

/-- Transfinite derived sequence `𝒟^α` of a tangent distribution. -/
def distributionDerivedIter (𝒟 : ∀ x : M, Submodule ℝ (TangentSpace I x)) (α : Ordinal) :
    ∀ x : M, Submodule ℝ (TangentSpace I x) :=
  OrdinalApprox.gfpApprox (distributionDerivedHom (M := M) I) 𝒟 α

/-- The core `ℭ(𝒟) = ⨅ α, 𝒟^α` of a tangent distribution `𝒟`. -/
def distributionCore (𝒟 : ∀ x : M, Submodule ℝ (TangentSpace I x)) :
    ∀ x : M, Submodule ℝ (TangentSpace I x) :=
  ⨅ α : Ordinal, distributionDerivedIter I 𝒟 α

/-- The support of a tangent distribution coincides with the support of its induced
`1`-Grassmannian distribution. -/
theorem distributionSupport_eq_support_inducedGrassmannian_one [FiniteDimensional ℝ E]
    [IsManifold I 1 M] (𝒟 : ∀ x : M, Submodule ℝ (TangentSpace I x)) :
    distributionSupport I 𝒟 =
      Grassmannian.SubspaceBundle.support
        (E := TangentSpace I (M := M)) (Grassmannian.inducedGrassmannian ℝ 1 E 𝒟) := by
  ext x; rw [distributionSupport, mem_ofPred_eq,
    Grassmannian.mem_support_inducedGrassmannian_iff (E := TangentSpace I (M := M)),
    Nat.one_le_iff_ne_zero, ne_eq, not_iff_not, Submodule.finrank_eq_zero]

/-- **Remark 2.6 (single step)**: `Gr_1(𝒟') = (Gr_1(𝒟))'`. -/
theorem inducedGrassmannian_one_distributionDerived [FiniteDimensional ℝ E]
    [IsManifold I 1 M] (𝒟 : ∀ x : M, Submodule ℝ (TangentSpace I x)) :
    Grassmannian.inducedGrassmannian ℝ 1 E (distributionDerived I 𝒟) =
      grassmannianDerived I
        (Grassmannian.inducedGrassmannian ℝ 1 E (E := TangentSpace I (M := M)) 𝒟) := by
  ext p; simp only [Grassmannian.mem_inducedGrassmannian_iff, distributionDerived_def, le_inf_iff,
    mem_grassmannianDerived_iff, distributionSupport_eq_support_inducedGrassmannian_one]

/-- **Remark 2.6 (transfinite induction)**: `Gr_1(𝒟^α) = (Gr_1(𝒟))^α` for every ordinal `α`. -/
theorem inducedGrassmannian_one_distributionDerivedIter [FiniteDimensional ℝ E]
    [IsManifold I 1 M] (𝒟 : ∀ x : M, Submodule ℝ (TangentSpace I x)) (α : Ordinal) :
    Grassmannian.inducedGrassmannian ℝ 1 E (distributionDerivedIter I 𝒟 α) =
      grassmannianDerivedIter I
        (Grassmannian.inducedGrassmannian ℝ 1 E (E := TangentSpace I (M := M)) 𝒟) α := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨β, rfl⟩ | hlim
    · simp only [distributionDerivedIter, OrdinalApprox.gfpApprox_zero,
        grassmannianDerivedIter_zero]
    · rw [Order.succ_eq_add_one] at *
      have hstep : distributionDerivedIter I 𝒟 (β + 1) =
          distributionDerived I (distributionDerivedIter I 𝒟 β) :=
        OrdinalApprox.gfpApprox_add_one (distributionDerivedHom (M := M) I)
          (fun _ ↦ inf_le_left) β
      rw [hstep, grassmannianDerivedIter_succ, inducedGrassmannian_one_distributionDerived,
        ih β (Order.lt_succ β)]
    · have hlim_d : distributionDerivedIter I 𝒟 α =
          ⨅ β : Set.Iio α, distributionDerivedIter I 𝒟 β :=
        OrdinalApprox.gfpApprox_of_isSuccLimit (distributionDerivedHom (M := M) I) (x := 𝒟) hlim
      rw [hlim_d, grassmannianDerivedIter_of_isSuccLimit I _ hlim]; ext p
      simp only [Grassmannian.mem_inducedGrassmannian_iff, iInf_apply, le_iInf_iff, mem_iInter]
      refine ⟨fun h β hβ ↦ ?_, fun h ⟨β, hβ⟩ ↦ ?_⟩
      · have hp := ih β hβ; rw [← hp, Grassmannian.mem_inducedGrassmannian_iff]; exact h ⟨β, hβ⟩
      · have hp : p ∈ Grassmannian.inducedGrassmannian ℝ 1 E (distributionDerivedIter I 𝒟 β) := by
          rw [ih β hβ]; exact h β hβ
        exact hp

/-- **Remark 2.6 (Grassmannian $1$-core)**: `ℭ_1(𝒟) = Gr_1(ℭ(𝒟))`. -/
theorem grassmannianQCore_one_eq_inducedGrassmannian [FiniteDimensional ℝ E]
    [IsManifold I 1 M] (𝒟 : ∀ x : M, Submodule ℝ (TangentSpace I x)) :
    grassmannianQCore (q := 1) I 𝒟 =
      Grassmannian.inducedGrassmannian ℝ 1 E (distributionCore I 𝒟) := by
  ext p; simp only [mem_grassmannianQCore_iff, Grassmannian.mem_inducedGrassmannian_iff,
    distributionCore, iInf_apply, le_iInf_iff]
  refine ⟨fun h α ↦ ?_, fun h α ↦ ?_⟩
  · have hp : p ∈ Grassmannian.inducedGrassmannian ℝ 1 E (distributionDerivedIter I 𝒟 α) := by
      rw [inducedGrassmannian_one_distributionDerivedIter]; exact h α
    exact hp
  · rw [← inducedGrassmannian_one_distributionDerivedIter]; exact h α

/-- **Remark 2.6 (equality of supports)**: the support of the Grassmannian $1$-core coincides
with the support of the distribution core `ℭ(𝒟)`. -/
theorem support_grassmannianQCore_one_eq_distributionSupport [FiniteDimensional ℝ E]
    [IsManifold I 1 M] (𝒟 : ∀ x : M, Submodule ℝ (TangentSpace I x)) :
    Grassmannian.SubspaceBundle.support (grassmannianQCore (q := 1) I 𝒟) =
      distributionSupport I (distributionCore I 𝒟) := by
  rw [grassmannianQCore_one_eq_inducedGrassmannian,
    distributionSupport_eq_support_inducedGrassmannian_one]

end CoreAndRankOne

/-! ### 4. Transfinite decomposition and local submanifold bounds (`pro_holdimlessq`) -/

section StratificationAndSubmanifolds

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]

/-- The `α`-th support stratum `S_α = S_{(Gr_q(𝒟))^α}` of a distribution `𝒟`. -/
def supportLevel {q : ℕ} (𝒟 : ∀ x : M, Submodule ℝ (TangentSpace I x)) (α : Ordinal) : Set M :=
  Grassmannian.SubspaceBundle.support
    (grassmannianDerivedIter I (Grassmannian.inducedGrassmannian ℝ q E 𝒟) α)

/-- Defining formula for `supportLevel`. -/
theorem supportLevel_def {q : ℕ} (𝒟 : ∀ x : M, Submodule ℝ (TangentSpace I x)) (α : Ordinal) :
    supportLevel (q := q) I 𝒟 α =
      Grassmannian.SubspaceBundle.support
        (grassmannianDerivedIter I (Grassmannian.inducedGrassmannian ℝ q E 𝒟) α) :=
  rfl

/-- The support levels `S_α` form an antitone chain of subsets of `M`. -/
theorem supportLevel_anti {q : ℕ} (𝒟 : ∀ x : M, Submodule ℝ (TangentSpace I x)) :
    Antitone (supportLevel (q := q) I 𝒟) :=
  fun _ _ h ↦ image_mono (grassmannianDerivedIter_anti I _ h)

/-- For a closed distribution `𝒟`, every support level `S_α` is closed in `M`. -/
theorem isClosed_supportLevel [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    {q : ℕ} {𝒟 : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (h𝒟 : IsClosed {z : TangentBundle I M | z.2 ∈ 𝒟 z.proj}) (α : Ordinal) :
    IsClosed (supportLevel (q := q) I 𝒟 α) :=
  isClosed_support_of_isClosed
    (isClosed_grassmannianDerivedIter I (isClosed_inducedGrassmannian_of_isClosed h𝒟) α)

/-- Each difference stratum `S_α \ S_{α+1}` is locally closed in `M`. -/
theorem isLocallyClosed_supportLevel_diff [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    {q : ℕ} {𝒟 : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (h𝒟 : IsClosed {z : TangentBundle I M | z.2 ∈ 𝒟 z.proj}) (α : Ordinal) :
    IsLocallyClosed (supportLevel (q := q) I 𝒟 α \ supportLevel (q := q) I 𝒟 (α + 1)) :=
  ⟨(supportLevel (q := q) I 𝒟 (α + 1))ᶜ, supportLevel (q := q) I 𝒟 α,
    (isClosed_supportLevel I h𝒟 (α + 1)).isOpen_compl, isClosed_supportLevel I h𝒟 α,
    sdiff_eq_compl_inter⟩

/-- The set `A` of countable ordinals `α < Ordinal.omega 1` where `S_α ≠ S_{α+1}`. -/
def diffOrdinals {q : ℕ} (𝒟 : ∀ x : M, Submodule ℝ (TangentSpace I x)) : Set Ordinal :=
  {α < Ordinal.omega 1 | supportLevel (q := q) I 𝒟 α ≠ supportLevel (q := q) I 𝒟 (α + 1)}

/-- The set `diffOrdinals I 𝒟` of strictly decreasing countable ordinal indices is countable. -/
theorem countable_diffOrdinals [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    [SecondCountableTopology M] {q : ℕ} {𝒟 : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (h𝒟 : IsClosed {z : TangentBundle I M | z.2 ∈ 𝒟 z.proj}) :
    (diffOrdinals (q := q) I 𝒟).Countable :=
  countable_gfpApprox_supportDiff (grassmannianDerivedHom I q)
    (grassmannianDerived_subset I) (fun _ ↦ isClosed_grassmannianDerived I)
    (isClosed_inducedGrassmannian_of_isClosed h𝒟)

/-- **Transfinite stratification (`\eqref{eq_decomp}`)**:
`M = (M \ S_0) ∪ (⋃ α ∈ A, S_α \ S_{α+1}) ∪ S_{ℭ_q(𝒟)}`. -/
theorem univ_eq_union_supportDiff_union_support_grassmannianQCore [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
    {q : ℕ} {𝒟 : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (h𝒟 : IsClosed {z : TangentBundle I M | z.2 ∈ 𝒟 z.proj}) :
    (Set.univ : Set M) =
      (Set.univ \ supportLevel (q := q) I 𝒟 0) ∪
        (⋃ α ∈ diffOrdinals (q := q) I 𝒟,
          supportLevel (q := q) I 𝒟 α \ supportLevel (q := q) I 𝒟 (α + 1)) ∪
        Grassmannian.SubspaceBundle.support (grassmannianQCore (q := q) I 𝒟) := by
  simpa only [supportLevel_def, diffOrdinals, grassmannianQCore_def, grassmannianCore_def,
    grassmannianDerivedIter, OrdinalApprox.gfpApprox_zero] using
    univ_eq_union_gfpApprox_supportDiff_union_support_core (grassmannianDerivedHom I q)
      (grassmannianDerived_subset I) (fun _ ↦ isClosed_grassmannianDerived I)
      (isClosed_inducedGrassmannian_of_isClosed h𝒟)

private theorem submanifoldTangentSubspace_le_ker_mfderiv_of_vanish
    [I.Boundaryless] {r : ℕ∞ω} (hr : 1 ≤ r)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F U : Set M} {g : M → G} (hU : IsOpen U) (hg : ContMDiffOn I 𝓘(ℝ, G) r g U)
    (hgF : ∀ z ∈ F, g z = 0) {y : M} (hyU : y ∈ U) :
    Manifold.submanifoldTangentSubspace I F y ≤
      LinearMap.ker (mfderiv I 𝓘(ℝ, G) g y).toLinearMap := by
  rw [Manifold.submanifoldTangentSubspace_def]
  refine Submodule.span_le.2 fun v hv ↦ ?_
  change mfderiv I 𝓘(ℝ, G) g y v = 0
  let φ : E → G := g ∘ (extChartAt I y).symm
  let p : E := extChartAt I y y
  have hmd : MDifferentiableAt I 𝓘(ℝ, G) g y :=
    (hg.contMDiffAt (hU.mem_nhds hyU)).mdifferentiableAt (ENat.one_le_iff_ne_zero_withTop.mp hr)
  have hφ_diff : DifferentiableAt ℝ φ p := by
    have h1 := hmd.differentiableWithinAt_writtenInExtChartAt
    rw [I.range_eq_univ, differentiableWithinAt_univ] at h1; exact h1
  have hmf_eq : mfderiv I 𝓘(ℝ, G) g y v = fderiv ℝ φ p v := by
    rw [hmd.mfderiv, I.range_eq_univ, fderivWithin_univ]; rfl
  rw [hmf_eq]; change (fderiv ℝ φ p v : G) = (0 : G)
  obtain ⟨α, l, hl, c, w, hw0, hmem, hcw⟩ := exists_fun_of_mem_tangentConeAt hv
  have hpw : Tendsto (fun n ↦ p + w n) l (𝓝 p) := by
    simpa only [add_zero] using tendsto_const_nhds.add hw0
  have hφ_zero : ∀ z ∈ extChartAt I y '' (F ∩ (extChartAt I y).source), φ z = 0 := by
    rintro z ⟨x', ⟨hx'F, hx'src⟩, rfl⟩
    simp only [φ, Function.comp_apply, (extChartAt I y).left_inv hx'src]; exact hgF x' hx'F
  have hφp : φ p = 0 := tendsto_nhds_unique (hφ_diff.continuousAt.tendsto.comp hpw)
    (tendsto_const_nhds.congr' (hmem.mono fun n hn ↦ (hφ_zero _ hn).symm))
  rw [← norm_eq_zero]; refine le_antisymm ?_ (norm_nonneg _)
  refine le_of_forall_pos_le_add (α := ℝ) fun ε hε ↦ ?_
  rw [zero_add]
  let δ : ℝ := ε / (‖v‖ + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have ho_n : ∀ᶠ n in l, ‖φ (p + w n) - φ p - fderiv ℝ φ p (w n)‖ ≤ δ * ‖w n‖ := by
    filter_upwards [hpw.eventually (hφ_diff.hasFDerivAt.isLittleO.def hδ)] with n hn
    have hsub : p + w n - p = w n := by abel
    rwa [hsub] at hn
  have hbound : ∀ᶠ n in l, ‖fderiv ℝ φ p (c n • w n)‖ ≤ δ * ‖c n • w n‖ := by
    filter_upwards [hmem, ho_n] with n hwn hle
    rw [hφ_zero _ hwn, hφp, sub_zero, zero_sub, norm_neg] at hle
    calc ‖fderiv ℝ φ p (c n • w n)‖ = ‖c n‖ * ‖fderiv ℝ φ p (w n)‖ := by
          rw [map_smul, norm_smul, Real.norm_eq_abs]
      _ ≤ ‖c n‖ * (δ * ‖w n‖) := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      _ = δ * ‖c n • w n‖ := by rw [norm_smul, Real.norm_eq_abs]; ring
  calc ‖fderiv ℝ φ p v‖ ≤ δ * ‖v‖ := le_of_tendsto_of_tendsto
        (((fderiv ℝ φ p).continuous.norm).continuousAt.tendsto.comp hcw)
        (tendsto_const_nhds.mul (continuous_norm.continuousAt.tendsto.comp hcw)) hbound
    _ ≤ δ * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
    _ = ε := div_mul_cancel₀ ε (by positivity)

/-- **Proposition `pro_holdimlessq` (`α = -1` stratum)**: for every `x ∈ M \ S_0`, there exist an
open neighborhood `U` of `x` and a full-dimensional embedded submanifold `F ⊆ U` (`F = U`) such
that `dim_ℝ (𝒟_y ∩ T_y F) < q` for all `y ∈ U`. -/
theorem exists_local_submanifold_finrank_inter_lt_zero [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold I ∞ M] {q : ℕ} {𝒟 : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (h𝒟 : IsClosed {z : TangentBundle I M | z.2 ∈ 𝒟 z.proj}) {x : M}
    (hx : x ∈ Set.univ \ supportLevel (q := q) I 𝒟 0) :
    ∃ (U F : Set M),
      IsOpen U ∧ x ∈ U ∧ F ⊆ U ∧
      Manifold.IsEmbeddedSubmanifold I ∞ (Module.finrank ℝ E) F ∧
      U ⊆ F ∧
      ∀ y ∈ U, Module.finrank ℝ ↥(𝒟 y ⊓ Manifold.submanifoldTangentSubspace I F y) < q := by
  have hx0 : x ∉ Grassmannian.SubspaceBundle.support
      (E := TangentSpace I (M := M)) (Grassmannian.inducedGrassmannian ℝ q E 𝒟) := by
    simpa only [supportLevel_def, grassmannianDerivedIter_zero] using hx.2
  obtain ⟨U₀, hU₀_nhds, hlt⟩ := (notMem_support_inducedGrassmannian_tangent_iff h𝒟 x).mp hx0
  obtain ⟨U, hUU₀, hU_open, hxU⟩ := mem_nhds_iff.mp hU₀_nhds
  exact ⟨U, U, hU_open, hxU, Subset.rfl, Manifold.isEmbeddedSubmanifold_isOpen hU_open,
    Subset.rfl, fun y hyU ↦ (Submodule.finrank_mono
      (inf_le_left : 𝒟 y ⊓ Manifold.submanifoldTangentSubspace I U y ≤ 𝒟 y)).trans_lt
        (hlt y (hUU₀ hyU))⟩

/-- **Proposition `pro_holdimlessq` (`α ∈ A` strata)**: for every `α ∈ diffOrdinals I 𝒟` and
`x ∈ S_α \ S_{α+1}`, there exist an open neighborhood `U` of `x` and a `C^∞` embedded submanifold
`F ⊆ U` such that `S_α ∩ U ⊆ F` and `dim_ℝ (𝒟_y ∩ T_y F) < q` for all `y ∈ U`. -/
theorem exists_local_submanifold_finrank_inter_lt [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold I ∞ M] {q : ℕ} {𝒟 : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (h𝒟 : IsClosed {z : TangentBundle I M | z.2 ∈ 𝒟 z.proj}) {α : Ordinal} {x : M}
    (hx : x ∈ supportLevel (q := q) I 𝒟 α \ supportLevel (q := q) I 𝒟 (α + 1)) :
    ∃ (d : ℕ) (U F : Set M),
      IsOpen U ∧ x ∈ U ∧ F ⊆ U ∧
      Manifold.IsEmbeddedSubmanifold I ∞ d F ∧
      supportLevel (q := q) I 𝒟 α ∩ U ⊆ F ∧
      ∀ y ∈ U, Module.finrank ℝ ↥(𝒟 y ⊓ Manifold.submanifoldTangentSubspace I F y) < q := by
  set Sα := supportLevel (q := q) I 𝒟 α
  have hxSα : x ∈ Sα := hx.1
  have hfin_x : Module.finrank ℝ ↥(𝒟 x ⊓ Manifold.smoothZariskiTangentSubspace I Sα x) < q := by
    rw [← not_le, ← Grassmannian.exists_mem_inducedGrassmannian_proj_eq_iff
      (F := E) (E := TangentSpace I (M := M))
      (fun y : M ↦ 𝒟 y ⊓ Manifold.smoothZariskiTangentSubspace I Sα y) x]
    rintro ⟨p, hp, hpx⟩; apply hx.2
    rw [supportLevel_def, grassmannianDerivedIter_succ_eq_inter]
    exact ⟨p, ⟨fun _ hv ↦ (hp hv).2, fun _ hv ↦ (hp hv).1⟩, hpx⟩
  set d := Module.finrank ℝ (Manifold.smoothZariskiTangentSubspace I Sα x)
  obtain ⟨U₀, F₀, hU₀_open, hxU₀, _, hF₀_emb, hS_sub, hF₀_tan⟩ :=
    Manifold.exists_isEmbeddedSubmanifold_superset_tangent_eq (I := I) hxSα
  set r := Module.finrank ℝ E - d
  obtain ⟨W, g, hW_open, hxW, hg_smooth, hFW, _, hker_x⟩ :=
    hF₀_emb.exists_local_submersion (by simp : (1 : ℕ∞ω) ≤ ∞) (hS_sub ⟨hxSα, hxU₀⟩)
  set e := trivializationAt E (TangentSpace I) x
  let B₀ : Set M := U₀ ∩ W ∩ e.baseSet
  have hB₀_open : IsOpen B₀ := (hU₀_open.inter hW_open).inter e.open_baseSet
  have hxB₀ : x ∈ B₀ := ⟨⟨hxU₀, hxW⟩, FiberBundle.mem_baseSet_trivializationAt' x⟩
  let 𝒢 : ∀ y : B₀, Submodule ℝ E := fun y ↦
    (𝒟 y.1 ⊓ LinearMap.ker (mfderiv I 𝓘(ℝ, Fin r → ℝ) g y.1).toLinearMap).comap
      (e.linearEquivAt ℝ y.1 y.2.2).symm.toLinearMap
  have h𝒢_closed : IsClosed {z : TotalSpace E (Bundle.Trivial B₀ E) | z.2 ∈ 𝒢 z.proj} := by
    have hsnd_cont : Continuous (fun z : TotalSpace E (Bundle.Trivial B₀ E) ↦ z.2) :=
      continuous_snd_trivial_totalSpace
    have hproj_cont : Continuous (fun z : TotalSpace E (Bundle.Trivial B₀ E) ↦ z.proj.1) :=
      continuous_subtype_val.comp (FiberBundle.continuous_proj E (Bundle.Trivial B₀ E))
    have hmap_cont : Continuous fun z : TotalSpace E (Bundle.Trivial B₀ E) ↦
        TotalSpace.mk' E z.proj.1 (e.symm z.proj.1 z.2) :=
      e.continuousOn_symm.comp_continuous (hproj_cont.prodMk hsnd_cont)
        fun z ↦ ⟨z.proj.2.2, mem_univ _⟩
    let φ : E → (Fin r → ℝ) := g ∘ (extChartAt I x).symm
    let U_chart : Set E := extChartAt I x '' (W ∩ (extChartAt I x).source)
    have hU_chart_open : IsOpen U_chart := by
      have himg : U_chart =
          (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (W ∩ (extChartAt I x).source) := by
        ext u; simp only [U_chart, mem_image, mem_inter_iff, mem_preimage]
        exact ⟨by rintro ⟨w, ⟨hwW, hwsrc⟩, rfl⟩; exact ⟨(extChartAt I x).map_source hwsrc,
            by rwa [(extChartAt I x).left_inv hwsrc], by rwa [(extChartAt I x).left_inv hwsrc]⟩,
          by rintro ⟨hutgt, hwW, _⟩; exact ⟨(extChartAt I x).symm u,
            ⟨hwW, (extChartAt I x).map_target hutgt⟩, (extChartAt I x).right_inv hutgt⟩⟩
      rw [himg]; exact (continuousOn_extChartAt_symm x).isOpen_inter_preimage
        (isOpen_extChartAt_target x) (hW_open.inter (isOpen_extChartAt_source x))
    have hne_top : (∞ : ℕ∞ω) ≠ 0 := WithTop.coe_ne_zero.mpr ENat.top_ne_zero
    have hφ_cd : ContDiffOn ℝ ∞ φ U_chart :=
      contMDiffOn_iff_contDiffOn.mp (hg_smooth.comp
        ((contMDiffOn_extChartAt_symm (I := I) (x := x)).mono
          (by rintro _ ⟨_, ⟨_, hs⟩, rfl⟩; exact (extChartAt I x).map_source hs))
        (by rintro _ ⟨_, hw, rfl⟩; rw [mem_preimage, (extChartAt I x).left_inv hw.2]; exact hw.1))
    have hdg_eq : ∀ z : TotalSpace E (Bundle.Trivial B₀ E),
        mfderiv I 𝓘(ℝ, Fin r → ℝ) g z.proj.1 ((e.linearEquivAt ℝ z.proj.1 z.proj.2.2).symm z.2) =
          fderiv ℝ φ (extChartAt I x z.proj.1) z.2 := by
      intro z; set y := z.proj.1
      have hy_chart : y ∈ (chartAt H x).source := z.proj.2.2
      have hy_ext : y ∈ (extChartAt I x).source := by rwa [extChartAt_source]
      have hlin_symm : (e.linearEquivAt ℝ y hy_chart).symm z.2 =
          tangentCoordChange I x y y z.2 := by
        rw [e.linearEquivAt_symm_apply y hy_chart z.2, ← e.symmL_apply (R := ℝ) hy_chart z.2]
        exact DFunLike.congr_fun
          (TangentBundle.symmL_trivializationAt_eq_core (I := I) hy_chart) z.2
      have hmd_ext := (contMDiffAt_extChartAt' (I := I) (x := x) hy_chart).mdifferentiableAt hne_top
      have hφ_at : DifferentiableAt ℝ φ (extChartAt I x y) :=
        (hφ_cd.differentiableOn (by simp)).differentiableAt
          (hU_chart_open.mem_nhds ⟨y, ⟨z.proj.2.1.2, hy_ext⟩, rfl⟩)
      have hgerm : φ ∘ extChartAt I x =ᶠ[𝓝 y] g := by
        filter_upwards [(isOpen_extChartAt_source x).mem_nhds hy_ext] with w hw
        simp only [φ, Function.comp_apply, (extChartAt I x).left_inv hw]
      have hmf_g : mfderiv I 𝓘(ℝ, Fin r → ℝ) g y =
          (fderiv ℝ φ (extChartAt I x y)).comp (mfderiv I 𝓘(ℝ, E) (extChartAt I x) y) :=
        (((hφ_at.hasFDerivAt.hasMFDerivAt).comp y
          hmd_ext.hasMFDerivAt).congr_of_eventuallyEq hgerm.symm).mfderiv
      have hmd_symm : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x y) :=
        ((contMDiffOn_extChartAt_symm (I := I) (x := x)).contMDiffAt
          ((isOpen_extChartAt_target x).mem_nhds
            ((extChartAt I x).map_source hy_ext))).mdifferentiableAt hne_top
      have htc : tangentCoordChange I x y y z.2 =
          mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x y) z.2 := by
        rw [tangentCoordChange_def, hmd_symm.mfderiv, 𝓘(ℝ, E).range_eq_univ,
          I.range_eq_univ, fderivWithin_univ, fderivWithin_univ]
        simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
          PartialEquiv.refl_symm, Function.comp_id, (extChartAt I x).left_inv hy_ext]
        rfl
      have hleft_germ : extChartAt I x ∘ (extChartAt I x).symm =ᶠ[𝓝 (extChartAt I x y)] id := by
        filter_upwards [(isOpen_extChartAt_target x).mem_nhds ((extChartAt I x).map_source hy_ext)]
          with u hu; exact (extChartAt I x).right_inv hu
      have hmd_ext_symm : HasMFDerivAt I 𝓘(ℝ, E) (extChartAt I x)
          ((extChartAt I x).symm (extChartAt I x y)) (mfderiv I 𝓘(ℝ, E) (extChartAt I x) y) := by
        rw [(extChartAt I x).left_inv hy_ext]; exact hmd_ext.hasMFDerivAt
      have hcomp2 := hmd_ext_symm.comp (extChartAt I x y) hmd_symm.hasMFDerivAt
      have hid : (mfderiv I 𝓘(ℝ, E) (extChartAt I x) y).comp
          (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x y)) =
          ContinuousLinearMap.id ℝ E := by
        have h1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt I x ∘ (extChartAt I x).symm)
            (extChartAt I x y) = ContinuousLinearMap.id ℝ E :=
          hleft_germ.mfderiv_eq.trans (by rw [mfderiv_id]; rfl)
        rwa [hcomp2.mfderiv] at h1
      have h1 : mfderiv I 𝓘(ℝ, Fin r → ℝ) g z.proj.1
          ((e.linearEquivAt ℝ z.proj.1 z.proj.2.2).symm z.2) =
          fderiv ℝ φ (extChartAt I x y)
            (mfderiv I 𝓘(ℝ, E) (extChartAt I x) y
              ((e.linearEquivAt ℝ y hy_chart).symm z.2)) := by
        rw [hmf_g]; rfl
      rw [h1, hlin_symm, htc]
      exact DFunLike.congr_arg (fderiv ℝ φ (extChartAt I x y)) (DFunLike.congr_fun hid z.2)
    have hext_cont : Continuous fun z : TotalSpace E (Bundle.Trivial B₀ E) ↦
        extChartAt I x z.proj.1 := by
      rw [continuous_iff_continuousAt]; intro z₀
      exact ((continuousOn_extChartAt x).continuousAt ((isOpen_extChartAt_source x).mem_nhds
        (by rw [extChartAt_source]; exact z₀.proj.2.2))).comp (hproj_cont.continuousAt (x := z₀))
    have hdg_cont : Continuous fun z : TotalSpace E (Bundle.Trivial B₀ E) ↦
        mfderiv I 𝓘(ℝ, Fin r → ℝ) g z.proj.1 ((e.linearEquivAt ℝ z.proj.1 z.proj.2.2).symm z.2) :=
      (((hφ_cd.continuousOn_fderiv_of_isOpen hU_chart_open (by simp)).comp_continuous hext_cont
        fun z ↦ ⟨z.proj.1, ⟨z.proj.2.1.2, by rw [extChartAt_source]; exact z.proj.2.2⟩,
          rfl⟩).clm_apply hsnd_cont).congr fun z ↦ (hdg_eq z).symm
    have heq : {z : TotalSpace E (Bundle.Trivial B₀ E) | z.2 ∈ 𝒢 z.proj} =
        ((fun z : TotalSpace E (Bundle.Trivial B₀ E) ↦
          TotalSpace.mk' E z.proj.1 (e.symm z.proj.1 z.2)) ⁻¹'
          {p : TangentBundle I M | p.2 ∈ 𝒟 p.proj}) ∩
        ((fun z : TotalSpace E (Bundle.Trivial B₀ E) ↦
          mfderiv I 𝓘(ℝ, Fin r → ℝ) g z.proj.1
            ((e.linearEquivAt ℝ z.proj.1 z.proj.2.2).symm z.2)) ⁻¹'
          ({0} : Set (Fin r → ℝ))) := by
      ext z; simp only [𝒢, mem_ofPred_eq, Submodule.mem_comap, LinearEquiv.coe_coe,
        Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, mem_inter_iff,
        mem_preimage, e.linearEquivAt_symm_apply z.proj.1 z.proj.2.2]; rfl
    rw [heq]; exact (h𝒟.preimage hmap_cont).inter (isClosed_singleton.preimage hdg_cont)
  have h𝒢_finrank : ∀ y : B₀, Module.finrank ℝ (𝒢 y) =
      Module.finrank ℝ
        ↥(𝒟 y.1 ⊓ LinearMap.ker (mfderiv I 𝓘(ℝ, Fin r → ℝ) g y.1).toLinearMap) :=
    fun y ↦ ((e.linearEquivAt ℝ y.1 y.2.2).symm.ofSubmodule' _).finrank_eq
  let V_open : Set B₀ := {y : B₀ | Module.finrank ℝ (𝒢 y) < q}
  have hx_mem_V : (⟨x, hxB₀⟩ : B₀) ∈ V_open := by
    change Module.finrank ℝ (𝒢 ⟨x, hxB₀⟩) < q; rw [h𝒢_finrank, hker_x, hF₀_tan]; exact hfin_x
  let U : Set M := (Subtype.val : B₀ → M) '' V_open
  have hU_open : IsOpen U :=
    hB₀_open.isOpenMap_subtype_val V_open (Grassmannian.isOpen_setOf_finrank_lt h𝒢_closed)
  have hUW : U ⊆ W := by rintro _ ⟨y, _, rfl⟩; exact y.2.1.2
  let F : Set M := F₀ ∩ U
  have hgF : ∀ z ∈ F, g z = 0 := fun z ⟨hzF₀, hzU⟩ ↦ by
    have hzFW : z ∈ F₀ ∩ W := ⟨hzF₀, hUW hzU⟩; rw [hFW] at hzFW; exact hzFW.2
  refine ⟨d, U, F, hU_open, ⟨⟨x, hxB₀⟩, hx_mem_V, rfl⟩, inter_subset_right,
    Manifold.isEmbeddedSubmanifold_inter_isOpen hF₀_emb hU_open,
    fun z ⟨hzS, y, hyV, hyz⟩ ↦ ⟨hS_sub ⟨hzS, hyz ▸ y.2.1.1⟩, y, hyV, hyz⟩, fun y hyU ↦ ?_⟩
  obtain ⟨yB, hyBV, rfl⟩ := hyU
  have hlt_y : Module.finrank ℝ
      ↥(𝒟 yB.1 ⊓ LinearMap.ker (mfderiv I 𝓘(ℝ, Fin r → ℝ) g yB.1).toLinearMap) < q := by
    rw [← h𝒢_finrank yB]; exact hyBV
  have htan_le := submanifoldTangentSubspace_le_ker_mfderiv_of_vanish I
    (by simp : (1 : ℕ∞ω) ≤ ∞) hW_open hg_smooth hgF (hUW ⟨yB, hyBV, rfl⟩)
  exact (Submodule.finrank_mono (inf_le_inf_left (𝒟 yB.1) htan_le)).trans_lt hlt_y

end StratificationAndSubmanifolds

end Papers.arxiv_2505_17693
