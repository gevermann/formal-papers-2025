module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Kharitonov, Argam Ohanyan,
   "Topological cones and positively polarizable hyperbolic norms", arXiv:2508.17052,
   https://arxiv.org/abs/2508.17052v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17052.ConeNormExtension
public import Papers.arxiv_2508_17052.TopologicalCones

/-!
# Norm Topologies on Real Linear Cones and Their Spans

This module formalizes norm-induced subspace topologies on real linear cones and compares the
resulting universal, quotient, original-norm, and extended-norm topologies on the Grothendieck span
`Algebra.GrothendieckAddGroup F`, covering Section 2.3 and the Section 3.3 nonempty-interior
topology lemma of Ethan Kharitonov and Argam Ohanyan, *Topological cones and positively polarizable
hyperbolic norms* (`arXiv:2508.17052v2`).

Given a `Nonneg ℝ`-module `F` and a seminorm `n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)`, we
endow `F` with the subspace topology `LinearCone.coneSubspaceTopology n` induced from
`LinearCone.normTopology n` along `LinearCone.toSpan ℝ`, verify that `F` becomes a topological cone
into which `toSpan ℝ` embeds whenever `F` is additively cancellative, and establish the
unconditional open-set inclusion chain
$$\tau_{\mathbf{n}} \subseteq \tau_{\mathrm{univ}} \subseteq \tau_{\mathrm{quot}} \subseteq
\tau_{\tilde{\mathbf{n}}}$$
on `Algebra.GrothendieckAddGroup F`. We prove that $\tau_{\mathrm{univ}}$, $\tau_{\mathrm{quot}}$,
and $\tau_{\tilde{\mathbf{n}}}$ coincide if and only if `toSpan ℝ` is continuous from
`coneSubspaceTopology n` into `normTopology (coneNormExt n)` (equivalently,
`coneSubspaceTopology (coneNormExt n) = coneSubspaceTopology n`), which holds unconditionally when
`F` carries `coneSubspaceTopology (coneNormExt n)` and whenever `Set.range (toSpan ℝ)` has nonempty
`normTopology n`-interior (establishing Theorem 2.21 and Lemma 3.33), while exhibiting a concrete
sharpness witness on `ℕ →₀ ℝ` with $\mathrm{Int}_{\tau_{\mathbf{n}}}(F) = \emptyset$ showing that
the nonempty-interior hypothesis in Theorem 2.21 cannot be dropped.

## Main declarations

* Subspace topology on `F` and induced span topologies:
  `LinearCone.coneSubspaceTopology`, `LinearCone.isInducing_toSpan_coneSubspaceTopology`,
  `LinearCone.continuous_toSpan_coneSubspaceTopology`,
  `LinearCone.mem_nhds_coneSubspaceTopology_iff`,
  `LinearCone.isOpen_coneSubspaceTopology_iff`,
  `LinearCone.tendsto_atTop_coneSubspaceTopology_iff`,
  `LinearCone.continuousAdd_coneSubspaceTopology`,
  `LinearCone.continuousSMul_coneSubspaceTopology`,
  `LinearCone.isEmbedding_toSpan_coneSubspaceTopology`,
  `LinearCone.coneNormUnivTopology`, `LinearCone.coneNormQuotTopology`.
* Four-topology comparison and sharp equality criteria:
  `LinearCone.coneNormUnivTopology_le_normTopology`,
  `LinearCone.coneNormQuotTopology_le_coneNormUnivTopology`,
  `LinearCone.normTopology_coneNormExt_le_coneNormQuotTopology`,
  `LinearCone.coneSubspaceTopology_coneNormExt_le`,
  `LinearCone.continuous_toSpan_coneNormExt_iff_coneSubspaceTopology_eq`,
  `LinearCone.coneNormUnivTopology_eq_coneNormExt_iff`,
  `LinearCone.coneNormQuotTopology_eq_coneNormExt_iff`,
  `LinearCone.coneNorm_topologies_eq_iff`,
  `LinearCone.coneNorm_topologies_eq_iff_coneSubspaceTopology_eq`,
  `LinearCone.coneNormExt_idem`, `LinearCone.coneNorm_topologies_eq_of_coneNormExt`.
* Sharpness witness on `ℕ →₀ ℝ` with $\mathrm{Int}_{\tau_{\mathbf{n}}}(F) = \emptyset$ separating
  $\tau_{\mathrm{univ}}$ and $\tau_{\mathrm{quot}}$ from $\tau_{\tilde{\mathbf{n}}}$:
  `LinearCone.finsuppNonnegCone`, `LinearCone.isZeroSumFree_finsuppNonnegCone`,
  `LinearCone.instIsZeroSumFreeFinsuppNonnegCone`,
  `LinearCone.finsuppNonnegCone_sub_eq_univ`, `LinearCone.span_finsuppNonnegCone`,
  `LinearCone.finsuppNonnegSpanEquiv`, `LinearCone.weightedSumSeminorm`,
  `LinearCone.eq_zero_of_weightedSumSeminorm_eq_zero`, `LinearCone.finsuppSpanNorm`,
  `LinearCone.eq_zero_of_finsuppSpanNorm_eq_zero`, `LinearCone.finsuppConeBasis`,
  `LinearCone.finsuppSpanNorm_sub_finsuppConeBasis`,
  `LinearCone.tendsto_finsuppConeBasis_coneSubspaceTopology`,
  `LinearCone.tendsto_toSpan_finsuppConeBasis_coneNormQuotTopology`,
  `LinearCone.tendsto_toSpan_finsuppConeBasis_coneNormUnivTopology`,
  `LinearCone.two_le_coneNormExt_finsuppSpanNorm_sub_finsuppConeBasis`,
  `LinearCone.not_continuous_toSpan_coneNormExt_finsuppSpanNorm`,
  `LinearCone.coneSubspaceTopology_coneNormExt_finsuppSpanNorm_ne`,
  `LinearCone.coneNormUnivTopology_finsuppSpanNorm_ne_normTopology_coneNormExt`,
  `LinearCone.coneNormQuotTopology_finsuppSpanNorm_ne_normTopology_coneNormExt`.
* Nonempty-interior norm topology identification:
  `LinearCone.normTopology_eq_coneNormUnivTopology_of_nonempty_interior`,
  `LinearCone.normTopology_eq_all_of_nonempty_interior`,
  `LinearCone.coneNorm_topologies_eq_of_nonempty_interior`,
  `LinearCone.coneNorm_topologies_quadrantSupSeminorm`.

## Source correspondence

* `Hypnorm.tex` (`arXiv:2508.17052v2`):
  * Section 2.3, Theorem 2.21, `\label{Theorem: normed cones quotient topology}`
    (`Hypnorm.tex:589-599`):
    `LinearCone.coneSubspaceTopology`, `LinearCone.continuousAdd_coneSubspaceTopology`,
    `LinearCone.continuousSMul_coneSubspaceTopology`,
    `LinearCone.isEmbedding_toSpan_coneSubspaceTopology`,
    `LinearCone.coneNormUnivTopology`, `LinearCone.coneNormQuotTopology`,
    `LinearCone.coneNormUnivTopology_le_normTopology`,
    `LinearCone.coneNormQuotTopology_le_coneNormUnivTopology`,
    `LinearCone.normTopology_coneNormExt_le_coneNormQuotTopology`,
    `LinearCone.coneNormUnivTopology_eq_coneNormExt_iff`,
    `LinearCone.coneNorm_topologies_eq_iff`,
    `LinearCone.coneNorm_topologies_eq_iff_coneSubspaceTopology_eq`,
    `LinearCone.coneNormExt_idem`, `LinearCone.coneNorm_topologies_eq_of_coneNormExt`,
    `LinearCone.coneNorm_topologies_eq_of_nonempty_interior`;
    sharpness witness when $\mathrm{Int}_{\tau_{\mathbf{n}}}(F) = \emptyset$:
    `LinearCone.finsuppNonnegCone`, `LinearCone.finsuppSpanNorm`,
    `LinearCone.coneNormUnivTopology_finsuppSpanNorm_ne_normTopology_coneNormExt`,
    `LinearCone.coneNormQuotTopology_finsuppSpanNorm_ne_normTopology_coneNormExt`.
  * Section 3.3, Lemma 3.33 (`Hypnorm.tex:995-1000`):
    `LinearCone.normTopology_eq_coneNormUnivTopology_of_nonempty_interior`,
    `LinearCone.normTopology_eq_all_of_nonempty_interior`,
    `LinearCone.coneNorm_topologies_quadrantSupSeminorm`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise Topology

namespace Papers.arxiv_2508_17052

open scoped Papers.arxiv_2508_17052

namespace LinearCone

/-! ### Subspace Topology on a Real Linear Cone Induced by a Span Seminorm -/

section SubspaceTopology

variable {F : Type*} [AddCommMonoid F] [Module (Nonneg ℝ) F]

/-- The subspace topology on a real linear cone `F` induced by a seminorm `n` on its Grothendieck
span `Algebra.GrothendieckAddGroup F` along `toSpan ℝ`. -/
@[instance_reducible]
noncomputable def coneSubspaceTopology
    (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)) : TopologicalSpace F :=
  TopologicalSpace.induced (toSpan ℝ) (normTopology n)

theorem coneSubspaceTopology_def (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)) :
    coneSubspaceTopology n = TopologicalSpace.induced (toSpan ℝ) (normTopology n) :=
  rfl

/-- `toSpan ℝ` is topology-inducing from `coneSubspaceTopology n` into `normTopology n`. -/
theorem isInducing_toSpan_coneSubspaceTopology
    (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)) :
    @Topology.IsInducing F (Algebra.GrothendieckAddGroup F)
      (coneSubspaceTopology n) (normTopology n) (toSpan ℝ) :=
  @Topology.IsInducing.mk F (Algebra.GrothendieckAddGroup F)
    (coneSubspaceTopology n) (normTopology n) (toSpan ℝ) rfl

/-- `toSpan ℝ` is continuous from `coneSubspaceTopology n` into `normTopology n`. -/
theorem continuous_toSpan_coneSubspaceTopology
    (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)) :
    @Continuous F (Algebra.GrothendieckAddGroup F)
      (coneSubspaceTopology n) (normTopology n) (toSpan ℝ) :=
  let _ : TopologicalSpace F := coneSubspaceTopology n
  let _ : TopologicalSpace (Algebra.GrothendieckAddGroup F) := normTopology n
  (isInducing_toSpan_coneSubspaceTopology n).continuous

/-- Neighborhood characterization in `coneSubspaceTopology n` via `n`-balls pulled back along
`toSpan ℝ`. -/
theorem mem_nhds_coneSubspaceTopology_iff
    {n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)} {s : Set F} {u₀ : F} :
    s ∈ @nhds F (coneSubspaceTopology n) u₀ ↔
      ∃ r : ℝ, 0 < r ∧ {u : F | n (toSpan ℝ u - toSpan ℝ u₀) < r} ⊆ s := by
  let _ : TopologicalSpace F := coneSubspaceTopology n
  let _ : TopologicalSpace (Algebra.GrothendieckAddGroup F) := normTopology n
  rw [(isInducing_toSpan_coneSubspaceTopology n).nhds_eq_comap, Filter.mem_comap]
  constructor
  · rintro ⟨t, ht, hts⟩
    obtain ⟨r, hr, hball⟩ := mem_nhds_normTopology_iff.mp ht
    refine ⟨r, hr, fun u hu ↦ hts (hball ?_)⟩
    exact hu
  · rintro ⟨r, hr, hrs⟩
    refine ⟨{y | n (y - toSpan ℝ u₀) < r},
      mem_nhds_normTopology_iff.mpr ⟨r, hr, Set.Subset.rfl⟩, hrs⟩

/-- Openness characterization in `coneSubspaceTopology n` via `n`-balls pulled back along
`toSpan ℝ`. -/
theorem isOpen_coneSubspaceTopology_iff
    {n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)} {U : Set F} :
    (coneSubspaceTopology n).IsOpen U ↔
      ∀ u₀ ∈ U, ∃ r : ℝ, 0 < r ∧ {u : F | n (toSpan ℝ u - toSpan ℝ u₀) < r} ⊆ U := by
  change @IsOpen F (coneSubspaceTopology n) U ↔ _
  rw [@isOpen_iff_mem_nhds F (coneSubspaceTopology n) U]
  simp only [mem_nhds_coneSubspaceTopology_iff]

/-- Sequential convergence in `coneSubspaceTopology n` in `ε`-`N` seminorm form. -/
theorem tendsto_atTop_coneSubspaceTopology_iff
    {n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)} {seq : ℕ → F} {u₀ : F} :
    Filter.Tendsto seq Filter.atTop (@nhds F (coneSubspaceTopology n) u₀) ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N, n (toSpan ℝ (seq k) - toSpan ℝ u₀) < ε := by
  let _ : TopologicalSpace F := coneSubspaceTopology n
  let _ : TopologicalSpace (Algebra.GrothendieckAddGroup F) := normTopology n
  rw [(isInducing_toSpan_coneSubspaceTopology n).tendsto_nhds_iff, tendsto_atTop_normTopology_iff]
  rfl

/-- Addition on `F` is continuous with respect to `coneSubspaceTopology n`. -/
theorem continuousAdd_coneSubspaceTopology
    (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)) :
    @ContinuousAdd F (coneSubspaceTopology n) _ := by
  let _ : TopologicalSpace F := coneSubspaceTopology n
  let _ : TopologicalSpace (Algebra.GrothendieckAddGroup F) := normTopology n
  have _ : IsTopologicalAddGroup (Algebra.GrothendieckAddGroup F) :=
    isTopologicalAddGroup_normTopology n
  refine ContinuousAdd.mk ?_
  rw [(isInducing_toSpan_coneSubspaceTopology n).continuous_iff]
  have hEq : (toSpan ℝ : F → Algebra.GrothendieckAddGroup F) ∘ (fun p : F × F ↦ p.1 + p.2) =
      fun p : F × F ↦ toSpan ℝ p.1 + toSpan ℝ p.2 := by
    ext p
    exact toSpan_add ℝ p.1 p.2
  rw [hEq]
  exact ((continuous_toSpan_coneSubspaceTopology n).comp continuous_fst).add
    ((continuous_toSpan_coneSubspaceTopology n).comp continuous_snd)

/-- `Nonneg ℝ`-scalar multiplication on `F` is jointly continuous with respect to
`coneSubspaceTopology n`, making `(F, coneSubspaceTopology n)` a topological cone over `ℝ`. -/
theorem continuousSMul_coneSubspaceTopology
    (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)) :
    @ContinuousSMul (Nonneg ℝ) F _ _ (coneSubspaceTopology n) := by
  let _ : TopologicalSpace F := coneSubspaceTopology n
  let _ : TopologicalSpace (Algebra.GrothendieckAddGroup F) := normTopology n
  have _ : ContinuousSMul ℝ (Algebra.GrothendieckAddGroup F) := continuousSMul_normTopology n
  refine ContinuousSMul.mk ?_
  rw [(isInducing_toSpan_coneSubspaceTopology n).continuous_iff]
  have hEq : (toSpan ℝ : F → Algebra.GrothendieckAddGroup F) ∘
      (fun p : Nonneg ℝ × F ↦ p.1 • p.2) =
      fun p : Nonneg ℝ × F ↦ (p.1 : ℝ) • toSpan ℝ p.2 := by
    ext p
    exact (coe_smul_toSpan p.1 p.2).symm
  rw [hEq]
  exact (continuous_subtype_val.comp continuous_fst).smul
    ((continuous_toSpan_coneSubspaceTopology n).comp continuous_snd)

/-- When `F` is additively cancellative, `toSpan ℝ` is a topological embedding from
`(F, coneSubspaceTopology n)` into `(Algebra.GrothendieckAddGroup F, normTopology n)`. -/
theorem isEmbedding_toSpan_coneSubspaceTopology [IsCancelAdd F]
    (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)) :
    @Topology.IsEmbedding F (Algebra.GrothendieckAddGroup F)
      (coneSubspaceTopology n) (normTopology n) (toSpan ℝ) :=
  @Topology.IsEmbedding.mk F (Algebra.GrothendieckAddGroup F)
    (coneSubspaceTopology n) (normTopology n) (toSpan ℝ)
    (isInducing_toSpan_coneSubspaceTopology n) (toSpan_injective ℝ)

/-- The universal topological vector space topology on `Algebra.GrothendieckAddGroup F` associated
with endowing `F` with `coneSubspaceTopology n`. -/
@[instance_reducible]
noncomputable def coneNormUnivTopology
    (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)) :
    TopologicalSpace (Algebra.GrothendieckAddGroup F) :=
  @univTopology ℝ F _ _ _ _ _ _ (coneSubspaceTopology n)

theorem coneNormUnivTopology_def (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)) :
    coneNormUnivTopology n = @univTopology ℝ F _ _ _ _ _ _ (coneSubspaceTopology n) :=
  rfl

/-- `coneNormUnivTopology n` makes `Algebra.GrothendieckAddGroup F` a topological additive group. -/
theorem isTopologicalAddGroup_coneNormUnivTopology
    (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)) :
    @IsTopologicalAddGroup (Algebra.GrothendieckAddGroup F) (coneNormUnivTopology n) _ :=
  let _ : TopologicalSpace F := coneSubspaceTopology n
  isTopologicalAddGroup_univTopology ℝ F

/-- `coneNormUnivTopology n` makes `ℝ`-scalar multiplication on `Algebra.GrothendieckAddGroup F`
continuous. -/
theorem continuousSMul_coneNormUnivTopology
    (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)) :
    @ContinuousSMul ℝ (Algebra.GrothendieckAddGroup F) _ _ (coneNormUnivTopology n) :=
  let _ : TopologicalSpace F := coneSubspaceTopology n
  continuousSMul_univTopology ℝ F

/-- `toSpan ℝ` is continuous from `coneSubspaceTopology n` into `coneNormUnivTopology n`. -/
theorem continuous_toSpan_coneNormUnivTopology
    (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)) :
    @Continuous F (Algebra.GrothendieckAddGroup F)
      (coneSubspaceTopology n) (coneNormUnivTopology n) (toSpan ℝ) :=
  let _ : TopologicalSpace F := coneSubspaceTopology n
  continuous_toSpan_univTopology ℝ F

/-- The quotient topology on `Algebra.GrothendieckAddGroup F` coinduced from `F × F` when `F` is
endowed with `coneSubspaceTopology n`. -/
@[instance_reducible]
noncomputable def coneNormQuotTopology
    (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)) :
    TopologicalSpace (Algebra.GrothendieckAddGroup F) :=
  @quotTopology ℝ F _ _ _ _ _ (coneSubspaceTopology n)

theorem coneNormQuotTopology_def (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)) :
    coneNormQuotTopology n = @quotTopology ℝ F _ _ _ _ _ (coneSubspaceTopology n) :=
  rfl

/-- `quotMap ℝ : F × F → Algebra.GrothendieckAddGroup F` is a quotient map from the product of
`coneSubspaceTopology n` with itself onto `coneNormQuotTopology n`. -/
theorem isQuotientMap_quotMap_coneNormQuotTopology
    (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)) :
    @Topology.IsQuotientMap (F × F) (Algebra.GrothendieckAddGroup F)
      (@instTopologicalSpaceProd F F (coneSubspaceTopology n) (coneSubspaceTopology n))
      (coneNormQuotTopology n) (quotMap ℝ) :=
  let _ : TopologicalSpace F := coneSubspaceTopology n
  isQuotientMap_quotMap ℝ F

/-- `toSpan ℝ` is continuous from `coneSubspaceTopology n` into `coneNormQuotTopology n`. -/
theorem continuous_toSpan_coneNormQuotTopology
    (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)) :
    @Continuous F (Algebra.GrothendieckAddGroup F)
      (coneSubspaceTopology n) (coneNormQuotTopology n) (toSpan ℝ) :=
  let _ : TopologicalSpace F := coneSubspaceTopology n
  continuous_toSpan_quotTopology ℝ F

end SubspaceTopology

/-! ### Four-Topology Comparison Chain and Sharp Equality Characterization -/

section TopologyComparison

variable {F : Type*} [AddCommMonoid F] [Module (Nonneg ℝ) F]

/-- `coneNormUnivTopology n` is finer than `normTopology n` ($\tau_{\mathbf{n}} \subseteq
\tau_{\mathrm{univ}}$ as collections of open sets). -/
theorem coneNormUnivTopology_le_normTopology
    (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)) :
    coneNormUnivTopology n ≤ normTopology n :=
  let _ : TopologicalSpace F := coneSubspaceTopology n
  univTopology_le (isTopologicalAddGroup_normTopology n) (continuousSMul_normTopology n)
    (continuous_toSpan_coneSubspaceTopology n)

/-- `coneNormQuotTopology n` is finer than `coneNormUnivTopology n` ($\tau_{\mathrm{univ}} \subseteq
\tau_{\mathrm{quot}}$ as collections of open sets). -/
theorem coneNormQuotTopology_le_coneNormUnivTopology
    (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)) :
    coneNormQuotTopology n ≤ coneNormUnivTopology n :=
  let _ : TopologicalSpace F := coneSubspaceTopology n
  quotTopology_le_univTopology ℝ F

/-- `normTopology (coneNormExt n)` is finer than `coneNormQuotTopology n` ($\tau_{\mathrm{quot}}
\subseteq \tau_{\tilde{\mathbf{n}}}$ as collections of open sets): every subset open in
`coneNormQuotTopology n` is open in `normTopology (coneNormExt n)`. -/
theorem normTopology_coneNormExt_le_coneNormQuotTopology
    (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)) :
    normTopology (coneNormExt n) ≤ coneNormQuotTopology n := by
  let tF : TopologicalSpace F := coneSubspaceTopology n
  intro U hU
  have hPreOpen : @IsOpen (F × F) (@instTopologicalSpaceProd F F tF tF) (quotMap ℝ ⁻¹' U) :=
    (@isOpen_quotTopology_iff ℝ F _ _ _ _ _ tF U).mp hU
  change (normTopology (coneNormExt n)).IsOpen U
  rw [isOpen_normTopology_iff]
  intro x₀ hx₀
  obtain ⟨u₀, v₀, hx₀_eq⟩ := exists_toSpan_sub ℝ x₀
  have hMemPre : (u₀, v₀) ∈ quotMap ℝ ⁻¹' U := by
    change quotMap ℝ (u₀, v₀) ∈ U
    rw [quotMap_apply, ← hx₀_eq]
    exact hx₀
  have hNhdsProd : quotMap ℝ ⁻¹' U ∈
      @nhds (F × F) (@instTopologicalSpaceProd F F tF tF) (u₀, v₀) :=
    @IsOpen.mem_nhds (F × F) (@instTopologicalSpaceProd F F tF tF) _ _ hPreOpen hMemPre
  rw [@nhds_prod_eq F F tF tF, Filter.mem_prod_iff] at hNhdsProd
  obtain ⟨S₁, hS₁, S₂, hS₂, hProdSub⟩ := hNhdsProd
  obtain ⟨r₁, hr₁, hB₁⟩ := mem_nhds_coneSubspaceTopology_iff.mp hS₁
  obtain ⟨r₂, hr₂, hB₂⟩ := mem_nhds_coneSubspaceTopology_iff.mp hS₂
  let r : ℝ := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁ hr₂
  refine ⟨r, hr_pos, fun x hx ↦ ?_⟩
  have hx' : coneNormExt n (x - x₀) < r := hx
  have hε_pos : 0 < r - coneNormExt n (x - x₀) := sub_pos.mpr hx'
  obtain ⟨a, b, hdiff, hab_lt⟩ := exists_decomp_lt_add n (x - x₀) hε_pos
  have hab_r : n (toSpan ℝ a) + n (toSpan ℝ b) < r := by
    simpa only [add_sub_cancel] using hab_lt
  let u : F := u₀ + a
  let v : F := v₀ + b
  have hu_mem : u ∈ S₁ := by
    apply hB₁
    change n (toSpan ℝ (u₀ + a) - toSpan ℝ u₀) < r₁
    rw [toSpan_add, add_sub_cancel_left]
    have hnb : 0 ≤ n (toSpan ℝ b) := apply_nonneg n (toSpan ℝ b)
    exact (le_add_of_nonneg_right hnb).trans_lt (hab_r.trans_le (min_le_left r₁ r₂))
  have hv_mem : v ∈ S₂ := by
    apply hB₂
    change n (toSpan ℝ (v₀ + b) - toSpan ℝ v₀) < r₂
    rw [toSpan_add, add_sub_cancel_left]
    have hna : 0 ≤ n (toSpan ℝ a) := apply_nonneg n (toSpan ℝ a)
    exact (le_add_of_nonneg_left hna).trans_lt (hab_r.trans_le (min_le_right r₁ r₂))
  have huv_U : quotMap ℝ (u, v) ∈ U := hProdSub ⟨hu_mem, hv_mem⟩
  have huv_eq : quotMap ℝ (u, v) = x := by
    rw [quotMap_apply]
    dsimp only [u, v]
    rw [toSpan_add, toSpan_add]
    have hcalc : (toSpan ℝ u₀ + toSpan ℝ a) - (toSpan ℝ v₀ + toSpan ℝ b) =
        (toSpan ℝ u₀ - toSpan ℝ v₀) + (toSpan ℝ a - toSpan ℝ b) := by
      abel
    rw [hcalc, ← hx₀_eq, ← hdiff, add_sub_cancel]
  rwa [huv_eq] at huv_U

/-- `coneSubspaceTopology (coneNormExt n)` is always finer than `coneSubspaceTopology n`. -/
theorem coneSubspaceTopology_coneNormExt_le
    (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)) :
    coneSubspaceTopology (coneNormExt n) ≤ coneSubspaceTopology n :=
  induced_mono (normTopology_coneNormExt_le n)

/-- `toSpan ℝ` is continuous from `coneSubspaceTopology n` to `normTopology (coneNormExt n)` if and
only if `coneNormExt n` and `n` induce the same subspace topology on `F`. -/
theorem continuous_toSpan_coneNormExt_iff_coneSubspaceTopology_eq
    (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)) :
    @Continuous F (Algebra.GrothendieckAddGroup F)
        (coneSubspaceTopology n) (normTopology (coneNormExt n)) (toSpan ℝ) ↔
      coneSubspaceTopology (coneNormExt n) = coneSubspaceTopology n := by
  let _ : TopologicalSpace F := coneSubspaceTopology n
  let _ : TopologicalSpace (Algebra.GrothendieckAddGroup F) := normTopology (coneNormExt n)
  rw [continuous_iff_le_induced, ← coneSubspaceTopology_def]
  exact ⟨fun h ↦ le_antisymm (coneSubspaceTopology_coneNormExt_le n) h, fun h ↦ h.symm.le⟩

/-- `coneNormUnivTopology n` coincides with `normTopology (coneNormExt n)` if and only if `toSpan ℝ`
is continuous from `coneSubspaceTopology n` to `normTopology (coneNormExt n)`. -/
theorem coneNormUnivTopology_eq_coneNormExt_iff
    (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)) :
    coneNormUnivTopology n = normTopology (coneNormExt n) ↔
      @Continuous F (Algebra.GrothendieckAddGroup F)
        (coneSubspaceTopology n) (normTopology (coneNormExt n)) (toSpan ℝ) := by
  constructor
  · intro hEq
    rw [← hEq]
    exact continuous_toSpan_coneNormUnivTopology n
  · intro hCont
    let _ : TopologicalSpace F := coneSubspaceTopology n
    have hle : coneNormUnivTopology n ≤ normTopology (coneNormExt n) :=
      univTopology_le (isTopologicalAddGroup_normTopology (coneNormExt n))
        (continuousSMul_normTopology (coneNormExt n)) hCont
    exact le_antisymm hle
      ((normTopology_coneNormExt_le_coneNormQuotTopology n).trans
        (coneNormQuotTopology_le_coneNormUnivTopology n))

/-- `coneNormQuotTopology n` coincides with `normTopology (coneNormExt n)` if and only if `toSpan ℝ`
is continuous from `coneSubspaceTopology n` to `normTopology (coneNormExt n)`. -/
theorem coneNormQuotTopology_eq_coneNormExt_iff
    (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)) :
    coneNormQuotTopology n = normTopology (coneNormExt n) ↔
      @Continuous F (Algebra.GrothendieckAddGroup F)
        (coneSubspaceTopology n) (normTopology (coneNormExt n)) (toSpan ℝ) := by
  constructor
  · intro hEq
    rw [← hEq]
    exact continuous_toSpan_coneNormQuotTopology n
  · intro hCont
    have hUniv : coneNormUnivTopology n = normTopology (coneNormExt n) :=
      (coneNormUnivTopology_eq_coneNormExt_iff n).mpr hCont
    exact le_antisymm
      ((coneNormQuotTopology_le_coneNormUnivTopology n).trans hUniv.le)
      (normTopology_coneNormExt_le_coneNormQuotTopology n)

/-- Sharp characterization of simultaneous agreement of `coneNormUnivTopology n`,
`coneNormQuotTopology n`, and `normTopology (coneNormExt n)` in terms of continuity of `toSpan ℝ`
into `normTopology (coneNormExt n)`. -/
theorem coneNorm_topologies_eq_iff
    (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)) :
    (coneNormUnivTopology n = coneNormQuotTopology n ∧
        coneNormUnivTopology n = normTopology (coneNormExt n)) ↔
      @Continuous F (Algebra.GrothendieckAddGroup F)
        (coneSubspaceTopology n) (normTopology (coneNormExt n)) (toSpan ℝ) := by
  constructor
  · rintro ⟨_, hUniv⟩
    exact (coneNormUnivTopology_eq_coneNormExt_iff n).mp hUniv
  · intro hCont
    have hUniv : coneNormUnivTopology n = normTopology (coneNormExt n) :=
      (coneNormUnivTopology_eq_coneNormExt_iff n).mpr hCont
    have hQuot : coneNormQuotTopology n = normTopology (coneNormExt n) :=
      (coneNormQuotTopology_eq_coneNormExt_iff n).mpr hCont
    exact ⟨hUniv.trans hQuot.symm, hUniv⟩

/-- Sharp characterization of simultaneous agreement of `coneNormUnivTopology n`,
`coneNormQuotTopology n`, and `normTopology (coneNormExt n)` in terms of coincidence of the subspace
topologies `coneSubspaceTopology (coneNormExt n)` and `coneSubspaceTopology n` on `F`. -/
theorem coneNorm_topologies_eq_iff_coneSubspaceTopology_eq
    (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)) :
    (coneNormUnivTopology n = coneNormQuotTopology n ∧
        coneNormUnivTopology n = normTopology (coneNormExt n)) ↔
      coneSubspaceTopology (coneNormExt n) = coneSubspaceTopology n :=
  (coneNorm_topologies_eq_iff n).trans
    (continuous_toSpan_coneNormExt_iff_coneSubspaceTopology_eq n)

/-- Extending a seminorm twice via `coneNormExt` is idempotent because `coneNormExt n` agrees with
`n` on `Set.range (toSpan ℝ)`. -/
@[simp]
theorem coneNormExt_idem (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)) :
    coneNormExt (coneNormExt n) = coneNormExt n := by
  ext x
  have hcosts : coneDecompCosts (coneNormExt n) x = coneDecompCosts n x := by
    ext c
    simp only [mem_coneDecompCosts, coneNormExt_toSpan]
  rw [coneNormExt_apply, coneNormExt_apply, hcosts]

/-- When `F` is endowed with the subspace topology `coneSubspaceTopology (coneNormExt n)` induced by
the extended seminorm `coneNormExt n`, its universal topology, quotient topology, and extended
seminorm topology on `Algebra.GrothendieckAddGroup F` all coincide unconditionally. -/
theorem coneNorm_topologies_eq_of_coneNormExt
    (n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)) :
    coneNormUnivTopology (coneNormExt n) = coneNormQuotTopology (coneNormExt n) ∧
      coneNormUnivTopology (coneNormExt n) = normTopology (coneNormExt n) := by
  have hSub :
      coneSubspaceTopology (coneNormExt (coneNormExt n)) =
        coneSubspaceTopology (coneNormExt n) := by
    rw [coneNormExt_idem]
  obtain ⟨hUQ, hUN⟩ :=
    (coneNorm_topologies_eq_iff_coneSubspaceTopology_eq (coneNormExt n)).mpr hSub
  rw [coneNormExt_idem] at hUN
  exact ⟨hUQ, hUN⟩

end TopologyComparison

/-!
### Sharpness Witness Separating $\tau_{\mathrm{univ}}$ and $\tau_{\tilde{\mathbf{n}}}$ Without
Nonempty Interior
-/

section SharpnessWitness

/-- The proper nonnegative cone `{u : ℕ →₀ ℝ | ∀ m, 0 ≤ u m}` inside the finitely supported sequence
space `ℕ →₀ ℝ`. -/
def finsuppNonnegCone : PointedCone ℝ (ℕ →₀ ℝ) where
  carrier := {u : ℕ →₀ ℝ | ∀ m : ℕ, 0 ≤ u m}
  zero_mem' _ := le_rfl
  add_mem' {u v} hu hv m := add_nonneg (hu m) (hv m)
  smul_mem' c u hu m := by
    rw [← Nonneg.coe_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg c.2 (hu m)

theorem finsuppNonnegCone_def :
    (finsuppNonnegCone : Set (ℕ →₀ ℝ)) = {u : ℕ →₀ ℝ | ∀ m : ℕ, 0 ≤ u m} :=
  rfl

@[simp, grind =]
theorem mem_finsuppNonnegCone {u : ℕ →₀ ℝ} :
    u ∈ finsuppNonnegCone ↔ ∀ m : ℕ, 0 ≤ u m :=
  Iff.rfl

/-- `finsuppNonnegCone` is a proper (`IsZeroSumFree`) real linear cone. -/
theorem isZeroSumFree_finsuppNonnegCone : IsZeroSumFree finsuppNonnegCone := by
  rw [PointedCone.isZeroSumFree_iff]
  intro u hu hnu
  ext m
  exact le_antisymm (neg_nonneg.mp (hnu m)) (hu m)

/-- Zero-sum-free instance on `finsuppNonnegCone`. -/
instance instIsZeroSumFreeFinsuppNonnegCone : IsZeroSumFree finsuppNonnegCone :=
  isZeroSumFree_finsuppNonnegCone

/-- Every finitely supported sequence in `ℕ →₀ ℝ` decomposes as a difference of two elements of
`finsuppNonnegCone`. -/
theorem finsuppNonnegCone_sub_eq_univ :
    (finsuppNonnegCone : Set (ℕ →₀ ℝ)) - (finsuppNonnegCone : Set (ℕ →₀ ℝ)) = Set.univ := by
  ext z
  simp only [Set.mem_sub, SetLike.mem_coe, mem_finsuppNonnegCone, Set.mem_univ, iff_true]
  let u : ℕ →₀ ℝ := z.mapRange (fun r ↦ max r 0) (max_self 0)
  let v : ℕ →₀ ℝ := z.mapRange (fun r ↦ max (-r) 0) (by simp)
  refine ⟨u, fun m ↦ ?_, v, fun m ↦ ?_, ?_⟩
  · simp only [u, Finsupp.mapRange_apply]
    exact le_max_right (z m) 0
  · simp only [v, Finsupp.mapRange_apply]
    exact le_max_right (-z m) 0
  · ext m
    simp only [Finsupp.coe_sub, Pi.sub_apply, u, v, Finsupp.mapRange_apply]
    rcases le_total 0 (z m) with hm | hm
    · rw [max_eq_left hm, max_eq_right (neg_nonpos.mpr hm), sub_zero]
    · rw [max_eq_right hm, max_eq_left (neg_nonneg.mpr hm), zero_sub, neg_neg]

/-- The `ℝ`-linear span of `finsuppNonnegCone` is the entire space `ℕ →₀ ℝ`. -/
@[simp]
theorem span_finsuppNonnegCone :
    Submodule.span ℝ (finsuppNonnegCone : Set (ℕ →₀ ℝ)) = ⊤ :=
  (PointedCone.span_eq_top_iff_sub_eq_univ finsuppNonnegCone).mpr finsuppNonnegCone_sub_eq_univ

/-- Canonical `ℝ`-linear isomorphism identifying the Grothendieck span of `finsuppNonnegCone` with
`ℕ →₀ ℝ`. -/
noncomputable def finsuppNonnegSpanEquiv :
    Algebra.GrothendieckAddGroup finsuppNonnegCone ≃ₗ[ℝ] (ℕ →₀ ℝ) :=
  subconeSpanLinearEquiv finsuppNonnegCone finsuppNonnegCone_sub_eq_univ

theorem finsuppNonnegSpanEquiv_def :
    finsuppNonnegSpanEquiv =
      subconeSpanLinearEquiv finsuppNonnegCone finsuppNonnegCone_sub_eq_univ :=
  rfl

@[simp, grind =]
theorem finsuppNonnegSpanEquiv_toSpan (u : finsuppNonnegCone) :
    finsuppNonnegSpanEquiv (toSpan ℝ u) = (u : ℕ →₀ ℝ) :=
  subconeSpanLinearEquiv_toSpan finsuppNonnegCone finsuppNonnegCone_sub_eq_univ u

private lemma sum_support_eq_of_subset {z : ℕ →₀ ℝ} {S : Finset ℕ} (hS : z.support ⊆ S) :
    ∑ m ∈ z.support, z m = ∑ m ∈ S, z m :=
  Finset.sum_subset hS fun _ _ hm ↦ Finsupp.notMem_support_iff.mp hm

private lemma sum_erase_zero_eq_of_subset {z : ℕ →₀ ℝ} {S : Finset ℕ} (hS : z.support ⊆ S) :
    ∑ m ∈ z.support.erase 0, |z m| / (m : ℝ) = ∑ m ∈ S.erase 0, |z m| / (m : ℝ) := by
  refine Finset.sum_subset (Finset.erase_subset_erase 0 hS) fun m hmS hmz ↦ ?_
  have hm0 : m ≠ 0 := (Finset.mem_erase.mp hmS).1
  have hnot_supp : m ∉ z.support := fun h ↦ hmz (Finset.mem_erase.mpr ⟨hm0, h⟩)
  rw [Finsupp.notMem_support_iff.mp hnot_supp, abs_zero, zero_div]

/-- The norm `z ↦ |∑ m ∈ z.support, z m| + ∑ m ∈ z.support.erase 0, |z m| / m` on `ℕ →₀ ℝ`,
packaged as a `Seminorm ℝ (ℕ →₀ ℝ)`. -/
noncomputable def weightedSumSeminorm : Seminorm ℝ (ℕ →₀ ℝ) :=
  Seminorm.of
    (fun z ↦ |∑ m ∈ z.support, z m| + ∑ m ∈ z.support.erase 0, |z m| / (m : ℝ))
    (fun z w ↦ by
      let S : Finset ℕ := z.support ∪ w.support
      have hzwS : (z + w).support ⊆ S := Finsupp.support_add
      have hzS : z.support ⊆ S := Finset.subset_union_left
      have hwS : w.support ⊆ S := Finset.subset_union_right
      have hsum₁ :
          |∑ m ∈ (z + w).support, (z + w) m| ≤
            |∑ m ∈ z.support, z m| + |∑ m ∈ w.support, w m| := by
        rw [sum_support_eq_of_subset hzwS, sum_support_eq_of_subset hzS,
          sum_support_eq_of_subset hwS]
        simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
        exact abs_add_le _ _
      have hsum₂ :
          ∑ m ∈ (z + w).support.erase 0, |(z + w) m| / (m : ℝ) ≤
            (∑ m ∈ z.support.erase 0, |z m| / (m : ℝ)) +
              ∑ m ∈ w.support.erase 0, |w m| / (m : ℝ) := by
        rw [sum_erase_zero_eq_of_subset hzwS, sum_erase_zero_eq_of_subset hzS,
          sum_erase_zero_eq_of_subset hwS, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun m _ ↦ ?_
        simp only [Finsupp.coe_add, Pi.add_apply, ← add_div]
        exact div_le_div_of_nonneg_right (abs_add_le (z m) (w m)) (Nat.cast_nonneg m)
      linarith)
    (fun r z ↦ by
      have hrz : (r • z).support ⊆ z.support := Finsupp.support_smul
      have hsum₁ :
          |∑ m ∈ (r • z).support, (r • z) m| = |r| * |∑ m ∈ z.support, z m| := by
        rw [sum_support_eq_of_subset hrz]
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, abs_mul]
      have hsum₂ :
          ∑ m ∈ (r • z).support.erase 0, |(r • z) m| / (m : ℝ) =
            |r| * ∑ m ∈ z.support.erase 0, |z m| / (m : ℝ) := by
        rw [sum_erase_zero_eq_of_subset hrz, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul, mul_div_assoc]
      rw [Real.norm_eq_abs, hsum₁, hsum₂, mul_add])

theorem weightedSumSeminorm_def (z : ℕ →₀ ℝ) :
    weightedSumSeminorm z =
      |∑ m ∈ z.support, z m| + ∑ m ∈ z.support.erase 0, |z m| / (m : ℝ) :=
  rfl

@[simp, grind =]
theorem weightedSumSeminorm_apply (z : ℕ →₀ ℝ) :
    weightedSumSeminorm z =
      |∑ m ∈ z.support, z m| + ∑ m ∈ z.support.erase 0, |z m| / (m : ℝ) :=
  rfl

/-- `weightedSumSeminorm` separates `0` and is therefore a norm on `ℕ →₀ ℝ`. -/
theorem eq_zero_of_weightedSumSeminorm_eq_zero (z : ℕ →₀ ℝ)
    (hz : weightedSumSeminorm z = 0) :
    z = 0 := by
  rw [weightedSumSeminorm_apply] at hz
  have hnonneg₁ : 0 ≤ |∑ m ∈ z.support, z m| := abs_nonneg _
  have hnonneg₂ : 0 ≤ ∑ m ∈ z.support.erase 0, |z m| / (m : ℝ) :=
    Finset.sum_nonneg fun m _ ↦ div_nonneg (abs_nonneg _) (Nat.cast_nonneg m)
  have htail_zero : ∑ m ∈ z.support.erase 0, |z m| / (m : ℝ) = 0 :=
    le_antisymm (by linarith) hnonneg₂
  have htot_zero : ∑ m ∈ z.support, z m = 0 :=
    abs_eq_zero.mp (le_antisymm (by linarith) hnonneg₁)
  have h_pos_zero : ∀ m : ℕ, m ≠ 0 → z m = 0 := by
    intro m hm0
    by_contra hzm
    have hmem : m ∈ z.support.erase 0 :=
      Finset.mem_erase.mpr ⟨hm0, Finsupp.mem_support_iff.mpr hzm⟩
    have hterm_zero : |z m| / (m : ℝ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ ↦ div_nonneg (abs_nonneg _) (Nat.cast_nonneg k))).mp htail_zero m hmem
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    have hzm_pos : 0 < |z m| / (m : ℝ) := div_pos (abs_pos.mpr hzm) hm_pos
    exact hzm_pos.ne' hterm_zero
  have hsupp_sub : z.support ⊆ {0} := by
    intro m hm
    rw [Finset.mem_singleton]
    by_contra hm0
    exact (Finsupp.mem_support_iff.mp hm) (h_pos_zero m hm0)
  have hz0 : z 0 = 0 := by
    have hsum0 : ∑ m ∈ z.support, z m = z 0 := by
      rw [sum_support_eq_of_subset hsupp_sub, Finset.sum_singleton]
    linarith
  ext m
  rcases eq_or_ne m 0 with rfl | hm0
  · exact hz0
  · exact h_pos_zero m hm0

/-- Pullback of `weightedSumSeminorm` along `finsuppNonnegSpanEquiv`, giving a norm on
`Algebra.GrothendieckAddGroup finsuppNonnegCone`. -/
noncomputable def finsuppSpanNorm :
    Seminorm ℝ (Algebra.GrothendieckAddGroup finsuppNonnegCone) :=
  weightedSumSeminorm.comp finsuppNonnegSpanEquiv.toLinearMap

theorem finsuppSpanNorm_def :
    finsuppSpanNorm = weightedSumSeminorm.comp finsuppNonnegSpanEquiv.toLinearMap :=
  rfl

@[simp, grind =]
theorem finsuppSpanNorm_apply
    (x : Algebra.GrothendieckAddGroup finsuppNonnegCone) :
    finsuppSpanNorm x = weightedSumSeminorm (finsuppNonnegSpanEquiv x) :=
  rfl

/-- `finsuppSpanNorm` separates `0` on `Algebra.GrothendieckAddGroup finsuppNonnegCone`. -/
theorem eq_zero_of_finsuppSpanNorm_eq_zero
    (x : Algebra.GrothendieckAddGroup finsuppNonnegCone)
    (hx : finsuppSpanNorm x = 0) :
    x = 0 := by
  apply finsuppNonnegSpanEquiv.injective
  rw [map_zero]
  exact eq_zero_of_weightedSumSeminorm_eq_zero (finsuppNonnegSpanEquiv x) hx

/-- The `k`-th standard unit basis vector `Finsupp.single k 1` viewed inside `finsuppNonnegCone`. -/
noncomputable def finsuppConeBasis (k : ℕ) : finsuppNonnegCone :=
  ⟨Finsupp.single k 1, fun m ↦ by
    rw [Finsupp.single_apply]
    split_ifs <;> norm_num⟩

theorem finsuppConeBasis_def (k : ℕ) :
    (finsuppConeBasis k : ℕ →₀ ℝ) = Finsupp.single k 1 :=
  rfl

@[simp, grind =]
theorem coe_finsuppConeBasis (k : ℕ) :
    (finsuppConeBasis k : ℕ →₀ ℝ) = Finsupp.single k 1 :=
  rfl

/-- Under `finsuppSpanNorm`, the difference `toSpan ℝ (b_{k+1}) - toSpan ℝ (b_0)` has norm
`1 / (k + 1)` because its coordinate sum vanishes. -/
theorem finsuppSpanNorm_sub_finsuppConeBasis (k : ℕ) :
    finsuppSpanNorm
        (toSpan ℝ (finsuppConeBasis (k + 1)) - toSpan ℝ (finsuppConeBasis 0)) =
      1 / ((k + 1 : ℕ) : ℝ) := by
  let z : ℕ →₀ ℝ := Finsupp.single (k + 1) 1 - Finsupp.single 0 1
  have hz_eq :
      finsuppNonnegSpanEquiv
        (toSpan ℝ (finsuppConeBasis (k + 1)) - toSpan ℝ (finsuppConeBasis 0)) = z := by
    rw [map_sub, finsuppNonnegSpanEquiv_toSpan, finsuppNonnegSpanEquiv_toSpan,
      coe_finsuppConeBasis, coe_finsuppConeBasis]
  rw [finsuppSpanNorm_apply, hz_eq, weightedSumSeminorm_apply]
  let S : Finset ℕ := {0, k + 1}
  have hzS : z.support ⊆ S := by
    refine Finsupp.support_sub.trans ?_
    intro m hm
    rcases Finset.mem_union.mp hm with hm₁ | hm₂
    · have hm_eq : m = k + 1 := Finset.mem_singleton.mp (Finsupp.support_single_subset hm₁)
      simp [S, hm_eq]
    · have hm_eq : m = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hm₂)
      simp [S, hm_eq]
  have hk0 : (0 : ℕ) ≠ k + 1 := (Nat.succ_ne_zero k).symm
  have hz0 : z 0 = -1 := by
    simp only [z, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hk0]
    norm_num
  have hzk : z (k + 1) = 1 := by
    simp only [z, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hk0.symm]
    norm_num
  have hsum₁ : ∑ m ∈ z.support, z m = 0 := by
    rw [sum_support_eq_of_subset hzS, Finset.sum_pair hk0, hz0, hzk]
    norm_num
  have hS_erase : S.erase 0 = {k + 1} := by
    change (insert 0 ({k + 1} : Finset ℕ)).erase 0 = {k + 1}
    exact Finset.erase_insert (Finset.notMem_singleton.mpr hk0)
  have hsum₂ :
      ∑ m ∈ z.support.erase 0, |z m| / (m : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
    rw [sum_erase_zero_eq_of_subset hzS, hS_erase, Finset.sum_singleton, hzk, abs_one]
  rw [hsum₁, abs_zero, zero_add, hsum₂]

/-- The sequence `k ↦ finsuppConeBasis (k + 1)` converges to `finsuppConeBasis 0` in
`coneSubspaceTopology finsuppSpanNorm`. -/
theorem tendsto_finsuppConeBasis_coneSubspaceTopology :
    Filter.Tendsto (fun k : ℕ ↦ finsuppConeBasis (k + 1)) Filter.atTop
      (@nhds finsuppNonnegCone (coneSubspaceTopology finsuppSpanNorm) (finsuppConeBasis 0)) := by
  rw [tendsto_atTop_coneSubspaceTopology_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [finsuppSpanNorm_sub_finsuppConeBasis]
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hN_lt_k : (1 / ε : ℝ) < ((k + 1 : ℕ) : ℝ) := by
    have hle : (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (hk.trans (Nat.le_succ k))
    exact hN.trans_le hle
  rw [div_lt_iff₀ hk_pos]
  have hmul : 1 < ε * ((k + 1 : ℕ) : ℝ) := (div_lt_iff₀' hε).mp hN_lt_k
  exact hmul

/-- The embedded sequence `k ↦ toSpan ℝ (finsuppConeBasis (k + 1))` converges to
`toSpan ℝ (finsuppConeBasis 0)` in `coneNormQuotTopology finsuppSpanNorm`. -/
theorem tendsto_toSpan_finsuppConeBasis_coneNormQuotTopology :
    Filter.Tendsto (fun k : ℕ ↦ toSpan ℝ (finsuppConeBasis (k + 1))) Filter.atTop
      (@nhds _ (coneNormQuotTopology finsuppSpanNorm) (toSpan ℝ (finsuppConeBasis 0))) := by
  let _ : TopologicalSpace finsuppNonnegCone := coneSubspaceTopology finsuppSpanNorm
  let _ : TopologicalSpace (Algebra.GrothendieckAddGroup finsuppNonnegCone) :=
    coneNormQuotTopology finsuppSpanNorm
  have hCont : Continuous (toSpan ℝ (F := finsuppNonnegCone)) :=
    continuous_toSpan_coneNormQuotTopology finsuppSpanNorm
  exact (hCont.tendsto (finsuppConeBasis 0)).comp tendsto_finsuppConeBasis_coneSubspaceTopology

/-- The embedded sequence `k ↦ toSpan ℝ (finsuppConeBasis (k + 1))` converges to
`toSpan ℝ (finsuppConeBasis 0)` in `coneNormUnivTopology finsuppSpanNorm`. -/
theorem tendsto_toSpan_finsuppConeBasis_coneNormUnivTopology :
    Filter.Tendsto (fun k : ℕ ↦ toSpan ℝ (finsuppConeBasis (k + 1))) Filter.atTop
      (@nhds _ (coneNormUnivTopology finsuppSpanNorm) (toSpan ℝ (finsuppConeBasis 0))) := by
  let _ : TopologicalSpace finsuppNonnegCone := coneSubspaceTopology finsuppSpanNorm
  let _ : TopologicalSpace (Algebra.GrothendieckAddGroup finsuppNonnegCone) :=
    coneNormUnivTopology finsuppSpanNorm
  have hCont : Continuous (toSpan ℝ (F := finsuppNonnegCone)) :=
    continuous_toSpan_coneNormUnivTopology finsuppSpanNorm
  exact (hCont.tendsto (finsuppConeBasis 0)).comp tendsto_finsuppConeBasis_coneSubspaceTopology

private lemma apply_le_finsuppSpanNorm_toSpan (w : finsuppNonnegCone) (j : ℕ) :
    (w : ℕ →₀ ℝ) j ≤ finsuppSpanNorm (toSpan ℝ w) := by
  rcases eq_or_ne ((w : ℕ →₀ ℝ) j) 0 with hj0 | hj_ne
  · rw [hj0]
    exact apply_nonneg finsuppSpanNorm (toSpan ℝ w)
  · rw [finsuppSpanNorm_apply, finsuppNonnegSpanEquiv_toSpan, weightedSumSeminorm_apply]
    have hj_mem : j ∈ (w : ℕ →₀ ℝ).support := Finsupp.mem_support_iff.mpr hj_ne
    have hle_sum : (w : ℕ →₀ ℝ) j ≤ ∑ m ∈ (w : ℕ →₀ ℝ).support, (w : ℕ →₀ ℝ) m :=
      Finset.single_le_sum (fun m _ ↦ w.2 m) hj_mem
    have htail_nonneg : 0 ≤ ∑ m ∈ (w : ℕ →₀ ℝ).support.erase 0, |(w : ℕ →₀ ℝ) m| / (m : ℝ) :=
      Finset.sum_nonneg fun m _ ↦ div_nonneg (abs_nonneg _) (Nat.cast_nonneg m)
    exact (hle_sum.trans (le_abs_self _)).trans (le_add_of_nonneg_right htail_nonneg)

/-- Every cone decomposition of `toSpan ℝ (b_{k+1}) - toSpan ℝ (b_0)` in `finsuppNonnegCone` has
total `finsuppSpanNorm` cost at least `2`, so `coneNormExt finsuppSpanNorm` is bounded below by `2`
along the differences `toSpan ℝ (b_{k+1}) - toSpan ℝ (b_0)`. -/
theorem two_le_coneNormExt_finsuppSpanNorm_sub_finsuppConeBasis (k : ℕ) :
    2 ≤ coneNormExt finsuppSpanNorm
      (toSpan ℝ (finsuppConeBasis (k + 1)) - toSpan ℝ (finsuppConeBasis 0)) := by
  let x := toSpan ℝ (finsuppConeBasis (k + 1)) - toSpan ℝ (finsuppConeBasis 0)
  rw [coneNormExt_apply]
  refine le_csInf (coneDecompCosts_nonempty finsuppSpanNorm x) ?_
  rintro c ⟨u, v, hx, rfl⟩
  have huv :
      (u : ℕ →₀ ℝ) - (v : ℕ →₀ ℝ) = Finsupp.single (k + 1) 1 - Finsupp.single 0 1 := by
    have happ := congrArg finsuppNonnegSpanEquiv hx.symm
    simpa only [x, map_sub, finsuppNonnegSpanEquiv_toSpan, coe_finsuppConeBasis] using happ
  have hk0 : (0 : ℕ) ≠ k + 1 := (Nat.succ_ne_zero k).symm
  have hu_ge : 1 ≤ (u : ℕ →₀ ℝ) (k + 1) := by
    have hk_eq : (u : ℕ →₀ ℝ) (k + 1) - (v : ℕ →₀ ℝ) (k + 1) = 1 := by
      have hval := DFunLike.congr_fun huv (k + 1)
      simpa only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hk0.symm, sub_zero] using hval
    have hv_nn : 0 ≤ (v : ℕ →₀ ℝ) (k + 1) := v.2 (k + 1)
    linarith
  have hv_ge : 1 ≤ (v : ℕ →₀ ℝ) 0 := by
    have h0_eq : (u : ℕ →₀ ℝ) 0 - (v : ℕ →₀ ℝ) 0 = -1 := by
      have hval := DFunLike.congr_fun huv 0
      simpa only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hk0, zero_sub] using hval
    have hu_nn : 0 ≤ (u : ℕ →₀ ℝ) 0 := u.2 0
    linarith
  have hnu : 1 ≤ finsuppSpanNorm (toSpan ℝ u) :=
    hu_ge.trans (apply_le_finsuppSpanNorm_toSpan u (k + 1))
  have hnv : 1 ≤ finsuppSpanNorm (toSpan ℝ v) :=
    hv_ge.trans (apply_le_finsuppSpanNorm_toSpan v 0)
  linarith

/-- `toSpan ℝ` is *not* continuous from `(finsuppNonnegCone, coneSubspaceTopology finsuppSpanNorm)`
to `(Algebra.GrothendieckAddGroup finsuppNonnegCone, normTopology (coneNormExt finsuppSpanNorm))`
because `b_{k+1} → b_0` in `coneSubspaceTopology finsuppSpanNorm` while
`coneNormExt finsuppSpanNorm (toSpan ℝ b_{k+1} - toSpan ℝ b_0) ≥ 2`. -/
theorem not_continuous_toSpan_coneNormExt_finsuppSpanNorm :
    ¬ @Continuous finsuppNonnegCone (Algebra.GrothendieckAddGroup finsuppNonnegCone)
        (coneSubspaceTopology finsuppSpanNorm)
        (normTopology (coneNormExt finsuppSpanNorm)) (toSpan ℝ) := by
  intro hCont
  let _ : TopologicalSpace finsuppNonnegCone := coneSubspaceTopology finsuppSpanNorm
  let _ : TopologicalSpace (Algebra.GrothendieckAddGroup finsuppNonnegCone) :=
    normTopology (coneNormExt finsuppSpanNorm)
  have hTendsto :
      Filter.Tendsto (fun k : ℕ ↦ toSpan ℝ (finsuppConeBasis (k + 1))) Filter.atTop
        (@nhds _ (normTopology (coneNormExt finsuppSpanNorm))
          (toSpan ℝ (finsuppConeBasis 0))) :=
    (hCont.tendsto (finsuppConeBasis 0)).comp tendsto_finsuppConeBasis_coneSubspaceTopology
  obtain ⟨N, hN⟩ := (tendsto_atTop_normTopology_iff.mp hTendsto) 1 one_pos
  have hlt :
      coneNormExt finsuppSpanNorm
        (toSpan ℝ (finsuppConeBasis (N + 1)) - toSpan ℝ (finsuppConeBasis 0)) < 1 :=
    hN N le_rfl
  have hge :
      2 ≤ coneNormExt finsuppSpanNorm
        (toSpan ℝ (finsuppConeBasis (N + 1)) - toSpan ℝ (finsuppConeBasis 0)) :=
    two_le_coneNormExt_finsuppSpanNorm_sub_finsuppConeBasis N
  linarith

/-- On `finsuppNonnegCone`, `coneNormExt finsuppSpanNorm` induces a strictly finer subspace topology
than `finsuppSpanNorm`, even though the two norms take identical values at every point of the cone.
-/
theorem coneSubspaceTopology_coneNormExt_finsuppSpanNorm_ne :
    coneSubspaceTopology (coneNormExt finsuppSpanNorm) ≠ coneSubspaceTopology finsuppSpanNorm :=
  mt (continuous_toSpan_coneNormExt_iff_coneSubspaceTopology_eq finsuppSpanNorm).mpr
    not_continuous_toSpan_coneNormExt_finsuppSpanNorm

/-- Sharpness witness showing that the nonempty-interior hypothesis
$\mathrm{Int}_{\tau_{\mathbf{n}}}(F) \ne \emptyset$ cannot be dropped from the normed-cone
universal-topology identification: for the proper generating cone `finsuppNonnegCone` equipped with
the norm `finsuppSpanNorm`, `coneNormUnivTopology finsuppSpanNorm` is strictly coarser than
`normTopology (coneNormExt finsuppSpanNorm)`. -/
theorem coneNormUnivTopology_finsuppSpanNorm_ne_normTopology_coneNormExt :
    coneNormUnivTopology finsuppSpanNorm ≠ normTopology (coneNormExt finsuppSpanNorm) :=
  mt (coneNormUnivTopology_eq_coneNormExt_iff finsuppSpanNorm).mp
    not_continuous_toSpan_coneNormExt_finsuppSpanNorm

/-- Sharpness witness showing that the nonempty-interior hypothesis
$\mathrm{Int}_{\tau_{\mathbf{n}}}(F) \ne \emptyset$ cannot be dropped from the normed-cone
quotient-topology identification: for the proper generating cone `finsuppNonnegCone` equipped with
the norm `finsuppSpanNorm`, `coneNormQuotTopology finsuppSpanNorm` is strictly coarser than
`normTopology (coneNormExt finsuppSpanNorm)`. -/
theorem coneNormQuotTopology_finsuppSpanNorm_ne_normTopology_coneNormExt :
    coneNormQuotTopology finsuppSpanNorm ≠ normTopology (coneNormExt finsuppSpanNorm) :=
  mt (coneNormQuotTopology_eq_coneNormExt_iff finsuppSpanNorm).mp
    not_continuous_toSpan_coneNormExt_finsuppSpanNorm

end SharpnessWitness

/-! ### Nonempty-Interior Norm Topology Identification -/

section NonemptyInterior

/-- For any additively cancellative real linear cone `F` and any seminorm `n` on
`Algebra.GrothendieckAddGroup F` such that `Set.range (toSpan ℝ)` has nonempty interior in
`normTopology n`, the universal topology `coneNormUnivTopology n` coincides with `normTopology n`.
-/
theorem normTopology_eq_coneNormUnivTopology_of_nonempty_interior
    {F : Type*} [AddCommMonoid F] [IsCancelAdd F] [Module (Nonneg ℝ) F]
    {n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)}
    (hint : (@interior (Algebra.GrothendieckAddGroup F) (normTopology n)
      (Set.range (toSpan ℝ (F := F)))).Nonempty) :
    normTopology n = coneNormUnivTopology n :=
  let _ : TopologicalSpace F := coneSubspaceTopology n
  eq_univTopology_of_isEmbedding
    (isTopologicalAddGroup_normTopology n)
    (continuousSMul_normTopology n)
    (isEmbedding_toSpan_coneSubspaceTopology n)
    hint

/-- When `n` is a norm (`∀ x, n x = 0 → x = 0`) on `Algebra.GrothendieckAddGroup F` and
`Set.range (toSpan ℝ)` has nonempty interior in `normTopology n`, all four topologies
`normTopology n`, `coneNormUnivTopology n`, `coneNormQuotTopology n`, and
`normTopology (coneNormExt n)` on `Algebra.GrothendieckAddGroup F` coincide. -/
theorem normTopology_eq_all_of_nonempty_interior
    {F : Type*} [AddCommMonoid F] [Module (Nonneg ℝ) F]
    {n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)}
    (hn : ∀ x, n x = 0 → x = 0)
    (hint : (@interior (Algebra.GrothendieckAddGroup F) (normTopology n)
      (Set.range (toSpan ℝ (F := F)))).Nonempty) :
    normTopology n = coneNormUnivTopology n ∧
      coneNormUnivTopology n = coneNormQuotTopology n ∧
      coneNormQuotTopology n = normTopology (coneNormExt n) := by
  have hExt : normTopology (coneNormExt n) = normTopology n :=
    normTopology_coneNormExt_eq_of_nonempty_interior hn hint
  have h₁ : coneNormUnivTopology n ≤ normTopology n := coneNormUnivTopology_le_normTopology n
  have h₂ : coneNormQuotTopology n ≤ coneNormUnivTopology n :=
    coneNormQuotTopology_le_coneNormUnivTopology n
  have h₃ : normTopology (coneNormExt n) ≤ coneNormQuotTopology n :=
    normTopology_coneNormExt_le_coneNormQuotTopology n
  have hNU : normTopology n = coneNormUnivTopology n :=
    le_antisymm (hExt ▸ h₃.trans h₂) h₁
  have hUQ : coneNormUnivTopology n = coneNormQuotTopology n :=
    le_antisymm (h₁.trans (hExt ▸ h₃)) h₂
  have hQE : coneNormQuotTopology n = normTopology (coneNormExt n) :=
    le_antisymm (h₂.trans (h₁.trans hExt.symm.le)) h₃
  exact ⟨hNU, hUQ, hQE⟩

/-- When `n` is a norm (`∀ x, n x = 0 → x = 0`) on `Algebra.GrothendieckAddGroup F` and
`Set.range (toSpan ℝ)` has nonempty interior in `normTopology n`, the universal topology
`coneNormUnivTopology n` and quotient topology `coneNormQuotTopology n` coincide and both equal
`normTopology (coneNormExt n)`. -/
theorem coneNorm_topologies_eq_of_nonempty_interior
    {F : Type*} [AddCommMonoid F] [Module (Nonneg ℝ) F]
    {n : Seminorm ℝ (Algebra.GrothendieckAddGroup F)}
    (hn : ∀ x, n x = 0 → x = 0)
    (hint : (@interior (Algebra.GrothendieckAddGroup F) (normTopology n)
      (Set.range (toSpan ℝ (F := F)))).Nonempty) :
    coneNormUnivTopology n = coneNormQuotTopology n ∧
      coneNormUnivTopology n = normTopology (coneNormExt n) := by
  obtain ⟨_, hUQ, hQE⟩ := normTopology_eq_all_of_nonempty_interior hn hint
  exact ⟨hUQ, hUQ.trans hQE⟩

/-- Positive intended-domain benchmark on the quadrant `PointedCone.positive ℝ (Fin 2 → ℝ)` with
`quadrantSupSeminorm`: all four topologies on the Grothendieck span coincide, even though
`coneNormExt quadrantSupSeminorm ≠ quadrantSupSeminorm`. -/
theorem coneNorm_topologies_quadrantSupSeminorm :
    normTopology quadrantSupSeminorm = coneNormUnivTopology quadrantSupSeminorm ∧
      coneNormUnivTopology quadrantSupSeminorm = coneNormQuotTopology quadrantSupSeminorm ∧
      coneNormQuotTopology quadrantSupSeminorm =
        normTopology (coneNormExt quadrantSupSeminorm) :=
  normTopology_eq_all_of_nonempty_interior
    eq_zero_of_quadrantSupSeminorm_eq_zero quadrantSupSeminorm_interior_nonempty

end NonemptyInterior

end LinearCone

end Papers.arxiv_2508_17052
