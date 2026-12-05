module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: N. Dinh, M. A. Goberna, D. H. Long, and
M. Volle, "Robust generalized S-Procedure", arXiv:2512.22561 (v1),
https://arxiv.org/abs/2512.22561. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2512.22561/README.md.
-/

public import Papers.arxiv_2512_22561.Defs

/-!
# Conjugate Calculus and Basic Properties for the Robust Generalized $S$-Procedure

Algebraic, topological, relative-closedness, weak*-dual conjugation, and Fenchel–Moreau lemmas
supporting N. Dinh, M. A. Goberna, D. H. Long, and M. Volle, *Robust generalized S-Procedure*,
`arXiv:2512.22561v1`.

## Main declarations

- `Papers.«arxiv-2512.22561».LowerSemicontinuous.isClosed_realEpigraph`,
  `Papers.«arxiv-2512.22561».fst_image_realEpigraph_eq_effectiveDomain`,
  `Papers.«arxiv-2512.22561».epigraphProj_eq_image_realEpigraph`,
  `Papers.«arxiv-2512.22561».IsClosed.isClosedRegarding`,
  `Papers.«arxiv-2512.22561».Convex.isClosedConvexRegarding_iff_isClosedRegarding`,
  `Papers.«arxiv-2512.22561».StmtDetB.stmtDetA`, `Papers.«arxiv-2512.22561».StmtRobB.stmtRobA`,
  `Papers.«arxiv-2512.22561».primalConjugate_dualConjugate_eq_of_convex_lsc`,
  `Papers.«arxiv-2512.22561».rockafellianBiconjugate_eq_of_convex_lsc`,
  `Papers.«arxiv-2512.22561».convex_detConjEpigraphProj`,
  `Papers.«arxiv-2512.22561».IsProperConvexLsc.primalBiconjugate_eq`,
  `Papers.«arxiv-2512.22561».stmtRobBh_iff_stmtRobBhPrimal`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_22561

section Epigraph

variable {Z X Y U : Type*}

/-- The real epigraph is antitone with respect to the pointwise order on functions. -/
theorem realEpigraph_anti {G₁ G₂ : Z → EReal} (h : G₁ ≤ G₂) : realEpigraph G₂ ⊆ realEpigraph G₁ :=
  fun _ hp ↦ mem_realEpigraph_iff.2 ((h _).trans (mem_realEpigraph_iff.1 hp))

/-- If $G \colon Z \to \overline{\mathbb{R}}$ is lower semicontinuous, `realEpigraph G` is
closed. -/
theorem LowerSemicontinuous.isClosed_realEpigraph [TopologicalSpace Z] {G : Z → EReal}
    (hG : LowerSemicontinuous G) : IsClosed (realEpigraph G) := by
  have heq : realEpigraph G =
      (fun p : Z × ℝ ↦ (p.1, (p.2 : EReal))) ⁻¹' {p : Z × EReal | G p.1 ≤ p.2} :=
    Set.ext fun _ ↦ mem_realEpigraph_iff
  rw [heq]
  exact hG.isClosed_epigraph.preimage
    (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd))

/-- A point belongs to `effectiveDomain G` iff $G(z) \neq \top$. -/
theorem mem_effectiveDomain_iff_ne_top {G : Z →
    EReal} {z : Z} : z ∈ effectiveDomain G ↔ G z ≠ ⊤ := by
  rw [mem_effectiveDomain_iff, lt_top_iff_ne_top]

/-- The effective domain of $G$ is empty iff $G$ is identically $\top$. -/
theorem effectiveDomain_eq_empty_iff {G : Z → EReal} : effectiveDomain G = ∅ ↔ ∀ z, G z = ⊤ := by
  simp [Set.eq_empty_iff_forall_notMem]

/-- The effective domain of $G$ is nonempty iff $G(z) \neq \top$ for some $z$. -/
theorem effectiveDomain_nonempty_iff {G : Z → EReal} :
    (effectiveDomain G).Nonempty ↔ ∃ z, G z ≠ ⊤ := by
  simp [Set.Nonempty, lt_top_iff_ne_top]

/-- The projection of $\mathrm{epi}\,G$ onto $Z$ is $\mathrm{dom}\,G$. -/
theorem fst_image_realEpigraph_eq_effectiveDomain (G : Z → EReal) :
    Prod.fst '' realEpigraph G = effectiveDomain G := by
  ext z
  simp only [Set.mem_image, mem_realEpigraph_iff, Prod.exists, exists_and_right, exists_eq_right,
    mem_effectiveDomain_iff]
  exact ⟨fun ⟨r, hr⟩ ↦ hr.trans_lt (EReal.coe_lt_top r),
    fun hz ↦ ⟨(G z).toReal, EReal.le_coe_toReal hz.ne⟩⟩

/-- `epigraphProj G` is the image of `realEpigraph G` under $((x, y), r) \mapsto (y, r)$. -/
theorem epigraphProj_eq_image_realEpigraph (G : X × Y → EReal) :
    epigraphProj G = (fun q : (X × Y) × ℝ ↦ (q.1.2, q.2)) '' realEpigraph G := by
  ext ⟨y, r⟩; simp [Prod.ext_iff]

/-- The projected epigraph $\mathcal{G}$ is empty iff $\mathrm{dom}\,G$ is empty. -/
theorem epigraphProj_eq_empty_iff {G : X × Y → EReal} :
    epigraphProj G = ∅ ↔ effectiveDomain G = ∅ := by
  rw [effectiveDomain_eq_empty_iff, Set.eq_empty_iff_forall_notMem]
  simp only [mem_epigraphProj_iff, Prod.forall, not_exists, not_le]
  refine ⟨fun h x y ↦ ?_, fun h y r x ↦ ?_⟩
  · by_contra hne
    exact (h y (G (x, y)).toReal x).not_ge (EReal.le_coe_toReal hne)
  · rw [h x y]; exact EReal.coe_lt_top r

/-- The projected epigraph $\mathcal{G}$ is nonempty iff $\mathrm{dom}\,G$ is nonempty. -/
theorem epigraphProj_nonempty_iff {G : X × Y → EReal} :
    (epigraphProj G).Nonempty ↔ (effectiveDomain G).Nonempty := by
  rw [Set.nonempty_iff_ne_empty, Set.nonempty_iff_ne_empty, not_iff_not, epigraphProj_eq_empty_iff]

/-- The projected epigraph of $\sup_{u \in U} F_u$ lies in $\bigcap_{u \in U} \mathcal{F}_u$. -/
theorem epigraphProj_iSup_subset_iInter (F : U → X × Y → EReal) :
    epigraphProj (fun xy ↦ ⨆ u : U, F u xy) ⊆ ⋂ u : U, epigraphProj (F u) := by
  rintro ⟨y, r⟩ h
  rcases mem_epigraphProj_iff.1 h with ⟨x, hx⟩
  rw [iSup_le_iff] at hx
  exact Set.mem_iInter.2 fun u ↦ mem_epigraphProj_iff.2 ⟨x, hx u⟩

/-- Over a nonempty $U$, the projected epigraph of $u \mapsto G$ equals `epigraphProj G`. -/
theorem epigraphProj_const_iSup_eq [Nonempty U] (G : X × Y → EReal) :
    epigraphProj (fun xy ↦ ⨆ _ : U, G xy) = epigraphProj G := by simp

/-- Over a singleton $U$, the projected epigraph of $\sup_u F_u$ equals
$\bigcap_u \mathcal{F}_u$. -/
theorem epigraphProj_iSup_eq_iInter_of_unique [Unique U] (F : U → X × Y → EReal) :
    epigraphProj (fun xy ↦ ⨆ u : U, F u xy) = ⋂ u : U, epigraphProj (F u) := by
  ext ⟨y, r⟩; simp [ciSup_unique, Unique.forall_iff]

end Epigraph

section Cones

/-- Every positive multiple of an element of $C$ is a nonnegative multiple. -/
theorem posCone_subset_nonnegCone {E : Type*} [SMul ℝ E] (C : Set E) : posCone C ⊆ nonnegCone C :=
  fun _ h ↦ let ⟨θ, hθ, c, hc, hzc⟩ :=
    mem_posCone_iff.1 h; mem_nonnegCone_iff.2 ⟨θ, hθ.le, c, hc, hzc⟩

@[simp] theorem posCone_empty {E : Type*} [SMul ℝ E] : posCone (∅ : Set E) = ∅ := by ext z; simp
@[simp] theorem nonnegCone_empty {E : Type*} [SMul ℝ E] : nonnegCone (∅ : Set E) = ∅ := by
  ext z; simp

/-- `posCone` is monotone with respect to set inclusion. -/
theorem posCone_mono {E : Type*} [SMul ℝ E] {C₁ C₂ : Set E} (h : C₁ ⊆ C₂) :
    posCone C₁ ⊆ posCone C₂ :=
  fun _ h' ↦ let ⟨θ, hθ, c, hc, hzc⟩ :=
    mem_posCone_iff.1 h'; mem_posCone_iff.2 ⟨θ, hθ, c, h hc, hzc⟩

/-- `nonnegCone` is monotone with respect to set inclusion. -/
theorem nonnegCone_mono {E : Type*} [SMul ℝ E] {C₁ C₂ : Set E} (h : C₁ ⊆ C₂) :
    nonnegCone C₁ ⊆ nonnegCone C₂ :=
  fun _ h' ↦
    let ⟨θ, hθ, c, hc, hzc⟩ := mem_nonnegCone_iff.1 h'
    mem_nonnegCone_iff.2 ⟨θ, hθ, c, h hc, hzc⟩

/-- Every subset $C$ is contained in $\mathbb{R}_+^\ast C$ via $\theta = 1$. -/
theorem subset_posCone {E : Type*} [MulAction ℝ E] (C : Set E) : C ⊆ posCone C :=
  fun c hc ↦ mem_posCone_iff.2 ⟨1, zero_lt_one, c, hc, one_smul ℝ c⟩

/-- Every subset $C$ is contained in $\mathbb{R}_+ C$ via $\theta = 1$. -/
theorem subset_nonnegCone {E : Type*} [MulAction ℝ E] (C : Set E) : C ⊆ nonnegCone C :=
  (subset_posCone C).trans (posCone_subset_nonnegCone C)

/-- `posCone C` is closed under scaling by positive real scalars. -/
theorem smul_mem_posCone {E : Type*} [MulAction ℝ E] {C : Set E} {t : ℝ} {z : E}
    (ht : 0 < t) (hz : z ∈ posCone C) : t • z ∈ posCone C := by
  rcases mem_posCone_iff.1 hz with ⟨θ, hθ, c, hc, rfl⟩
  exact mem_posCone_iff.2 ⟨t * θ, mul_pos ht hθ, c, hc, mul_smul t θ c⟩

/-- `nonnegCone C` is closed under scaling by nonnegative real scalars. -/
theorem smul_mem_nonnegCone {E : Type*} [MulAction ℝ E] {C : Set E} {t : ℝ} {z : E}
    (ht : 0 ≤ t) (hz : z ∈ nonnegCone C) : t • z ∈ nonnegCone C := by
  rcases mem_nonnegCone_iff.1 hz with ⟨θ, hθ, c, hc, rfl⟩
  exact mem_nonnegCone_iff.2 ⟨t * θ, mul_nonneg ht hθ, c, hc, mul_smul t θ c⟩

/-- If $C$ is nonempty, then $0 \in \mathbb{R}_+ C$. -/
theorem zero_mem_nonnegCone_of_nonempty {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {C : Set E} (hC : C.Nonempty) : (0 : E) ∈ nonnegCone C := by
  rcases hC with ⟨c, hc⟩; exact mem_nonnegCone_iff.2 ⟨0, le_rfl, c, hc, zero_smul ℝ c⟩

/-- A nonzero vector belongs to $\mathbb{R}_+ C$ iff it belongs to $\mathbb{R}_+^\ast C$. -/
theorem mem_nonnegCone_iff_mem_posCone_of_ne_zero {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {C : Set E} {z : E} (hz : z ≠ 0) : z ∈ nonnegCone C ↔ z ∈ posCone C := by
  refine ⟨fun h ↦ ?_, fun h ↦ posCone_subset_nonnegCone C h⟩
  rcases mem_nonnegCone_iff.1 h with ⟨θ, hθ, c, hc, hzc⟩
  refine mem_posCone_iff.2 ⟨θ, hθ.lt_of_ne' ?_, c, hc, hzc⟩
  rintro rfl; rw [zero_smul] at hzc; exact hz hzc.symm

end Cones

section ClosedRegarding

/-- $C$ is closed regarding $D$ iff $\overline{C} \cap D \subseteq C$. -/
theorem isClosedRegarding_iff_subset {α : Type*} [TopologicalSpace α] {C D : Set α} :
    IsClosedRegarding C D ↔ closure C ∩ D ⊆ C := by
  rw [isClosedRegarding_iff, Set.Subset.antisymm_iff]
  exact ⟨fun h ↦ h.1.trans Set.inter_subset_left,
    fun h ↦ ⟨Set.subset_inter h Set.inter_subset_right,
      Set.inter_subset_inter_left D subset_closure⟩⟩

/-- $C$ is closed regarding $\{x\}$ iff $x \in \overline{C}$ implies $x \in C$. -/
@[simp, grind =]
theorem isClosedRegarding_singleton_iff {α : Type*} [TopologicalSpace α] {C : Set α} {x : α} :
    IsClosedRegarding C {x} ↔ (x ∈ closure C → x ∈ C) := by
  rw [isClosedRegarding_iff_subset]; exact ⟨fun h hx ↦ h ⟨hx, rfl⟩, fun h _ ⟨hy, rfl⟩ ↦ h hy⟩

/-- Every closed set is closed regarding any subset $D$. -/
theorem IsClosed.isClosedRegarding {α : Type*} [TopologicalSpace α] {C : Set α}
    (hC : IsClosed C) (D : Set α) : IsClosedRegarding C D := by
  rw [isClosedRegarding_iff, hC.closure_eq]

variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]

/-- $C$ is closed convex regarding $D$ iff $\overline{\mathrm{co}}\,C \cap D \subseteq C$. -/
theorem isClosedConvexRegarding_iff_subset {C D : Set E} :
    IsClosedConvexRegarding C D ↔ closure (convexHull ℝ C) ∩ D ⊆ C := by
  rw [isClosedConvexRegarding_iff, Set.Subset.antisymm_iff]
  exact ⟨fun h ↦ h.1.trans Set.inter_subset_left,
    fun h ↦ ⟨Set.subset_inter h Set.inter_subset_right,
    Set.inter_subset_inter_left D ((subset_convexHull ℝ C).trans subset_closure)⟩⟩

/-- $C$ is closed convex regarding $\{x\}$ iff $x \in \overline{\mathrm{co}}\,C$ implies
$x \in C$. -/
@[simp, grind =]
theorem isClosedConvexRegarding_singleton_iff {C : Set E} {x : E} :
    IsClosedConvexRegarding C {x} ↔ (x ∈ closure (convexHull ℝ C) → x ∈ C) := by
  rw [isClosedConvexRegarding_iff_subset]; exact ⟨fun h hx ↦ h ⟨hx, rfl⟩, fun h _ ⟨hy, rfl⟩ ↦ h hy⟩

/-- When $C$ is convex, closed-convexity regarding $D$ coincides with closedness regarding $D$. -/
theorem Convex.isClosedConvexRegarding_iff_isClosedRegarding {C D : Set E}
    (hC : Convex ℝ C) : IsClosedConvexRegarding C D ↔ IsClosedRegarding C D := by
  rw [isClosedConvexRegarding_iff, isClosedRegarding_iff, hC.convexHull_eq]

/-- If $\overline{C}$ is convex, then $\overline{\mathrm{co}}\,C = \overline{C}$. -/
theorem closure_convexHull_eq_closure_of_convex_closure {C : Set E} (hC : Convex ℝ (closure C)) :
    closure (convexHull ℝ C) = closure C :=
  le_antisymm (isClosed_closure.closure_subset_iff.2 (convexHull_min subset_closure hC))
    (closure_mono (subset_convexHull ℝ C))

/-- When $\overline{C}$ is convex, $C$ is closed convex regarding $D$ iff closed regarding $D$. -/
theorem isClosedConvexRegarding_iff_isClosedRegarding_of_convex_closure {C D : Set E}
    (hC : Convex ℝ (closure C)) : IsClosedConvexRegarding C D ↔ IsClosedRegarding C D := by
  rw [isClosedConvexRegarding_iff, isClosedRegarding_iff,
    closure_convexHull_eq_closure_of_convex_closure hC]

end ClosedRegarding

section SProcedureBasic

/-- Over a nonempty $U$, $(\mathfrak{A})$ for $u \mapsto G$ is equivalent to $(\mathbb{A})$ for
$G$. -/
theorem stmtRobA_const_iff {U X Y : Type*} [Zero Y] [Nonempty U] {G : X × Y → EReal} :
    StmtRobA (fun _ : U ↦ G) ↔ StmtDetA G := by simp [stmtRobA_iff, stmtDetA_iff]

/-- Over a singleton $U$, $(\mathfrak{A})$ for $F$ is equivalent to $(\mathbb{A})$ for
$F_{\mathrm{default}}$. -/
theorem stmtRobA_unique_iff {U X Y : Type*} [Zero Y] [Unique U] {F : U → X × Y → EReal} :
    StmtRobA F ↔ StmtDetA (F default) := by simp [stmtRobA_iff, stmtDetA_iff, ciSup_unique]

variable {U X Y : Type*} [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y]

/-- Statement $(\mathbb{B})$ implies statement $(\mathbb{A})$ by evaluating at $y = 0_Y$. -/
theorem StmtDetB.stmtDetA {F : X × Y → EReal} (h : StmtDetB F) : StmtDetA F := by
  rcases stmtDetB_iff.1 h with ⟨l, hl⟩; refine stmtDetA_iff.2 fun x ↦ ?_; simpa using hl x 0

/-- The $S_F$-procedure is valid iff $(\mathbb{A}) \Longrightarrow (\mathbb{B})$. -/
theorem isValidSProcedure_iff_imp {F : X × Y → EReal} :
    IsValidSProcedure F ↔ (StmtDetA F → StmtDetB F) := by
  rw [isValidSProcedure_iff]; exact ⟨Iff.mp, fun h ↦ ⟨h, StmtDetB.stmtDetA⟩⟩

/-- Statement $(\mathfrak{B})$ holds for $\{F_u\}$ iff $(\mathbb{B})$ holds for some $F_u$. -/
theorem stmtRobB_iff_exists_stmtDetB {F : U → X × Y → EReal} :
    StmtRobB F ↔ ∃ u : U, StmtDetB (F u) := by rw [stmtRobB_iff]; simp only [stmtDetB_iff]

/-- Statement $(\mathfrak{B})$ implies statement $(\mathfrak{A})$ by evaluating at $y = 0_Y$. -/
theorem StmtRobB.stmtRobA {F : U → X × Y → EReal} (h : StmtRobB F) : StmtRobA F := by
  rcases stmtRobB_iff.1 h with ⟨u, l, hl⟩
  refine stmtRobA_iff.2 fun x ↦ ?_
  have h0 : (0 : EReal) ≤ F u (x, 0) := by simpa using hl x 0
  exact h0.trans (le_iSup (fun u' : U ↦ F u' (x, 0)) u)

/-- The robust $S$-procedure is valid iff $(\mathfrak{A}) \Longrightarrow (\mathfrak{B})$. -/
theorem isValidRobustSProcedure_iff_imp {F : U → X × Y → EReal} :
    IsValidRobustSProcedure F ↔ (StmtRobA F → StmtRobB F) := by
  rw [isValidRobustSProcedure_iff]; exact ⟨Iff.mp, fun h ↦ ⟨h, StmtRobB.stmtRobA⟩⟩

/-- Over a nonempty $U$, $(\mathfrak{B})$ for $u \mapsto G$ is equivalent to $(\mathbb{B})$ for
$G$. -/
theorem stmtRobB_const_iff [Nonempty U] {G : X × Y → EReal} :
    StmtRobB (fun _ : U ↦ G) ↔ StmtDetB G := by simp [stmtRobB_iff_exists_stmtDetB]

/-- Over a nonempty $U$, the robust $S$-procedure for $u \mapsto G$ is valid iff $S_G$ is
valid. -/
theorem isValidRobustSProcedure_const_iff [Nonempty U] {G : X × Y → EReal} :
    IsValidRobustSProcedure (fun _ : U ↦ G) ↔ IsValidSProcedure G := by
  rw [isValidRobustSProcedure_iff, isValidSProcedure_iff, stmtRobA_const_iff, stmtRobB_const_iff]

/-- Over a singleton $U$, $(\mathfrak{B})$ for $F$ is equivalent to $(\mathbb{B})$ for
$F_{\mathrm{default}}$. -/
theorem stmtRobB_unique_iff [Unique U] {F : U → X × Y → EReal} :
    StmtRobB F ↔ StmtDetB (F default) := by simp [stmtRobB_iff_exists_stmtDetB, Unique.exists_iff]

/-- Over a singleton $U$, the robust $S$-procedure for $F$ is valid iff $S_{F_{\mathrm{default}}}$
is valid. -/
theorem isValidRobustSProcedure_unique_iff [Unique U] {F : U → X × Y → EReal} :
    IsValidRobustSProcedure F ↔ IsValidSProcedure (F default) := by
  rw [isValidRobustSProcedure_iff, isValidSProcedure_iff, stmtRobA_unique_iff, stmtRobB_unique_iff]

end SProcedureBasic

section Pairings

/-- Every continuous linear functional on $E$ is represented in `WeakDual ℝ E`. -/
theorem exists_weakDualPairing_eq {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    (ℓ : E →L[ℝ] ℝ) : ∃ x' : WeakDual ℝ E, ∀ x : E, weakDualPairing E x x' = ℓ x :=
  ⟨StrongDual.toWeakDual ℓ, fun _ ↦ weakDualPairing_apply _ _⟩

/-- Every continuous linear functional on $X \times Y$ is represented in
`WeakDual ℝ X × WeakDual ℝ Y`. -/
theorem exists_prodWeakDualPairing_eq {X Y : Type*} [AddCommMonoid X] [Module ℝ X]
    [TopologicalSpace X] [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y]
    (ℓ : (X × Y) →L[ℝ] ℝ) :
    ∃ q : WeakDual ℝ X × WeakDual ℝ Y, ∀ p : X × Y, prodWeakDualPairing X Y p q = ℓ p := by
  refine ⟨(StrongDual.toWeakDual (ℓ.comp (ContinuousLinearMap.inl ℝ X Y)),
      StrongDual.toWeakDual (ℓ.comp (ContinuousLinearMap.inr ℝ X Y))), fun ⟨x, y⟩ ↦ ?_⟩
  have hxy : ((x, y) : X × Y) = (x, 0) + (0, y) := by simp
  conv_rhs => rw [hxy, map_add]
  rw [prodWeakDualPairing_apply]; rfl

end Pairings

section PrimalDualConjugates

variable {X : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]

/-- Upper-bound characterization of `primalConjugate`. -/
theorem primalConjugate_le_iff {f : X → EReal} {x' : WeakDual ℝ X} {a : EReal} :
    primalConjugate f x' ≤ a ↔ ∀ x : X, (x' x : EReal) - f x ≤ a := by
  rw [primalConjugate_def, TauCeti.fenchelConjugate_le_iff]; simp only [weakDualPairing_apply]

/-- Upper-bound characterization of `dualConjugate`. -/
theorem dualConjugate_le_iff {g : WeakDual ℝ X → EReal} {x : X} {a : EReal} :
    dualConjugate g x ≤ a ↔ ∀ x' : WeakDual ℝ X, (x' x : EReal) - g x' ≤ a := by
  rw [dualConjugate_def, TauCeti.fenchelConjugate_le_iff]
  simp only [LinearMap.flip_apply, weakDualPairing_apply]

/-- The Fenchel–Young inequality $\langle x', x \rangle - f(x) \le f^\ast(x')$. -/
theorem sub_le_primalConjugate (f : X → EReal) (x : X) (x' : WeakDual ℝ X) :
    (x' x : EReal) - f x ≤ primalConjugate f x' := by
  rw [primalConjugate_def]
  simpa only [weakDualPairing_apply] using
    TauCeti.sub_le_fenchelConjugate (weakDualPairing X) f x x'

/-- The Fenchel–Young inequality $\langle x', x \rangle - g(x') \le g^\ast(x)$. -/
theorem sub_le_dualConjugate (g : WeakDual ℝ X → EReal) (x' : WeakDual ℝ X) (x : X) :
    (x' x : EReal) - g x' ≤ dualConjugate g x := by
  rw [dualConjugate_def]
  simpa only [LinearMap.flip_apply, weakDualPairing_apply] using
    TauCeti.sub_le_fenchelConjugate (weakDualPairing X).flip g x' x

/-- Galois-connection equivalence $f^\ast \le g \iff g^\ast \le f$. -/
theorem primalConjugate_le_iff_dualConjugate_le {f : X → EReal} {g : WeakDual ℝ X → EReal} :
    primalConjugate f ≤ g ↔ dualConjugate g ≤ f := by
  rw [primalConjugate_def, dualConjugate_def]
  exact TauCeti.fenchelConjugate_le_iff_fenchelConjugate_flip_le (weakDualPairing X)

/-- `primalConjugate` reverses pointwise order. -/
theorem primalConjugate_antitone : Antitone (primalConjugate (X := X)) := by
  intro f₁ f₂ h x'; rw [primalConjugate_def, primalConjugate_def]
  exact TauCeti.fenchelConjugate_antitone (weakDualPairing X) h x'

/-- `dualConjugate` reverses pointwise order. -/
theorem dualConjugate_antitone : Antitone (dualConjugate (X := X)) := by
  intro g₁ g₂ h x; rw [dualConjugate_def, dualConjugate_def]
  exact TauCeti.fenchelConjugate_antitone (weakDualPairing X).flip h x

/-- `primalBiconjugate` preserves pointwise order. -/
theorem primalBiconjugate_mono : Monotone (primalBiconjugate (X := X)) := by
  intro f₁ f₂ h x; rw [primalBiconjugate_def, primalBiconjugate_def]
  exact dualConjugate_antitone (primalConjugate_antitone h) x

/-- The biconjugate inequality $f^{\ast\ast} \le f$. -/
theorem primalBiconjugate_le (f : X → EReal) : primalBiconjugate f ≤ f := by
  rw [primalBiconjugate_def, dualConjugate_def, primalConjugate_def]
  exact TauCeti.fenchelConjugate_flip_fenchelConjugate_le (weakDualPairing X) f

/-- The dual biconjugate inequality $(g^\ast)^\ast \le g$. -/
theorem primalConjugate_dualConjugate_le (g : WeakDual ℝ X → EReal) :
    primalConjugate (dualConjugate g) ≤ g := by
  rw [primalConjugate_def, dualConjugate_def]
  exact TauCeti.fenchelConjugate_flip_fenchelConjugate_le (weakDualPairing X).flip g

/-- Triple-conjugate identity $(f^{\ast\ast})^\ast = f^\ast$. -/
@[simp] theorem primalConjugate_primalBiconjugate (f : X → EReal) :
    primalConjugate (primalBiconjugate f) = primalConjugate f := by
  simp only [primalConjugate_def, primalBiconjugate_def, dualConjugate_def]
  exact TauCeti.fenchelConjugate_fenchelConjugate_flip_fenchelConjugate (weakDualPairing X) f

/-- Triple-conjugate identity $((g^\ast)^\ast)^\ast = g^\ast$. -/
@[simp] theorem dualConjugate_primalConjugate_dualConjugate (g : WeakDual ℝ X → EReal) :
    dualConjugate (primalConjugate (dualConjugate g)) = dualConjugate g := by
  simp only [dualConjugate_def, primalConjugate_def]
  exact TauCeti.fenchelConjugate_fenchelConjugate_flip_fenchelConjugate (weakDualPairing X).flip g

@[simp] theorem primalConjugate_eq_bot_iff {f : X → EReal} {x' : WeakDual ℝ X} :
    primalConjugate f x' = ⊥ ↔ ∀ x, f x = ⊤ := by
  rw [primalConjugate_def]; exact TauCeti.fenchelConjugate_eq_bot_iff (weakDualPairing X)

@[simp] theorem dualConjugate_eq_bot_iff {g : WeakDual ℝ X → EReal} {x : X} :
    dualConjugate g x = ⊥ ↔ ∀ x', g x' = ⊤ := by
  rw [dualConjugate_def]; exact TauCeti.fenchelConjugate_eq_bot_iff (weakDualPairing X).flip

@[simp] theorem primalConjugate_top (x' : WeakDual ℝ X) : primalConjugate (⊤ : X →
  EReal) x' = ⊥ := by
  rw [primalConjugate_def]; exact TauCeti.fenchelConjugate_top (weakDualPairing X) x'

@[simp] theorem dualConjugate_top (x : X) : dualConjugate (⊤ : WeakDual ℝ X → EReal) x = ⊥ := by
  rw [dualConjugate_def]; exact TauCeti.fenchelConjugate_top (weakDualPairing X).flip x

/-- The real epigraph $\mathrm{epi}\,f^\ast \subseteq X^\ast \times \mathbb{R}$ is convex. -/
theorem convex_realEpigraph_primalConjugate (f : X → EReal) :
    Convex ℝ (realEpigraph (primalConjugate f)) := by
  rw [realEpigraph_def, primalConjugate_def]
  exact TauCeti.convex_epigraph_fenchelConjugate (weakDualPairing X) f

/-- The real epigraph $\mathrm{epi}\,g^\ast \subseteq X \times \mathbb{R}$ is convex. -/
theorem convex_realEpigraph_dualConjugate (g : WeakDual ℝ X → EReal) :
    Convex ℝ (realEpigraph (dualConjugate g)) := by
  rw [realEpigraph_def, dualConjugate_def]
  exact TauCeti.convex_epigraph_fenchelConjugate (weakDualPairing X).flip g

/-- Every conjugate $f^\ast$ is weak*-lower semicontinuous on `WeakDual ℝ X`. -/
theorem lowerSemicontinuous_primalConjugate (f : X → EReal) :
    LowerSemicontinuous (primalConjugate f) := by
  rw [primalConjugate_def]
  refine TauCeti.lowerSemicontinuous_fenchelConjugate (weakDualPairing X) (fun x ↦ ?_) f
  have hc : Continuous (fun x' : WeakDual ℝ X ↦ x' x) := WeakDual.eval_continuous (𝕜 := ℝ) x
  convert hc using 1; ext x'; exact weakDualPairing_apply x x'

/-- The real epigraph $\mathrm{epi}\,f^\ast$ is weak*-closed in `WeakDual ℝ X × ℝ`. -/
theorem isClosed_realEpigraph_primalConjugate (f : X → EReal) :
    IsClosed (realEpigraph (primalConjugate f)) :=
  LowerSemicontinuous.isClosed_realEpigraph (lowerSemicontinuous_primalConjugate f)

/-- Every dual conjugate $g^\ast$ is lower semicontinuous on $X$. -/
theorem lowerSemicontinuous_dualConjugate (g : WeakDual ℝ X → EReal) :
    LowerSemicontinuous (dualConjugate g) := by
  rw [dualConjugate_def]
  refine TauCeti.lowerSemicontinuous_fenchelConjugate (weakDualPairing X).flip (fun x' ↦ ?_) g
  have hc : Continuous (fun x : X ↦ x' x) := map_continuous x'
  convert hc using 1; ext x; exact weakDualPairing_apply x x'

/-- The real epigraph $\mathrm{epi}\,g^\ast$ is closed in $X \times \mathbb{R}$. -/
theorem isClosed_realEpigraph_dualConjugate (g : WeakDual ℝ X → EReal) :
    IsClosed (realEpigraph (dualConjugate g)) :=
  LowerSemicontinuous.isClosed_realEpigraph (lowerSemicontinuous_dualConjugate g)

end PrimalDualConjugates

section WeakDualFenchelMoreau

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

/-- **Weak* Fenchel–Moreau theorem**: if $g \colon X^\ast \to \overline{\mathbb{R}}$ has convex
real epigraph, is weak*-lower semicontinuous, and never takes $\bot$, then $(g^\ast)^\ast = g$. -/
theorem primalConjugate_dualConjugate_eq_of_convex_lsc {g : WeakDual ℝ X → EReal}
    (hg : Convex ℝ (realEpigraph g)) (hlsc : LowerSemicontinuous g) (hbot : ∀ x', g x' ≠ ⊥) :
    primalConjugate (dualConjugate g) = g := by
  rw [realEpigraph_def] at hg
  rw [primalConjugate_def, dualConjugate_def]
  exact TauCeti.fenchelConjugate_flip_fenchelConjugate_eq (B := (weakDualPairing X).flip)
    (fun ℓ ↦ WeakDual.exists_forall_apply_eq_apply ℓ |>.imp fun _ hx φ ↦ by
      simpa only [LinearMap.flip_apply, weakDualPairing_apply] using (hx φ).symm)
    hg hlsc hbot

end WeakDualFenchelMoreau

section RockafellianConjugates

variable {X Y : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
  [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y]

/-- Upper-bound characterization of `rockafellianConjugate`. -/
theorem rockafellianConjugate_le_iff {G : X × Y → EReal} {q : WeakDual ℝ X × WeakDual ℝ Y}
    {a : EReal} :
    rockafellianConjugate G q ≤ a ↔ ∀ p : X × Y, ((q.1 p.1 + q.2 p.2 : ℝ) : EReal) - G p ≤ a := by
  rw [rockafellianConjugate_def,
    TauCeti.fenchelConjugate_le_iff]; simp only [prodWeakDualPairing_apply]

/-- Upper-bound characterization of `rockafellianBiconjugate`. -/
theorem rockafellianBiconjugate_le_iff {G : X × Y → EReal} {p : X × Y} {a : EReal} :
    rockafellianBiconjugate G p ≤ a ↔
      ∀ q : WeakDual ℝ X × WeakDual ℝ Y,
        ((q.1 p.1 + q.2 p.2 : ℝ) : EReal) - rockafellianConjugate G q ≤ a := by
  rw [rockafellianBiconjugate_def, TauCeti.fenchelConjugate_le_iff]
  simp only [LinearMap.flip_apply, prodWeakDualPairing_apply]

/-- Fenchel–Young inequality for `rockafellianConjugate`. -/
theorem sub_le_rockafellianConjugate (G : X × Y → EReal) (p : X × Y)
    (q : WeakDual ℝ X × WeakDual ℝ Y) :
    ((q.1 p.1 + q.2 p.2 : ℝ) : EReal) - G p ≤ rockafellianConjugate G q := by
  rw [rockafellianConjugate_def]
  simpa only [prodWeakDualPairing_apply] using
    TauCeti.sub_le_fenchelConjugate (prodWeakDualPairing X Y) G p q

/-- Fenchel–Young inequality for `rockafellianBiconjugate`. -/
theorem sub_le_rockafellianBiconjugate (G : X × Y → EReal) (q : WeakDual ℝ X × WeakDual ℝ Y)
    (p : X × Y) :
    ((q.1 p.1 + q.2 p.2 : ℝ) : EReal) - rockafellianConjugate G q ≤
      rockafellianBiconjugate G p := by
  rw [rockafellianBiconjugate_def]
  simpa only [LinearMap.flip_apply, prodWeakDualPairing_apply] using
    TauCeti.sub_le_fenchelConjugate (prodWeakDualPairing X Y).flip (rockafellianConjugate G) q p

/-- `rockafellianConjugate` reverses pointwise order. -/
theorem rockafellianConjugate_antitone : Antitone (rockafellianConjugate (X := X) (Y := Y)) := by
  intro G₁ G₂ h q; rw [rockafellianConjugate_def, rockafellianConjugate_def]
  exact TauCeti.fenchelConjugate_antitone (prodWeakDualPairing X Y) h q

/-- `rockafellianBiconjugate` preserves pointwise order. -/
theorem rockafellianBiconjugate_mono : Monotone (rockafellianBiconjugate (X := X) (Y := Y)) := by
  intro G₁ G₂ h p; rw [rockafellianBiconjugate_def, rockafellianBiconjugate_def]
  exact TauCeti.fenchelConjugate_antitone (prodWeakDualPairing X Y).flip
    (rockafellianConjugate_antitone h) p

/-- The biconjugate inequality $G^{\ast\ast} \le G$. -/
theorem rockafellianBiconjugate_le (G : X × Y → EReal) : rockafellianBiconjugate G ≤ G := by
  rw [rockafellianBiconjugate_def, rockafellianConjugate_def]
  exact TauCeti.fenchelConjugate_flip_fenchelConjugate_le (prodWeakDualPairing X Y) G

/-- Triple-conjugate identity $(G^{\ast\ast})^\ast = G^\ast$. -/
@[simp] theorem rockafellianConjugate_rockafellianBiconjugate (G : X × Y → EReal) :
    rockafellianConjugate (rockafellianBiconjugate G) = rockafellianConjugate G := by
  simp only [rockafellianConjugate_def, rockafellianBiconjugate_def]
  exact TauCeti.fenchelConjugate_fenchelConjugate_flip_fenchelConjugate (prodWeakDualPairing X Y) G

/-- The real epigraph $\mathrm{epi}\,G^\ast$ is convex. -/
theorem convex_realEpigraph_rockafellianConjugate (G : X × Y → EReal) :
    Convex ℝ (realEpigraph (rockafellianConjugate G)) := by
  rw [realEpigraph_def, rockafellianConjugate_def]
  exact TauCeti.convex_epigraph_fenchelConjugate (prodWeakDualPairing X Y) G

/-- The real epigraph $\mathrm{epi}\,G^{\ast\ast}$ is convex. -/
theorem convex_realEpigraph_rockafellianBiconjugate (G : X × Y → EReal) :
    Convex ℝ (realEpigraph (rockafellianBiconjugate G)) := by
  rw [realEpigraph_def, rockafellianBiconjugate_def]
  exact TauCeti.convex_epigraph_fenchelConjugate (prodWeakDualPairing X Y).flip
    (rockafellianConjugate G)

/-- Every Rockafellian conjugate $G^\ast$ is weak*-lower semicontinuous. -/
theorem lowerSemicontinuous_rockafellianConjugate (G : X × Y → EReal) :
    LowerSemicontinuous (rockafellianConjugate G) := by
  rw [rockafellianConjugate_def]
  refine TauCeti.lowerSemicontinuous_fenchelConjugate (prodWeakDualPairing X Y) (fun p ↦ ?_) G
  have hc : Continuous (fun q : WeakDual ℝ X × WeakDual ℝ Y ↦ q.1 p.1 + q.2 p.2) :=
    ((WeakDual.eval_continuous (𝕜 := ℝ) p.1).comp continuous_fst).add
      ((WeakDual.eval_continuous (𝕜 := ℝ) p.2).comp continuous_snd)
  convert hc using 1; ext q; exact prodWeakDualPairing_apply p q

/-- The real epigraph $\mathrm{epi}\,G^\ast$ is weak*-closed. -/
theorem isClosed_realEpigraph_rockafellianConjugate (G : X × Y → EReal) :
    IsClosed (realEpigraph (rockafellianConjugate G)) :=
  LowerSemicontinuous.isClosed_realEpigraph (lowerSemicontinuous_rockafellianConjugate G)

end RockafellianConjugates

section RockafellianFenchelMoreau

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
  [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y]

/-- **Fenchel–Moreau theorem for Rockafellians**: on real locally convex spaces $X$ and $Y$, if
$G \colon X \times Y \to \overline{\mathbb{R}}$ has convex real epigraph, is lower semicontinuous,
and never takes $\bot$, then $G^{\ast\ast} = G$. -/
theorem rockafellianBiconjugate_eq_of_convex_lsc {G : X × Y → EReal}
    (hG : Convex ℝ (realEpigraph G)) (hlsc : LowerSemicontinuous G) (hbot : ∀ p, G p ≠ ⊥) :
    rockafellianBiconjugate G = G := by
  rw [realEpigraph_def] at hG
  rw [rockafellianBiconjugate_def, rockafellianConjugate_def]
  exact TauCeti.fenchelConjugate_flip_fenchelConjugate_eq exists_prodWeakDualPairing_eq hG hlsc hbot

end RockafellianFenchelMoreau

section RobustDualObjects

variable {U X Y : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
  [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y]

/-- Over a nonempty $U$, `conjEpigraphProj` of $u \mapsto G$ equals `detConjEpigraphProj G`. -/
theorem conjEpigraphProj_const_eq [Nonempty U] (G : X × Y → EReal) :
    conjEpigraphProj (fun _ : U ↦ G) = detConjEpigraphProj G := by ext p; simp

/-- Over a singleton $U$, `conjEpigraphProj F` equals `detConjEpigraphProj (F default)`. -/
theorem conjEpigraphProj_unique_eq [Unique U] (F : U → X × Y → EReal) :
    conjEpigraphProj F = detConjEpigraphProj (F default) := by ext p; simp [Unique.exists_iff]

/-- `detConjEpigraphProj G` is the projection of $\mathrm{epi}\,G^\ast$ onto $X^\ast \times
\mathbb{R}$. -/
theorem detConjEpigraphProj_eq_image_realEpigraph (G : X × Y → EReal) :
    detConjEpigraphProj G =
      (fun q : (WeakDual ℝ X × WeakDual ℝ Y) × ℝ ↦ (q.1.1, q.2)) ''
        realEpigraph (rockafellianConjugate G) := by ext ⟨x', s⟩; simp [Prod.ext_iff]

/-- `conjEpigraphProj F` is the union of the projections of $\mathrm{epi}\,(F_u)^\ast$ onto
$X^\ast \times \mathbb{R}$. -/
theorem conjEpigraphProj_eq_iUnion_image_realEpigraph (F : U → X × Y → EReal) :
    conjEpigraphProj F =
      ⋃ u : U, (fun q : (WeakDual ℝ X × WeakDual ℝ Y) × ℝ ↦ (q.1.1, q.2)) ''
        realEpigraph (rockafellianConjugate (F u)) := by ext ⟨x', s⟩; simp [Prod.ext_iff]

/-- `detConjEpigraphProj G` is convex in $X^\ast \times \mathbb{R}$. -/
theorem convex_detConjEpigraphProj (G : X × Y → EReal) : Convex ℝ (detConjEpigraphProj G) := by
  let proj : (WeakDual ℝ X × WeakDual ℝ Y) × ℝ →ₗ[ℝ] WeakDual ℝ X × ℝ :=
    ((LinearMap.fst ℝ (WeakDual ℝ X) (WeakDual ℝ Y)).comp
      (LinearMap.fst ℝ (WeakDual ℝ X × WeakDual ℝ Y) ℝ)).prod
      (LinearMap.snd ℝ (WeakDual ℝ X × WeakDual ℝ Y) ℝ)
  have hproj : detConjEpigraphProj G = proj '' realEpigraph (rockafellianConjugate G) :=
    detConjEpigraphProj_eq_image_realEpigraph G
  rw [hproj]; exact (convex_realEpigraph_rockafellianConjugate G).linear_image proj

end RobustDualObjects

section ProperConvexLsc

variable {X : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]

/-- A function $h \in \Gamma(X)$ takes a value strictly below $\top$ at some point. -/
theorem IsProperConvexLsc.exists_ne_top {h : X → EReal} (hh : IsProperConvexLsc h) :
    ∃ x : X, h x ≠ ⊤ := (isProperConvexLsc_iff.1 hh).1

/-- A function $h \in \Gamma(X)$ never takes the value $\bot$. -/
theorem IsProperConvexLsc.ne_bot {h : X → EReal} (hh : IsProperConvexLsc h) (x : X) :
    h x ≠ ⊥ := (isProperConvexLsc_iff.1 hh).2.1 x

/-- A function $h \in \Gamma(X)$ has convex real epigraph. -/
theorem IsProperConvexLsc.convex_realEpigraph {h : X → EReal} (hh : IsProperConvexLsc h) :
    Convex ℝ (realEpigraph h) := (isProperConvexLsc_iff.1 hh).2.2.1

/-- A function $h \in \Gamma(X)$ is lower semicontinuous. -/
theorem IsProperConvexLsc.lowerSemicontinuous {h : X → EReal} (hh : IsProperConvexLsc h) :
    LowerSemicontinuous h := (isProperConvexLsc_iff.1 hh).2.2.2

/-- The effective domain of $h \in \Gamma(X)$ is convex. -/
theorem IsProperConvexLsc.convex_effectiveDomain {h : X → EReal} (hh : IsProperConvexLsc h) :
    Convex ℝ (effectiveDomain h) := by
  have heq : effectiveDomain h = {x : X | h x ≠ ⊤} := Set.ext fun _ ↦ mem_effectiveDomain_iff_ne_top
  have hconv := hh.convex_realEpigraph; rw [realEpigraph_def] at hconv; rw [heq]
  exact TauCeti.convex_setOf_ne_top hconv

/-- For $h \in \Gamma(X)$, the Fenchel conjugate $h^\ast$ never takes the value $\bot$. -/
theorem IsProperConvexLsc.primalConjugate_ne_bot {h : X → EReal} (hh : IsProperConvexLsc h)
    (a' : WeakDual ℝ X) : primalConjugate h a' ≠ ⊥ := by
  rw [primalConjugate_def]; rcases hh.exists_ne_top with ⟨x₀, hx₀⟩
  exact TauCeti.fenchelConjugate_ne_bot (weakDualPairing X) hx₀ a'

end ProperConvexLsc

section ProperConvexLscLocallyConvex

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]

/-- **Fenchel–Moreau theorem on $\Gamma(X)$**: on a real locally convex space $X$, every
$h \in \Gamma(X)$ satisfies $h^{\ast\ast} = h$. -/
theorem IsProperConvexLsc.primalBiconjugate_eq {h : X → EReal} (hh : IsProperConvexLsc h) :
    primalBiconjugate h = h := by
  have hconv := hh.convex_realEpigraph
  rw [realEpigraph_def] at hconv
  rw [primalBiconjugate_def, dualConjugate_def, primalConjugate_def]
  exact TauCeti.fenchelConjugate_flip_fenchelConjugate_eq exists_weakDualPairing_eq
    hconv hh.lowerSemicontinuous hh.ne_bot

/-- On a real locally convex space $X$, if $h \in \Gamma(X)$, then $\mathrm{dom}\,h^\ast$ is
nonempty. -/
theorem IsProperConvexLsc.effectiveDomain_primalConjugate_nonempty {h : X → EReal}
    (hh : IsProperConvexLsc h) : (effectiveDomain (primalConjugate h)).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]; intro hemp
  have htop : primalConjugate h = ⊤ := funext (effectiveDomain_eq_empty_iff.1 hemp)
  have h0 : h 0 = ⊥ := by
    rw [← hh.primalBiconjugate_eq, primalBiconjugate_def, htop, dualConjugate_top]
  exact hh.ne_bot 0 h0

end ProperConvexLscLocallyConvex

section RealGraph

variable {Z : Type*}

/-- Every point of the real graph belongs to the real epigraph. -/
theorem realGraph_subset_realEpigraph (g : Z → EReal) : realGraph g ⊆ realEpigraph g :=
  fun _ hp ↦ mem_realEpigraph_iff.2 (mem_realGraph_iff.1 hp).le

/-- When $g$ never takes $\bot$, `realGraph g` is the image of `effectiveDomain g`. -/
theorem realGraph_eq_image_effectiveDomain {g : Z → EReal} (hbot : ∀ z, g z ≠ ⊥) :
    realGraph g = (fun z ↦ (z, (g z).toReal)) '' effectiveDomain g := by
  ext ⟨z, r⟩
  simp only [mem_realGraph_iff, Set.mem_image, mem_effectiveDomain_iff_ne_top, Prod.mk.injEq]
  refine ⟨fun hzr ↦ ⟨z, ?_, ?_⟩, ?_⟩
  · rw [hzr]; exact EReal.coe_ne_top r
  · exact ⟨rfl, by rw [hzr, EReal.toReal_coe]⟩
  · rintro ⟨w, hw, rfl, rfl⟩; exact (EReal.coe_toReal hw (hbot w)).symm

end RealGraph

section SProcedureRHS

/-- Over a nonempty $U$, $(\mathfrak{A}_h)$ for $u \mapsto G$ is equivalent to $(\mathbb{A}_h)$
for $G$. -/
theorem stmtRobAh_const_iff {U X Y : Type*} [Zero Y] [Nonempty U] {G : X × Y → EReal}
    {h : X → EReal} : StmtRobAh (fun _ : U ↦ G) h ↔ StmtDetAh G h := by
  simp [stmtRobAh_iff, stmtDetAh_iff]

/-- Over a singleton $U$, $(\mathfrak{A}_h)$ for $F$ is equivalent to $(\mathbb{A}_h)$ for
$F_{\mathrm{default}}$. -/
theorem stmtRobAh_unique_iff {U X Y : Type*} [Zero Y] [Unique U] {F : U → X × Y → EReal}
    {h : X → EReal} : StmtRobAh F h ↔ StmtDetAh (F default) h := by
  simp [stmtRobAh_iff, stmtDetAh_iff, ciSup_unique]

variable {U X Y : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
  [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y]

/-- When $h^\ast$ never takes $\bot$, conjugate and primal $(\mathfrak{B}_h)$ are equivalent via
$\bar{\lambda} = -\mu$. -/
theorem stmtRobBh_iff_stmtRobBhPrimal {F : U → X × Y → EReal} {h : X → EReal}
    (hbot : ∀ a', primalConjugate h a' ≠ ⊥) :
    StmtRobBh F h ↔ StmtRobBhPrimal F h := by
  rw [stmtRobBh_iff, stmtRobBhPrimal_iff]
  refine forall₂_congr fun a' ha' ↦ ?_
  have hr : ((primalConjugate h a').toReal : EReal) = primalConjugate h a' :=
    EReal.coe_toReal (mem_effectiveDomain_iff_ne_top.1 ha') (hbot a')
  set r := (primalConjugate h a').toReal
  have key : ∀ (u : U) (μ l : WeakDual ℝ Y), (∀ y, l y = -μ y) →
      (rockafellianConjugate (F u) (a', μ) ≤ (r : EReal) ↔
        ∀ (x : X) (y : Y), (a' x : EReal) - (r : EReal) ≤ F u (x, y) + (l y : EReal)) := by
    intro u μ l hμl
    rw [rockafellianConjugate_le_iff, Prod.forall]
    refine forall₂_congr fun x y ↦ ?_
    rw [EReal.coe_sub_le_comm]
    generalize F u (x, y) = z
    induction z with
    | bot => simp only [← EReal.coe_sub, EReal.bot_add, le_bot_iff, EReal.coe_ne_bot]
    | coe s =>
      simp only [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff, hμl y]
      constructor <;> intro hle <;> linarith
    | top => simp
  rw [← hr]
  refine ⟨fun ⟨u, μ, hμ⟩ ↦ ⟨u, (-1 : ℝ) • μ, (key u μ ((-1 : ℝ) • μ) fun y ↦ ?_).1 hμ⟩,
    fun ⟨u, l, hl⟩ ↦ ⟨u, (-1 : ℝ) • l, (key u ((-1 : ℝ) • l) l fun y ↦ ?_).2 hl⟩⟩
  · simp
  · simp

/-- For $h \in \Gamma(X)$, `StmtRobBh F h` and `StmtRobBhPrimal F h` are equivalent. -/
theorem IsProperConvexLsc.stmtRobBh_iff_stmtRobBhPrimal {F : U → X × Y → EReal} {h : X → EReal}
    (hh : IsProperConvexLsc h) : StmtRobBh F h ↔ StmtRobBhPrimal F h :=
  Papers.arxiv_2512_22561.stmtRobBh_iff_stmtRobBhPrimal hh.primalConjugate_ne_bot

/-- Over a nonempty $U$, $(\mathfrak{B}_h)$ for $u \mapsto G$ is equivalent to $(\mathbb{B}_h)$
for $G$. -/
theorem stmtRobBh_const_iff [Nonempty U] {G : X × Y → EReal} {h : X → EReal} :
    StmtRobBh (fun _ : U ↦ G) h ↔ StmtDetBh G h := by simp [stmtRobBh_iff, stmtDetBh_iff]

/-- Over a nonempty $U$, the robust $S^h$-procedure for $u \mapsto G$ is valid iff $S_G^h$ is
valid. -/
theorem isValidRobustSProcedureRHS_const_iff [Nonempty U] {G : X × Y → EReal} {h : X → EReal} :
    IsValidRobustSProcedureRHS (fun _ : U ↦ G) h ↔ IsValidSProcedureRHS G h := by
  rw [isValidRobustSProcedureRHS_iff, isValidSProcedureRHS_iff, stmtRobAh_const_iff,
    stmtRobBh_const_iff]

/-- Over a singleton $U$, $(\mathfrak{B}_h)$ for $F$ is equivalent to $(\mathbb{B}_h)$ for
$F_{\mathrm{default}}$. -/
theorem stmtRobBh_unique_iff [Unique U] {F : U → X × Y → EReal} {h : X → EReal} :
    StmtRobBh F h ↔ StmtDetBh (F default) h := by
  simp [stmtRobBh_iff, stmtDetBh_iff, Unique.exists_iff]

/-- Over a singleton $U$, the robust $S^h$-procedure for $F$ is valid iff
$S_{F_{\mathrm{default}}}^h$ is valid. -/
theorem isValidRobustSProcedureRHS_unique_iff [Unique U] {F : U → X × Y → EReal} {h : X → EReal} :
    IsValidRobustSProcedureRHS F h ↔ IsValidSProcedureRHS (F default) h := by
  rw [isValidRobustSProcedureRHS_iff, isValidSProcedureRHS_iff, stmtRobAh_unique_iff,
    stmtRobBh_unique_iff]

end SProcedureRHS

end Papers.arxiv_2512_22561

end

end
