module

public import PaperLib.Topology.Homeomorph.Conjugacy
public import PaperLib.Topology.Homeomorph.Homogeneous
public import PaperLib.Topology.Maps.Condensation
public import PaperLib.Topology.Metrizable.HilbertCube
public import PaperLib.Topology.Metrizable.TychonoffCube
public import Mathlib.Topology.Compactification.OnePoint.Basic

import PaperLib.Topology.Connected.SierpinskiContinuum
import PaperLib.Topology.FixedPoint.FanGlicksberg
import PaperLib.Topology.Homeomorph.HilbertCubeHomogeneous
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Positive Condensation Theorems for Topological Sums and $\sigma$-Compact Summands

Lean 4 formalization with standard Lean axioms of Sections 1–3 of
István Juhász, Jan van Mill, and Lajos Soukup,
*Condensations with extra properties*
(`arXiv:2511.13850v1`, `Condensations_4.tex`,
public-domain dedication `CC0`).

## Main declarations

- `Papers.arxiv_2511_13850.hasFixedPointProperty_hilbertCube`,
  `Papers.arxiv_2511_13850.instHasFixedPointPropertyHilbertCube`,
  `Papers.arxiv_2511_13850.not_exists_isTopologicalGroup_of_hasFixedPointProperty`,
  `Papers.arxiv_2511_13850.not_exists_isTopologicalAddGroup_of_hasFixedPointProperty`,
  `Papers.arxiv_2511_13850.not_exists_isTopologicalGroup_hilbertCube`,
  `Papers.arxiv_2511_13850.not_exists_isTopologicalAddGroup_hilbertCube`,
  `Papers.arxiv_2511_13850.isTopologicallyHomogeneous_hilbertCube`:
  the Hilbert cube $[0, 1]^{\mathbb{N}}$ is topologically homogeneous, has the fixed-point
  property (via Tychonoff's fixed-point theorem in $\mathbb{R}^{\mathbb{N}}$), and therefore
  admits no compatible topological group or additive topological group structure.
- `Papers.arxiv_2511_13850.condensesOnto_separable_of_sigma_weight_le_continuum`,
  `Papers.arxiv_2511_13850.condensesOnto_separable_of_cardinal_sigma`:
  for an infinite index set of size $\kappa \le 2^{\mathfrak{c}}$ and nonempty Tychonoff spaces
  $X_\alpha$ of weight at most $\mathfrak{c}$, the topological sum $\bigoplus_{\alpha} X_\alpha$
  condenses onto an infinite separable Tychonoff space $Y$ of weight at most
  $\max(\log \kappa, \sup_\alpha w(X_\alpha))$.
- `Papers.arxiv_2511_13850.exists_areSomewhereHomeomorphic_of_sigmaCompact_condensesOnto`
  (and `_of_nonempty`),
  `Papers.arxiv_2511_13850.infinite_areSomewhereHomeomorphic_of_compact_condensesOnto`,
  `Papers.arxiv_2511_13850.infinite_clopen_component_homeomorph_of_continuum_condensesOnto`:
  Baire category and continuum-decomposition obstructions for condensations of countable
  topological sums $\bigoplus_{n \in \mathbb{N}} X_n$.
- `Papers.arxiv_2511_13850.LindelofSeparableCondensationQuestion`,
  `Papers.arxiv_2511_13850.lindelofSeparableCondensationQuestion_def`,
  `Papers.arxiv_2511_13850.lindelofSeparableCondensationQuestion_iff`:
  open question on whether a countable sum of nonempty Tychonoff Lindelöf spaces of weight at most
  $\mathfrak{c}$ condensing onto a compact Hausdorff separable space must have a somewhere
  separable summand.
- `Papers.arxiv_2511_13850.condensesOnto_sigma_nat_unitInterval_onePoint_prod`,
  `Papers.arxiv_2511_13850.witness_condensesOnto_separable_sigma_nat_unitInterval`,
  `Papers.arxiv_2511_13850.witness_exists_areSomewhereHomeomorphic_sigma_nat_unitInterval`,
  `Papers.arxiv_2511_13850.witness_infinite_areSomewhereHomeomorphic_sigma_nat_unitInterval`,
  `Papers.arxiv_2511_13850.witness_infinite_clopen_component_sigma_nat_unitInterval`:
  intended-domain non-vacuity witnesses on $\bigoplus_{n \in \mathbb{N}} [0, 1]$ condensing onto
  $\mathrm{OnePoint}\,\mathbb{N} \times [0, 1]$.

## Source correspondence

In `Condensations_4.tex` (`arXiv:2511.13850v1`):

- Section 1–2 (`lines 68–89`, standing infinite Tychonoff convention, condensations, sums,
  homogeneity, $\mathfrak{c}$, and $\log$): reused via `TopologicalSpace.CondensesOnto`,
  `TopologicalSpace.condensesOnto_iff_exists_coarser_homeomorph`,
  `TopologicalSpace.IsTopologicallyHomogeneous`,
  `TopologicalSpace.isTopologicallyHomogeneous_hilbertCube`,
  `TopologicalSpace.isTopologicallyHomogeneous_pi_unitInterval`, and `Cardinal.log`.
- Section 2 (`lines 84–85`, fixed-point property of the Hilbert cube and non-existence of a
  compatible topological group structure):
  `Papers.arxiv_2511_13850.hasFixedPointProperty_hilbertCube`,
  `Papers.arxiv_2511_13850.instHasFixedPointPropertyHilbertCube`,
  `Papers.arxiv_2511_13850.not_exists_isTopologicalGroup_of_hasFixedPointProperty`,
  `Papers.arxiv_2511_13850.not_exists_isTopologicalAddGroup_of_hasFixedPointProperty`,
  `Papers.arxiv_2511_13850.not_exists_isTopologicalGroup_hilbertCube`,
  `Papers.arxiv_2511_13850.not_exists_isTopologicalAddGroup_hilbertCube`,
  `Papers.arxiv_2511_13850.isTopologicallyHomogeneous_hilbertCube`.
- Section 3, Theorem 3.1 (`\label{eerstestelling}`, `lines 96–119`):
  `Papers.arxiv_2511_13850.condensesOnto_separable_of_sigma_weight_le_continuum`,
  `Papers.arxiv_2511_13850.condensesOnto_separable_of_cardinal_sigma`.
- Section 3, Definition (`line 121`, somewhere homeomorphic):
  reused via `TopologicalSpace.AreSomewhereHomeomorphic`.
- Section 3, Theorem 3.2 (`\label{tweedestelling}`, `lines 123–142`):
  - Part (1):
    `Papers.arxiv_2511_13850.exists_areSomewhereHomeomorphic_of_sigmaCompact_condensesOnto`
    and its nonempty variant.
  - Part (2):
    `Papers.arxiv_2511_13850.infinite_areSomewhereHomeomorphic_of_compact_condensesOnto`.
  - Part (3):
    `Papers.arxiv_2511_13850.infinite_clopen_component_homeomorph_of_continuum_condensesOnto`.
- Section 3, Question 3.3 (`lines 144–148`):
  `Papers.arxiv_2511_13850.LindelofSeparableCondensationQuestion`,
  `Papers.arxiv_2511_13850.lindelofSeparableCondensationQuestion_def`,
  `Papers.arxiv_2511_13850.lindelofSeparableCondensationQuestion_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2511_13850

open TopologicalSpace

section PreliminariesHilbertCube

open Function Set Topology

/-- The Hilbert cube $[0, 1]^{\mathbb{N}}$ (`TopologicalSpace.HilbertCube`) has the topological
fixed-point property: every continuous self-map $f \in C(\mathrm{HilbertCube},
\mathrm{HilbertCube})$ admits a fixed point. -/
theorem hasFixedPointProperty_hilbertCube : HasFixedPointProperty HilbertCube where
  exists_isFixedPt f := by
    let K : Set (ℕ → ℝ) := Set.univ.pi fun _ : ℕ ↦ Set.Icc (0 : ℝ) 1
    have hne : K.Nonempty := ⟨0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩
    have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hK_convex : Convex ℝ K := convex_pi fun _ _ ↦ convex_Icc 0 1
    let proj : (ℕ → ℝ) → HilbertCube := fun v n ↦ Set.projIcc 0 1 zero_le_one (v n)
    have hproj_cont : Continuous proj :=
      continuous_pi fun n ↦ continuous_projIcc.comp (continuous_apply n)
    let ι : HilbertCube → (ℕ → ℝ) := fun x n ↦ (x n : ℝ)
    have hι_cont : Continuous ι :=
      continuous_pi fun n ↦ continuous_subtype_val.comp (continuous_apply n)
    let F : (ℕ → ℝ) → (ℕ → ℝ) := ι ∘ f ∘ proj
    have hF_cont : ContinuousOn F K := (hι_cont.comp (f.continuous.comp hproj_cont)).continuousOn
    have hF_maps : Set.MapsTo F K K := fun v _ n _ ↦ (f (proj v) n).2
    obtain ⟨vStar, hvStarK, hvStarFix⟩ :=
      exists_isFixedPt_of_locallyConvexSpace hne hK_compact hK_convex hF_cont hF_maps
    let xStar : HilbertCube := fun n ↦ ⟨vStar n, hvStarK n (Set.mem_univ n)⟩
    have hproj_eq : proj vStar = xStar :=
      funext fun n ↦ Set.projIcc_of_mem zero_le_one (hvStarK n (Set.mem_univ n))
    refine ⟨xStar, funext fun n ↦ Subtype.ext ?_⟩
    have hn := congrFun hvStarFix n
    dsimp only [F, Function.comp_apply, ι] at hn
    rwa [hproj_eq] at hn

/-- Scoped `HasFixedPointProperty` instance on `TopologicalSpace.HilbertCube`. -/
scoped instance instHasFixedPointPropertyHilbertCube : HasFixedPointProperty HilbertCube :=
  hasFixedPointProperty_hilbertCube

/-- No nontrivial topological space with the fixed-point property admits a compatible topological
group structure, since left translation by any non-identity element is a fixed-point-free
continuous self-map. -/
@[to_additive /-- No nontrivial topological space with the fixed-point property admits a compatible
additive topological group structure, since left translation by any nonzero element is a
fixed-point-free continuous self-map. -/]
theorem not_exists_isTopologicalGroup_of_hasFixedPointProperty (X : Type*) [TopologicalSpace X]
    [Nontrivial X] [HasFixedPointProperty X] :
    ¬ ∃ (_ : Group X), IsTopologicalGroup X := by
  rintro ⟨instG, instTopG⟩
  let _ : Group X := instG
  have _ : IsTopologicalGroup X := instTopG
  obtain ⟨g, hg⟩ := exists_ne (1 : X)
  obtain ⟨x, hx⟩ := HasFixedPointProperty.exists_isFixedPt
    ⟨fun x : X ↦ g * x, continuous_mul.comp (continuous_const.prodMk continuous_id)⟩
  change g * x = x at hx
  have hg1 : g = 1 := by simpa [mul_assoc] using congrArg (· * x⁻¹) hx
  exact hg hg1

/-- The Hilbert cube $[0, 1]^{\mathbb{N}}$ admits no compatible topological group structure. -/
theorem not_exists_isTopologicalGroup_hilbertCube :
    ¬ ∃ (_ : Group HilbertCube), IsTopologicalGroup HilbertCube :=
  not_exists_isTopologicalGroup_of_hasFixedPointProperty HilbertCube

/-- The Hilbert cube $[0, 1]^{\mathbb{N}}$ admits no compatible additive topological group
structure. -/
theorem not_exists_isTopologicalAddGroup_hilbertCube :
    ¬ ∃ (_ : AddGroup HilbertCube), IsTopologicalAddGroup HilbertCube :=
  not_exists_isTopologicalAddGroup_of_hasFixedPointProperty HilbertCube

/-- The Hilbert cube $[0, 1]^{\mathbb{N}}$ is topologically homogeneous (Keller's theorem,
recalled from `TopologicalSpace.isTopologicallyHomogeneous_hilbertCube`). -/
theorem isTopologicallyHomogeneous_hilbertCube : IsTopologicallyHomogeneous HilbertCube :=
  TopologicalSpace.isTopologicallyHomogeneous_hilbertCube

end PreliminariesHilbertCube

section SeparableCondensationOfSigma

open Cardinal Set Topology

universe u

private lemma infinite_of_condensesOnto_sigma {I Y : Type u} {X : I → Type u}
    [TopologicalSpace Y] [∀ i, TopologicalSpace (X i)] [Infinite I] [∀ i, Nonempty (X i)]
    (hcond : CondensesOnto (Σ i : I, X i) Y) : Infinite Y := by
  obtain ⟨f, hf⟩ := hcond
  have hinj_I : Function.Injective (fun i : I ↦ (⟨i, Classical.arbitrary (X i)⟩ : Σ j, X j)) :=
    fun i₁ i₂ h ↦ (Sigma.ext_iff.mp h).1
  exact Infinite.of_injective (fun i : I ↦ f ⟨i, Classical.arbitrary (X i)⟩)
    (hf.injective.comp hinj_I)

private lemma isEmbedding_prodMk_left {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (a : A) : Topology.IsEmbedding (fun b : B ↦ (a, b)) :=
  Function.LeftInverse.isEmbedding (g := fun b : B ↦ (a, b)) (f := Prod.snd) (fun _ ↦ rfl)
    continuous_snd (continuous_const.prodMk continuous_id)

private lemma isEmbedding_prodMk_right {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (b : B) : Topology.IsEmbedding (fun a : A ↦ (a, b)) :=
  Function.LeftInverse.isEmbedding (g := fun a : A ↦ (a, b)) (f := Prod.fst) (fun _ ↦ rfl)
    continuous_fst (continuous_id.prodMk continuous_const)

private def piUnitIntervalProdHomeomorph {L : Type u} (e : L ⊕ L ≃ L) :
    (L → unitInterval) × (L → unitInterval) ≃ₜ (L → unitInterval) where
  toFun p l := Sum.elim p.1 p.2 (e.symm l)
  invFun z := (fun l ↦ z (e (Sum.inl l)), fun l ↦ z (e (Sum.inr l)))
  left_inv p := by
    ext l <;> simp
  right_inv z := by
    ext l
    cases h : e.symm l with
    | inl a =>
      have hl : l = e (Sum.inl a) := e.symm_apply_eq.mp h
      simp [hl]
    | inr b =>
      have hl : l = e (Sum.inr b) := e.symm_apply_eq.mp h
      simp [hl]
  continuous_toFun := by
    refine continuous_pi fun l ↦ ?_
    cases e.symm l with
    | inl a => exact (continuous_apply a).comp continuous_fst
    | inr b => exact (continuous_apply b).comp continuous_snd
  continuous_invFun :=
    (continuous_pi fun l ↦ continuous_apply (e (Sum.inl l))).prodMk
      (continuous_pi fun l ↦ continuous_apply (e (Sum.inr l)))

private lemma dense_subset_of_denseRange_seq {Z : Type u} [TopologicalSpace Z]
    {S : Set Z} {d : ℕ → Z} (hd : DenseRange d) (hsub : Set.range d ⊆ S) :
    SeparableSpace S := by
  let g : ℕ → S := fun n ↦ ⟨d n, hsub (Set.mem_range_self n)⟩
  refine ⟨⟨Set.range g, Set.countable_range g, ?_⟩⟩
  rw [dense_iff_inter_open]
  intro V hVo hVne
  rcases isOpen_induced_iff.mp hVo with ⟨W, hWo, rfl⟩
  rcases hVne with ⟨y, hyW⟩
  obtain ⟨n, hnW⟩ := hd.exists_mem_open hWo ⟨y.1, hyW⟩
  exact ⟨g n, hnW, Set.mem_range_self n⟩

private lemma condensesOnto_separable_case_aleph0
    {I : Type u} (hI_inf : Cardinal.aleph0 ≤ #I)
    (hI_le_c : #I ≤ (𝔠 : Cardinal.{u}))
    (X : I → Type u) [∀ i, TopologicalSpace (X i)] [∀ i, T35Space (X i)]
    [∀ i, Nonempty (X i)] (hw_a : ∀ i : I, topologicalWeight (X i) ≤ Cardinal.aleph0) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T35Space Y) (_ : SeparableSpace Y)
      (_ : Infinite Y),
      CondensesOnto (Σ i : I, X i) Y ∧ topologicalWeight Y ≤ Cardinal.aleph0 := by
  classical
  have hI_lift : Cardinal.lift.{0, u} #I ≤ Cardinal.lift.{u, 0} #unitInterval := by
    rw [Cardinal.lift_id', Cardinal.mk_unitInterval, Cardinal.lift_continuum]
    exact hI_le_c
  obtain ⟨ι⟩ := Cardinal.lift_mk_le'.mp hI_lift
  have hN_inf : Cardinal.aleph0 ≤ Cardinal.lift.{u, 0} #ℕ := by simp
  have hw_lift : ∀ i : I,
      Cardinal.lift.{0, u} (topologicalWeight (X i)) ≤ Cardinal.lift.{u, 0} #ℕ := fun i ↦ by
    simpa using hw_a i
  choose g hg using fun i : I ↦ exists_isEmbedding_pi_unitInterval (X i) ℕ hN_inf (hw_lift i)
  let Z₀ := unitInterval × (ℕ → unitInterval)
  let Z : Type u := ULift.{u, 0} Z₀
  have hT35_Z : T35Space Z := Topology.IsEmbedding.uliftDown.t35Space
  have hSC_Z : SecondCountableTopology Z :=
    Topology.IsEmbedding.uliftDown.secondCountableTopology
  let f : ∀ i : I, X i → Z := fun i x ↦ ULift.up (ι i, g i x)
  have hf_emb : ∀ i : I, Topology.IsEmbedding (f i) := fun i ↦
    Homeomorph.ulift.symm.isEmbedding.comp ((isEmbedding_prodMk_left (ι i)).comp (hg i))
  have hf_disj : Pairwise fun i j ↦ Disjoint (Set.range (f i)) (Set.range (f j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro z ⟨x, rfl⟩ ⟨y, hy⟩
    exact hij (ι.injective (congrArg (fun w : Z ↦ w.down.1) hy).symm)
  let Y : Type u := ↥(⋃ i : I, Set.range (f i))
  have hcond : CondensesOnto (Σ i : I, X i) Y := condensesOnto_sigma_range hf_emb hf_disj
  have hSC_Y : SecondCountableTopology Y := inferInstance
  have hsep_Y : SeparableSpace Y := inferInstance
  have : Infinite I := Cardinal.aleph0_le_mk_iff.mp hI_inf
  have hinf_Y : Infinite Y := infinite_of_condensesOnto_sigma hcond
  obtain ⟨B, hBcnt, -, hBbasis⟩ := exists_countable_basis Y
  have hw_Y : topologicalWeight Y ≤ Cardinal.aleph0 :=
    (topologicalWeight_le_card_of_isTopologicalBasis hBbasis).trans
      (Cardinal.le_aleph0_iff_set_countable.mpr hBcnt)
  exact ⟨Y, inferInstance, inferInstance, hsep_Y, hinf_Y, hcond, hw_Y⟩

private lemma condensesOnto_separable_case_gt_aleph0
    {I : Type u} (hI_inf : Cardinal.aleph0 ≤ #I)
    (X : I → Type u) [∀ i, TopologicalSpace (X i)] [∀ i, T35Space (X i)]
    [∀ i, Nonempty (X i)]
    {lam : Cardinal.{u}} (hlam_lt : Cardinal.aleph0 < lam) (hlam_le : lam ≤ (𝔠 : Cardinal.{u}))
    (hI_le_pow : #I ≤ (2 : Cardinal.{u}) ^ lam)
    (hw_lam : ∀ i : I, topologicalWeight (X i) ≤ lam) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T35Space Y) (_ : SeparableSpace Y)
      (_ : Infinite Y),
      CondensesOnto (Σ i : I, X i) Y ∧ topologicalWeight Y ≤ lam := by
  classical
  let L : Type u := lam.ord.ToType
  have hL_card : #L = lam := Cardinal.mk_ord_toType lam
  have hL_inf : Infinite L := Cardinal.aleph0_le_mk_iff.mp (hL_card ▸ hlam_lt.le)
  have hL_le_c : #L ≤ (𝔠 : Cardinal.{u}) := hL_card.symm ▸ hlam_le
  let Z : Type u := L → unitInterval
  have hZ_sep : SeparableSpace Z := separableSpace_pi_unitInterval_of_le_continuum hL_le_c
  have hZ_inf : Infinite Z := by
    have hinj : Function.Injective (fun (t : unitInterval) (_ : L) ↦ t) :=
      fun _ _ h ↦ congrFun h (Classical.arbitrary L)
    have hunit_inf : Infinite unitInterval :=
      Cardinal.aleph0_le_mk_iff.mp (Cardinal.mk_unitInterval.symm ▸ Cardinal.aleph0_le_continuum)
    exact Infinite.of_injective _ hinj
  obtain ⟨D, hD_cnt, hD_dense⟩ := exists_countable_dense Z
  have hD_inf : D.Infinite := by
    intro hD_fin
    have hD_univ : D = Set.univ := by rw [← hD_fin.isClosed.closure_eq, hD_dense.closure_eq]
    have : Finite Z := Set.finite_univ_iff.mp (hD_univ ▸ hD_fin)
    exact _root_.not_finite Z
  have hD_card : #↥D = (Cardinal.aleph0 : Cardinal.{u}) :=
    le_antisymm (Cardinal.le_aleph0_iff_set_countable.mpr hD_cnt)
      (Cardinal.aleph0_le_mk_iff.mpr hD_inf.to_subtype)
  have hUN_card : #(ULift.{u} ℕ) = (Cardinal.aleph0 : Cardinal.{u}) := by
    rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
  obtain ⟨eD⟩ := Cardinal.eq.mp (hUN_card.trans hD_card.symm)
  let d : ℕ → Z := fun n ↦ (eD (ULift.up n)).1
  have hd_inj : Function.Injective d :=
    Subtype.coe_injective.comp (eD.injective.comp ULift.up_injective)
  have hd_dense : DenseRange d := by
    have hr : Set.range d = D := by
      ext z
      refine ⟨fun ⟨n, hn⟩ ↦ hn ▸ (eD (ULift.up n)).2, fun hz ↦ ?_⟩
      refine ⟨(eD.symm ⟨z, hz⟩).down, ?_⟩
      exact congrArg Subtype.val (eD.apply_symm_apply ⟨z, hz⟩)
    rw [DenseRange, hr]
    exact hD_dense
  let sepL : ℕ × ℕ → L := fun p ↦
    if h : p.1 ≠ p.2 then Classical.choose (Function.ne_iff.mp (hd_inj.ne h))
    else Classical.arbitrary L
  let E : Set L := Set.range sepL ∪ Set.range (Infinite.natEmbedding L)
  have hE_cnt : E.Countable := (Set.countable_range sepL).union (Set.countable_range _)
  have hE_inf : E.Infinite :=
    (Set.infinite_range_of_injective (Infinite.natEmbedding L).injective).mono
      Set.subset_union_right
  have hE_card : #↥E = (Cardinal.aleph0 : Cardinal.{u}) :=
    le_antisymm (Cardinal.le_aleph0_iff_set_countable.mpr hE_cnt)
      (Cardinal.aleph0_le_mk_iff.mpr hE_inf.to_subtype)
  have hE_lt : #↥E < #L := by
    rw [hE_card, hL_card]
    exact hlam_lt
  obtain ⟨eEc⟩ := Cardinal.eq.mp (Cardinal.mk_compl_of_infinite E hE_lt)
  obtain ⟨eE⟩ := Cardinal.eq.mp (hUN_card.trans hE_card.symm)
  let eE_nat : ℕ ≃ ↥E := Equiv.ulift.symm.trans eE
  let p : ↥E → unitInterval := fun e ↦
    if ((d (eE_nat.symm e) e.1 : ℝ) < 1 / 2) then ⟨1, unitInterval.one_mem⟩
    else ⟨0, unitInterval.zero_mem⟩
  let q : ℕ → (↥E → unitInterval) := fun n e ↦ d n e.1
  have hq_inj : Function.Injective q := by
    intro m n hmn
    by_contra hne
    have hmem : sepL (m, n) ∈ E := Or.inl (Set.mem_range_self (m, n))
    have hdiff : d m (sepL (m, n)) ≠ d n (sepL (m, n)) := by
      dsimp only [sepL]
      rw [dite_eq_left hne]
      exact Classical.choose_spec (Function.ne_iff.mp (hd_inj.ne hne))
    exact hdiff (congrFun hmn ⟨sepL (m, n), hmem⟩)
  have hp_ne : ∀ n : ℕ, p ≠ q n := by
    intro n heq
    have hval := congrFun heq (eE_nat n)
    dsimp only [p, q] at hval
    rw [eE_nat.symm_apply_apply] at hval
    split_ifs at hval with hlt
    · have hr : (1 : ℝ) = (d n (eE_nat n).1 : ℝ) := congrArg Subtype.val hval
      linarith
    · have hr : (0 : ℝ) = (d n (eE_nat n).1 : ℝ) := congrArg Subtype.val hval
      linarith
  let e_split : Z ≃ₜ (↥E → unitInterval) × (↥(Eᶜ : Set L) → unitInterval) :=
    Homeomorph.piEquivPiSubtypeProd (· ∈ E) (fun _ : L ↦ unitInterval)
  let e_fib : (↥(Eᶜ : Set L) → unitInterval) ≃ₜ Z :=
    Homeomorph.piCongrLeft (Y := fun _ : L ↦ unitInterval) eEc
  let Ψ_homeo : Z ≃ₜ (↥E → unitInterval) × Z :=
    e_split.trans ((Homeomorph.refl _).prodCongr e_fib)
  have hΨ_fst : ∀ n : ℕ, (Ψ_homeo (d n)).1 = q n := fun _ ↦ rfl
  have hΨ_eq : ∀ n : ℕ, Ψ_homeo.symm (q n, (Ψ_homeo (d n)).2) = d n := fun n ↦ by
    rw [← hΨ_fst n, Prod.mk.eta, Ψ_homeo.symm_apply_apply]
  have hL_sum : #(L ⊕ L) = #L := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.add_mk_eq_self]
  obtain ⟨eSum⟩ := Cardinal.eq.mp hL_sum
  let Φ_prod : Z × Z ≃ₜ Z := piUnitIntervalProdHomeomorph eSum
  have hI_le_Z : #I ≤ #Z := by
    have hpow_le : (2 : Cardinal.{u}) ^ lam ≤ #(L → Bool) := by
      rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_bool, Cardinal.lift_ofNat,
        Cardinal.lift_id', hL_card]
    have hbool_emb : #(L → Bool) ≤ #Z := by
      refine Cardinal.mk_le_of_injective (f := fun (b : L → Bool) (l : L) ↦
        if b l then ⟨1, unitInterval.one_mem⟩ else ⟨0, unitInterval.zero_mem⟩) fun b₁ b₂ h ↦ ?_
      ext l
      have hl := congrArg Subtype.val (congrFun h l)
      cases h₁ : b₁ l <;> cases h₂ : b₂ l <;> simp [h₁, h₂] at hl ⊢
    exact hI_le_pow.trans (hpow_le.trans hbool_emb)
  obtain ⟨w⟩ := (Cardinal.le_def I Z).mp hI_le_Z
  choose f₀ hf₀ using fun i : I ↦
    exists_isEmbedding_pi_unitInterval_of_le (X i) L (Cardinal.aleph0_le_mk L)
      (hL_card.symm ▸ hw_lam i)
  have : Infinite I := Cardinal.aleph0_le_mk_iff.mp hI_inf
  let ι_nat : ℕ ↪ I := Infinite.natEmbedding I
  have hZ_hom : IsTopologicallyHomogeneous Z := isTopologicallyHomogeneous_pi_unitInterval L
  have hh_ex : ∀ n : ℕ, ∃ h : Z ≃ₜ Z,
      h (f₀ (ι_nat n) (Classical.arbitrary (X (ι_nat n)))) = (Ψ_homeo (d n)).2 := fun n ↦
    hZ_hom.exists_homeomorph_apply_eq _ _
  choose h_hom hh_hom using hh_ex
  let F : ∀ i : I, X i → Z := fun i x ↦
    if h : ∃ n : ℕ, ι_nat n = i then
      Ψ_homeo.symm (q h.choose, h_hom h.choose (f₀ i x))
    else
      Ψ_homeo.symm (p, Φ_prod (w i, f₀ i x))
  have hF_emb : ∀ i : I, Topology.IsEmbedding (F i) := fun i ↦ by
    by_cases h : ∃ n : ℕ, ι_nat n = i
    · have hFeq : F i = fun x ↦ Ψ_homeo.symm (q h.choose, h_hom h.choose (f₀ i x)) := by
        ext x
        simp [F, h]
      rw [hFeq]
      exact Ψ_homeo.symm.isEmbedding.comp
        ((isEmbedding_prodMk_left (q h.choose)).comp ((h_hom h.choose).isEmbedding.comp (hf₀ i)))
    · have hFeq : F i = fun x ↦ Ψ_homeo.symm (p, Φ_prod (w i, f₀ i x)) := by
        ext x
        simp [F, h]
      rw [hFeq]
      exact Ψ_homeo.symm.isEmbedding.comp ((isEmbedding_prodMk_left p).comp
        (Φ_prod.isEmbedding.comp ((isEmbedding_prodMk_left (w i)).comp (hf₀ i))))
  have hF_disj : Pairwise fun i j ↦ Disjoint (Set.range (F i)) (Set.range (F j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro z ⟨x, rfl⟩ ⟨y, hy⟩
    by_cases hi : ∃ n₁ : ℕ, ι_nat n₁ = i <;> by_cases hj : ∃ n₂ : ℕ, ι_nat n₂ = j
    · simp only [F, hi, hj, ↓reduceDIte] at hy
      have hfst := congrArg (fun u ↦ (Ψ_homeo u).1) hy
      simp only [Homeomorph.apply_symm_apply] at hfst
      have hneq : hj.choose ≠ hi.choose := fun h ↦
        hij (hi.choose_spec.symm.trans ((congrArg ι_nat h.symm).trans hj.choose_spec))
      exact hneq (hq_inj hfst)
    · simp only [F, hi, hj, ↓reduceDIte] at hy
      have hfst := congrArg (fun u ↦ (Ψ_homeo u).1) hy
      simp only [Homeomorph.apply_symm_apply] at hfst
      exact hp_ne hi.choose hfst
    · simp only [F, hi, hj, ↓reduceDIte] at hy
      have hfst := congrArg (fun u ↦ (Ψ_homeo u).1) hy
      simp only [Homeomorph.apply_symm_apply] at hfst
      exact hp_ne hj.choose hfst.symm
    · simp only [F, hi, hj, ↓reduceDIte] at hy
      have hsnd := congrArg (fun u ↦ (Ψ_homeo u).2) hy
      simp only [Homeomorph.apply_symm_apply] at hsnd
      have hpair := Φ_prod.injective hsnd
      exact hij (w.injective (congrArg Prod.fst hpair).symm)
  let Y : Type u := ↥(⋃ i : I, Set.range (F i))
  have hcond : CondensesOnto (Σ i : I, X i) Y := condensesOnto_sigma_range hF_emb hF_disj
  have hd_mem : Set.range d ⊆ ⋃ i : I, Set.range (F i) := by
    rintro _ ⟨n, rfl⟩
    refine Set.mem_iUnion.mpr ⟨ι_nat n, Classical.arbitrary (X (ι_nat n)), ?_⟩
    have hex : ∃ m : ℕ, ι_nat m = ι_nat n := ⟨n, rfl⟩
    have hch : hex.choose = n := ι_nat.injective hex.choose_spec
    simp only [F, hex, ↓reduceDIte, hch, hh_hom n, hΨ_eq n]
  have hsep_Y : SeparableSpace Y := dense_subset_of_denseRange_seq hd_dense hd_mem
  have hinf_Y : Infinite Y := infinite_of_condensesOnto_sigma hcond
  have hw_Y : topologicalWeight Y ≤ lam := by
    calc
      topologicalWeight Y ≤ topologicalWeight Z := topologicalWeight_subtype_le _
      _ ≤ #L := topologicalWeight_pi_unitInterval_le_of_infinite L
      _ = lam := hL_card
  exact ⟨Y, inferInstance, inferInstance, hsep_Y, hinf_Y, hcond, hw_Y⟩

/-- For an infinite index type $I$ of cardinality $\aleph_0 \le \#I \le 2^{\mathfrak{c}}$ and a
family of nonempty Tychonoff spaces $(X_i)_{i \in I}$ each of weight at most $\mathfrak{c}$, the
topological sum $\bigoplus_{i \in I} X_i$ condenses onto an infinite separable Tychonoff space
$Y$ of weight at most $\max(\log(\#I),\, \sup_{i \in I} w(X_i))$. -/
theorem condensesOnto_separable_of_sigma_weight_le_continuum
    (I : Type u) (hI_inf : Cardinal.aleph0 ≤ #I)
    (hI_le : #I ≤ (2 : Cardinal.{u}) ^ (𝔠 : Cardinal.{u}))
    (X : I → Type u) [∀ i, TopologicalSpace (X i)] [∀ i, T35Space (X i)]
    [∀ i, Nonempty (X i)] (hw : ∀ i : I, topologicalWeight (X i) ≤ (𝔠 : Cardinal.{u})) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T35Space Y) (_ : SeparableSpace Y)
      (_ : Infinite Y),
      CondensesOnto (Σ i : I, X i) Y ∧
        topologicalWeight Y ≤ max (Cardinal.log #I) (⨆ i : I, topologicalWeight (X i)) := by
  let μ : Cardinal.{u} := ⨆ i : I, topologicalWeight (X i)
  let lam : Cardinal.{u} := max (Cardinal.log #I) μ
  have hbdd : BddAbove (Set.range fun i : I ↦ topologicalWeight (X i)) :=
    ⟨(𝔠 : Cardinal.{u}), Set.forall_mem_range.mpr hw⟩
  have hμ_le : μ ≤ (𝔠 : Cardinal.{u}) := ciSup_le' hw
  have hw_le_μ : ∀ i : I, topologicalWeight (X i) ≤ μ := fun i ↦ le_ciSup hbdd i
  have hlog_ge : Cardinal.aleph0 ≤ Cardinal.log #I := Cardinal.aleph0_le_log_iff.mpr hI_inf
  have hlog_le : Cardinal.log #I ≤ (𝔠 : Cardinal.{u}) :=
    Cardinal.log_le_continuum_of_le_two_power_continuum hI_le
  have hlam_ge : Cardinal.aleph0 ≤ lam := hlog_ge.trans (le_max_left _ _)
  have hlam_le : lam ≤ (𝔠 : Cardinal.{u}) := max_le hlog_le hμ_le
  rcases eq_or_lt_of_le hlam_ge with hlam_eq | hlam_lt
  · have hlog_a : Cardinal.log #I ≤ Cardinal.aleph0 :=
      (le_max_left _ _).trans hlam_eq.symm.le
    have hI_le_c : #I ≤ (𝔠 : Cardinal.{u}) := Cardinal.log_le_aleph0_iff.mp hlog_a
    have hw_a : ∀ i : I, topologicalWeight (X i) ≤ Cardinal.aleph0 := fun i ↦
      (hw_le_μ i).trans ((le_max_right _ _).trans hlam_eq.symm.le)
    obtain ⟨Y, tY, hT35, hsep, hinf, hcond, hwY⟩ :=
      condensesOnto_separable_case_aleph0 hI_inf hI_le_c X hw_a
    exact ⟨Y, tY, hT35, hsep, hinf, hcond, hwY.trans hlam_ge⟩
  · have hI_le_pow : #I ≤ (2 : Cardinal.{u}) ^ lam :=
      Cardinal.log_le_iff.mp (le_max_left _ _)
    have hw_lam : ∀ i : I, topologicalWeight (X i) ≤ lam := fun i ↦
      (hw_le_μ i).trans (le_max_right _ _)
    exact condensesOnto_separable_case_gt_aleph0 hI_inf X hlam_lt hlam_le hI_le_pow hw_lam

/-- Cardinal-indexed form of
`Papers.arxiv_2511_13850.condensesOnto_separable_of_sigma_weight_le_continuum` matching
$X = \bigoplus \{X_\alpha : \alpha < \kappa\}$ with $\aleph_0 \le \kappa \le 2^{\mathfrak{c}}$. -/
theorem condensesOnto_separable_of_cardinal_sigma
    (κ : Cardinal.{u}) (hκ_inf : Cardinal.aleph0 ≤ κ)
    (hκ_le : κ ≤ (2 : Cardinal.{u}) ^ (𝔠 : Cardinal.{u}))
    (X : κ.ord.ToType → Type u) [∀ α, TopologicalSpace (X α)] [∀ α, T35Space (X α)]
    [∀ α, Nonempty (X α)]
    (hw : ∀ α : κ.ord.ToType, topologicalWeight (X α) ≤ (𝔠 : Cardinal.{u})) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T35Space Y) (_ : SeparableSpace Y)
      (_ : Infinite Y),
      CondensesOnto (Σ α : κ.ord.ToType, X α) Y ∧
        topologicalWeight Y ≤
          max (Cardinal.log κ) (⨆ α : κ.ord.ToType, topologicalWeight (X α)) := by
  have hcard : #κ.ord.ToType = κ := Cardinal.mk_ord_toType κ
  simpa only [hcard] using condensesOnto_separable_of_sigma_weight_le_continuum κ.ord.ToType
    (hcard.symm ▸ hκ_inf) (hcard.symm ▸ hκ_le) X hw

end SeparableCondensationOfSigma


section SigmaCompactBaireObstructions

open Cardinal Function Set Topology

/-- If a countable topological sum of nonempty $\sigma$-compact spaces condenses onto a Hausdorff
Baire space $Y$, then some summand $X_n$ is somewhere homeomorphic to $Y$. -/
theorem exists_areSomewhereHomeomorphic_of_sigmaCompact_condensesOnto
    {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, SigmaCompactSpace (X n)]
    [∀ n, Nonempty (X n)] {Y : Type*} [TopologicalSpace Y] [T2Space Y] [BaireSpace Y]
    (h : CondensesOnto (Σ n : ℕ, X n) Y) :
    ∃ n : ℕ, AreSomewhereHomeomorphic (X n) Y := by
  obtain ⟨f, hf⟩ := h
  have : Nonempty Y := ⟨f ⟨0, Classical.arbitrary (X 0)⟩⟩
  exact exists_areSomewhereHomeomorphic_of_sigmaCompact_condensesOnto_baire ⟨f, hf⟩

/-- `[Nonempty Y]` variant of
`Papers.arxiv_2511_13850.exists_areSomewhereHomeomorphic_of_sigmaCompact_condensesOnto` without
requiring every summand $X_n$ to be nonempty. -/
theorem exists_areSomewhereHomeomorphic_of_sigmaCompact_condensesOnto_of_nonempty
    {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, SigmaCompactSpace (X n)]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [BaireSpace Y] [Nonempty Y]
    (h : CondensesOnto (Σ n : ℕ, X n) Y) :
    ∃ n : ℕ, AreSomewhereHomeomorphic (X n) Y :=
  exists_areSomewhereHomeomorphic_of_sigmaCompact_condensesOnto_baire h

/-- If a countable topological sum of nonempty compact spaces condenses onto a Hausdorff Baire
space $Y$, then infinitely many summands $X_n$ are somewhere homeomorphic to $Y$. -/
theorem infinite_areSomewhereHomeomorphic_of_compact_condensesOnto
    {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, Nonempty (X n)] {Y : Type*} [TopologicalSpace Y] [T2Space Y] [BaireSpace Y]
    (h : CondensesOnto (Σ n : ℕ, X n) Y) :
    {n : ℕ | AreSomewhereHomeomorphic (X n) Y}.Infinite :=
  infinite_areSomewhereHomeomorphic_of_compact_condensesOnto_baire h

/-- If a countable topological sum $\bigoplus_{n \in \mathbb{N}} X_n$ of continua (compact
connected spaces) condenses onto a compact Hausdorff space $Y$, then infinitely many summands $X_n$
are homeomorphic to a clopen connected component of $Y$. -/
theorem infinite_clopen_component_homeomorph_of_continuum_condensesOnto
    {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, ConnectedSpace (X n)] {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (h : CondensesOnto (Σ n : ℕ, X n) Y) :
    {n : ℕ | ∃ C : Set Y, (∃ y : Y, connectedComponent y = C) ∧
      IsClopen C ∧ Nonempty (X n ≃ₜ C)}.Infinite := by
  obtain ⟨f, hf⟩ := h
  let C : ℕ → Set Y := fun n ↦ (f ∘ Sigma.mk n) '' Set.univ
  have hC_cont : ∀ n : ℕ, IsContinuum (C n) := fun n ↦
    isContinuum_univ.image (hf.continuous.comp continuous_sigmaMk).continuousOn
  have hC_disj : Pairwise (Disjoint on C) := fun m n hmn ↦ by
    change Disjoint (C m) (C n)
    rw [Set.disjoint_left]
    rintro y ⟨x₁, -, rfl⟩ ⟨x₂, -, hx₂⟩
    have hSigma : (⟨n, x₂⟩ : Σ k, X k) = ⟨m, x₁⟩ := hf.injective hx₂
    exact hmn (Sigma.ext_iff.mp hSigma).1.symm
  have hC_cov : (⋃ n : ℕ, C n) = Set.univ := by
    refine Set.eq_univ_of_forall fun y ↦ ?_
    obtain ⟨⟨n, x⟩, rfl⟩ := hf.surjective y
    exact Set.mem_iUnion.mpr ⟨n, x, Set.mem_univ x, rfl⟩
  have hclopen_inf : {n : ℕ | IsClopen (C n)}.Infinite :=
    infinite_isClopen_of_continuum_partition hC_cont hC_disj hC_cov
  refine hclopen_inf.mono fun n hn_clopen ↦ ?_
  let y₀ : Y := f ⟨n, Classical.arbitrary (X n)⟩
  have hy₀ : y₀ ∈ C n := ⟨Classical.arbitrary (X n), Set.mem_univ _, rfl⟩
  have hcomp_eq : connectedComponent y₀ = C n :=
    connectedComponent_eq_of_continuum_partition hC_cont hC_disj hC_cov n hy₀
  let φ : X n → C n := fun x ↦ ⟨f ⟨n, x⟩, ⟨x, Set.mem_univ x, rfl⟩⟩
  have hφ_cont : Continuous φ :=
    (hf.continuous.comp continuous_sigmaMk).subtype_mk _
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun x₁ x₂ hx ↦ ?_, fun ⟨_, x, _, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
    have hSigma : (⟨n, x₁⟩ : Σ k, X k) = ⟨n, x₂⟩ := hf.injective (congrArg Subtype.val hx)
    exact eq_of_heq (Sigma.ext_iff.mp hSigma).2
  have hφ_cond : IsCondensation φ := ⟨hφ_cont, hφ_bij⟩
  exact ⟨C n, ⟨y₀, hcomp_eq⟩, hn_clopen, ⟨hφ_cond.toHomeomorphOfCompactT2⟩⟩

universe u

/-- Open question asking whether for every countable family $(X_n)_{n \in \mathbb{N}}$ of nonempty
Tychonoff Lindelöf spaces of topological weight at most $\mathfrak{c}$ whose topological sum
$\bigoplus_{n \in \mathbb{N}} X_n$ condenses onto a compact Hausdorff separable space $Y$, some
summand $X_n$ fails to be nowhere separable (equivalently, admits a nonempty open separable
subspace). -/
@[expose] def LindelofSeparableCondensationQuestion : Prop :=
  ∀ (X : ℕ → Type u) [∀ n, TopologicalSpace (X n)] [∀ n, T35Space (X n)]
    [∀ n, Nonempty (X n)] [∀ n, LindelofSpace (X n)],
    (∀ n : ℕ, topologicalWeight (X n) ≤ (𝔠 : Cardinal.{u})) →
    ∀ (Y : Type u) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [SeparableSpace Y],
      CondensesOnto (Σ n : ℕ, X n) Y → ∃ n : ℕ, ¬ IsNowhereSeparable (X n)

/-- Definitional unfolding of `Papers.arxiv_2511_13850.LindelofSeparableCondensationQuestion`. -/
lemma lindelofSeparableCondensationQuestion_def :
    LindelofSeparableCondensationQuestion.{u} =
      (∀ (X : ℕ → Type u) [∀ n, TopologicalSpace (X n)] [∀ n, T35Space (X n)]
        [∀ n, Nonempty (X n)] [∀ n, LindelofSpace (X n)],
        (∀ n : ℕ, topologicalWeight (X n) ≤ (𝔠 : Cardinal.{u})) →
        ∀ (Y : Type u) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [SeparableSpace Y],
          CondensesOnto (Σ n : ℕ, X n) Y → ∃ n : ℕ, ¬ IsNowhereSeparable (X n)) :=
  rfl

/-- Logical characterization of
`Papers.arxiv_2511_13850.LindelofSeparableCondensationQuestion`. -/
@[simp, grind =]
lemma lindelofSeparableCondensationQuestion_iff :
    LindelofSeparableCondensationQuestion.{u} ↔
      ∀ (X : ℕ → Type u) [∀ n, TopologicalSpace (X n)] [∀ n, T35Space (X n)]
        [∀ n, Nonempty (X n)] [∀ n, LindelofSpace (X n)],
        (∀ n : ℕ, topologicalWeight (X n) ≤ (𝔠 : Cardinal.{u})) →
        ∀ (Y : Type u) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [SeparableSpace Y],
          CondensesOnto (Σ n : ℕ, X n) Y → ∃ n : ℕ, ¬ IsNowhereSeparable (X n) :=
  Iff.rfl

end SigmaCompactBaireObstructions


section IntendedDomainWitnesses

open Cardinal Set Topology
open scoped OnePoint

/-- Canonical condensation of the countable sum $\bigoplus_{n \in \mathbb{N}} [0, 1]$ onto the
compact Hausdorff separable space $\mathrm{OnePoint}\,\mathbb{N} \times [0, 1]$, sending summand
$0$ to $\{\infty\} \times [0, 1]$ and summand $n + 1$ to $\{n\} \times [0, 1]$. -/
theorem condensesOnto_sigma_nat_unitInterval_onePoint_prod :
    CondensesOnto (Σ _ : ℕ, unitInterval) (OnePoint ℕ × unitInterval) := by
  let f : (Σ _ : ℕ, unitInterval) → OnePoint ℕ × unitInterval
    | ⟨0, t⟩ => (∞, t)
    | ⟨n + 1, t⟩ => ((n : OnePoint ℕ), t)
  have hf_cont : Continuous f := by
    refine continuous_sigma fun n ↦ ?_
    cases n with
    | zero => exact continuous_const.prodMk continuous_id
    | succ n => exact continuous_const.prodMk continuous_id
  have hf_inj : Function.Injective f := by
    rintro ⟨m, s⟩ ⟨n, t⟩ h
    cases m <;> cases n
    · exact congrArg (Sigma.mk 0) (Prod.ext_iff.mp h).2
    · exact False.elim (OnePoint.infty_ne_coe _ (Prod.ext_iff.mp h).1)
    · exact False.elim (OnePoint.coe_ne_infty _ (Prod.ext_iff.mp h).1)
    · have hnat : (_ : ℕ) = _ := OnePoint.coe_eq_coe.mp (Prod.ext_iff.mp h).1
      subst hnat
      exact congrArg (Sigma.mk _) (Prod.ext_iff.mp h).2
  have hf_surj : Function.Surjective f := by
    rintro ⟨p, t⟩
    induction p using OnePoint.rec with
    | infty => exact ⟨⟨0, t⟩, rfl⟩
    | coe k => exact ⟨⟨k + 1, t⟩, rfl⟩
  exact ⟨f, hf_cont, hf_inj, hf_surj⟩

/-- Intended-domain non-vacuity witness for
`Papers.arxiv_2511_13850.condensesOnto_separable_of_sigma_weight_le_continuum`: the countable sum
$\bigoplus_{n \in \mathbb{N}} [0, 1]$ satisfies every hypothesis and condenses onto an infinite
separable Tychonoff space of weight at most $\aleph_0$. -/
theorem witness_condensesOnto_separable_sigma_nat_unitInterval :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T35Space Y) (_ : SeparableSpace Y) (_ : Infinite Y),
      CondensesOnto (Σ _ : ℕ, unitInterval) Y ∧
        topologicalWeight Y ≤
          max (Cardinal.log #ℕ) (⨆ _ : ℕ, topologicalWeight unitInterval) := by
  have hw : ∀ _ : ℕ, topologicalWeight unitInterval ≤ (𝔠 : Cardinal.{0}) := fun _ ↦ by
    obtain ⟨B, hBcnt, -, hBbasis⟩ := exists_countable_basis unitInterval
    exact (topologicalWeight_le_card_of_isTopologicalBasis hBbasis).trans
      ((Cardinal.le_aleph0_iff_set_countable.mpr hBcnt).trans Cardinal.aleph0_le_continuum)
  exact condensesOnto_separable_of_sigma_weight_le_continuum ℕ (by simp)
    (Cardinal.mk_nat.symm ▸
      Cardinal.aleph0_le_continuum.trans (Cardinal.cantor (𝔠 : Cardinal.{0})).le)
    (fun _ ↦ unitInterval) hw

/-- Intended-domain non-vacuity witness for
`Papers.arxiv_2511_13850.exists_areSomewhereHomeomorphic_of_sigmaCompact_condensesOnto` on
$\bigoplus_{n \in \mathbb{N}} [0, 1]$ condensing onto
$\mathrm{OnePoint}\,\mathbb{N} \times [0, 1]$. -/
theorem witness_exists_areSomewhereHomeomorphic_sigma_nat_unitInterval :
    ∃ _n : ℕ, AreSomewhereHomeomorphic unitInterval (OnePoint ℕ × unitInterval) := by
  have : BaireSpace (OnePoint ℕ × unitInterval) := BaireSpace.of_t2Space_locallyCompactSpace
  exact exists_areSomewhereHomeomorphic_of_sigmaCompact_condensesOnto
    condensesOnto_sigma_nat_unitInterval_onePoint_prod

/-- Intended-domain non-vacuity witness for
`Papers.arxiv_2511_13850.infinite_areSomewhereHomeomorphic_of_compact_condensesOnto`: along the
condensation of $\bigoplus_{n \in \mathbb{N}} [0, 1]$ onto
$\mathrm{OnePoint}\,\mathbb{N} \times [0, 1]$, infinitely many summands are somewhere homeomorphic
to the target. -/
theorem witness_infinite_areSomewhereHomeomorphic_sigma_nat_unitInterval :
    {_n : ℕ | AreSomewhereHomeomorphic unitInterval (OnePoint ℕ × unitInterval)}.Infinite := by
  have : BaireSpace (OnePoint ℕ × unitInterval) := BaireSpace.of_t2Space_locallyCompactSpace
  exact infinite_areSomewhereHomeomorphic_of_compact_condensesOnto
    condensesOnto_sigma_nat_unitInterval_onePoint_prod

/-- Intended-domain non-vacuity witness for
`Papers.arxiv_2511_13850.infinite_clopen_component_homeomorph_of_continuum_condensesOnto`: along
the condensation of $\bigoplus_{n \in \mathbb{N}} [0, 1]$ onto
$\mathrm{OnePoint}\,\mathbb{N} \times [0, 1]$, infinitely many summands are homeomorphic to clopen
connected components of the target. -/
theorem witness_infinite_clopen_component_sigma_nat_unitInterval :
    {_n : ℕ | ∃ C : Set (OnePoint ℕ × unitInterval),
      (∃ y : OnePoint ℕ × unitInterval, connectedComponent y = C) ∧
      IsClopen C ∧ Nonempty (unitInterval ≃ₜ C)}.Infinite :=
  infinite_clopen_component_homeomorph_of_continuum_condensesOnto
    condensesOnto_sigma_nat_unitInterval_onePoint_prod

end IntendedDomainWitnesses

end Papers.arxiv_2511_13850
