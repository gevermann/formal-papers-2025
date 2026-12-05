module

public import PaperLib.SetTheory.Cardinal.EndExtensionTree
public import PaperLib.SetTheory.Cardinal.KurepaTree
public import Papers.arxiv_2511_13850.DiscreteSpectrum

import TauCeti.SetTheory.Cardinal.AlephOne

/-!
# Cofinal Branches of $\omega_1$-Trees and the Separable Compact Spectrum under CH

Lean 4 formalization with standard Lean axioms of the $\omega_1$-tree cofinal-branch
characterization of the separable compact cardinality spectrum $\mathbf{S}$ under
`ContinuumHypothesis` (Section 4.1, lines 208–216) together with the standing infinite-space
convention (Section 1, line 69) of István Juhász, Jan van Mill, and Lajos Soukup,
*Condensations with extra properties* (`arXiv:2511.13850v1`,
`Condensations_4.tex`, public-domain dedication `CC0`).

## Main declarations

- `Papers.arxiv_2511_13850.DisjointCountableChainsOmega1`,
  `Papers.arxiv_2511_13850.instPartialOrderDisjointCountableChainsOmega1`,
  `Papers.arxiv_2511_13850.isOmega1Tree_disjointCountableChainsOmega1`,
  `Papers.arxiv_2511_13850.cardinalMk_disjointCountableChainsOmega1`,
  `Papers.arxiv_2511_13850.cofinalBranches_disjointCountableChainsOmega1_eq_empty`,
  `Papers.arxiv_2511_13850.cardinalMk_cofinalBranches_disjointCountableChainsOmega1`,
  `Papers.arxiv_2511_13850.not_literal_tree_branch_eq_separableCompactSpectrum`:
  an explicit $\omega_1$-tree of height $\omega_1$ and cardinality $\aleph_1$ having zero cofinal
  branches (`Order.cofinalBranches`), witnessing that the unrestricted tree-branch cardinality set
  contains $0 \notin \mathbf{S}$.
- `Papers.arxiv_2511_13850.separableCompactSpectrum_eq_omega1Tree_branches_of_ch`,
  `Papers.arxiv_2511_13850.separableCompactSpectrum_inter_Ioo_eq_omega1Tree_branches_of_ch`:
  under `ContinuumHypothesis`, `Papers.arxiv_2511_13850.separableCompactSpectrum` ($\mathbf{S}$)
  equals the set of infinite cardinals $\kappa \ge \aleph_0$ realized as the cardinality of
  `Order.cofinalBranches` for an $\omega_1$-tree $T$ of cardinality $\aleph_1$, and coincides
  without any lower-bound guard on the open cardinal interval $(\aleph_1, 2^{\aleph_1})$.

## Source correspondence

In `Condensations_4.tex` (`arXiv:2511.13850v1`):

- Section 1 (`line 69`, standing infinite Tychonoff convention) & Section 4.1 (`lines 208–216`,
  closed subspaces of $\mathbb{I}^{\omega_1}$ and cofinal branches `Order.cofinalBranches` of
  $\omega_1$-trees of cardinality $\aleph_1$ under CH):
  `Order.cofinalBranches`,
  `Papers.arxiv_2511_13850.DisjointCountableChainsOmega1`,
  `Papers.arxiv_2511_13850.instPartialOrderDisjointCountableChainsOmega1`,
  `Papers.arxiv_2511_13850.isOmega1Tree_disjointCountableChainsOmega1`,
  `Papers.arxiv_2511_13850.cardinalMk_disjointCountableChainsOmega1`,
  `Papers.arxiv_2511_13850.cofinalBranches_disjointCountableChainsOmega1_eq_empty`,
  `Papers.arxiv_2511_13850.cardinalMk_cofinalBranches_disjointCountableChainsOmega1`,
  `Papers.arxiv_2511_13850.not_literal_tree_branch_eq_separableCompactSpectrum`,
  `Papers.arxiv_2511_13850.separableCompactSpectrum_eq_omega1Tree_branches_of_ch`,
  `Papers.arxiv_2511_13850.separableCompactSpectrum_inter_Ioo_eq_omega1Tree_branches_of_ch`.

## Formalization notes

- **Line 210 ($\omega_1$-tree cofinal-branch display lower bound)**:
  `Condensations_4.tex` writes
  $\mathbf{S} = \{|\mathrm{br}(T)| : T \text{ is a tree with } \mathrm{ht}(T) = |T| = \omega_1\}$
  under CH without restricting to trees with infinitely many cofinal branches. Under the standing
  infinite-space convention (Section 1, line 69), $\mathbf{S}$ consists of infinite cardinals,
  whereas `Papers.arxiv_2511_13850.DisjointCountableChainsOmega1` has height $\omega_1$,
  cardinality $\aleph_1$, and $0$ cofinal branches (`Order.cofinalBranches`)
  (`Papers.arxiv_2511_13850.not_literal_tree_branch_eq_separableCompactSpectrum`). Requiring
  $\aleph_0 \le |\mathrm{br}(T)|$
  (`Papers.arxiv_2511_13850.separableCompactSpectrum_eq_omega1Tree_branches_of_ch`) or
  intersecting with the target interval $(\aleph_1, 2^{\aleph_1})$
  (`Papers.arxiv_2511_13850.separableCompactSpectrum_inter_Ioo_eq_omega1Tree_branches_of_ch`)
  yields exact equalities.
-/

public section

universe u

namespace Papers.arxiv_2511_13850

open Cardinal Set Topology TopologicalSpace Order

section TreeBranchesAndSpectrum

private abbrev OmegaOneType : Type u := (Cardinal.aleph.{u} 1).ord.ToType

/-- An $\omega_1$-tree of cardinality $\aleph_1$ with zero cofinal branches
(`Order.cofinalBranches`), built as the disjoint union over all $\gamma < \omega_1$ possessing a
predecessor (`∃ x, x < γ`) of `Set.Iio γ`, ordered coordinatewise within each summand. -/
@[expose] def DisjointCountableChainsOmega1 : Type u :=
  Σ α : {γ : (Cardinal.aleph.{u} 1).ord.ToType // ∃ x, x < γ}, Set.Iio α.1

/-- Partial order on `Papers.arxiv_2511_13850.DisjointCountableChainsOmega1` comparing nodes
within the same summand. -/
instance instPartialOrderDisjointCountableChainsOmega1 :
    PartialOrder DisjointCountableChainsOmega1.{u} where
  le p q := p.1 = q.1 ∧ p.2.1 ≤ q.2.1
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ hpq hqr := ⟨hpq.1.trans hqr.1, hpq.2.trans hqr.2⟩
  le_antisymm := by
    rintro ⟨α₁, x₁⟩ ⟨α₂, x₂⟩ ⟨h1, h2⟩ ⟨_, h4⟩
    cases h1
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (le_antisymm h2 h4)))

private lemma disjointCountableChainsOmega1_lt_iff
    {p q : DisjointCountableChainsOmega1.{u}} :
    p < q ↔ p.1 = q.1 ∧ p.2.1 < q.2.1 := by
  rw [lt_iff_le_not_ge]
  constructor
  · rintro ⟨⟨h1, h2⟩, hnot⟩
    refine ⟨h1, lt_of_le_of_ne h2 fun heq ↦ hnot ⟨h1.symm, heq.symm.le⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, h2.le⟩, fun ⟨_, h3⟩ ↦ not_le_of_gt h2 h3⟩

private lemma disjointCountableChainsOmega1_ext
    {p q : DisjointCountableChainsOmega1.{u}} (h1 : p.1 = q.1) (h2 : p.2.1 = q.2.1) : p = q := by
  rcases p with ⟨⟨γ₁, hγ₁⟩, ⟨x₁, hx₁⟩⟩
  rcases q with ⟨⟨γ₂, hγ₂⟩, ⟨x₂, hx₂⟩⟩
  cases h1
  cases h2
  rfl

private lemma isSetTheoreticTree_disjointCountableChainsOmega1 :
    Order.IsSetTheoreticTree DisjointCountableChainsOmega1.{u} := by
  intro t
  let r : Set.Iio t → Set.Iio t → Prop := fun x y ↦ x.1 < y.1
  let f : Set.Iio t → Set.Iio t.2.1 := fun x ↦
    ⟨x.1.2.1, (disjointCountableChainsOmega1_lt_iff.mp x.2).2⟩
  have hf_inj : Function.Injective f := fun x y hxy ↦ by
    apply Subtype.ext
    have h1x := (disjointCountableChainsOmega1_lt_iff.mp x.2).1
    have h1y := (disjointCountableChainsOmega1_lt_iff.mp y.2).1
    exact disjointCountableChainsOmega1_ext (h1x.trans h1y.symm) (congrArg Subtype.val hxy)
  have hf_rel : ∀ x y : Set.Iio t, r x y ↔ f x < f y := fun x y ↦ by
    change x.1 < y.1 ↔ x.1.2.1 < y.1.2.1
    rw [disjointCountableChainsOmega1_lt_iff]
    have h1x := (disjointCountableChainsOmega1_lt_iff.mp x.2).1
    have h1y := (disjointCountableChainsOmega1_lt_iff.mp y.2).1
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h1x.trans h1y.symm, h⟩⟩
  have hwo : IsWellOrder (Set.Iio t.2.1) (· < ·) := inferInstance
  exact
    { trichotomous := fun x y hxy hyx ↦ hf_inj <| hwo.trichotomous (f x) (f y)
        (fun h ↦ hxy ((hf_rel x y).mpr h)) (fun h ↦ hyx ((hf_rel y x).mpr h))
      wf := Subrelation.wf (fun h ↦ (hf_rel _ _).mp h) (InvImage.wf f hwo.wf) }

private lemma treeHeight_disjointCountableChainsOmega1
    (t : DisjointCountableChainsOmega1.{u}) :
    Order.treeHeight isSetTheoreticTree_disjointCountableChainsOmega1 t =
      Ordinal.typein LT.lt t.2.1 := by
  rw [Order.treeHeight_eq_type]
  have hwt : IsWellOrder (Set.Iio t) (fun x y ↦ x.1 < y.1) :=
    isSetTheoreticTree_disjointCountableChainsOmega1 t
  have hwl : IsWellOrder (Set.Iio t.2.1) LT.lt := inferInstance
  let e : RelIso (fun x y : Set.Iio t ↦ x.1 < y.1)
      (LT.lt : Set.Iio t.2.1 → Set.Iio t.2.1 → Prop) :=
    { toFun := fun x ↦ ⟨x.1.2.1, (disjointCountableChainsOmega1_lt_iff.mp x.2).2⟩
      invFun := fun y ↦ ⟨⟨t.1, ⟨y.1, (Set.mem_Iio.mp y.2).trans t.2.2⟩⟩,
        disjointCountableChainsOmega1_lt_iff.mpr ⟨rfl, y.2⟩⟩
      left_inv := fun x ↦ Subtype.ext <| disjointCountableChainsOmega1_ext
        (disjointCountableChainsOmega1_lt_iff.mp x.2).1.symm rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := fun {x y} ↦ by
        change x.1.2.1 < y.1.2.1 ↔ x.1 < y.1
        rw [disjointCountableChainsOmega1_lt_iff]
        have h1x := (disjointCountableChainsOmega1_lt_iff.mp x.2).1
        have h1y := (disjointCountableChainsOmega1_lt_iff.mp y.2).1
        exact ⟨fun h ↦ ⟨h1x.trans h1y.symm, h⟩, fun h ↦ h.2⟩ }
  exact (@Ordinal.type_eq _ _ _ _ hwt hwl).mpr ⟨e⟩ |>.trans (Ordinal.type_Iio_lt t.2.1)

/-- `Papers.arxiv_2511_13850.DisjointCountableChainsOmega1.{u}` is an $\omega_1$-tree
(`Order.IsOmega1Tree`). -/
theorem isOmega1Tree_disjointCountableChainsOmega1 :
    Order.IsOmega1Tree DisjointCountableChainsOmega1.{u} := by
  rw [Order.isOmega1Tree_iff]
  refine ⟨isSetTheoreticTree_disjointCountableChainsOmega1, fun α hα ↦ ?_,
    Set.eq_empty_iff_forall_notMem.mpr fun t ht ↦ ?_⟩
  · have hα' : α < Ordinal.type (α := OmegaOneType.{u}) LT.lt := by
      simpa [Ordinal.type_toType, Cardinal.ord_aleph] using hα
    let x : OmegaOneType.{u} := Ordinal.enum LT.lt ⟨α, hα'⟩
    have : NoMaxOrder OmegaOneType.{u} := Cardinal.noMaxOrder (Cardinal.aleph0_le_aleph 1)
    obtain ⟨γ, hxγ⟩ := exists_gt x
    let t : DisjointCountableChainsOmega1.{u} := ⟨⟨γ, x, hxγ⟩, ⟨x, Set.mem_Iio.mpr hxγ⟩⟩
    refine ⟨t, ?_⟩
    rw [Order.mem_treeLevel_iff, treeHeight_disjointCountableChainsOmega1]
    exact Ordinal.typein_enum LT.lt hα'
  · rw [Order.mem_treeLevel_iff, treeHeight_disjointCountableChainsOmega1] at ht
    have hlt : Ordinal.typein LT.lt t.2.1 < Ordinal.omega 1 := by
      simpa [Cardinal.ord_aleph] using Ordinal.typein_lt_self t.2.1
    exact hlt.ne ht

/-- The cardinality of `Papers.arxiv_2511_13850.DisjointCountableChainsOmega1.{u}` equals
$\aleph_1$. -/
theorem cardinalMk_disjointCountableChainsOmega1 :
    #DisjointCountableChainsOmega1.{u} = Cardinal.aleph 1 := by
  refine le_antisymm ?_ isOmega1Tree_disjointCountableChainsOmega1.mk_ge_aleph_one
  have hIio_le : ∀ γ : OmegaOneType.{u}, #(Set.Iio γ) ≤ Cardinal.aleph0 := fun γ ↦ by
    have hord : (Ordinal.typein LT.lt γ).card < Cardinal.aleph 1 :=
      Cardinal.lt_ord.mp (Ordinal.typein_lt_self γ)
    have hcard_eq : #(Set.Iio γ) = (Ordinal.typein LT.lt γ).card := by
      rw [← Ordinal.card_type (r := (LT.lt : Set.Iio γ → Set.Iio γ → Prop)),
        Ordinal.type_Iio_lt γ]
    rw [hcard_eq]
    exact Order.le_of_lt_succ (by simpa [Cardinal.succ_aleph0] using hord)
  have hidx_le : #{γ : OmegaOneType.{u} // ∃ x, x < γ} ≤ Cardinal.aleph.{u} 1 := by
    calc
      #{γ : OmegaOneType.{u} // ∃ x, x < γ} ≤ #OmegaOneType.{u} := Cardinal.mk_subtype_le _
      _ = Cardinal.aleph 1 := Cardinal.mk_ord_toType _
  calc
    #DisjointCountableChainsOmega1.{u} =
        Cardinal.sum (fun α : {γ : OmegaOneType.{u} // ∃ x, x < γ} ↦ #(Set.Iio α.1)) :=
      Cardinal.mk_sigma (f := fun α : {γ : OmegaOneType.{u} // ∃ x, x < γ} ↦ ↥(Set.Iio α.1))
    _ ≤ #{γ : OmegaOneType.{u} // ∃ x, x < γ} * Cardinal.aleph0 := by
      refine (Cardinal.sum_le_sum (fun α : {γ : OmegaOneType.{u} // ∃ x, x < γ} ↦ #(Set.Iio α.1))
        (fun _ ↦ Cardinal.aleph0) fun α ↦ hIio_le α.1).trans_eq ?_
      simp
    _ ≤ Cardinal.aleph 1 * Cardinal.aleph0 := mul_le_mul' hidx_le le_rfl
    _ = Cardinal.aleph 1 :=
      Cardinal.mul_aleph0_eq (Cardinal.aleph0_le_aleph 1)

/-- `Papers.arxiv_2511_13850.DisjointCountableChainsOmega1.{u}` has no cofinal branches
(`Order.cofinalBranches`). -/
theorem cofinalBranches_disjointCountableChainsOmega1_eq_empty :
    Order.cofinalBranches
        isOmega1Tree_disjointCountableChainsOmega1.{u}.isSetTheoreticTree (Cardinal.aleph 1) =
      ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro C hC
  have hC' := Order.mem_cofinalBranches_iff.mp hC
  rcases hC' with ⟨hchain, hcof⟩
  have h0_lt : (0 : Ordinal.{u}) < (Cardinal.aleph.{u} 1).ord := by
    rw [Cardinal.lt_ord, Ordinal.card_zero]
    exact Cardinal.aleph_pos 1
  obtain ⟨t₀, ht₀C, -⟩ := hcof 0 h0_lt
  have hbound : Ordinal.typein LT.lt t₀.1.1 < (Cardinal.aleph.{u} 1).ord :=
    Ordinal.typein_lt_self t₀.1.1
  obtain ⟨t₁, ht₁C, ht₁_lvl⟩ := hcof (Ordinal.typein LT.lt t₀.1.1) hbound
  have hcomp : t₀ ≤ t₁ ∨ t₁ ≤ t₀ := hchain.total ht₀C ht₁C
  have h1_eq : t₁.1 = t₀.1 := by
    rcases hcomp with h | h
    · exact h.1.symm
    · exact h.1
  have hht : Order.treeHeight isSetTheoreticTree_disjointCountableChainsOmega1 t₁ =
      Ordinal.typein LT.lt t₀.1.1 := by
    rw [Order.mem_treeLevel_iff] at ht₁_lvl
    exact ht₁_lvl
  rw [treeHeight_disjointCountableChainsOmega1] at hht
  have hlt : t₁.2.1 < t₀.1.1 := h1_eq ▸ t₁.2.2
  exact (Ordinal.typein_lt_typein LT.lt |>.mpr hlt).ne hht

/-- The number of cofinal branches (`Order.cofinalBranches`) of
`Papers.arxiv_2511_13850.DisjointCountableChainsOmega1.{u}` is $0$. -/
@[simp]
theorem cardinalMk_cofinalBranches_disjointCountableChainsOmega1 :
    #(Order.cofinalBranches
        isOmega1Tree_disjointCountableChainsOmega1.{u}.isSetTheoreticTree (Cardinal.aleph 1)) =
      0 := by
  simp [cofinalBranches_disjointCountableChainsOmega1_eq_empty]

/-- The spectrum `Papers.arxiv_2511_13850.separableCompactSpectrum` ($\mathbf{S}$) is not
equal to the unrestricted set of cardinalities
`#(Order.cofinalBranches hT.isSetTheoreticTree (Cardinal.aleph 1))` over $\omega_1$-trees $T$ with
`#T = Cardinal.aleph 1`, because `Papers.arxiv_2511_13850.DisjointCountableChainsOmega1` realizes
$0 \notin \mathbf{S}$. -/
theorem not_literal_tree_branch_eq_separableCompactSpectrum :
    separableCompactSpectrum.{u} ≠
      {κ : Cardinal.{u} | ∃ (T : Type u) (_ : PartialOrder T) (hT : Order.IsOmega1Tree T),
        #T = Cardinal.aleph 1 ∧
          #(Order.cofinalBranches hT.isSetTheoreticTree (Cardinal.aleph 1)) = κ} := by
  intro heq
  have h0_mem : (0 : Cardinal.{u}) ∈
      {κ : Cardinal.{u} | ∃ (T : Type u) (_ : PartialOrder T) (hT : Order.IsOmega1Tree T),
        #T = Cardinal.aleph 1 ∧
          #(Order.cofinalBranches hT.isSetTheoreticTree (Cardinal.aleph 1)) = κ} :=
    ⟨DisjointCountableChainsOmega1.{u}, inferInstance, isOmega1Tree_disjointCountableChainsOmega1,
      cardinalMk_disjointCountableChainsOmega1,
      cardinalMk_cofinalBranches_disjointCountableChainsOmega1⟩
  rw [← heq] at h0_mem
  have hle := (separableCompactSpectrum_subset_Icc h0_mem).1
  exact not_le_of_gt Cardinal.aleph0_pos hle

private lemma treeHeight_subtype_of_isLowerSet {T : Type u} [PartialOrder T]
    (hT : Order.IsSetTheoreticTree T) {S : Set T} (hS : IsLowerSet S)
    (t : S) :
    Order.treeHeight (hT.subtype S) t = Order.treeHeight hT t.1 := by
  rw [Order.treeHeight_eq_type, Order.treeHeight_eq_type]
  have hws : IsWellOrder (Set.Iio t) (fun x y ↦ x.1 < y.1) := hT.subtype S t
  have hwt : IsWellOrder (Set.Iio t.1) (fun x y ↦ x.1 < y.1) := hT t.1
  let e : RelIso (fun x y : Set.Iio t ↦ x.1 < y.1)
      (fun x y : Set.Iio t.1 ↦ x.1 < y.1) :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, hS y.2.le t.2⟩, y.2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := Iff.rfl }
  exact (@Ordinal.type_eq _ _ _ _ hws hwt).mpr ⟨e⟩

private lemma exists_gt_finset_omegaOne (F : Finset OmegaOneType.{u}) :
    ∃ γ : OmegaOneType.{u}, ∀ i ∈ F, i < γ := by
  have : NoMaxOrder OmegaOneType.{u} := Cardinal.noMaxOrder (Cardinal.aleph0_le_aleph 1)
  by_cases hF : F.Nonempty
  · obtain ⟨γ, hγ⟩ := exists_gt (F.max' hF)
    exact ⟨γ, fun i hi ↦ (F.le_max' i hi).trans_lt hγ⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hF
    subst hF
    have h0 : (0 : Ordinal.{u}) < Ordinal.type (α := OmegaOneType.{u}) LT.lt := by
      rw [Ordinal.type_toType, Cardinal.lt_ord, Ordinal.card_zero]
      exact Cardinal.aleph_pos 1
    exact ⟨Ordinal.enum LT.lt ⟨0, h0⟩, fun _ hi ↦ False.elim (Finset.notMem_empty _ hi)⟩

private lemma cardinalMk_endExtensionTree_omegaOne_le_aleph1_of_ch (hCH : ContinuumHypothesis) :
    #(Order.EndExtensionTree OmegaOneType.{u} unitInterval) ≤ Cardinal.aleph.{u} 1 := by
  have hc : (𝔠 : Cardinal.{u}) = Cardinal.aleph 1 :=
    Cardinal.continuumHypothesis_iff_continuum_eq_aleph_one.mp hCH
  let E := Order.EndExtensionTree OmegaOneType.{u} unitInterval
  let φ : E → Σ γ : OmegaOneType.{u}, (Set.Iio γ → unitInterval) := fun s ↦ ⟨s.len, s.val⟩
  have hφ_inj : Function.Injective φ := fun s t h ↦ by
    have hlen : s.len = t.len := (Sigma.ext_iff.mp h).1
    refine Order.EndExtensionTree.ext hlen fun i hi ↦ ?_
    have hval := (Sigma.ext_iff.mp h).2
    have hfun : HEq s.val t.val := hval
    have : ∀ (γ₁ γ₂ : OmegaOneType.{u}) (hγ : γ₁ = γ₂)
        (f₁ : Set.Iio γ₁ → unitInterval) (f₂ : Set.Iio γ₂ → unitInterval),
        HEq f₁ f₂ → ∀ (i : OmegaOneType.{u}) (hi : i < γ₁),
          f₁ ⟨i, hi⟩ = f₂ ⟨i, hγ ▸ hi⟩ := by
      rintro γ₁ γ₂ rfl f₁ f₂ hf i hi
      cases eq_of_heq hf
      rfl
    exact this s.len t.len hlen s.val t.val hfun i hi
  have hfib_le : ∀ γ : OmegaOneType.{u}, #(Set.Iio γ → unitInterval) ≤ Cardinal.aleph.{u} 1 := by
    intro γ
    have hord : (Ordinal.typein LT.lt γ).card < Cardinal.aleph 1 :=
      Cardinal.lt_ord.mp (Ordinal.typein_lt_self γ)
    have hcard_eq : #(Set.Iio γ) = (Ordinal.typein LT.lt γ).card := by
      rw [← Ordinal.card_type (r := (LT.lt : Set.Iio γ → Set.Iio γ → Prop)),
        Ordinal.type_Iio_lt γ]
    have hIio_le : #(Set.Iio γ) ≤ Cardinal.aleph0 := by
      rw [hcard_eq]
      exact Order.le_of_lt_succ (by simpa [Cardinal.succ_aleph0] using hord)
    have hunit : #unitInterval = (𝔠 : Cardinal.{0}) := Cardinal.mk_unitInterval
    calc
      #(Set.Iio γ → unitInterval) =
          (Cardinal.lift.{u, 0} #unitInterval) ^ #(Set.Iio γ) := by
        rw [Cardinal.mk_arrow, Cardinal.lift_id']
      _ = (𝔠 : Cardinal.{u}) ^ #(Set.Iio γ) := by
        rw [hunit, Cardinal.lift_continuum]
      _ ≤ (𝔠 : Cardinal.{u}) ^ Cardinal.aleph0.{u} :=
        Cardinal.power_le_power_left (Cardinal.aleph0_pos.trans_le Cardinal.aleph0_le_continuum).ne'
          hIio_le
      _ = (2 : Cardinal.{u}) ^ (Cardinal.aleph0.{u} * Cardinal.aleph0.{u}) := by
        rw [← Cardinal.two_power_aleph0, ← Cardinal.power_mul]
      _ = (𝔠 : Cardinal.{u}) := by rw [Cardinal.aleph0_mul_aleph0, Cardinal.two_power_aleph0]
      _ = Cardinal.aleph 1 := hc
  calc
    #E ≤ #(Σ γ : OmegaOneType.{u}, (Set.Iio γ → unitInterval)) :=
      Cardinal.mk_le_of_injective hφ_inj
    _ = Cardinal.sum (fun γ : OmegaOneType.{u} ↦ #(Set.Iio γ → unitInterval)) :=
      Cardinal.mk_sigma (f := fun γ : OmegaOneType.{u} ↦ (Set.Iio γ → unitInterval))
    _ ≤ #OmegaOneType.{u} * Cardinal.aleph.{u} 1 := by
      refine (Cardinal.sum_le_sum _ (fun _ ↦ Cardinal.aleph.{u} 1) hfib_le).trans_eq ?_
      simp
    _ = Cardinal.aleph 1 * Cardinal.aleph 1 := by rw [Cardinal.mk_ord_toType]
    _ = Cardinal.aleph 1 := Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph 1)

private lemma spectrum_subset_omega1Tree_branches_of_ch (hCH : ContinuumHypothesis)
    {κ : Cardinal.{u}} (hκ : κ ∈ separableCompactSpectrum.{u}) :
    Cardinal.aleph0 ≤ κ ∧
      ∃ (T : Type u) (_ : PartialOrder T) (hT : Order.IsOmega1Tree T),
        #T = Cardinal.aleph 1 ∧
          #(Order.cofinalBranches hT.isSetTheoreticTree (Cardinal.aleph 1)) = κ := by
  refine ⟨(separableCompactSpectrum_subset_Icc hκ).1, ?_⟩
  rw [separableCompactSpectrum_eq_weight_le_aleph1_of_ch hCH] at hκ
  obtain ⟨X, tX, hC, hT2, hI, hw, rfl⟩ := hκ
  let I := OmegaOneType.{u}
  have hI_card : #I = Cardinal.aleph.{u} 1 := Cardinal.mk_ord_toType (Cardinal.aleph.{u} 1)
  have hI_inf : Cardinal.aleph0 ≤ #I := hI_card ▸ Cardinal.aleph0_le_aleph 1
  have hI_wt : topologicalWeight X ≤ #I := hI_card ▸ hw
  obtain ⟨ι, hι⟩ := exists_isClosedEmbedding_pi_unitInterval_of_le X I hI_inf hI_wt
  let K : Set (I → unitInterval) := Set.range ι
  have hK_closed : IsClosed K := hι.isClosed_range
  have hK_card : #K = #X := (Cardinal.mk_congr (Equiv.ofInjective ι hι.injective)).symm
  let TSet : Set (Order.EndExtensionTree I unitInterval) :=
    {s | ∃ x ∈ K, ∀ (i : I) (hi : i < s.len), s.val ⟨i, hi⟩ = x i}
  have hTSet_lower : IsLowerSet TSet := by
    rintro s t hts ⟨x, hxK, hx⟩
    exact ⟨x, hxK, fun i hi ↦ (Order.EndExtensionTree.val_eq_of_le hts hi).trans
      (hx i (hi.trans_le (Order.EndExtensionTree.len_le_of_le hts)))⟩
  let hBase := Order.isSetTheoreticTree_endExtensionTree I unitInterval
  let hSub := hBase.subtype TSet
  have hht : ∀ s : TSet, Order.treeHeight hSub s = Ordinal.typein LT.lt s.1.len := fun s ↦
    (treeHeight_subtype_of_isLowerSet hBase hTSet_lower s).trans
      (Order.treeHeight_endExtensionTree s.1)
  have hT_omega1 : Order.IsOmega1Tree TSet := by
    rw [Order.isOmega1Tree_iff]
    refine ⟨hSub, fun α hα ↦ ?_, Set.eq_empty_iff_forall_notMem.mpr fun s hs ↦ ?_⟩
    · obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
      have hα' : α < Ordinal.type (α := I) LT.lt := by
        rw [Ordinal.type_toType, Cardinal.ord_aleph]
        exact hα
      let γ : I := Ordinal.enum LT.lt ⟨α, hα'⟩
      let s : Order.EndExtensionTree I unitInterval := ⟨γ, fun i ↦ ι x₀ i.1⟩
      have hs : s ∈ TSet := ⟨ι x₀, Set.mem_range_self x₀, fun _ _ ↦ rfl⟩
      refine ⟨⟨s, hs⟩, ?_⟩
      rw [Order.mem_treeLevel_iff, hht ⟨s, hs⟩]
      exact Ordinal.typein_enum LT.lt hα'
    · rw [Order.mem_treeLevel_iff, hht s] at hs
      have hlt : Ordinal.typein LT.lt s.1.len < Ordinal.omega 1 := by
        simpa [Cardinal.ord_aleph] using Ordinal.typein_lt_self s.1.len
      exact hlt.ne hs
  have hT_card : #TSet = Cardinal.aleph 1 := by
    refine le_antisymm ?_ hT_omega1.mk_ge_aleph_one
    exact (Cardinal.mk_set_le TSet).trans
      (cardinalMk_endExtensionTree_omegaOne_le_aleph1_of_ch hCH)
  let Φ : K → Order.cofinalBranches hT_omega1.isSetTheoreticTree (Cardinal.aleph 1) := fun x ↦
    ⟨{s : TSet | ∀ (i : I) (hi : i < s.1.len), s.1.val ⟨i, hi⟩ = x.1 i}, by
      refine Order.mem_cofinalBranches_iff.mpr ⟨?_, ?_⟩
      · intro s₁ hs₁ s₂ hs₂ _
        rcases le_total s₁.1.len s₂.1.len with hle | hle
        · exact Or.inl ⟨hle, fun i hi ↦ (hs₁ i hi).trans (hs₂ i (hi.trans_le hle)).symm⟩
        · exact Or.inr ⟨hle, fun i hi ↦ (hs₂ i hi).trans (hs₁ i (hi.trans_le hle)).symm⟩
      · intro α hα
        have hα' : α < Ordinal.type (α := I) LT.lt := by
          rw [Ordinal.type_toType]
          exact hα
        let γ : I := Ordinal.enum LT.lt ⟨α, hα'⟩
        let s : Order.EndExtensionTree I unitInterval := ⟨γ, fun i ↦ x.1 i.1⟩
        have hs : s ∈ TSet := ⟨x.1, x.2, fun _ _ ↦ rfl⟩
        refine ⟨⟨s, hs⟩, fun _ _ ↦ rfl, ?_⟩
        rw [Order.mem_treeLevel_iff, hht ⟨s, hs⟩]
        exact Ordinal.typein_enum LT.lt hα'⟩
  have hΦ_bij : Function.Bijective Φ := by
    have : NoMaxOrder I := Cardinal.noMaxOrder (Cardinal.aleph0_le_aleph 1)
    refine ⟨fun x₁ x₂ hx ↦ ?_, fun ⟨C, hC⟩ ↦ ?_⟩
    · apply Subtype.ext
      funext i
      let γ := Order.succ i
      let s : Order.EndExtensionTree I unitInterval := ⟨γ, fun j ↦ x₁.1 j.1⟩
      have hs : s ∈ TSet := ⟨x₁.1, x₁.2, fun _ _ ↦ rfl⟩
      have hmem₁ : (⟨s, hs⟩ : TSet) ∈ (Φ x₁).1 := fun _ _ ↦ rfl
      have hmem₂ : (⟨s, hs⟩ : TSet) ∈ (Φ x₂).1 := (congrArg Subtype.val hx) ▸ hmem₁
      exact hmem₂ i (Order.lt_succ i)
    · have hC' := Order.mem_cofinalBranches_iff.mp hC
      rcases hC' with ⟨hC_chain, hC_cof⟩
      have hex_succ : ∀ i : I, ∃ s : TSet, s ∈ C ∧ s.1.len = Order.succ i := fun i ↦ by
        have hord : Ordinal.typein LT.lt (Order.succ i) < (Cardinal.aleph.{u} 1).ord := by
          simpa [Cardinal.ord_aleph] using Ordinal.typein_lt_self (Order.succ i)
        obtain ⟨s, hsC, hs_lvl⟩ := hC_cof (Ordinal.typein LT.lt (Order.succ i)) hord
        rw [Order.mem_treeLevel_iff, hht s] at hs_lvl
        exact ⟨s, hsC, Ordinal.typein_injective LT.lt hs_lvl⟩
      choose s_i hs_iC hs_ilen using hex_succ
      let x : I → unitInterval := fun i ↦
        (s_i i).1.val ⟨i, (hs_ilen i).symm ▸ Order.lt_succ i⟩
      have hC_sub : ∀ s ∈ C, ∀ (i : I) (hi : i < s.1.len), s.1.val ⟨i, hi⟩ = x i := by
        intro s hsC i hi
        rcases hC_chain.total hsC (hs_iC i) with hle | hle
        · exact Order.EndExtensionTree.val_eq_of_le hle hi
        · exact (Order.EndExtensionTree.val_eq_of_le hle ((hs_ilen i).symm ▸ Order.lt_succ i)).symm
      have hxK : x ∈ K := by
        rw [← hK_closed.closure_eq, mem_closure_iff]
        intro W hWo hxW
        obtain ⟨F, U, hUo, hUsub⟩ := isOpen_pi_iff.mp hWo x hxW
        obtain ⟨γ, hγ⟩ := exists_gt_finset_omegaOne F
        have hγ_ord : Ordinal.typein LT.lt γ < (Cardinal.aleph.{u} 1).ord := by
          simpa [Cardinal.ord_aleph] using Ordinal.typein_lt_self γ
        obtain ⟨s, hsC, hs_lvl⟩ := hC_cof (Ordinal.typein LT.lt γ) hγ_ord
        rw [Order.mem_treeLevel_iff, hht s] at hs_lvl
        have hslen : s.1.len = γ := Ordinal.typein_injective LT.lt hs_lvl
        obtain ⟨y, hyK, hy⟩ := s.2
        refine ⟨y, hUsub fun i hiF ↦ ?_, hyK⟩
        have hi_lt : i < s.1.len := hslen.symm ▸ hγ i hiF
        rw [← hy i hi_lt, hC_sub s hsC i hi_lt]
        exact (hUo i hiF).2
      refine ⟨⟨x, hxK⟩, Subtype.ext (Set.Subset.antisymm ?_ ?_)⟩
      · intro s hs_phi
        have hslen_ord : Ordinal.typein LT.lt s.1.len < (Cardinal.aleph.{u} 1).ord := by
          simpa [Cardinal.ord_aleph] using Ordinal.typein_lt_self s.1.len
        obtain ⟨t, htC, ht_lvl⟩ := hC_cof (Ordinal.typein LT.lt s.1.len) hslen_ord
        rw [Order.mem_treeLevel_iff, hht t] at ht_lvl
        have htlen : t.1.len = s.1.len := Ordinal.typein_injective LT.lt ht_lvl
        have hst : s = t := Subtype.ext (Order.EndExtensionTree.ext htlen.symm fun i hi ↦
          (hs_phi i hi).trans (hC_sub t htC i (htlen.symm ▸ hi)).symm)
        exact hst ▸ htC
      · exact fun s hsC ↦ hC_sub s hsC
  have hbr_card :
      #(Order.cofinalBranches hT_omega1.isSetTheoreticTree (Cardinal.aleph 1)) = #X :=
    (Cardinal.mk_congr (Equiv.ofBijective Φ hΦ_bij)).symm.trans hK_card
  exact ⟨TSet, inferInstance, hT_omega1, hT_card, hbr_card⟩

private lemma countable_chain_of_not_cofinal {T : Type u} [PartialOrder T]
    (hT : Order.IsOmega1Tree T) {B : Set T} (hB_chain : Order.IsTreeChain B)
    (hB_lower : IsLowerSet B)
    (hB_not : ¬ ∀ α < (Cardinal.aleph.{u} 1).ord,
      (B ∩ Order.treeLevel hT.isSetTheoreticTree α).Nonempty) :
    B.Countable := by
  push Not at hB_not
  rcases hB_not with ⟨α, hα, hemp⟩
  have hB_ht : ∀ t ∈ B, Order.treeHeight hT.isSetTheoreticTree t < α := by
    intro t htB
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt
    · exact Set.eq_empty_iff_forall_notMem.mp hemp t ⟨htB, heq.symm⟩
    · obtain ⟨s, hst, hs_ht⟩ := hT.isSetTheoreticTree.exists_lt_treeHeight_eq hlt
      exact Set.eq_empty_iff_forall_notMem.mp hemp s ⟨hB_lower hst.le htB, hs_ht⟩
  let h : B → α.ToType := fun t ↦
    Ordinal.ToType.mk ⟨Order.treeHeight hT.isSetTheoreticTree t.1, hB_ht t.1 t.2⟩
  have hh_inj : Function.Injective h := fun t₁ t₂ ht ↦ by
    have heq : Order.treeHeight hT.isSetTheoreticTree t₁.1 =
        Order.treeHeight hT.isSetTheoreticTree t₂.1 :=
      congrArg Subtype.val (Ordinal.ToType.mk.injective ht)
    by_contra hne
    have hne' : t₁.1 ≠ t₂.1 := fun he ↦ hne (Subtype.ext he)
    rcases hB_chain.total t₁.2 t₂.2 with hle | hle
    · exact (hT.isSetTheoreticTree.treeHeight_lt_of_lt (lt_of_le_of_ne hle hne')).ne heq
    · exact (hT.isSetTheoreticTree.treeHeight_lt_of_lt (lt_of_le_of_ne hle hne'.symm)).ne
        heq.symm
  have hα_cnt : Countable α.ToType := by
    rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_toType]
    exact Order.le_of_lt_succ (by simpa [Cardinal.succ_aleph0] using Cardinal.lt_ord.mp hα)
  exact (Function.Injective.countable hh_inj).to_set

private lemma mk_countable_subsets_le_aleph1_of_ch (hCH : ContinuumHypothesis)
    {T : Type u} (hT_card : #T = Cardinal.aleph.{u} 1) :
    #{B : Set T | B.Countable} ≤ Cardinal.aleph.{u} 1 := by
  have hc : (𝔠 : Cardinal.{u}) = Cardinal.aleph 1 :=
    Cardinal.continuumHypothesis_iff_continuum_eq_aleph_one.mp hCH
  let φ : (ULift.{u, 0} ℕ → Option T) → {B : Set T | B.Countable} := fun g ↦
    ⟨{t : T | ∃ n : ULift.{u, 0} ℕ, g n = some t},
      (Set.countable_range g).preimage fun _ _ ↦ Option.some.inj⟩
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨B, hB⟩
    by_cases hBne : B.Nonempty
    · obtain ⟨g, hg⟩ := hB.exists_eq_range hBne
      refine ⟨fun n ↦ some (g n.down), Subtype.ext ?_⟩
      ext t
      change (∃ n : ULift.{u, 0} ℕ, some (g n.down) = some t) ↔ t ∈ B
      simp only [Option.some.injEq]
      constructor
      · rintro ⟨n, hn⟩
        rw [hg]
        exact ⟨n.down, hn⟩
      · intro ht
        rw [hg] at ht
        obtain ⟨n, hn⟩ := ht
        exact ⟨ULift.up n, hn⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hBne
      subst hBne
      refine ⟨fun _ ↦ none, Subtype.ext ?_⟩
      ext t
      simp [φ]
  have hdom_card : #(ULift.{u, 0} ℕ → Option T) = Cardinal.aleph.{u} 1 := by
    have hopt : #(Option T) = Cardinal.aleph.{u} 1 := by
      rw [Cardinal.mk_option, hT_card,
        Cardinal.add_eq_left (Cardinal.aleph0_le_aleph 1)
          (Cardinal.one_le_aleph0.trans (Cardinal.aleph0_le_aleph 1))]
    have hnat : #(ULift.{u, 0} ℕ) = Cardinal.aleph0.{u} := by
      rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
    rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, hopt, hnat, ← hc,
      ← Cardinal.two_power_aleph0, ← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0,
      Cardinal.two_power_aleph0, hc]
  exact (Cardinal.mk_le_of_surjective hφ_surj).trans_eq hdom_card

private lemma omega1Tree_branches_subset_spectrum_of_ch (hCH : ContinuumHypothesis)
    {κ : Cardinal.{u}} (hκ_inf : Cardinal.aleph0 ≤ κ)
    {T : Type u} [PartialOrder T] (hT : Order.IsOmega1Tree T)
    (hT_card : #T = Cardinal.aleph.{u} 1)
    (hbr_card : #(Order.cofinalBranches hT.isSetTheoreticTree (Cardinal.aleph 1)) = κ) :
    κ ∈ separableCompactSpectrum.{u} := by
  have hc : (𝔠 : Cardinal.{u}) = Cardinal.aleph 1 :=
    Cardinal.continuumHypothesis_iff_continuum_eq_aleph_one.mp hCH
  by_cases hκ_le : κ ≤ Cardinal.aleph.{u} 1
  · exact repaired_star_subset_separableCompactSpectrum (Or.inl ⟨hκ_inf, hc.symm ▸ hκ_le⟩)
  · have hκ_gt : Cardinal.aleph.{u} 1 < κ := not_le.mp hκ_le
    classical
    let χ : Order.cofinalBranches hT.isSetTheoreticTree (Cardinal.aleph 1) → (T → Bool) :=
      fun C t ↦ decide (t ∈ C.1)
    have hχ_inj : Function.Injective χ := fun C₁ C₂ h ↦ by
      apply Subtype.ext
      ext t
      have ht := congrFun h t
      simpa [χ] using ht
    let K : Set (T → Bool) := closure (Set.range χ)
    have hK_closed : IsClosed K := isClosed_closure
    have _ : CompactSpace K := hK_closed.isCompact |> isCompact_iff_compactSpace.mp
    have _ : Uncountable T := hT.uncountable
    have hT_inf : Infinite T := inferInstance
    have hw_K : topologicalWeight K ≤ Cardinal.aleph.{u} 1 :=
      (topologicalWeight_subtype_le K).trans
        ((topologicalWeight_pi_bool_le_of_infinite T).trans_eq hT_card)
    have hK_ge : κ ≤ #K := by
      have hsub : Set.range χ ⊆ K := subset_closure
      calc
        κ = #(Order.cofinalBranches hT.isSetTheoreticTree (Cardinal.aleph 1)) := hbr_card.symm
        _ = #(Set.range χ) := Cardinal.mk_congr (Equiv.ofInjective χ hχ_inj)
        _ ≤ #K := Cardinal.mk_le_mk_of_subset hsub
    have hdiff_le : #(↥(K \ Set.range χ)) ≤ Cardinal.aleph.{u} 1 := by
      let B_of : ↥(K \ Set.range χ) → {B : Set T | B.Countable} := fun f ↦
        ⟨{t : T | f.1 t = true}, by
          have hfK : f.1 ∈ closure (Set.range χ) := f.2.1
          have hf_not : f.1 ∉ Set.range χ := f.2.2
          have hchain : Order.IsTreeChain {t : T | f.1 t = true} := by
            intro t₁ ht₁ t₂ ht₂ _
            let U : Set (T → Bool) := {g | g t₁ = true ∧ g t₂ = true}
            have hUo : IsOpen U := by
              dsimp only [U]
              exact
                ((isOpen_discrete ({true} : Set Bool)).preimage
                  (continuous_apply (A := fun _ : T ↦ Bool) t₁)).inter
                ((isOpen_discrete ({true} : Set Bool)).preimage
                  (continuous_apply (A := fun _ : T ↦ Bool) t₂))
            obtain ⟨g, ⟨hg₁, hg₂⟩, C, rfl⟩ :=
              mem_closure_iff.mp hfK U hUo ⟨ht₁, ht₂⟩
            have h1 : t₁ ∈ C.1 := by simpa [χ] using hg₁
            have h2 : t₂ ∈ C.1 := by simpa [χ] using hg₂
            exact (Order.mem_cofinalBranches_iff.mp C.2).isTreeChain.total h1 h2
          have hlower : IsLowerSet {t : T | f.1 t = true} := by
            intro t s hst ht
            by_contra hs
            have hsf : f.1 s = false := Bool.eq_false_iff.mpr (by simpa using hs)
            let U : Set (T → Bool) := {g | g s = false ∧ g t = true}
            have hUo : IsOpen U := by
              dsimp only [U]
              exact
                ((isOpen_discrete ({false} : Set Bool)).preimage
                  (continuous_apply (A := fun _ : T ↦ Bool) s)).inter
                ((isOpen_discrete ({true} : Set Bool)).preimage
                  (continuous_apply (A := fun _ : T ↦ Bool) t))
            obtain ⟨g, ⟨hgs, hgt⟩, C, rfl⟩ :=
              mem_closure_iff.mp hfK U hUo ⟨hsf, ht⟩
            have htC : t ∈ C.1 := by simpa [χ] using hgt
            have hs_notC : s ∉ C.1 := by simpa [χ] using hgs
            exact hs_notC
              ((Order.mem_cofinalBranches_iff.mp C.2).isLowerSet hT.isKappaTree hst htC)
          have hnot_cof : ¬ ∀ α < (Cardinal.aleph.{u} 1).ord,
              ({t : T | f.1 t = true} ∩ Order.treeLevel hT.isSetTheoreticTree α).Nonempty := by
            intro hcof
            let C : Order.cofinalBranches hT.isSetTheoreticTree (Cardinal.aleph 1) :=
              ⟨{t : T | f.1 t = true},
                Order.mem_cofinalBranches_iff.mpr ⟨hchain, hcof⟩⟩
            refine hf_not ⟨C, funext fun t ↦ ?_⟩
            cases hft : f.1 t <;> simp [χ, C, hft]
          exact countable_chain_of_not_cofinal hT hchain hlower hnot_cof⟩
      have hB_inj : Function.Injective B_of := fun f₁ f₂ h ↦ by
        apply Subtype.ext
        funext t
        have hmem : t ∈ (B_of f₁).1 ↔ t ∈ (B_of f₂).1 := by
          rw [congrArg Subtype.val h]
        have hmem' : (f₁.1 t = true) ↔ (f₂.1 t = true) := hmem
        cases h₁ : f₁.1 t <;> cases h₂ : f₂.1 t <;> simp_all
      exact (Cardinal.mk_le_of_injective hB_inj).trans
        (mk_countable_subsets_le_aleph1_of_ch hCH hT_card)
    have hK_le : #K ≤ κ := by
      have hsub : K ⊆ Set.range χ ∪ (K \ Set.range χ) := fun f hf ↦ by
        by_cases hmem : f ∈ Set.range χ
        · exact Or.inl hmem
        · exact Or.inr ⟨hf, hmem⟩
      calc
        #K ≤ #(↥(Set.range χ ∪ (K \ Set.range χ))) := Cardinal.mk_le_mk_of_subset hsub
        _ ≤ #(Set.range χ) + #(↥(K \ Set.range χ)) := Cardinal.mk_union_le _ _
        _ = #(Order.cofinalBranches hT.isSetTheoreticTree (Cardinal.aleph 1)) +
              #(↥(K \ Set.range χ)) := by
          rw [Cardinal.mk_congr (Equiv.ofInjective χ hχ_inj)]
        _ = κ + #(↥(K \ Set.range χ)) := by rw [hbr_card]
        _ ≤ κ + Cardinal.aleph.{u} 1 := add_le_add le_rfl hdiff_le
        _ = κ := Cardinal.add_eq_left hκ_inf hκ_gt.le
    have hK_card : #K = κ := le_antisymm hK_le hK_ge
    have hK_inf : Infinite K := Cardinal.aleph0_le_mk_iff.mp (hK_card ▸ hκ_inf)
    rw [separableCompactSpectrum_eq_weight_le_aleph1_of_ch hCH]
    exact ⟨K, inferInstance, inferInstance, inferInstance, hK_inf, hw_K, hK_card⟩

/-- Under `ContinuumHypothesis`, `Papers.arxiv_2511_13850.separableCompactSpectrum` ($\mathbf{S}$)
equals the set of infinite cardinals $\kappa \ge \aleph_0$ realized as the cardinality of
`Order.cofinalBranches hT.isSetTheoreticTree (Cardinal.aleph 1)` for an $\omega_1$-tree $T$
of cardinality $\aleph_1$. -/
theorem separableCompactSpectrum_eq_omega1Tree_branches_of_ch (hCH : ContinuumHypothesis) :
    separableCompactSpectrum.{u} =
      {κ : Cardinal.{u} | Cardinal.aleph0 ≤ κ ∧
        ∃ (T : Type u) (_ : PartialOrder T) (hT : Order.IsOmega1Tree T),
          #T = Cardinal.aleph 1 ∧
            #(Order.cofinalBranches hT.isSetTheoreticTree (Cardinal.aleph 1)) = κ} := by
  ext κ
  constructor
  · exact spectrum_subset_omega1Tree_branches_of_ch hCH
  · rintro ⟨hκ_inf, T, _, hT, hT_card, hbr_card⟩
    exact omega1Tree_branches_subset_spectrum_of_ch hCH hκ_inf hT hT_card hbr_card

/-- Under `ContinuumHypothesis`, intersecting
`Papers.arxiv_2511_13850.separableCompactSpectrum` ($\mathbf{S}$) with the open cardinal
interval $(\aleph_1, 2^{\aleph_1})$ equals the intersection with $(\aleph_1, 2^{\aleph_1})$
of the unrestricted cardinalities of `Order.cofinalBranches` for $\omega_1$-trees of
cardinality $\aleph_1$. -/
theorem separableCompactSpectrum_inter_Ioo_eq_omega1Tree_branches_of_ch
    (hCH : ContinuumHypothesis) :
    separableCompactSpectrum.{u} ∩
        Set.Ioo (Cardinal.aleph.{u} 1) ((2 : Cardinal.{u}) ^ Cardinal.aleph 1) =
      {κ : Cardinal.{u} | ∃ (T : Type u) (_ : PartialOrder T) (hT : Order.IsOmega1Tree T),
        #T = Cardinal.aleph 1 ∧
          #(Order.cofinalBranches hT.isSetTheoreticTree (Cardinal.aleph 1)) = κ} ∩
        Set.Ioo (Cardinal.aleph.{u} 1) ((2 : Cardinal.{u}) ^ Cardinal.aleph 1) := by
  rw [separableCompactSpectrum_eq_omega1Tree_branches_of_ch hCH]
  ext κ
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo]
  exact ⟨fun ⟨⟨_, h⟩, hIoo⟩ ↦ ⟨h, hIoo⟩,
    fun ⟨h, hIoo⟩ ↦ ⟨⟨(Cardinal.aleph0_lt_aleph_one.trans hIoo.1).le, h⟩, hIoo⟩⟩

end TreeBranchesAndSpectrum

end Papers.arxiv_2511_13850
