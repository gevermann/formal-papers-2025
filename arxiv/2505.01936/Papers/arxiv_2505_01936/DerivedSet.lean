module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Brown, Ricardo Suárez, "Algebraic
   structures arising from the finite condensation on linear orders", arXiv:2505.01936,
   https://arxiv.org/abs/2505.01936, DOI: https://doi.org/10.1007/s11083-026-09738-z. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Ordinal.Topology
public import Mathlib.Topology.DerivedSet
public import Papers.arxiv_2505_01936.FiniteDegreeOrdinals

/-!
# Derived Sets of Ordinals and Finite Condensation

Topological derived sets `X^d` of ordinals equipped with the order topology, comparison with the
finite-condensation map `phiLeft oneRON α = condenseOrd α`, the exact universal identity
`1 + derivedSetOrd α = condenseOrd α` for all `0 < α`, and the sharp characterization of when
`X^d` is order-isomorphic to `(phiLeft oneRON α).ToType` (`α = 0` or `ω ^ 2 ≤ α`), anchored to
§5 (L633–638) of `linearOrders_arxiv_Sept25.tex`
(`arXiv:2505.01936v4`).

To avoid declaring any global topological instance on `Ordinal.ToType`, we work primarily on the
canonical initial segment `↥(Set.Iio α)` inside `Ordinal.{u}` (which carries `OrderTopology` as
an order-connected subspace) and transfer results along `OrderIso.toHomeomorphOfOrderTopology` to
any linearly ordered space `X` equipped with `[OrderTopology X]` and an order isomorphism
`e : X ≃o α.ToType`.

## Main declarations

- Canonical order isomorphisms & homeomorphisms: `orderIsoIioToType`, `orderIsoToTypeIio`,
  `OrderIso.toHomeomorphOfOrderTopology`, `Homeomorph.image_derivedSet`,
  `OrderIso.mem_derivedSet_univ_iff`, `OrderIso.image_derivedSet_univ`,
  `OrderIso.derivedSetUnivOrderIso`, `nonempty_orderIso_toType_iff`.
- Derived set characterization: `mem_derivedSet_univ_Iio_iff`, `derivedSet_univ_Iio_eq`,
  `isSuccLimit_Iio_iff`, `mem_derivedSet_univ_iff_isSuccLimit`, `derivedSetOrd`,
  `derivedSetOrd_lift_eq`, `derivedSetOrd_eq_type_of_orderIso`, `nonempty_orderIso_derivedSet_Iio`,
  `nonempty_orderIso_derivedSet_of_orderIso`, `nonempty_orderIso_derivedSet_phiLeft_iff`.
- Exact ordinal formula: `isSuccLimit_iff_exists_mul`, `isSuccLimit_lt_iff_exists_mul`,
  `condenseOrd_omega0_mul`, `condenseOrd_mod_omega0`, `condenseOrd_eq_div_add_condenseOrd_mod`,
  `omega0_mul_lt_iff_lt_condenseOrd`, `derivedSetOrd_eq_of_pos`, `derivedSetOrd_zero`,
  `derivedSetOrd_one`, `derivedSetOrd_le_condenseOrd`, `derivedSetOrd_natCast`,
  `derivedSetOrd_omega0`.
- Erratum & sharp equivalence: `derivedSetOrd_add_one_eq_condenseOrd_of_lt_omega0_sq`,
  `derivedSetOrd_ne_condenseOrd_of_lt_omega0_sq`,
  `not_nonempty_orderIso_derivedSet_of_lt_omega0_sq`,
  `erratum_derivedSet_omega0_ne_condenseOrd`, `erratum_derivedSet_one_ne_condenseOrd`,
  `erratum_derivedSet_finiteDeg_counterexample`, `derivedSetOrd_eq_condenseOrd_of_omega0_sq_le`,
  `derivedSetOrd_eq_condenseOrd_iff`, `nonempty_orderIso_derivedSet_condenseOrd_iff`,
  `nonempty_orderIso_derivedSet_phiLeft_iff_eq_zero_or_sq_le`,
  `omega0_sq_le_iff_two_le_finOrdDeg`, `derivedSetOrd_eq_condenseOrd_of_finOrdDeg_ge_two`,
  `nonempty_orderIso_derivedSet_of_hasFiniteDeg_iff`,
  `nonempty_orderIso_derivedSet_of_finOrdDeg_ge_two`,
  `nonempty_orderIso_derivedSet_finiteCondensationQuot_iff`,
  `nonempty_orderIso_derivedSet_finiteCondensationQuot_of_finOrdDeg_ge_two`.

## Source correspondence

- `linearOrders_arxiv_Sept25.tex` (`arXiv:2505.01936v4`, §5):
  - Derived-set discussion (L633–638): `mem_derivedSet_univ_Iio_iff`, `derivedSet_univ_Iio_eq`,
    `derivedSetOrd`, `derivedSetOrd_eq_of_pos`, `nonempty_orderIso_derivedSet_condenseOrd_iff`,
    `nonempty_orderIso_derivedSet_of_finOrdDeg_ge_two`,
    `nonempty_orderIso_derivedSet_finiteCondensationQuot_of_finOrdDeg_ge_two`.

## Formalization Notes

- §5 (L635) asserts that if `X = α` is an ordinal of finite degree equipped with the order
  topology, then `X^d` (with the inherited order) is order-isomorphic to `phiLeft oneRON α`
  (equivalently `FiniteCondensationQuot α`). This fails for every positive finite-degree ordinal
  with `α < ω ^ 2` (degrees `0` and `1`), where `derivedSetOrd α + 1 = condenseOrd α` instead of
  `derivedSetOrd α = condenseOrd α`: for example, at `α = 1` (`derivedSetOrd 1 = 0 ≠ 1`) and
  at `α = ω` (`derivedSetOrd ω = 0 ≠ 1`, `erratum_derivedSet_omega0_ne_condenseOrd`). The order
  isomorphism `X^d ≃o (phiLeft oneRON α).ToType` holds precisely when `α = 0` or `ω ^ 2 ≤ α`
  (`nonempty_orderIso_derivedSet_condenseOrd_iff`), i.e., for finite-degree ordinals precisely when
  `α = 0` or `2 ≤ finOrdDeg α` (`nonempty_orderIso_derivedSet_of_hasFiniteDeg_iff`).
-/

public section

namespace Papers.arxiv_2505_01936

universe u v w

section OrderIsomorphismsAndHomeomorphisms

/-- Canonical order isomorphism identifying the initial segment `Set.Iio α` with `α.ToType`. -/
noncomputable def orderIsoIioToType (α : Ordinal.{u}) : ↥(Set.Iio α) ≃o α.ToType :=
  Ordinal.ToType.mk

/-- Definitional formula for `orderIsoIioToType`. -/
theorem orderIsoIioToType_def (α : Ordinal.{u}) :
    orderIsoIioToType α = Ordinal.ToType.mk := by rfl

/-- Canonical order isomorphism identifying `α.ToType` with the initial segment `Set.Iio α`. -/
noncomputable def orderIsoToTypeIio (α : Ordinal.{u}) : α.ToType ≃o ↥(Set.Iio α) :=
  (orderIsoIioToType α).symm

/-- Definitional formula for `orderIsoToTypeIio`. -/
theorem orderIsoToTypeIio_def (α : Ordinal.{u}) :
    orderIsoToTypeIio α = (orderIsoIioToType α).symm := by rfl

/-- `(orderIsoIioToType α).symm` equals `orderIsoToTypeIio α`. -/
@[simp] theorem orderIsoIioToType_symm (α : Ordinal.{u}) :
    (orderIsoIioToType α).symm = orderIsoToTypeIio α := by rfl

/-- `(orderIsoToTypeIio α).symm` equals `orderIsoIioToType α`. -/
@[simp] theorem orderIsoToTypeIio_symm (α : Ordinal.{u}) :
    (orderIsoToTypeIio α).symm = orderIsoIioToType α := by rfl

/-- Every order isomorphism between linear orders equipped with the order topology is a
homeomorphism. -/
noncomputable def OrderIso.toHomeomorphOfOrderTopology {X : Type v} {Y : Type w}
    [LinearOrder X] [LinearOrder Y] [TopologicalSpace X] [TopologicalSpace Y]
    [OrderTopology X] [OrderTopology Y] (e : X ≃o Y) : X ≃ₜ Y where
  toFun := e
  invFun := e.symm
  left_inv := e.left_inv
  right_inv := e.right_inv
  continuous_toFun := by
    rw [‹OrderTopology Y›.topology_eq_generate_intervals, continuous_generateFrom_iff]
    rintro s ⟨y, rfl | rfl⟩
    · rw [e.preimage_Ioi]; exact isOpen_lt' _
    · rw [e.preimage_Iio]; exact isOpen_gt' _
  continuous_invFun := by
    rw [‹OrderTopology X›.topology_eq_generate_intervals, continuous_generateFrom_iff]
    rintro s ⟨x, rfl | rfl⟩
    · rw [e.symm.preimage_Ioi]; exact isOpen_lt' _
    · rw [e.symm.preimage_Iio]; exact isOpen_gt' _

/-- Definitional characterization of `OrderIso.toHomeomorphOfOrderTopology`. -/
theorem OrderIso.toHomeomorphOfOrderTopology_def {X : Type v} {Y : Type w}
    [LinearOrder X] [LinearOrder Y] [TopologicalSpace X] [TopologicalSpace Y]
    [OrderTopology X] [OrderTopology Y] (e : X ≃o Y) :
    (OrderIso.toHomeomorphOfOrderTopology e : X → Y) = e := by rfl

/-- Forward evaluation of `OrderIso.toHomeomorphOfOrderTopology`. -/
@[simp, grind =] theorem OrderIso.toHomeomorphOfOrderTopology_apply {X : Type v} {Y : Type w}
    [LinearOrder X] [LinearOrder Y] [TopologicalSpace X] [TopologicalSpace Y]
    [OrderTopology X] [OrderTopology Y] (e : X ≃o Y) (x : X) :
    OrderIso.toHomeomorphOfOrderTopology e x = e x := by rfl

/-- Inverse evaluation of `OrderIso.toHomeomorphOfOrderTopology`. -/
@[simp, grind =] theorem OrderIso.toHomeomorphOfOrderTopology_symm_apply {X : Type v} {Y : Type w}
    [LinearOrder X] [LinearOrder Y] [TopologicalSpace X] [TopologicalSpace Y]
    [OrderTopology X] [OrderTopology Y] (e : X ≃o Y) (y : Y) :
    (OrderIso.toHomeomorphOfOrderTopology e).symm y = e.symm y := by rfl

/-- Symmetry compatibility for `OrderIso.toHomeomorphOfOrderTopology`. -/
theorem OrderIso.toHomeomorphOfOrderTopology_symm {X : Type v} {Y : Type w}
    [LinearOrder X] [LinearOrder Y] [TopologicalSpace X] [TopologicalSpace Y]
    [OrderTopology X] [OrderTopology Y] (e : X ≃o Y) :
    (OrderIso.toHomeomorphOfOrderTopology e).symm =
      OrderIso.toHomeomorphOfOrderTopology e.symm := by rfl

/-- Homeomorphisms preserve derived sets of subsets. -/
theorem Homeomorph.image_derivedSet {X : Type v} {Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y) (s : Set X) :
    h '' derivedSet s = derivedSet (h '' s) := by
  refine subset_antisymm (h.continuous.image_derivedSet h.injective) fun y hy ↦ ?_
  have hy' : h.symm y ∈ derivedSet (h.symm '' (h '' s)) :=
    h.symm.continuous.image_derivedSet h.symm.injective ⟨y, hy, rfl⟩
  rw [Set.image_image] at hy'
  simp only [Homeomorph.symm_apply_apply, Set.image_id'] at hy'
  exact ⟨h.symm y, hy', h.apply_symm_apply y⟩

/-- Membership in `derivedSet Set.univ` is preserved by order isomorphisms between order
topologies. -/
theorem OrderIso.mem_derivedSet_univ_iff {X : Type v} {Y : Type w}
    [LinearOrder X] [LinearOrder Y] [TopologicalSpace X] [TopologicalSpace Y]
    [OrderTopology X] [OrderTopology Y] (e : X ≃o Y) (x : X) :
    x ∈ derivedSet (Set.univ : Set X) ↔ e x ∈ derivedSet (Set.univ : Set Y) := by
  let h := OrderIso.toHomeomorphOfOrderTopology e
  have himg := Homeomorph.image_derivedSet h (Set.univ : Set X)
  rw [Set.image_univ, h.surjective.range_eq] at himg
  constructor
  · intro hx
    rw [← himg]
    exact ⟨x, hx, rfl⟩
  · intro hy
    rw [← himg] at hy
    rcases hy with ⟨z, hz, hzx⟩
    have hxz : z = x := e.injective hzx
    exact hxz ▸ hz

/-- An order isomorphism between order-topology spaces maps `derivedSet Set.univ` onto
`derivedSet Set.univ`. -/
theorem OrderIso.image_derivedSet_univ {X : Type v} {Y : Type w}
    [LinearOrder X] [LinearOrder Y] [TopologicalSpace X] [TopologicalSpace Y]
    [OrderTopology X] [OrderTopology Y] (e : X ≃o Y) :
    e '' derivedSet (Set.univ : Set X) = derivedSet (Set.univ : Set Y) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (OrderIso.mem_derivedSet_univ_iff e x).mp hx
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    exact (OrderIso.mem_derivedSet_univ_iff e (e.symm y)).mpr (by simpa using hy)

/-- An order isomorphism `e : X ≃o Y` between order-topology spaces restricts to an order
isomorphism `↥(derivedSet (Set.univ : Set X)) ≃o ↥(derivedSet (Set.univ : Set Y))`. -/
noncomputable def OrderIso.derivedSetUnivOrderIso {X : Type v} {Y : Type w}
    [LinearOrder X] [LinearOrder Y] [TopologicalSpace X] [TopologicalSpace Y]
    [OrderTopology X] [OrderTopology Y] (e : X ≃o Y) :
    ↥(derivedSet (Set.univ : Set X)) ≃o ↥(derivedSet (Set.univ : Set Y)) where
  toFun x := ⟨e x.1, (OrderIso.mem_derivedSet_univ_iff e x.1).mp x.2⟩
  invFun y := ⟨e.symm y.1, (OrderIso.mem_derivedSet_univ_iff e.symm y.1).mp y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' {_ _} := e.map_rel_iff

/-- Forward evaluation of `OrderIso.derivedSetUnivOrderIso`. -/
@[simp, grind =] theorem OrderIso.derivedSetUnivOrderIso_apply {X : Type v} {Y : Type w}
    [LinearOrder X] [LinearOrder Y] [TopologicalSpace X] [TopologicalSpace Y]
    [OrderTopology X] [OrderTopology Y] (e : X ≃o Y) (x : ↥(derivedSet (Set.univ : Set X))) :
    (OrderIso.derivedSetUnivOrderIso e x).1 = e x.1 := by rfl

/-- Inverse evaluation of `OrderIso.derivedSetUnivOrderIso`. -/
@[simp, grind =] theorem OrderIso.derivedSetUnivOrderIso_symm_apply {X : Type v} {Y : Type w}
    [LinearOrder X] [LinearOrder Y] [TopologicalSpace X] [TopologicalSpace Y]
    [OrderTopology X] [OrderTopology Y] (e : X ≃o Y) (y : ↥(derivedSet (Set.univ : Set Y))) :
    ((OrderIso.derivedSetUnivOrderIso e).symm y).1 = e.symm y.1 := by rfl

/-- Two ordinals have order-isomorphic `ToType` carriers if and only if they are equal. -/
theorem nonempty_orderIso_toType_iff {α β : Ordinal.{u}} :
    Nonempty (α.ToType ≃o β.ToType) ↔ α = β := by
  rw [← ordToOrderType_inj, ordToOrderType_def, ordToOrderType_def,
    OrderType.type_eq_type]

end OrderIsomorphismsAndHomeomorphisms

section DerivedSetCharacterization

/-- A point `x : ↥(Set.Iio α)` belongs to the derived set of `Set.Iio α` (equipped with the
subspace order topology from `Ordinal.{u}`) if and only if `x.1` is a limit ordinal. -/
theorem mem_derivedSet_univ_Iio_iff {α : Ordinal.{u}} (x : ↥(Set.Iio α)) :
    x ∈ derivedSet (Set.univ : Set ↥(Set.Iio α)) ↔ Order.IsSuccLimit x.1 := by
  rw [mem_derivedSet]
  have hcomap : Filter.comap (Subtype.val : ↥(Set.Iio α) → Ordinal.{u})
      (Filter.principal (Set.univ : Set Ordinal.{u})) =
        Filter.principal (Set.univ : Set ↥(Set.Iio α)) := by
    simp
  rw [← hcomap, isOpen_Iio.isOpenEmbedding_subtypeVal.accPt_comap_iff]
  refine ⟨fun hx ↦ hx.isSuccLimit, fun hx ↦ ?_⟩
  rw [SuccOrder.accPt_principal]
  refine ⟨hx.not_isMin, fun b hb ↦ ?_⟩
  rw [Set.univ_inter]
  exact hx.isSuccPrelimit.nonempty_Ioo_of_lt hb

/-- Explicit characterization of the derived set of `↥(Set.Iio α)` as the limit ordinals strictly
below `α`. -/
theorem derivedSet_univ_Iio_eq (α : Ordinal.{u}) :
    derivedSet (Set.univ : Set ↥(Set.Iio α)) = {x : ↥(Set.Iio α) | Order.IsSuccLimit x.1} := by
  ext x
  exact mem_derivedSet_univ_Iio_iff x

/-- In the lower set `Set.Iio α`, `Order.IsSuccLimit` on the subtype agrees with
`Order.IsSuccLimit` on the underlying ordinal. -/
theorem isSuccLimit_Iio_iff {α : Ordinal.{u}} (x : ↥(Set.Iio α)) :
    Order.IsSuccLimit x ↔ Order.IsSuccLimit x.1 := by
  constructor
  · intro hx
    exact hx.subtypeVal (IsLowerSet.Iio α)
  · intro hx
    rw [Order.isSuccLimit_iff]
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rw [not_isMin_iff]
      obtain ⟨y, hy⟩ := not_isMin_iff.mp hx.not_isMin
      exact ⟨⟨y, hy.trans x.2⟩, hy⟩
    · obtain ⟨z, hbz, hzx⟩ := hx.isSuccPrelimit.nonempty_Ioo_of_lt hb.lt
      exact hb.2 (c := ⟨z, hzx.trans x.2⟩) hbz hzx

private lemma orderIso_isSuccLimit {A : Type v} {B : Type w} [LinearOrder A] [LinearOrder B]
    (f : A ≃o B) {a : A} (ha : Order.IsSuccLimit a) : Order.IsSuccLimit (f a) := by
  rw [Order.isSuccLimit_iff]
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rw [not_isMin_iff]
    obtain ⟨y, hy⟩ := not_isMin_iff.mp ha.not_isMin
    exact ⟨f y, f.lt_iff_lt.mpr hy⟩
  · have hcov : f.symm b ⋖ a := by
      refine ⟨f.symm_apply_lt.mpr hb.lt, fun c hc₁ hc₂ ↦ ?_⟩
      exact hb.2 (f.symm_apply_lt.mp hc₁) (f.lt_iff_lt.mpr hc₂)
    exact ha.isSuccPrelimit (f.symm b) hcov

private lemma orderIso_isSuccLimit_iff {X : Type v} {Y : Type w}
    [LinearOrder X] [LinearOrder Y] (e : X ≃o Y) (x : X) :
    Order.IsSuccLimit x ↔ Order.IsSuccLimit (e x) :=
  ⟨orderIso_isSuccLimit e, fun h ↦ by simpa using orderIso_isSuccLimit e.symm h⟩

/-- For any linearly ordered space `X` equipped with `[OrderTopology X]` and an order isomorphism
`e : X ≃o α.ToType`, the derived set `derivedSet (Set.univ : Set X)` consists precisely of the
elements satisfying `Order.IsSuccLimit`. -/
theorem mem_derivedSet_univ_iff_isSuccLimit {α : Ordinal.{u}} {X : Type v}
    [LinearOrder X] [TopologicalSpace X] [OrderTopology X] (e : X ≃o α.ToType) (x : X) :
    x ∈ derivedSet (Set.univ : Set X) ↔ Order.IsSuccLimit x := by
  let f : X ≃o ↥(Set.Iio α) := e.trans (orderIsoToTypeIio α)
  rw [OrderIso.mem_derivedSet_univ_iff f x, mem_derivedSet_univ_Iio_iff, ← isSuccLimit_Iio_iff,
    ← orderIso_isSuccLimit_iff f x]

/-- The ordinal order type `derivedSetOrd α : Ordinal.{u}` of the derived set of `α`, transported
from `↥(Set.Iio α)` to `α.ToType` via `orderIsoIioToType α`. -/
noncomputable def derivedSetOrd (α : Ordinal.{u}) : Ordinal.{u} :=
  Ordinal.type (α := ↥((orderIsoIioToType α) '' derivedSet (Set.univ : Set ↥(Set.Iio α))))
    (· < ·)

/-- Definitional formula for `derivedSetOrd`. -/
theorem derivedSetOrd_def (α : Ordinal.{u}) : derivedSetOrd α =
    Ordinal.type (α := ↥((orderIsoIioToType α) '' derivedSet (Set.univ : Set ↥(Set.Iio α))))
      (· < ·) := by rfl

private noncomputable def derivedSetImageOrderIso (α : Ordinal.{u}) :
    ↥(derivedSet (Set.univ : Set ↥(Set.Iio α))) ≃o
      ↥((orderIsoIioToType α) '' derivedSet (Set.univ : Set ↥(Set.Iio α))) :=
  (orderIsoIioToType α).strictMono.strictMonoOn _ |>.orderIso _ _

/-- Lifting `derivedSetOrd α` to `Ordinal.{u + 1}` recovers the order type of
`↥(derivedSet (Set.univ : Set ↥(Set.Iio α)))`. -/
theorem derivedSetOrd_lift_eq (α : Ordinal.{u}) :
    Ordinal.lift.{u + 1, u} (derivedSetOrd α) =
      Ordinal.type (α := ↥(derivedSet (Set.univ : Set ↥(Set.Iio α)))) (· < ·) := by
  rw [derivedSetOrd_def]
  have heq := (derivedSetImageOrderIso α).symm.toRelIsoLT.ordinal_lift_type_eq
  rw [Ordinal.lift_id'.{u, u + 1}] at heq
  exact heq

/-- For any `X : Type u` equipped with `[LinearOrder X] [TopologicalSpace X] [OrderTopology X]`,
`[WellFoundedLT X]`, and `e : X ≃o α.ToType`, `derivedSetOrd α` equals the ordinal order type of
`↥(derivedSet (Set.univ : Set X))`. -/
theorem derivedSetOrd_eq_type_of_orderIso {α : Ordinal.{u}} {X : Type u}
    [LinearOrder X] [TopologicalSpace X] [OrderTopology X] [WellFoundedLT X]
    (e : X ≃o α.ToType) :
    derivedSetOrd α = Ordinal.type (α := ↥(derivedSet (Set.univ : Set X))) (· < ·) := by
  let f : X ≃o ↥(Set.Iio α) := e.trans (orderIsoToTypeIio α)
  let g : ↥(derivedSet (Set.univ : Set X)) ≃o
      ↥((orderIsoIioToType α) '' derivedSet (Set.univ : Set ↥(Set.Iio α))) :=
    (OrderIso.derivedSetUnivOrderIso f).trans (derivedSetImageOrderIso α)
  rw [derivedSetOrd_def]
  exact g.symm.ordinalType_congr

/-- The derived set of `↥(Set.Iio α)` is order-isomorphic to `(derivedSetOrd α).ToType`. -/
theorem nonempty_orderIso_derivedSet_Iio (α : Ordinal.{u}) :
    Nonempty (↥(derivedSet (Set.univ : Set ↥(Set.Iio α))) ≃o (derivedSetOrd α).ToType) := by
  let M := ↥((orderIsoIioToType α) '' derivedSet (Set.univ : Set ↥(Set.Iio α)))
  have he : Nonempty (M ≃o (derivedSetOrd α).ToType) := by
    rw [← OrderType.type_eq_type, ← ordToOrderType_def, derivedSetOrd_def,
      ordToOrderType_type]
  obtain ⟨e⟩ := he
  exact ⟨(derivedSetImageOrderIso α).trans e⟩

/-- For any linearly ordered space `X : Type v` equipped with `[OrderTopology X]` and
`e : X ≃o α.ToType`, `↥(derivedSet (Set.univ : Set X))` is order-isomorphic to
`(derivedSetOrd α).ToType`. -/
theorem nonempty_orderIso_derivedSet_of_orderIso {α : Ordinal.{u}} {X : Type v}
    [LinearOrder X] [TopologicalSpace X] [OrderTopology X] (e : X ≃o α.ToType) :
    Nonempty (↥(derivedSet (Set.univ : Set X)) ≃o (derivedSetOrd α).ToType) := by
  let f : X ≃o ↥(Set.Iio α) := e.trans (orderIsoToTypeIio α)
  obtain ⟨g⟩ := nonempty_orderIso_derivedSet_Iio α
  exact ⟨(OrderIso.derivedSetUnivOrderIso f).trans g⟩

/-- For any linear order `X : Type v` with `e : X ≃o α.ToType`, `FiniteCondensationQuot X` is
order-isomorphic to `(phiLeft oneRON α).ToType`. -/
theorem nonempty_orderIso_finiteCondensationQuot_phiLeft {α : Ordinal.{u}} {X : Type v}
    [LinearOrder X] (e : X ≃o α.ToType) :
    Nonempty (FiniteCondensationQuot X ≃o (phiLeft oneRON α).ToType) := by
  have he : Nonempty (FiniteCondensationQuot α.ToType ≃o (phiLeft oneRON α).ToType) := by
    rw [← OrderType.type_eq_type, ← ordToOrderType_def, phiLeft_oneRON,
      ordToOrderType_condenseOrd, ordToOrderType_def, orderTypeCondense_type]
  obtain ⟨g⟩ := he
  exact ⟨(finiteCondensationQuotCongr e).trans g⟩

/-- For any `X : Type v` with `[OrderTopology X]` and `e : X ≃o α.ToType`, the derived set of `X`
is order-isomorphic to `(phiLeft oneRON α).ToType` iff `derivedSetOrd α = condenseOrd α`. -/
theorem nonempty_orderIso_derivedSet_phiLeft_iff {α : Ordinal.{u}} {X : Type v}
    [LinearOrder X] [TopologicalSpace X] [OrderTopology X] (e : X ≃o α.ToType) :
    Nonempty (↥(derivedSet (Set.univ : Set X)) ≃o (phiLeft oneRON α).ToType) ↔
      derivedSetOrd α = condenseOrd α := by
  obtain ⟨g⟩ := nonempty_orderIso_derivedSet_of_orderIso e
  rw [phiLeft_oneRON, ← nonempty_orderIso_toType_iff (α := derivedSetOrd α) (β := condenseOrd α)]
  exact ⟨fun ⟨h⟩ ↦ ⟨g.symm.trans h⟩, fun ⟨h⟩ ↦ ⟨g.trans h⟩⟩

/-- For any `α : Ordinal.{u}`, `↥(derivedSet (Set.univ : Set ↥(Set.Iio α)))` is order-isomorphic
to `(phiLeft oneRON α).ToType` iff `derivedSetOrd α = condenseOrd α`. -/
theorem nonempty_orderIso_derivedSet_Iio_phiLeft_iff {α : Ordinal.{u}} :
    Nonempty (↥(derivedSet (Set.univ : Set ↥(Set.Iio α))) ≃o (phiLeft oneRON α).ToType) ↔
      derivedSetOrd α = condenseOrd α := by
  obtain ⟨g⟩ := nonempty_orderIso_derivedSet_Iio α
  rw [phiLeft_oneRON, ← nonempty_orderIso_toType_iff (α := derivedSetOrd α) (β := condenseOrd α)]
  exact ⟨fun ⟨h⟩ ↦ ⟨g.symm.trans h⟩, fun ⟨h⟩ ↦ ⟨g.trans h⟩⟩

end DerivedSetCharacterization

section ExactDerivedSetFormula

/-- An ordinal `x : Ordinal.{u}` is a limit ordinal iff it is of the form `ω * γ` with `0 < γ`. -/
theorem isSuccLimit_iff_exists_mul (x : Ordinal.{u}) :
    Order.IsSuccLimit x ↔ ∃ γ : Ordinal.{u}, 0 < γ ∧ x = Ordinal.omega0 * γ := by
  rw [Order.isSuccLimit_iff_of_orderBot, Ordinal.bot_eq_zero,
    Ordinal.isSuccPrelimit_iff_omega0_dvd]
  constructor
  · rintro ⟨hne, ⟨γ, rfl⟩⟩
    refine ⟨γ, ?_, rfl⟩
    by_contra! hle
    have h0 : γ = 0 := nonpos_iff_eq_zero.mp hle
    simp [h0] at hne
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨(mul_pos Ordinal.omega0_pos hγ).ne', dvd_mul_right Ordinal.omega0 γ⟩

/-- Bounded characterization of limit ordinals below `α`: `Order.IsSuccLimit x ∧ x < α` holds
iff `x = ω * γ` for some `γ` with `0 < γ` and `ω * γ < α`. -/
theorem isSuccLimit_lt_iff_exists_mul (α x : Ordinal.{u}) :
    Order.IsSuccLimit x ∧ x < α ↔
      ∃ γ : Ordinal.{u}, 0 < γ ∧ Ordinal.omega0 * γ < α ∧ x = Ordinal.omega0 * γ := by
  constructor
  · rintro ⟨hx, hlt⟩
    obtain ⟨γ, hγ, rfl⟩ := (isSuccLimit_iff_exists_mul x).mp hx
    exact ⟨γ, hγ, hlt, rfl⟩
  · rintro ⟨γ, hγ, hlt, rfl⟩
    exact ⟨(isSuccLimit_iff_exists_mul _).mpr ⟨γ, hγ, rfl⟩, hlt⟩

/-- `condenseOrd (Ordinal.omega0 * γ) = γ` for every ordinal `γ`. -/
@[simp, grind =] theorem condenseOrd_omega0_mul (γ : Ordinal.{u}) :
    condenseOrd (Ordinal.omega0 * γ) = γ := by
  rw [← lexMul_def, ← timesFOrd_def, timesFOrd_omega0_right]

/-- `condenseOrd (α % Ordinal.omega0)` equals `0` if `α % ω = 0` and `1` otherwise. -/
theorem condenseOrd_mod_omega0 (α : Ordinal.{u}) :
    condenseOrd (α % Ordinal.omega0) = if α % Ordinal.omega0 = 0 then 0 else 1 := by
  obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp (Ordinal.mod_lt α Ordinal.omega0_ne_zero)
  rw [hk, condenseOrd_natCast]
  by_cases hk0 : k = 0 <;> simp [hk0]

/-- Exact division-remainder formula for finite condensation on arbitrary ordinals:
`condenseOrd α = α / ω + (if α % ω = 0 then 0 else 1)`. -/
theorem condenseOrd_eq_div_add_condenseOrd_mod (α : Ordinal.{u}) :
    condenseOrd α = α / Ordinal.omega0 + (if α % Ordinal.omega0 = 0 then 0 else 1) := by
  rw [← condenseOrd_mod_omega0]
  rcases eq_zero_or_pos (α / Ordinal.omega0) with hdiv | hpos
  · have hmod : α % Ordinal.omega0 = α := by
      have h := Ordinal.div_add_mod α Ordinal.omega0
      rwa [hdiv, mul_zero, zero_add] at h
    rw [hdiv, zero_add, hmod]
  · have hlim : Order.IsSuccLimit (Ordinal.omega0 * (α / Ordinal.omega0)) :=
      Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 hpos
    conv_lhs => rw [← Ordinal.div_add_mod α Ordinal.omega0]
    rw [condenseOrd_add_of_isSuccLimit hlim, condenseOrd_omega0_mul]

/-- Characterization of `Ordinal.omega0 * γ < α` via `condenseOrd α`:
`ω * γ < α ↔ γ < condenseOrd α`. -/
theorem omega0_mul_lt_iff_lt_condenseOrd {α γ : Ordinal.{u}} :
    Ordinal.omega0 * γ < α ↔ γ < condenseOrd α := by
  rw [condenseOrd_eq_div_add_condenseOrd_mod]
  by_cases hmod : α % Ordinal.omega0 = 0
  · rw [ite_eq_left hmod, add_zero]
    have hα : α = Ordinal.omega0 * (α / Ordinal.omega0) := by
      have h := Ordinal.div_add_mod α Ordinal.omega0
      rw [hmod, add_zero] at h
      exact h.symm
    conv_lhs => rw [hα]
    exact (Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono.lt_iff_lt
  · rw [ite_eq_right hmod, Order.lt_add_one_iff]
    constructor
    · intro hlt
      exact (Ordinal.mul_le_iff_le_div Ordinal.omega0_ne_zero).mp hlt.le
    · intro hle
      have h1 : Ordinal.omega0 * γ ≤ Ordinal.omega0 * (α / Ordinal.omega0) :=
        mul_le_mul_right hle Ordinal.omega0
      have h2 : Ordinal.omega0 * (α / Ordinal.omega0) < α := by
        nth_rw 2 [← Ordinal.div_add_mod α Ordinal.omega0]
        exact lt_add_of_pos_right _ (pos_iff_ne_zero.mpr hmod)
      exact h1.trans_lt h2

private noncomputable def iioCondenseOrdIsoWithBotDerivedSet {α : Ordinal.{u}} (hpos : 0 < α) :
    ↥(Set.Iio (condenseOrd α)) ≃o WithBot ↥(derivedSet (Set.univ : Set ↥(Set.Iio α))) where
  toFun γ := if h0 : γ.1 = 0 then ⊥ else
    ↑(⟨⟨Ordinal.omega0 * γ.1,
        Set.mem_Iio.mpr (omega0_mul_lt_iff_lt_condenseOrd.mpr (Set.mem_Iio.mp γ.2))⟩,
      (mem_derivedSet_univ_Iio_iff _).mpr
        ((isSuccLimit_iff_exists_mul _).mpr ⟨γ.1, pos_iff_ne_zero.mpr h0, rfl⟩)⟩ :
      ↥(derivedSet (Set.univ : Set ↥(Set.Iio α))))
  invFun x := match x with
    | ⊥ => ⟨0, Set.mem_Iio.mpr ((@omega0_mul_lt_iff_lt_condenseOrd α 0).mp (by simpa using hpos))⟩
    | (y : ↥(derivedSet (Set.univ : Set ↥(Set.Iio α)))) =>
      ⟨y.1.1 / Ordinal.omega0, Set.mem_Iio.mpr (omega0_mul_lt_iff_lt_condenseOrd.mp <| by
        have hy : Order.IsSuccLimit y.1.1 := (mem_derivedSet_univ_Iio_iff _).mp y.2
        have hdvd : Ordinal.omega0 ∣ y.1.1 :=
          Ordinal.isSuccPrelimit_iff_omega0_dvd.mp hy.isSuccPrelimit
        rw [Ordinal.div_mul_cancel Ordinal.omega0_ne_zero hdvd]
        exact Set.mem_Iio.mp y.1.2)⟩
  left_inv γ := by
    dsimp only
    by_cases h0 : γ.1 = 0
    · rw [dite_eq_left h0]; exact Subtype.ext h0.symm
    · rw [dite_eq_right h0]
      exact Subtype.ext (Ordinal.mul_div_cancel γ.1 Ordinal.omega0_ne_zero)
  right_inv x := by
    cases x with
    | bot => simp
    | coe y =>
      have hy : Order.IsSuccLimit y.1.1 := (mem_derivedSet_univ_Iio_iff _).mp y.2
      have hdvd : Ordinal.omega0 ∣ y.1.1 :=
        Ordinal.isSuccPrelimit_iff_omega0_dvd.mp hy.isSuccPrelimit
      have hmul : Ordinal.omega0 * (y.1.1 / Ordinal.omega0) = y.1.1 :=
        Ordinal.div_mul_cancel Ordinal.omega0_ne_zero hdvd
      have hne : y.1.1 / Ordinal.omega0 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hmul
        exact hy.ne_zero hmul.symm
      dsimp only
      rw [dite_eq_right hne]
      exact congrArg WithBot.some (Subtype.ext (Subtype.ext hmul))
  map_rel_iff' {γ₁ γ₂} := by
    simp only [Equiv.coe_fn_mk]
    by_cases h1 : γ₁.1 = 0 <;> by_cases h2 : γ₂.1 = 0
    · simp only [dite_eq_left h1, dite_eq_left h2, le_rfl, true_iff]
      exact le_of_eq (Subtype.ext (h1.trans h2.symm))
    · simp only [dite_eq_left h1, dite_eq_right h2, bot_le, true_iff]
      exact Subtype.coe_le_coe.mp (h1 ▸ (zero_le : (0 : Ordinal.{u}) ≤ γ₂.1))
    · simp only [dite_eq_right h1, dite_eq_left h2, le_bot_iff, WithBot.coe_ne_bot, false_iff,
        not_le]
      change γ₂.1 < γ₁.1
      rw [h2]
      exact pos_iff_ne_zero.mpr h1
    · simp only [dite_eq_right h1, dite_eq_right h2, WithBot.coe_le_coe]
      change Ordinal.omega0 * γ₁.1 ≤ Ordinal.omega0 * γ₂.1 ↔ γ₁.1 ≤ γ₂.1
      exact (Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono.le_iff_le

/-- Universal exact formula relating `derivedSetOrd α` and `condenseOrd α` for every positive
ordinal `α`: `1 + derivedSetOrd α = condenseOrd α`. -/
theorem derivedSetOrd_eq_of_pos {α : Ordinal.{u}} (hpos : 0 < α) :
    1 + derivedSetOrd α = condenseOrd α := by
  rw [← Ordinal.lift_inj.{u + 1, u}, Ordinal.lift_add, Ordinal.lift_one,
    derivedSetOrd_lift_eq, ← Ordinal.type_lt_withBot, ← Ordinal.type_lt_Iio]
  exact (iioCondenseOrdIsoWithBotDerivedSet hpos).symm.ordinalType_congr

/-- At `α = 0`, `derivedSetOrd 0 = 0`. -/
@[simp, grind =] theorem derivedSetOrd_zero : derivedSetOrd (0 : Ordinal.{u}) = 0 := by
  rw [derivedSetOrd_def]
  have hemp : IsEmpty ↥((orderIsoIioToType (0 : Ordinal.{u})) ''
      derivedSet (Set.univ : Set ↥(Set.Iio (0 : Ordinal.{u})))) :=
    ⟨fun ⟨y, _⟩ ↦ IsEmpty.false y⟩
  exact Ordinal.type_eq_zero_iff_isEmpty.mpr hemp

/-- For every ordinal `α`, `derivedSetOrd α ≤ condenseOrd α`. -/
theorem derivedSetOrd_le_condenseOrd (α : Ordinal.{u}) : derivedSetOrd α ≤ condenseOrd α := by
  rcases eq_zero_or_pos α with rfl | hpos
  · simp
  · rw [← derivedSetOrd_eq_of_pos hpos]
    exact le_add_self

private lemma eq_zero_of_one_add_eq_one {x : Ordinal.{u}} (h : 1 + x = 1) : x = 0 := by
  by_contra hne
  have h1 : (1 : Ordinal.{u}) ≤ x := by
    simpa using Order.succ_le_of_lt (pos_iff_ne_zero.mpr hne)
  have h2 : (2 : Ordinal.{u}) ≤ 1 + x := by
    simpa [one_add_one_eq_two] using add_le_add_right h1 1
  rw [h] at h2
  exact (one_lt_two : (1 : Ordinal.{u}) < 2).not_ge h2

/-- Every finite ordinal `n : ℕ` has empty derived set (`derivedSetOrd n = 0`). -/
@[simp, grind =] theorem derivedSetOrd_natCast (n : ℕ) : derivedSetOrd (n : Ordinal.{u}) = 0 := by
  cases n with
  | zero => simp
  | succ k =>
    have hpos : (0 : Ordinal.{u}) < ((k + 1 : ℕ) : Ordinal.{u}) :=
      pos_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
    have h := derivedSetOrd_eq_of_pos hpos
    rw [condenseOrd_natCast_succ] at h
    exact eq_zero_of_one_add_eq_one h

/-- At `α = 1`, `derivedSetOrd 1 = 0`. -/
@[simp, grind =] theorem derivedSetOrd_one : derivedSetOrd (1 : Ordinal.{u}) = 0 := by
  simpa using derivedSetOrd_natCast.{u} 1

/-- `derivedSetOrd ω = 0`: every point of `ω` is isolated. -/
@[simp, grind =] theorem derivedSetOrd_omega0 :
    derivedSetOrd (Ordinal.omega0 : Ordinal.{u}) = 0 := by
  have h := derivedSetOrd_eq_of_pos (Ordinal.omega0_pos : (0 : Ordinal.{u}) < Ordinal.omega0)
  rw [condenseOrd_omega0] at h
  exact eq_zero_of_one_add_eq_one h

end ExactDerivedSetFormula

section SharpClassificationAndErratum

/-- For every positive ordinal `α < ω ^ 2`, `derivedSetOrd α + 1 = condenseOrd α`. -/
theorem derivedSetOrd_add_one_eq_condenseOrd_of_lt_omega0_sq {α : Ordinal.{u}} (hpos : 0 < α)
    (hlt : α < (Ordinal.omega0 : Ordinal.{u}) ^ (2 : ℕ)) :
    derivedSetOrd α + 1 = condenseOrd α := by
  have hltmul : α < Ordinal.omega0 * Ordinal.omega0 := by simpa [sq] using hlt
  have hdiv : α / Ordinal.omega0 < Ordinal.omega0 :=
    (Ordinal.lt_mul_iff_div_lt Ordinal.omega0_ne_zero).mp hltmul
  have hcond : condenseOrd α < Ordinal.omega0 := by
    rw [condenseOrd_eq_div_add_condenseOrd_mod]
    obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hdiv
    rw [hk]
    split_ifs
    · rw [add_zero]; exact Ordinal.natCast_lt_omega0 k
    · rw [← Nat.cast_add_one]; exact Ordinal.natCast_lt_omega0 (k + 1)
  have hder : derivedSetOrd α < Ordinal.omega0 :=
    (derivedSetOrd_le_condenseOrd α).trans_lt hcond
  obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp hder
  rw [← derivedSetOrd_eq_of_pos hpos, hm, ← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_add,
    add_comm m 1]

/-- For every positive ordinal `α < ω ^ 2`, `derivedSetOrd α ≠ condenseOrd α`. -/
theorem derivedSetOrd_ne_condenseOrd_of_lt_omega0_sq {α : Ordinal.{u}} (hpos : 0 < α)
    (hlt : α < (Ordinal.omega0 : Ordinal.{u}) ^ (2 : ℕ)) :
    derivedSetOrd α ≠ condenseOrd α := by
  rw [← derivedSetOrd_add_one_eq_condenseOrd_of_lt_omega0_sq hpos hlt]
  exact (Order.lt_succ (derivedSetOrd α)).ne

/-- No linearly ordered space `X ≃o α.ToType` with `0 < α < ω ^ 2` has derived set order-isomorphic
to `(phiLeft oneRON α).ToType`. -/
theorem not_nonempty_orderIso_derivedSet_of_lt_omega0_sq {α : Ordinal.{u}} {X : Type v}
    [LinearOrder X] [TopologicalSpace X] [OrderTopology X] (hpos : 0 < α)
    (hlt : α < (Ordinal.omega0 : Ordinal.{u}) ^ (2 : ℕ)) (e : X ≃o α.ToType) :
    ¬ Nonempty (↥(derivedSet (Set.univ : Set X)) ≃o (phiLeft oneRON α).ToType) := by
  rw [nonempty_orderIso_derivedSet_phiLeft_iff e]
  exact derivedSetOrd_ne_condenseOrd_of_lt_omega0_sq hpos hlt

/-- Counterexample at `α = ω` to the literal finite-degree derived-set claim in §5 (L635):
`HasFiniteDeg ω`, yet `(Set.Iio ω)^d = ∅` (`derivedSetOrd ω = 0`) while `phiLeft oneRON ω = 1`,
so `(Set.Iio ω)^d` is not order-isomorphic to `(phiLeft oneRON ω).ToType`. -/
theorem erratum_derivedSet_omega0_ne_condenseOrd :
    HasFiniteDeg (Ordinal.omega0 : Ordinal.{u}) ∧
      derivedSetOrd (Ordinal.omega0 : Ordinal.{u}) ≠ condenseOrd (Ordinal.omega0 : Ordinal.{u}) ∧
      ¬ Nonempty (↥(derivedSet (Set.univ : Set ↥(Set.Iio (Ordinal.omega0 : Ordinal.{u})))) ≃o
        (phiLeft oneRON (Ordinal.omega0 : Ordinal.{u})).ToType) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using hasFiniteDeg_omega0_pow 1
  · simp
  · rw [nonempty_orderIso_derivedSet_Iio_phiLeft_iff]
    simp

/-- Counterexample at `α = 1` to the literal finite-degree derived-set claim in §5 (L635):
`HasFiniteDeg 1`, yet `(Set.Iio 1)^d = ∅` while `phiLeft oneRON 1 = 1`. -/
theorem erratum_derivedSet_one_ne_condenseOrd :
    HasFiniteDeg (1 : Ordinal.{u}) ∧
      derivedSetOrd (1 : Ordinal.{u}) ≠ condenseOrd (1 : Ordinal.{u}) ∧
      ¬ Nonempty (↥(derivedSet (Set.univ : Set ↥(Set.Iio (1 : Ordinal.{u})))) ≃o
        (phiLeft oneRON (1 : Ordinal.{u})).ToType) := by
  refine ⟨?_, ?_, ?_⟩
  · simp
  · simp
  · rw [nonempty_orderIso_derivedSet_Iio_phiLeft_iff]
    simp

/-- Existential counterexample showing the unguarded finite-degree derived-set isomorphism claim at
§5 (L635) fails. -/
theorem erratum_derivedSet_finiteDeg_counterexample :
    ∃ α : Ordinal.{u}, HasFiniteDeg α ∧
      ¬ Nonempty (↥(derivedSet (Set.univ : Set ↥(Set.Iio α))) ≃o (phiLeft oneRON α).ToType) :=
  ⟨Ordinal.omega0, erratum_derivedSet_omega0_ne_condenseOrd.1,
    erratum_derivedSet_omega0_ne_condenseOrd.2.2⟩

/-- For every ordinal `α ≥ ω ^ 2`, `derivedSetOrd α = condenseOrd α`. -/
theorem derivedSetOrd_eq_condenseOrd_of_omega0_sq_le {α : Ordinal.{u}}
    (hle : (Ordinal.omega0 : Ordinal.{u}) ^ (2 : ℕ) ≤ α) :
    derivedSetOrd α = condenseOrd α := by
  have hsqpos : (0 : Ordinal.{u}) < (Ordinal.omega0 : Ordinal.{u}) ^ (2 : ℕ) :=
    pow_pos Ordinal.omega0_pos 2
  have hpos : 0 < α := hsqpos.trans_le hle
  have hmul : Ordinal.omega0 * Ordinal.omega0 ≤ α := by simpa [sq] using hle
  have hdiv : Ordinal.omega0 ≤ α / Ordinal.omega0 :=
    (Ordinal.mul_le_iff_le_div Ordinal.omega0_ne_zero).mp hmul
  have hcond : Ordinal.omega0 ≤ condenseOrd α := by
    rw [condenseOrd_eq_div_add_condenseOrd_mod]
    exact hdiv.trans le_self_add
  have hder : Ordinal.omega0 ≤ derivedSetOrd α := by
    by_contra! hlt
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hlt
    have h1 : 1 + derivedSetOrd α < Ordinal.omega0 := by
      rw [hn, ← Nat.cast_one, ← Nat.cast_add]
      exact Ordinal.natCast_lt_omega0 (1 + n)
    rw [derivedSetOrd_eq_of_pos hpos] at h1
    exact h1.not_ge hcond
  rw [← derivedSetOrd_eq_of_pos hpos, Ordinal.one_add_of_omega0_le hder]

/-- Sharp ordinal criterion: `derivedSetOrd α = condenseOrd α` iff `α = 0` or `ω ^ 2 ≤ α`. -/
theorem derivedSetOrd_eq_condenseOrd_iff {α : Ordinal.{u}} :
    derivedSetOrd α = condenseOrd α ↔ α = 0 ∨ (Ordinal.omega0 : Ordinal.{u}) ^ (2 : ℕ) ≤ α := by
  constructor
  · intro heq
    rcases eq_zero_or_pos α with rfl | hpos
    · exact Or.inl rfl
    · right
      by_contra! hlt
      exact derivedSetOrd_ne_condenseOrd_of_lt_omega0_sq hpos hlt heq
  · rintro (rfl | hle)
    · simp
    · exact derivedSetOrd_eq_condenseOrd_of_omega0_sq_le hle

/-- Sharp characterization on `Set.Iio α`: `(Set.Iio α)^d ≃o (phiLeft oneRON α).ToType` holds
iff `α = 0` or `ω ^ 2 ≤ α`. -/
theorem nonempty_orderIso_derivedSet_condenseOrd_iff {α : Ordinal.{u}} :
    Nonempty (↥(derivedSet (Set.univ : Set ↥(Set.Iio α))) ≃o (phiLeft oneRON α).ToType) ↔
      α = 0 ∨ (Ordinal.omega0 : Ordinal.{u}) ^ (2 : ℕ) ≤ α :=
  (nonempty_orderIso_derivedSet_Iio_phiLeft_iff).trans derivedSetOrd_eq_condenseOrd_iff

/-- Sharp characterization for any linearly ordered space `X : Type v` with `[OrderTopology X]`
and `e : X ≃o α.ToType`. -/
theorem nonempty_orderIso_derivedSet_phiLeft_iff_eq_zero_or_sq_le {α : Ordinal.{u}} {X : Type v}
    [LinearOrder X] [TopologicalSpace X] [OrderTopology X] (e : X ≃o α.ToType) :
    Nonempty (↥(derivedSet (Set.univ : Set X)) ≃o (phiLeft oneRON α).ToType) ↔
      α = 0 ∨ (Ordinal.omega0 : Ordinal.{u}) ^ (2 : ℕ) ≤ α :=
  (nonempty_orderIso_derivedSet_phiLeft_iff e).trans derivedSetOrd_eq_condenseOrd_iff

/-- For finite-degree ordinals `α`, `ω ^ 2 ≤ α` is equivalent to `2 ≤ finOrdDeg α`. -/
theorem omega0_sq_le_iff_two_le_finOrdDeg {α : Ordinal.{u}} (hα : HasFiniteDeg α) :
    (Ordinal.omega0 : Ordinal.{u}) ^ (2 : ℕ) ≤ α ↔ 2 ≤ finOrdDeg α := by
  rcases eq_zero_or_pos α with rfl | hpos
  · simp [(pow_pos Ordinal.omega0_pos 2).not_ge]
  · rw [← Ordinal.opow_natCast, Nat.cast_two,
      Ordinal.opow_le_iff_le_log Ordinal.one_lt_omega0 hpos.ne', ← ordDeg_def,
      ordDeg_eq_natCast_finOrdDeg hα, ← Nat.cast_two (R := Ordinal.{u}), Nat.cast_le]

/-- For finite-degree ordinals `α` of degree at least `2`, `derivedSetOrd α = condenseOrd α`. -/
theorem derivedSetOrd_eq_condenseOrd_of_finOrdDeg_ge_two {α : Ordinal.{u}}
    (hα : HasFiniteDeg α) (hdeg : 2 ≤ finOrdDeg α) : derivedSetOrd α = condenseOrd α :=
  derivedSetOrd_eq_condenseOrd_of_omega0_sq_le ((omega0_sq_le_iff_two_le_finOrdDeg hα).mpr hdeg)

/-- Sharp finite-degree classification: for `HasFiniteDeg α` and `e : X ≃o α.ToType`,
`X^d ≃o (phiLeft oneRON α).ToType` holds iff `α = 0` or `2 ≤ finOrdDeg α`. -/
theorem nonempty_orderIso_derivedSet_of_hasFiniteDeg_iff {α : Ordinal.{u}} {X : Type v}
    [LinearOrder X] [TopologicalSpace X] [OrderTopology X]
    (hα : HasFiniteDeg α) (e : X ≃o α.ToType) :
    Nonempty (↥(derivedSet (Set.univ : Set X)) ≃o (phiLeft oneRON α).ToType) ↔
      α = 0 ∨ 2 ≤ finOrdDeg α := by
  rw [nonempty_orderIso_derivedSet_phiLeft_iff_eq_zero_or_sq_le e,
    omega0_sq_le_iff_two_le_finOrdDeg hα]

/-- Repaired §5 (L635) theorem for finite-degree ordinals of degree at least `2`: for any
`[OrderTopology X]` with `e : X ≃o α.ToType`, `HasFiniteDeg α`, and `2 ≤ finOrdDeg α`,
`X^d` is order-isomorphic to `(phiLeft oneRON α).ToType`. -/
theorem nonempty_orderIso_derivedSet_of_finOrdDeg_ge_two {X : Type v}
    [LinearOrder X] [TopologicalSpace X] [OrderTopology X] {α : Ordinal.{u}}
    (hα : HasFiniteDeg α) (hdeg : 2 ≤ finOrdDeg α) (e : X ≃o α.ToType) :
    Nonempty (↥(derivedSet (Set.univ : Set X)) ≃o (phiLeft oneRON α).ToType) :=
  (nonempty_orderIso_derivedSet_of_hasFiniteDeg_iff hα e).mpr (Or.inr hdeg)

/-- Sharp finite-condensation quotient classification for any `[OrderTopology X]` with
`e : X ≃o α.ToType`: `X^d ≃o FiniteCondensationQuot X` iff `α = 0` or `ω ^ 2 ≤ α`. -/
theorem nonempty_orderIso_derivedSet_finiteCondensationQuot_iff {α : Ordinal.{u}} {X : Type v}
    [LinearOrder X] [TopologicalSpace X] [OrderTopology X] (e : X ≃o α.ToType) :
    Nonempty (↥(derivedSet (Set.univ : Set X)) ≃o FiniteCondensationQuot X) ↔
      α = 0 ∨ (Ordinal.omega0 : Ordinal.{u}) ^ (2 : ℕ) ≤ α := by
  obtain ⟨q⟩ := nonempty_orderIso_finiteCondensationQuot_phiLeft e
  rw [← nonempty_orderIso_derivedSet_phiLeft_iff_eq_zero_or_sq_le e]
  exact ⟨fun ⟨h⟩ ↦ ⟨h.trans q⟩, fun ⟨h⟩ ↦ ⟨h.trans q.symm⟩⟩

/-- Finite-condensation quotient form of the repaired §5 (L635) theorem: for any
`[OrderTopology X]` with `e : X ≃o α.ToType`, `HasFiniteDeg α`, and `2 ≤ finOrdDeg α`,
`X^d` is order-isomorphic to `FiniteCondensationQuot X`. -/
theorem nonempty_orderIso_derivedSet_finiteCondensationQuot_of_finOrdDeg_ge_two {X : Type v}
    [LinearOrder X] [TopologicalSpace X] [OrderTopology X] {α : Ordinal.{u}}
    (hα : HasFiniteDeg α) (hdeg : 2 ≤ finOrdDeg α) (e : X ≃o α.ToType) :
    Nonempty (↥(derivedSet (Set.univ : Set X)) ≃o FiniteCondensationQuot X) :=
  (nonempty_orderIso_derivedSet_finiteCondensationQuot_iff e).mpr
    (Or.inr ((omega0_sq_le_iff_two_le_finOrdDeg hα).mpr hdeg))

/-- Non-vacuity sanity check at `α = ω ^ 2` (degree `2`): `derivedSetOrd (ω ^ 2) = ω`, matching
`phiLeft oneRON (ω ^ 2) = ω`. -/
theorem derivedSetOrd_omega0_sq :
    derivedSetOrd ((Ordinal.omega0 : Ordinal.{u}) ^ (2 : ℕ)) = Ordinal.omega0 := by
  rw [derivedSetOrd_eq_condenseOrd_of_omega0_sq_le le_rfl, ← Ordinal.opow_natCast, Nat.cast_two,
    condenseOrd_omega0_sq]

end SharpClassificationAndErratum

end Papers.arxiv_2505_01936
