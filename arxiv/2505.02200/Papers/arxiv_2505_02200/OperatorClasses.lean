module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, "Automatic boundedness of
   some operators between ordered and topological vector spaces", arXiv:2505.02200v2,
   https://arxiv.org/abs/2505.02200. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.VectorLattice.OrderBounded
public import Papers.arxiv_2505_02200.Convergence

/-!
# Operator Classes and Collectively Qualified Sets of Operators

Formalization of Definitions 1.1 and 1.2 from Emelyanov (`arXiv:2505.02200v2`):

- Single-operator classes (Definition 1.1): order-bounded (`PaperLib.LinearMap.IsOrderBounded`),
  order-continuous (`IsOrderContinuous`), `ru`-continuous (`IsRuContinuous`), order-to-topology
  continuous (`IsOrderToTopContinuous`), `ru`-to-topology continuous (`IsRuToTopContinuous`),
  order-to-topology bounded (`IsOrderToTopBounded`), and their sequential (`σ`) versions.
- Collective operator-set classes (Definition 1.2): collectively order-bounded
  (`IsCollOrderBounded`), collectively order-continuous (`IsCollOrderContinuous`), collectively
  `ru`-continuous (`IsCollRuContinuous`), collectively order-to-topology continuous
  (`IsCollOrderToTopContinuous`), collectively `ru`-to-topology continuous
  (`IsCollRuToTopContinuous`), collectively order-to-topology bounded (`IsCollOrderToTopBounded`),
  collectively continuous (`IsCollContinuous`), collectively bounded (`IsCollBounded`), and
  sequential (`σ`) versions.
- Universe-polymorphic net evaluation bridges and singleton-set equivalences.

## Main declarations

- `IsOrderContinuous`, `IsRuContinuous`, `IsOrderToTopContinuous`, `IsRuToTopContinuous`,
  `IsOrderToTopBounded`
- `IsSigmaOrderContinuous`, `IsSigmaRuContinuous`, `IsSigmaOrderToTopContinuous`,
  `IsSigmaRuToTopContinuous`
- `IsCollOrderBounded`, `IsCollOrderContinuous`, `IsCollRuContinuous`,
  `IsCollOrderToTopContinuous`, `IsCollRuToTopContinuous`, `IsCollOrderToTopBounded`,
  `IsCollContinuous`, `IsCollBounded`
- `isCollOrderToTopBounded_singleton_iff`, `isCollRuToTopContinuous_singleton_iff`,
  `isCollOrderToTopContinuous_singleton_iff`, `isCollBounded_singleton_iff`

## Source correspondence

- Definition 1.1 (`autho-cont-in-OBS-arXiv-11-03-2026.tex`, lines 83–108): single operator classes
  and sequential counterparts.
- Definition 1.2 (`autho-cont-in-OBS-arXiv-11-03-2026.tex`, lines 134–175): collective
  operator-set classes and sequential counterparts.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_02200

open Bornology Filter Topology

/-! ### Definition 1: Single-Operator Classes -/

section SingleOperators

universe u v

/-- An `ℝ`-linear operator `T : X →ₗ[ℝ] Y` between ordered vector spaces is *order continuous*
(`T ∈ ℒ_{oc}(X, Y)`) if `T x_α →^o 0` whenever `x_α →^o 0`. -/
def IsOrderContinuous {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] (T : X →ₗ[ℝ] Y) : Prop :=
  ∀ {A : Type u} [Preorder A] [IsDirected A (· ≤ ·)] [Nonempty A] (x : A → X),
    OrderTendsto x 0 → OrderTendsto (fun α ↦ T (x α)) 0

theorem isOrderContinuous_def {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] (T : X →ₗ[ℝ] Y) :
    IsOrderContinuous T =
      ∀ {A : Type u} [Preorder A] [IsDirected A (· ≤ ·)] [Nonempty A] (x : A → X),
        OrderTendsto x 0 → OrderTendsto (fun α ↦ T (x α)) 0 := by
  unfold IsOrderContinuous; rfl

@[simp, grind =]
theorem isOrderContinuous_iff {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] {T : X →ₗ[ℝ] Y} :
    IsOrderContinuous T ↔
      ∀ {A : Type u} [Preorder A] [IsDirected A (· ≤ ·)] [Nonempty A] (x : A → X),
        OrderTendsto x 0 → OrderTendsto (fun α ↦ T (x α)) 0 := by
  unfold IsOrderContinuous; exact Iff.rfl

/-- An `ℝ`-linear operator `T : X →ₗ[ℝ] Y` between ordered vector spaces is *`ru`-continuous*
(`T ∈ ℒ_{rc}(X, Y)`) if `T x_α →^{ru} 0` whenever `x_α →^{ru} 0`. -/
def IsRuContinuous {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] (T : X →ₗ[ℝ] Y) : Prop :=
  ∀ {A : Type u} [Preorder A] [IsDirected A (· ≤ ·)] [Nonempty A] (x : A → X),
    RuTendsto x 0 → RuTendsto (fun α ↦ T (x α)) 0

theorem isRuContinuous_def {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] (T : X →ₗ[ℝ] Y) :
    IsRuContinuous T =
      ∀ {A : Type u} [Preorder A] [IsDirected A (· ≤ ·)] [Nonempty A] (x : A → X),
        RuTendsto x 0 → RuTendsto (fun α ↦ T (x α)) 0 := by
  unfold IsRuContinuous; rfl

@[simp, grind =]
theorem isRuContinuous_iff {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] {T : X →ₗ[ℝ] Y} :
    IsRuContinuous T ↔
      ∀ {A : Type u} [Preorder A] [IsDirected A (· ≤ ·)] [Nonempty A] (x : A → X),
        RuTendsto x 0 → RuTendsto (fun α ↦ T (x α)) 0 := by
  unfold IsRuContinuous; exact Iff.rfl

/-- An `ℝ`-linear operator `T : X →ₗ[ℝ] Y` from an ordered vector space `X` to a topological
vector space `Y` is *order-to-topology continuous* (`T ∈ ℒ_{oτc}(X, Y)`) if `T x_α →^τ 0`
whenever `x_α →^o 0`. -/
def IsOrderToTopContinuous {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] (T : X →ₗ[ℝ] Y) : Prop :=
  ∀ {A : Type u} [Preorder A] [IsDirected A (· ≤ ·)] [Nonempty A] (x : A → X),
    OrderTendsto x 0 → Tendsto (fun α ↦ T (x α)) atTop (𝓝 0)

theorem isOrderToTopContinuous_def {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] (T : X →ₗ[ℝ] Y) :
    IsOrderToTopContinuous T =
      ∀ {A : Type u} [Preorder A] [IsDirected A (· ≤ ·)] [Nonempty A] (x : A → X),
        OrderTendsto x 0 → Tendsto (fun α ↦ T (x α)) atTop (𝓝 0) := by
  unfold IsOrderToTopContinuous; rfl

@[simp, grind =]
theorem isOrderToTopContinuous_iff {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] {T : X →ₗ[ℝ] Y} :
    IsOrderToTopContinuous T ↔
      ∀ {A : Type u} [Preorder A] [IsDirected A (· ≤ ·)] [Nonempty A] (x : A → X),
        OrderTendsto x 0 → Tendsto (fun α ↦ T (x α)) atTop (𝓝 0) := by
  unfold IsOrderToTopContinuous; exact Iff.rfl

/-- An `ℝ`-linear operator `T : X →ₗ[ℝ] Y` from an ordered vector space `X` to a topological
vector space `Y` is *`ru`-to-topology continuous* (`T ∈ ℒ_{rτc}(X, Y)`) if `T x_α →^τ 0`
whenever `x_α →^{ru} 0`. -/
def IsRuToTopContinuous {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] (T : X →ₗ[ℝ] Y) : Prop :=
  ∀ {A : Type u} [Preorder A] [IsDirected A (· ≤ ·)] [Nonempty A] (x : A → X),
    RuTendsto x 0 → Tendsto (fun α ↦ T (x α)) atTop (𝓝 0)

theorem isRuToTopContinuous_def {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] (T : X →ₗ[ℝ] Y) :
    IsRuToTopContinuous T =
      ∀ {A : Type u} [Preorder A] [IsDirected A (· ≤ ·)] [Nonempty A] (x : A → X),
        RuTendsto x 0 → Tendsto (fun α ↦ T (x α)) atTop (𝓝 0) := by
  unfold IsRuToTopContinuous; rfl

@[simp, grind =]
theorem isRuToTopContinuous_iff {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] {T : X →ₗ[ℝ] Y} :
    IsRuToTopContinuous T ↔
      ∀ {A : Type u} [Preorder A] [IsDirected A (· ≤ ·)] [Nonempty A] (x : A → X),
        RuTendsto x 0 → Tendsto (fun α ↦ T (x α)) atTop (𝓝 0) := by
  unfold IsRuToTopContinuous; exact Iff.rfl

/-- An `ℝ`-linear operator `T : X →ₗ[ℝ] Y` from an ordered vector space `X` to a topological
vector space `Y` is *order-to-topology bounded* (`T ∈ ℒ_{oτb}(X, Y)`) if `T[a, b]` is
von Neumann bounded in `Y` for every order interval `[a, b] ⊆ X`. -/
def IsOrderToTopBounded {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] (T : X →ₗ[ℝ] Y) : Prop :=
  ∀ ⦃a b : X⦄, a ≤ b → IsVonNBounded ℝ (T '' Set.Icc a b)

theorem isOrderToTopBounded_def {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] (T : X →ₗ[ℝ] Y) :
    IsOrderToTopBounded T = ∀ ⦃a b : X⦄, a ≤ b → IsVonNBounded ℝ (T '' Set.Icc a b) := by
  unfold IsOrderToTopBounded; rfl

@[simp, grind =]
theorem isOrderToTopBounded_iff {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] {T : X →ₗ[ℝ] Y} :
    IsOrderToTopBounded T ↔ ∀ ⦃a b : X⦄, a ≤ b → IsVonNBounded ℝ (T '' Set.Icc a b) := by
  unfold IsOrderToTopBounded; exact Iff.rfl

/-- Into a normed space `Y`, `IsOrderToTopBounded T` coincides with order-to-norm boundedness:
every order interval maps to a norm-bounded subset. -/
theorem isOrderToTopBounded_iff_isBounded {X : Type u} {Y : Type v}
    [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T : X →ₗ[ℝ] Y} :
    IsOrderToTopBounded T ↔ ∀ ⦃a b : X⦄, a ≤ b → IsBounded (T '' Set.Icc a b) := by
  simp only [IsOrderToTopBounded, NormedSpace.isVonNBounded_iff]

private structure OrderNetIdx {X : Type u} [AddCommGroup X] [PartialOrder X] (S : Set X) where
  bound : S
  val : X
  neg_le : -(bound.1) ≤ val
  le_pos : val ≤ bound.1

private instance {X : Type u} [AddCommGroup X] [PartialOrder X] (S : Set X) :
    Preorder (OrderNetIdx S) :=
  Preorder.lift fun p : OrderNetIdx S ↦ OrderDual.toDual p.bound.1

private structure RuNetIdx {X : Type u} [AddCommGroup X] [PartialOrder X] [Module ℝ X] (u : X) where
  step : ℕ
  val : X
  neg_le : -((1 / ((step : ℝ) + 1)) • u) ≤ val
  le_pos : val ≤ (1 / ((step : ℝ) + 1)) • u

private instance {X : Type u} [AddCommGroup X] [PartialOrder X] [Module ℝ X] (u : X) :
    Preorder (RuNetIdx u) :=
  Preorder.lift fun p : RuNetIdx u ↦ p.step

private lemma ruNetIdx_isDirected {X : Type u} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] {u : X} (hu : 0 ≤ u) :
    IsDirected (RuNetIdx u) (· ≤ ·) :=
  ⟨fun p q ↦ by
    let m := max p.step q.step
    have hm : 0 ≤ (1 / ((m : ℝ) + 1)) • u := smul_nonneg (by positivity) hu
    have hp : p.step ≤ m := le_max_left _ _
    have hq : q.step ≤ m := le_max_right _ _
    exact ⟨⟨m, 0, neg_nonpos.mpr hm, hm⟩, hp, hq⟩⟩

private lemma ruNetIdx_nonempty {X : Type u} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] {u : X} (hu : 0 ≤ u) :
    Nonempty (RuNetIdx u) :=
  ⟨⟨0, 0, neg_nonpos.mpr (smul_nonneg (by positivity) hu), smul_nonneg (by positivity) hu⟩⟩

private lemma ruNetIdx_ruTendsto {X : Type u} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] {u : X} (hu : 0 ≤ u) :
    RuTendsto (fun p : RuNetIdx u ↦ p.val) 0 := by
  refine ruTendsto_iff.mpr ⟨u, hu,
    fun n ↦ ⟨n, 0, neg_nonpos.mpr (smul_nonneg (by positivity) hu), smul_nonneg (by positivity) hu⟩,
    fun _ _ hmn ↦ hmn, fun n p hp ↦ ?_⟩
  change n ≤ p.step at hp
  have hle : (1 / ((p.step : ℝ) + 1)) • u ≤ (1 / ((n : ℝ) + 1)) • u := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hcast : (n : ℝ) + 1 ≤ (p.step : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hp 1
    exact smul_le_smul_of_nonneg_right (one_div_le_one_div_of_le hn hcast) hu
  simpa only [sub_zero] using ⟨(neg_le_neg hle).trans p.neg_le, p.le_pos.trans hle⟩

/-- Universe-polymorphic net evaluation for `IsOrderContinuous`. -/
theorem IsOrderContinuous.orderTendsto {X : Type u} {Y : Type v} {A : Type*}
    [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X] [Module ℝ X]
    [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y]
    [Preorder A]
    {T : X →ₗ[ℝ] Y} (hT : IsOrderContinuous T) {x : A → X} (hx : OrderTendsto x 0) :
    OrderTendsto (fun α ↦ T (x α)) 0 := by
  obtain ⟨S, hne, hdir, hglb, hdom⟩ := orderTendsto_iff.mp hx
  have : IsDirected (OrderNetIdx S) (· ≤ ·) := ⟨fun p q ↦ by
    obtain ⟨w, hwS, hwp, hwq⟩ := hdir p.bound.1 p.bound.2 q.bound.1 q.bound.2
    have hw0 : 0 ≤ w := hglb.1 hwS
    exact ⟨⟨⟨w, hwS⟩, 0, neg_nonpos.mpr hw0, hw0⟩, hwp, hwq⟩⟩
  obtain ⟨s₀, hs₀⟩ := hne
  have hs₀_nonneg : 0 ≤ s₀ := hglb.1 hs₀
  have : Nonempty (OrderNetIdx S) :=
    ⟨⟨⟨s₀, hs₀⟩, 0, neg_nonpos.mpr hs₀_nonneg, hs₀_nonneg⟩⟩
  have hy_ord : OrderTendsto (fun p : OrderNetIdx S ↦ p.val) 0 := by
    refine orderTendsto_iff.mpr ⟨S, ⟨s₀, hs₀⟩, hdir, hglb, fun s hs ↦ ?_⟩
    have hs0 : 0 ≤ s := hglb.1 hs
    refine ⟨⟨⟨s, hs⟩, 0, neg_nonpos.mpr hs0, hs0⟩, fun p hp ↦ ?_⟩
    change p.bound.1 ≤ s at hp
    simpa only [sub_zero] using ⟨(neg_le_neg hp).trans p.neg_le, p.le_pos.trans hp⟩
  obtain ⟨S', hne', hdir', hglb', hdom'⟩ :=
    orderTendsto_iff.mp (hT (fun p : OrderNetIdx S ↦ p.val) hy_ord)
  refine orderTendsto_iff.mpr ⟨S', hne', hdir', hglb', fun s' hs' ↦ ?_⟩
  obtain ⟨p₀, hp₀⟩ := hdom' s' hs'
  obtain ⟨α₀, hα₀⟩ := hdom p₀.bound.1 p₀.bound.2
  refine ⟨α₀, fun α hα ↦ ?_⟩
  have hmem : -(p₀.bound.1) ≤ x α ∧ x α ≤ p₀.bound.1 := by
    simpa only [sub_zero] using hα₀ α hα
  exact hp₀ ⟨p₀.bound, x α, hmem.1, hmem.2⟩ le_rfl

/-- Universe-polymorphic net evaluation for `IsOrderToTopContinuous`. -/
theorem IsOrderToTopContinuous.tendsto {X : Type u} {Y : Type v} {A : Type*}
    [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    [Preorder A] [IsDirected A (· ≤ ·)] [Nonempty A]
    {T : X →ₗ[ℝ] Y} (hT : IsOrderToTopContinuous T) {x : A → X} (hx : OrderTendsto x 0) :
    Tendsto (fun α ↦ T (x α)) atTop (𝓝 0) := by
  obtain ⟨S, hne, hdir, hglb, hdom⟩ := orderTendsto_iff.mp hx
  have : IsDirected (OrderNetIdx S) (· ≤ ·) := ⟨fun p q ↦ by
    obtain ⟨w, hwS, hwp, hwq⟩ := hdir p.bound.1 p.bound.2 q.bound.1 q.bound.2
    have hw0 : 0 ≤ w := hglb.1 hwS
    exact ⟨⟨⟨w, hwS⟩, 0, neg_nonpos.mpr hw0, hw0⟩, hwp, hwq⟩⟩
  obtain ⟨s₀, hs₀⟩ := hne
  have hs₀_nonneg : 0 ≤ s₀ := hglb.1 hs₀
  have : Nonempty (OrderNetIdx S) :=
    ⟨⟨⟨s₀, hs₀⟩, 0, neg_nonpos.mpr hs₀_nonneg, hs₀_nonneg⟩⟩
  have hy_ord : OrderTendsto (fun p : OrderNetIdx S ↦ p.val) 0 := by
    refine orderTendsto_iff.mpr ⟨S, ⟨s₀, hs₀⟩, hdir, hglb, fun s hs ↦ ?_⟩
    have hs0 : 0 ≤ s := hglb.1 hs
    refine ⟨⟨⟨s, hs⟩, 0, neg_nonpos.mpr hs0, hs0⟩, fun p hp ↦ ?_⟩
    change p.bound.1 ≤ s at hp
    simpa only [sub_zero] using ⟨(neg_le_neg hp).trans p.neg_le, p.le_pos.trans hp⟩
  have htend := hT (fun p : OrderNetIdx S ↦ p.val) hy_ord
  rw [tendsto_def] at htend ⊢
  intro U hU
  obtain ⟨p₀, hp₀⟩ := mem_atTop_sets.mp (htend U hU)
  obtain ⟨α₀, hα₀⟩ := hdom p₀.bound.1 p₀.bound.2
  refine mem_atTop_sets.mpr ⟨α₀, fun α hα ↦ ?_⟩
  have hmem : -(p₀.bound.1) ≤ x α ∧ x α ≤ p₀.bound.1 := by
    simpa only [sub_zero] using hα₀ α hα
  exact hp₀ ⟨p₀.bound, x α, hmem.1, hmem.2⟩ le_rfl

/-- Universe-polymorphic net evaluation for `IsRuContinuous`. -/
theorem IsRuContinuous.ruTendsto {X : Type u} {Y : Type v} {A : Type*}
    [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
    [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y]
    [Preorder A] [IsDirected A (· ≤ ·)]
    {T : X →ₗ[ℝ] Y} (hT : IsRuContinuous T) {x : A → X} (hx : RuTendsto x 0) :
    RuTendsto (fun α ↦ T (x α)) 0 := by
  obtain ⟨u, hu, α, _, hbound⟩ := ruTendsto_iff.mp hx
  have := ruNetIdx_isDirected hu
  have := ruNetIdx_nonempty hu
  obtain ⟨v, hv, β, _, hbound'⟩ :=
    ruTendsto_iff.mp (hT (fun p : RuNetIdx u ↦ p.val) (ruNetIdx_ruTendsto hu))
  refine RuTendsto.of_forall_nat hv fun n ↦ ?_
  let p₀ := β n
  refine ⟨α p₀.step, fun i hi ↦ ?_⟩
  have hmem := hbound p₀.step i hi
  rw [sub_zero] at hmem
  have hle_step : p₀.step ≤ p₀.step := le_rfl
  exact hbound' n ⟨p₀.step, x i, hmem.1, hmem.2⟩ hle_step

/-- Universe-polymorphic net evaluation for `IsRuToTopContinuous`. -/
theorem IsRuToTopContinuous.tendsto {X : Type u} {Y : Type v} {A : Type*}
    [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    [Preorder A] [IsDirected A (· ≤ ·)] [Nonempty A]
    {T : X →ₗ[ℝ] Y} (hT : IsRuToTopContinuous T) {x : A → X} (hx : RuTendsto x 0) :
    Tendsto (fun α ↦ T (x α)) atTop (𝓝 0) := by
  obtain ⟨u, hu, α, _, hbound⟩ := ruTendsto_iff.mp hx
  have := ruNetIdx_isDirected hu
  have := ruNetIdx_nonempty hu
  have htend := hT (fun p : RuNetIdx u ↦ p.val) (ruNetIdx_ruTendsto hu)
  rw [tendsto_def] at htend ⊢
  intro U hU
  obtain ⟨p₀, hp₀⟩ := mem_atTop_sets.mp (htend U hU)
  refine mem_atTop_sets.mpr ⟨α p₀.step, fun i hi ↦ ?_⟩
  have hmem := hbound p₀.step i hi
  rw [sub_zero] at hmem
  have hle_step : p₀.step ≤ p₀.step := le_rfl
  exact hp₀ ⟨p₀.step, x i, hmem.1, hmem.2⟩ hle_step

/-- Sequential (`σ`) order continuity (`T ∈ ℒ_{σoc}(X, Y)`). -/
def IsSigmaOrderContinuous {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] (T : X →ₗ[ℝ] Y) : Prop :=
  ∀ x : ℕ → X, SeqOrderTendsto x 0 → SeqOrderTendsto (fun n ↦ T (x n)) 0

theorem isSigmaOrderContinuous_def {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] (T : X →ₗ[ℝ] Y) :
    IsSigmaOrderContinuous T =
      ∀ x : ℕ → X, SeqOrderTendsto x 0 → SeqOrderTendsto (fun n ↦ T (x n)) 0 := by
  unfold IsSigmaOrderContinuous; rfl

@[simp, grind =]
theorem isSigmaOrderContinuous_iff {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] {T : X →ₗ[ℝ] Y} :
    IsSigmaOrderContinuous T ↔
      ∀ x : ℕ → X, SeqOrderTendsto x 0 → SeqOrderTendsto (fun n ↦ T (x n)) 0 := by
  unfold IsSigmaOrderContinuous; exact Iff.rfl

/-- Sequential (`σ`) `ru`-continuity (`T ∈ ℒ_{σrc}(X, Y)`). -/
def IsSigmaRuContinuous {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] (T : X →ₗ[ℝ] Y) : Prop :=
  ∀ x : ℕ → X, SeqRuTendsto x 0 → SeqRuTendsto (fun n ↦ T (x n)) 0

theorem isSigmaRuContinuous_def {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] (T : X →ₗ[ℝ] Y) :
    IsSigmaRuContinuous T =
      ∀ x : ℕ → X, SeqRuTendsto x 0 → SeqRuTendsto (fun n ↦ T (x n)) 0 := by
  unfold IsSigmaRuContinuous; rfl

@[simp, grind =]
theorem isSigmaRuContinuous_iff {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] {T : X →ₗ[ℝ] Y} :
    IsSigmaRuContinuous T ↔
      ∀ x : ℕ → X, SeqRuTendsto x 0 → SeqRuTendsto (fun n ↦ T (x n)) 0 := by
  unfold IsSigmaRuContinuous; exact Iff.rfl

/-- Sequential (`σ`) order-to-topology continuity (`T ∈ ℒ_{σoτc}(X, Y)`). -/
def IsSigmaOrderToTopContinuous {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] (T : X →ₗ[ℝ] Y) : Prop :=
  ∀ x : ℕ → X, SeqOrderTendsto x 0 → Tendsto (fun n ↦ T (x n)) atTop (𝓝 0)

theorem isSigmaOrderToTopContinuous_def {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] (T : X →ₗ[ℝ] Y) :
    IsSigmaOrderToTopContinuous T =
      ∀ x : ℕ → X, SeqOrderTendsto x 0 → Tendsto (fun n ↦ T (x n)) atTop (𝓝 0) := by
  unfold IsSigmaOrderToTopContinuous; rfl

@[simp, grind =]
theorem isSigmaOrderToTopContinuous_iff {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] {T : X →ₗ[ℝ] Y} :
    IsSigmaOrderToTopContinuous T ↔
      ∀ x : ℕ → X, SeqOrderTendsto x 0 → Tendsto (fun n ↦ T (x n)) atTop (𝓝 0) := by
  unfold IsSigmaOrderToTopContinuous; exact Iff.rfl

/-- Sequential (`σ`) `ru`-to-topology continuity (`T ∈ ℒ_{σrτc}(X, Y)`). -/
def IsSigmaRuToTopContinuous {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] (T : X →ₗ[ℝ] Y) : Prop :=
  ∀ x : ℕ → X, SeqRuTendsto x 0 → Tendsto (fun n ↦ T (x n)) atTop (𝓝 0)

theorem isSigmaRuToTopContinuous_def {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] (T : X →ₗ[ℝ] Y) :
    IsSigmaRuToTopContinuous T =
      ∀ x : ℕ → X, SeqRuTendsto x 0 → Tendsto (fun n ↦ T (x n)) atTop (𝓝 0) := by
  unfold IsSigmaRuToTopContinuous; rfl

@[simp, grind =]
theorem isSigmaRuToTopContinuous_iff {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] {T : X →ₗ[ℝ] Y} :
    IsSigmaRuToTopContinuous T ↔
      ∀ x : ℕ → X, SeqRuTendsto x 0 → Tendsto (fun n ↦ T (x n)) atTop (𝓝 0) := by
  unfold IsSigmaRuToTopContinuous; exact Iff.rfl

end SingleOperators

/-! ### Definition 2: Collectively Qualified Sets of Operators -/

section CollectiveOperators

universe u v

/-- A set `𝒯` of operators from `X` to `Y` is *collectively order bounded* (`𝒯 ∈ L_{ob}(X, Y)`)
if `𝒯[a, b] = ⋃ T ∈ 𝒯, T '' [a, b]` is order bounded in `Y` for every `[a, b] ⊆ X`. -/
def IsCollOrderBounded {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] (𝒯 : Set (X →ₗ[ℝ] Y)) : Prop :=
  ∀ ⦃a b : X⦄, a ≤ b →
    BddBelow (⋃ T ∈ 𝒯, T '' Set.Icc a b) ∧ BddAbove (⋃ T ∈ 𝒯, T '' Set.Icc a b)

theorem isCollOrderBounded_def {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] (𝒯 : Set (X →ₗ[ℝ] Y)) :
    IsCollOrderBounded 𝒯 =
      ∀ ⦃a b : X⦄, a ≤ b →
        BddBelow (⋃ T ∈ 𝒯, T '' Set.Icc a b) ∧ BddAbove (⋃ T ∈ 𝒯, T '' Set.Icc a b) := by
  unfold IsCollOrderBounded; rfl

@[simp, grind =]
theorem isCollOrderBounded_iff {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] {𝒯 : Set (X →ₗ[ℝ] Y)} :
    IsCollOrderBounded 𝒯 ↔
      ∀ ⦃a b : X⦄, a ≤ b →
        BddBelow (⋃ T ∈ 𝒯, T '' Set.Icc a b) ∧ BddAbove (⋃ T ∈ 𝒯, T '' Set.Icc a b) := by
  unfold IsCollOrderBounded; exact Iff.rfl

/-- A set `𝒯` of operators from `X` to `Y` is *collectively `o`-continuous* (`𝒯 ∈ L_{oc}(X, Y)`)
if `𝒯 x_α →^{c-o} 0` whenever `x_α →^o 0`. -/
def IsCollOrderContinuous {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] (𝒯 : Set (X →ₗ[ℝ] Y)) : Prop :=
  ∀ {A : Type u} [Preorder A] [IsDirected A (· ≤ ·)] [Nonempty A] (x : A → X),
    OrderTendsto x 0 → CollOrderTendsto (fun (T : 𝒯) α ↦ T.1 (x α))

theorem isCollOrderContinuous_def {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] (𝒯 : Set (X →ₗ[ℝ] Y)) :
    IsCollOrderContinuous 𝒯 =
      ∀ {A : Type u} [Preorder A] [IsDirected A (· ≤ ·)] [Nonempty A] (x : A → X),
        OrderTendsto x 0 → CollOrderTendsto (fun (T : 𝒯) α ↦ T.1 (x α)) := by
  unfold IsCollOrderContinuous; rfl

@[simp, grind =]
theorem isCollOrderContinuous_iff {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] {𝒯 : Set (X →ₗ[ℝ] Y)} :
    IsCollOrderContinuous 𝒯 ↔
      ∀ {A : Type u} [Preorder A] [IsDirected A (· ≤ ·)] [Nonempty A] (x : A → X),
        OrderTendsto x 0 → CollOrderTendsto (fun (T : 𝒯) α ↦ T.1 (x α)) := by
  unfold IsCollOrderContinuous; exact Iff.rfl

/-- A set `𝒯` of operators from `X` to `Y` is *collectively `ru`-continuous* (`𝒯 ∈ L_{rc}(X, Y)`)
if `𝒯 x_α →^{c-ru} 0` whenever `x_α →^{ru} 0`. -/
def IsCollRuContinuous {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] (𝒯 : Set (X →ₗ[ℝ] Y)) : Prop :=
  ∀ {A : Type u} [Preorder A] [IsDirected A (· ≤ ·)] [Nonempty A] (x : A → X),
    RuTendsto x 0 → CollRuTendsto (fun (T : 𝒯) α ↦ T.1 (x α))

theorem isCollRuContinuous_def {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] (𝒯 : Set (X →ₗ[ℝ] Y)) :
    IsCollRuContinuous 𝒯 =
      ∀ {A : Type u} [Preorder A] [IsDirected A (· ≤ ·)] [Nonempty A] (x : A → X),
        RuTendsto x 0 → CollRuTendsto (fun (T : 𝒯) α ↦ T.1 (x α)) := by
  unfold IsCollRuContinuous; rfl

@[simp, grind =]
theorem isCollRuContinuous_iff {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] {𝒯 : Set (X →ₗ[ℝ] Y)} :
    IsCollRuContinuous 𝒯 ↔
      ∀ {A : Type u} [Preorder A] [IsDirected A (· ≤ ·)] [Nonempty A] (x : A → X),
        RuTendsto x 0 → CollRuTendsto (fun (T : 𝒯) α ↦ T.1 (x α)) := by
  unfold IsCollRuContinuous; exact Iff.rfl

/-- A set `𝒯` of operators from an OVS `X` to a TVS `Y` is *collectively order-to-topology
continuous* (`𝒯 ∈ L_{oτc}(X, Y)`) if `𝒯 x_α →^{c-τ} 0` whenever `x_α →^o 0`. -/
def IsCollOrderToTopContinuous {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (𝒯 : Set (X →ₗ[ℝ] Y)) : Prop :=
  ∀ {A : Type u} [Preorder A] [IsDirected A (· ≤ ·)] [Nonempty A] (x : A → X),
    OrderTendsto x 0 → CollTopTendsto (fun (T : 𝒯) α ↦ T.1 (x α))

theorem isCollOrderToTopContinuous_def {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] (𝒯 : Set (X →ₗ[ℝ] Y)) :
    IsCollOrderToTopContinuous 𝒯 =
      ∀ {A : Type u} [Preorder A] [IsDirected A (· ≤ ·)] [Nonempty A] (x : A → X),
        OrderTendsto x 0 → CollTopTendsto (fun (T : 𝒯) α ↦ T.1 (x α)) := by
  unfold IsCollOrderToTopContinuous; rfl

@[simp, grind =]
theorem isCollOrderToTopContinuous_iff {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] {𝒯 : Set (X →ₗ[ℝ] Y)} :
    IsCollOrderToTopContinuous 𝒯 ↔
      ∀ {A : Type u} [Preorder A] [IsDirected A (· ≤ ·)] [Nonempty A] (x : A → X),
        OrderTendsto x 0 → CollTopTendsto (fun (T : 𝒯) α ↦ T.1 (x α)) := by
  unfold IsCollOrderToTopContinuous; exact Iff.rfl

/-- A set `𝒯` of operators from an OVS `X` to a TVS `Y` is *collectively `ru`-to-topology
continuous* (`𝒯 ∈ L_{rτc}(X, Y)`) if `𝒯 x_α →^{c-τ} 0` whenever `x_α →^{ru} 0`. -/
def IsCollRuToTopContinuous {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (𝒯 : Set (X →ₗ[ℝ] Y)) : Prop :=
  ∀ {A : Type u} [Preorder A] [IsDirected A (· ≤ ·)] [Nonempty A] (x : A → X),
    RuTendsto x 0 → CollTopTendsto (fun (T : 𝒯) α ↦ T.1 (x α))

theorem isCollRuToTopContinuous_def {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] (𝒯 : Set (X →ₗ[ℝ] Y)) :
    IsCollRuToTopContinuous 𝒯 =
      ∀ {A : Type u} [Preorder A] [IsDirected A (· ≤ ·)] [Nonempty A] (x : A → X),
        RuTendsto x 0 → CollTopTendsto (fun (T : 𝒯) α ↦ T.1 (x α)) := by
  unfold IsCollRuToTopContinuous; rfl

@[simp, grind =]
theorem isCollRuToTopContinuous_iff {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] {𝒯 : Set (X →ₗ[ℝ] Y)} :
    IsCollRuToTopContinuous 𝒯 ↔
      ∀ {A : Type u} [Preorder A] [IsDirected A (· ≤ ·)] [Nonempty A] (x : A → X),
        RuTendsto x 0 → CollTopTendsto (fun (T : 𝒯) α ↦ T.1 (x α)) := by
  unfold IsCollRuToTopContinuous; exact Iff.rfl

/-- A set `𝒯` of operators from an OVS `X` to a TVS `Y` is *collectively order-to-topology
bounded* (`𝒯 ∈ L_{oτb}(X, Y)`) if `𝒯[a, b]` is von Neumann bounded in `Y` for every
`[a, b] ⊆ X`. -/
def IsCollOrderToTopBounded {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (𝒯 : Set (X →ₗ[ℝ] Y)) : Prop :=
  ∀ ⦃a b : X⦄, a ≤ b → IsVonNBounded ℝ (⋃ T ∈ 𝒯, T '' Set.Icc a b)

theorem isCollOrderToTopBounded_def {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] (𝒯 : Set (X →ₗ[ℝ] Y)) :
    IsCollOrderToTopBounded 𝒯 =
      ∀ ⦃a b : X⦄, a ≤ b → IsVonNBounded ℝ (⋃ T ∈ 𝒯, T '' Set.Icc a b) := by
  unfold IsCollOrderToTopBounded; rfl

@[simp, grind =]
theorem isCollOrderToTopBounded_iff {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] {𝒯 : Set (X →ₗ[ℝ] Y)} :
    IsCollOrderToTopBounded 𝒯 ↔
      ∀ ⦃a b : X⦄, a ≤ b → IsVonNBounded ℝ (⋃ T ∈ 𝒯, T '' Set.Icc a b) := by
  unfold IsCollOrderToTopBounded; exact Iff.rfl

/-- A set `𝒯` of operators from a TVS `X` to a TVS `Y` is *collectively continuous*
(`𝒯 ∈ L_{c}(X, Y)`) if `𝒯 x_α →^{c-τ} 0` whenever `x_α →^ξ 0`. -/
def IsCollContinuous {X : Type u} {Y : Type v} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] (𝒯 : Set (X →ₗ[ℝ] Y)) : Prop :=
  ∀ {A : Type u} [Preorder A] [IsDirected A (· ≤ ·)] [Nonempty A] (x : A → X),
    Tendsto x atTop (𝓝 0) → CollTopTendsto (fun (T : 𝒯) α ↦ T.1 (x α))

theorem isCollContinuous_def {X : Type u} {Y : Type v} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (𝒯 : Set (X →ₗ[ℝ] Y)) :
    IsCollContinuous 𝒯 =
      ∀ {A : Type u} [Preorder A] [IsDirected A (· ≤ ·)] [Nonempty A] (x : A → X),
        Tendsto x atTop (𝓝 0) → CollTopTendsto (fun (T : 𝒯) α ↦ T.1 (x α)) := by
  unfold IsCollContinuous; rfl

@[simp, grind =]
theorem isCollContinuous_iff {X : Type u} {Y : Type v} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    {𝒯 : Set (X →ₗ[ℝ] Y)} :
    IsCollContinuous 𝒯 ↔
      ∀ {A : Type u} [Preorder A] [IsDirected A (· ≤ ·)] [Nonempty A] (x : A → X),
        Tendsto x atTop (𝓝 0) → CollTopTendsto (fun (T : 𝒯) α ↦ T.1 (x α)) := by
  unfold IsCollContinuous; exact Iff.rfl

/-- A set `𝒯` of operators from a TVS `X` to a TVS `Y` is *collectively bounded*
(`𝒯 ∈ L_{b}(X, Y)`) if `𝒯 U = ⋃ T ∈ 𝒯, T '' U` is von Neumann bounded in `Y` whenever `U` is
von Neumann bounded in `X`. -/
def IsCollBounded {X : Type u} {Y : Type v} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] (𝒯 : Set (X →ₗ[ℝ] Y)) : Prop :=
  ∀ U : Set X, IsVonNBounded ℝ U → IsVonNBounded ℝ (⋃ T ∈ 𝒯, T '' U)

theorem isCollBounded_def {X : Type u} {Y : Type v} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (𝒯 : Set (X →ₗ[ℝ] Y)) :
    IsCollBounded 𝒯 = ∀ U : Set X, IsVonNBounded ℝ U → IsVonNBounded ℝ (⋃ T ∈ 𝒯, T '' U) := by
  unfold IsCollBounded; rfl

@[simp, grind =]
theorem isCollBounded_iff {X : Type u} {Y : Type v} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    {𝒯 : Set (X →ₗ[ℝ] Y)} :
    IsCollBounded 𝒯 ↔ ∀ U : Set X, IsVonNBounded ℝ U → IsVonNBounded ℝ (⋃ T ∈ 𝒯, T '' U) := by
  unfold IsCollBounded; exact Iff.rfl

/-- Universe-polymorphic net evaluation for `IsCollRuToTopContinuous`. -/
theorem IsCollRuToTopContinuous.collTopTendsto {X : Type u} {Y : Type v} {A : Type*}
    [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    [Preorder A]
    {𝒯 : Set (X →ₗ[ℝ] Y)} (h𝒯 : IsCollRuToTopContinuous 𝒯) {x : A → X} (hx : RuTendsto x 0) :
    CollTopTendsto (fun (T : 𝒯) α ↦ T.1 (x α)) := by
  obtain ⟨u, hu, α, _, hbound⟩ := ruTendsto_iff.mp hx
  have := ruNetIdx_isDirected hu
  have := ruNetIdx_nonempty hu
  have htend := collTopTendsto_iff.mp (h𝒯 (fun p : RuNetIdx u ↦ p.val) (ruNetIdx_ruTendsto hu))
  refine collTopTendsto_iff.mpr fun U hU ↦ ?_
  obtain ⟨p₀, hp₀⟩ := htend U hU
  refine ⟨α p₀.step, fun i hi T ↦ ?_⟩
  have hmem := hbound p₀.step i hi
  rw [sub_zero] at hmem
  have hle_step : p₀.step ≤ p₀.step := le_rfl
  exact hp₀ ⟨p₀.step, x i, hmem.1, hmem.2⟩ hle_step T

/-- Singleton specialization for `IsCollOrderToTopBounded`. -/
theorem isCollOrderToTopBounded_singleton_iff {X : Type u} {Y : Type v}
    [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] (T : X →ₗ[ℝ] Y) :
    IsCollOrderToTopBounded ({T} : Set (X →ₗ[ℝ] Y)) ↔ IsOrderToTopBounded T := by
  simp [IsCollOrderToTopBounded, IsOrderToTopBounded]

/-- Singleton specialization for `IsCollRuToTopContinuous`. -/
theorem isCollRuToTopContinuous_singleton_iff {X : Type u} {Y : Type v}
    [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] (T : X →ₗ[ℝ] Y) :
    IsCollRuToTopContinuous ({T} : Set (X →ₗ[ℝ] Y)) ↔ IsRuToTopContinuous T := by
  simp only [IsCollRuToTopContinuous, IsRuToTopContinuous, collTopTendsto_iff, tendsto_def]
  constructor
  · intro h A _ _ _ x hx U hU
    obtain ⟨α₀, hα₀⟩ := h x hx U hU
    exact mem_atTop_sets.mpr ⟨α₀, fun α hα ↦ hα₀ α hα ⟨T, rfl⟩⟩
  · intro h A _ _ _ x hx U hU
    obtain ⟨α₀, hα₀⟩ := mem_atTop_sets.mp (h x hx U hU)
    exact ⟨α₀, fun α hα ⟨S, hS⟩ ↦ by rcases Set.mem_singleton_iff.mp hS with rfl; exact hα₀ α hα⟩

/-- Singleton specialization for `IsCollOrderToTopContinuous`. -/
theorem isCollOrderToTopContinuous_singleton_iff {X : Type u} {Y : Type v}
    [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] (T : X →ₗ[ℝ] Y) :
    IsCollOrderToTopContinuous ({T} : Set (X →ₗ[ℝ] Y)) ↔ IsOrderToTopContinuous T := by
  simp only [IsCollOrderToTopContinuous, IsOrderToTopContinuous, collTopTendsto_iff, tendsto_def]
  constructor
  · intro h A _ _ _ x hx U hU
    obtain ⟨α₀, hα₀⟩ := h x hx U hU
    exact mem_atTop_sets.mpr ⟨α₀, fun α hα ↦ hα₀ α hα ⟨T, rfl⟩⟩
  · intro h A _ _ _ x hx U hU
    obtain ⟨α₀, hα₀⟩ := mem_atTop_sets.mp (h x hx U hU)
    exact ⟨α₀, fun α hα ⟨S, hS⟩ ↦ by rcases Set.mem_singleton_iff.mp hS with rfl; exact hα₀ α hα⟩

/-- Singleton specialization for `IsCollBounded`. -/
theorem isCollBounded_singleton_iff {X : Type u} {Y : Type v}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] (T : X →ₗ[ℝ] Y) :
    IsCollBounded ({T} : Set (X →ₗ[ℝ] Y)) ↔
      ∀ U : Set X, IsVonNBounded ℝ U → IsVonNBounded ℝ (T '' U) := by
  simp [IsCollBounded]

/-- Sequential (`σ`) collectively order-continuous sets (`𝒯 ∈ L_{σoc}(X, Y)`). -/
def IsCollSigmaOrderContinuous {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] (𝒯 : Set (X →ₗ[ℝ] Y)) : Prop :=
  ∀ x : ℕ → X, SeqOrderTendsto x 0 → CollSeqOrderTendsto (fun (T : 𝒯) n ↦ T.1 (x n))

theorem isCollSigmaOrderContinuous_def {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] (𝒯 : Set (X →ₗ[ℝ] Y)) :
    IsCollSigmaOrderContinuous 𝒯 =
      ∀ x : ℕ → X, SeqOrderTendsto x 0 → CollSeqOrderTendsto (fun (T : 𝒯) n ↦ T.1 (x n)) := by
  unfold IsCollSigmaOrderContinuous; rfl

@[simp, grind =]
theorem isCollSigmaOrderContinuous_iff {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] {𝒯 : Set (X →ₗ[ℝ] Y)} :
    IsCollSigmaOrderContinuous 𝒯 ↔
      ∀ x : ℕ → X, SeqOrderTendsto x 0 → CollSeqOrderTendsto (fun (T : 𝒯) n ↦ T.1 (x n)) := by
  unfold IsCollSigmaOrderContinuous; exact Iff.rfl

/-- Sequential (`σ`) collectively `ru`-continuous sets (`𝒯 ∈ L_{σrc}(X, Y)`). -/
def IsCollSigmaRuContinuous {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] (𝒯 : Set (X →ₗ[ℝ] Y)) : Prop :=
  ∀ x : ℕ → X, SeqRuTendsto x 0 → CollSeqRuTendsto (fun (T : 𝒯) n ↦ T.1 (x n))

theorem isCollSigmaRuContinuous_def {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] (𝒯 : Set (X →ₗ[ℝ] Y)) :
    IsCollSigmaRuContinuous 𝒯 =
      ∀ x : ℕ → X, SeqRuTendsto x 0 → CollSeqRuTendsto (fun (T : 𝒯) n ↦ T.1 (x n)) := by
  unfold IsCollSigmaRuContinuous; rfl

@[simp, grind =]
theorem isCollSigmaRuContinuous_iff {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] {𝒯 : Set (X →ₗ[ℝ] Y)} :
    IsCollSigmaRuContinuous 𝒯 ↔
      ∀ x : ℕ → X, SeqRuTendsto x 0 → CollSeqRuTendsto (fun (T : 𝒯) n ↦ T.1 (x n)) := by
  unfold IsCollSigmaRuContinuous; exact Iff.rfl

/-- Sequential (`σ`) collectively order-to-topology continuous sets (`𝒯 ∈ L_{σoτc}(X, Y)`). -/
def IsCollSigmaOrderToTopContinuous {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (𝒯 : Set (X →ₗ[ℝ] Y)) : Prop :=
  ∀ x : ℕ → X, SeqOrderTendsto x 0 → CollSeqTopTendsto (fun (T : 𝒯) n ↦ T.1 (x n))

theorem isCollSigmaOrderToTopContinuous_def {X : Type u} {Y : Type v} [AddCommGroup X]
    [PartialOrder X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (𝒯 : Set (X →ₗ[ℝ] Y)) :
    IsCollSigmaOrderToTopContinuous 𝒯 =
      ∀ x : ℕ → X, SeqOrderTendsto x 0 → CollSeqTopTendsto (fun (T : 𝒯) n ↦ T.1 (x n)) := by
  unfold IsCollSigmaOrderToTopContinuous; rfl

@[simp, grind =]
theorem isCollSigmaOrderToTopContinuous_iff {X : Type u} {Y : Type v} [AddCommGroup X]
    [PartialOrder X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    {𝒯 : Set (X →ₗ[ℝ] Y)} :
    IsCollSigmaOrderToTopContinuous 𝒯 ↔
      ∀ x : ℕ → X, SeqOrderTendsto x 0 → CollSeqTopTendsto (fun (T : 𝒯) n ↦ T.1 (x n)) := by
  unfold IsCollSigmaOrderToTopContinuous; exact Iff.rfl

/-- Sequential (`σ`) collectively `ru`-to-topology continuous sets (`𝒯 ∈ L_{σrτc}(X, Y)`). -/
def IsCollSigmaRuToTopContinuous {X : Type u} {Y : Type v} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (𝒯 : Set (X →ₗ[ℝ] Y)) : Prop :=
  ∀ x : ℕ → X, SeqRuTendsto x 0 → CollSeqTopTendsto (fun (T : 𝒯) n ↦ T.1 (x n))

theorem isCollSigmaRuToTopContinuous_def {X : Type u} {Y : Type v} [AddCommGroup X]
    [PartialOrder X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (𝒯 : Set (X →ₗ[ℝ] Y)) :
    IsCollSigmaRuToTopContinuous 𝒯 =
      ∀ x : ℕ → X, SeqRuTendsto x 0 → CollSeqTopTendsto (fun (T : 𝒯) n ↦ T.1 (x n)) := by
  unfold IsCollSigmaRuToTopContinuous; rfl

@[simp, grind =]
theorem isCollSigmaRuToTopContinuous_iff {X : Type u} {Y : Type v} [AddCommGroup X]
    [PartialOrder X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    {𝒯 : Set (X →ₗ[ℝ] Y)} :
    IsCollSigmaRuToTopContinuous 𝒯 ↔
      ∀ x : ℕ → X, SeqRuTendsto x 0 → CollSeqTopTendsto (fun (T : 𝒯) n ↦ T.1 (x n)) := by
  unfold IsCollSigmaRuToTopContinuous; exact Iff.rfl

/-- Sequential (`σ`) collectively continuous sets (`𝒯 ∈ L_{σc}(X, Y)`). -/
def IsCollSigmaContinuous {X : Type u} {Y : Type v} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (𝒯 : Set (X →ₗ[ℝ] Y)) : Prop :=
  ∀ x : ℕ → X, Tendsto x atTop (𝓝 0) → CollSeqTopTendsto (fun (T : 𝒯) n ↦ T.1 (x n))

theorem isCollSigmaContinuous_def {X : Type u} {Y : Type v} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (𝒯 : Set (X →ₗ[ℝ] Y)) :
    IsCollSigmaContinuous 𝒯 =
      ∀ x : ℕ → X, Tendsto x atTop (𝓝 0) → CollSeqTopTendsto (fun (T : 𝒯) n ↦ T.1 (x n)) := by
  unfold IsCollSigmaContinuous; rfl

@[simp, grind =]
theorem isCollSigmaContinuous_iff {X : Type u} {Y : Type v} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    {𝒯 : Set (X →ₗ[ℝ] Y)} :
    IsCollSigmaContinuous 𝒯 ↔
      ∀ x : ℕ → X, Tendsto x atTop (𝓝 0) → CollSeqTopTendsto (fun (T : 𝒯) n ↦ T.1 (x n)) := by
  unfold IsCollSigmaContinuous; exact Iff.rfl

end CollectiveOperators

end Papers.arxiv_2505_02200
