module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Grant, Kyle Hambrook, Alex
   Rusterholtz, "L'Hôpital's Rule is Equivalent to the Least Upper Bound Property",
   arXiv:2505.23092 (v1), https://arxiv.org/abs/2505.23092v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.CompleteField
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# Ordered-Field Calculus and Completeness Properties

This module develops one-dimensional differential calculus over an arbitrary ordered field `F`
equipped with its order topology, together with the completeness, cofinality, and calculus
properties studied in `arXiv:2505.23092v1`, under standard Lean axioms. Because Mathlib's
`HasDerivAt` requires a `NontriviallyNormedField` (`ℝ`-valued norm), which does not exist on
non-Archimedean ordered fields, derivatives and iterated derivatives are defined intrinsically via
difference quotients in the order topology of `F`, conjugated across order-ring isomorphisms
`F ≃+*o K`, and bridged to `HasDerivAt`, `DifferentiableAt`, `deriv`, and `iteratedDeriv` on `ℝ`.

## Main declarations

* Order-topology punctured limits and `ε`-`δ` characterizations:
  `nhdsWithin_compl_singleton_neBot`, `eventually_nhds_iff_eps_delta`,
  `eventually_nhdsWithin_neq_iff_eps_delta`, `tendsto_nhdsWithin_neq_iff_eps_delta`,
  `continuousAt_iff_eps_delta`, `continuousAt_iff_tendsto_nhdsWithin_neq`,
  `tendsto_nhdsWithin_neq_of_abs_sub_le`, `tendsto_nhdsWithin_neq_zero_of_abs_le_mul_abs_sub`.
* First-order calculus over an ordered field:
  `HasOrderedDerivAt`, `OrderedDifferentiableAt`, `orderedDeriv`, along with uniqueness,
  continuity, neighborhood and `Function.update` congruence, local constancy, and algebraic rules.
* Iterated derivatives and `n`-fold differentiability:
  `iteratedOrderedDeriv`, `OrderedDifferentiableAtN`, `iteratedOrderedDeriv_succ'`,
  `orderedDifferentiableAtN_succ_iff_orderedDeriv`, `iteratedOrderedDeriv_sub_const_pow`,
  `iteratedOrderedDeriv_sub_const_pow_self`, and vanishing-derivative consequences.
* Order-ring isomorphism transfer and bridge to `ℝ`:
  `hasOrderedDerivAt_orderRingIso_iff`, `orderedDifferentiableAt_orderRingIso_iff`,
  `orderedDeriv_orderRingIso`, `iteratedOrderedDeriv_orderRingIso`,
  `orderedDifferentiableAtN_orderRingIso_iff`, `hasOrderedDerivAt_real_iff`,
  `orderedDifferentiableAt_real_iff`, `orderedDeriv_real_eq`, `iteratedOrderedDeriv_real_eq`,
  `leastUpperBoundProperty_nonempty_orderRingIso_real`.
* Ordered-field properties:
  `LeastUpperBoundProperty`, `ArchimedeanProperty`, `CountableCofinality`, `MeanValueProperty`,
  `TaylorLagrangeProperty`, `TaylorPeanoProperty`, `LHopitalRule`, `lHopitalRule_iff_continuousAt`,
  `LHopitalRuleVerbatim`, `LimitOfDerivativesProperty`,
  `limitOfDerivativesProperty_iff_exists_limit`, `MonotoneConvergenceProperty`,
  `IntermediateValueProperty`, `ExtremeValueProperty`, `CauchyCompleteProperty`.

## Source correspondence

* `L_Hopital_2025_05_27.tex`, Section 1 (lines 63–76 of `arXiv:2505.23092v1`):
  `MonotoneConvergenceProperty`, `IntermediateValueProperty`, `ExtremeValueProperty`,
  `CauchyCompleteProperty`.
* `L_Hopital_2025_05_27.tex`, Section 2 (lines 95–145 of `arXiv:2505.23092v1`):
  `tendsto_nhdsWithin_neq_iff_eps_delta`, `HasOrderedDerivAt`, `OrderedDifferentiableAt`,
  `orderedDeriv`, `iteratedOrderedDeriv`, `OrderedDifferentiableAtN`, `LeastUpperBoundProperty`,
  `ArchimedeanProperty`, `CountableCofinality`, `MeanValueProperty`, `TaylorLagrangeProperty`,
  `TaylorPeanoProperty`, `LHopitalRule`, `LHopitalRuleVerbatim`, `LimitOfDerivativesProperty`.

## Formalization Notes

Section 2 (`L_Hopital_2025_05_27.tex`, lines 138–140 of `arXiv:2505.23092v1`) states L'Hôpital's
Rule under single-point differentiability at `a` with `g'(a) ≠ 0` and `f(a) = f'(a) = g(a) = 0`
(`LHopitalRuleVerbatim`), whereas the proofs of `(b) ⇒ (c)` and `(b) ⇒ (d)` in Section 3 apply the
standard punctured-neighborhood form (`LHopitalRule`). Both predicates are defined here.
-/

public section

namespace Papers.arxiv_2505_23092

/-! ### 1. Order-topology punctured limits and `ε`-`δ` characterizations -/

section OrderLimits

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [TopologicalSpace F] [OrderTopology F]

/-- Every punctured neighborhood `nhdsWithin a {a}ᶜ` in an ordered field is `NeBot`. -/
theorem nhdsWithin_compl_singleton_neBot (a : F) : (nhdsWithin a {a}ᶜ).NeBot := by
  refine Filter.forall_mem_nonempty_iff_neBot.mp fun s hs ↦ ?_
  obtain ⟨u, hu_open, hau, hus⟩ := mem_nhdsWithin.mp hs
  obtain ⟨l, r, hlr, hlru⟩ := hu_open.exists_Ioo_subset ⟨a, hau⟩
  obtain ⟨y, hly, hyr⟩ := exists_between hlr
  rcases ne_or_eq y a with hya | rfl
  · exact ⟨y, hus ⟨hlru ⟨hly, hyr⟩, hya⟩⟩
  · obtain ⟨z, hlz, hza⟩ := exists_between hly
    exact ⟨z, hus ⟨hlru ⟨hlz, hza.trans hyr⟩, hza.ne⟩⟩

/-- Eventual truth in `nhds a` is equivalent to a `δ`-ball condition in `|·|`. -/
theorem eventually_nhds_iff_eps_delta {p : F → Prop} {a : F} :
    (∀ᶠ x in nhds a, p x) ↔ ∃ δ : F, 0 < δ ∧ ∀ x : F, |x - a| < δ → p x := by
  simpa [Set.subset_def] using (nhds_basis_abs_sub_lt a).eventually_iff

/-- Eventual truth on `nhdsWithin a {a}ᶜ` is equivalent to `0 < |x - a| < δ`. -/
theorem eventually_nhdsWithin_neq_iff_eps_delta {p : F → Prop} {a : F} :
    (∀ᶠ x in nhdsWithin a {a}ᶜ, p x) ↔
      ∃ δ : F, 0 < δ ∧ ∀ x : F, 0 < |x - a| → |x - a| < δ → p x := by
  rw [nhdsWithin, Filter.eventually_inf_principal, eventually_nhds_iff_eps_delta]
  refine exists_congr fun δ ↦ and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  rw [Set.mem_compl_singleton_iff, ← sub_ne_zero, ← abs_pos]; tauto

/-- Order-topology punctured limits `lim_{x → a} f(x) = L` coincide with the `ε`-`δ` condition. -/
theorem tendsto_nhdsWithin_neq_iff_eps_delta {f : F → F} {a L : F} :
    Filter.Tendsto f (nhdsWithin a {a}ᶜ) (nhds L) ↔
      ∀ ε : F, 0 < ε → ∃ δ : F, 0 < δ ∧ ∀ x : F, 0 < |x - a| → |x - a| < δ → |f x - L| < ε := by
  rw [nhdsWithin,
    ((nhds_basis_abs_sub_lt a).inf_principal {a}ᶜ).tendsto_iff (nhds_basis_abs_sub_lt L)]
  refine forall₂_congr fun _ _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun h x hx0 hxd ↦ h x ⟨hxd, sub_ne_zero.mp (abs_pos.mp hx0)⟩,
    fun h x ⟨hxd, hxa⟩ ↦ h x (abs_pos.mpr (sub_ne_zero.mpr hxa)) hxd⟩

/-- Continuity of `f : F → F` at `a` in the order topology is equivalent to `ε`-`δ` continuity. -/
theorem continuousAt_iff_eps_delta {f : F → F} {a : F} :
    ContinuousAt f a ↔
      ∀ ε : F, 0 < ε → ∃ δ : F, 0 < δ ∧ ∀ x : F, |x - a| < δ → |f x - f a| < ε := by
  rw [ContinuousAt, (nhds_basis_abs_sub_lt a).tendsto_iff (nhds_basis_abs_sub_lt (f a))]; rfl

/-- `f : F → F` is continuous at `a` if and only if its punctured limit at `a` equals `f a`. -/
theorem continuousAt_iff_tendsto_nhdsWithin_neq {f : F → F} {a : F} :
    ContinuousAt f a ↔ Filter.Tendsto f (nhdsWithin a {a}ᶜ) (nhds (f a)) := by
  rw [continuousAt_iff_eps_delta, tendsto_nhdsWithin_neq_iff_eps_delta]
  refine forall₂_congr fun ε hε ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun h x _ hxd ↦ h x hxd, fun h x hxd ↦ ?_⟩
  rcases eq_or_ne x a with rfl | hxa
  · simpa using hε
  · exact h x (abs_pos.mpr (sub_ne_zero.mpr hxa)) hxd

/-- Punctured-neighborhood comparison lemma: if `|f x - L| ≤ g x` and `g → 0`, then `f → L`. -/
theorem tendsto_nhdsWithin_neq_of_abs_sub_le {f g : F → F} {a L : F}
    (hg : Filter.Tendsto g (nhdsWithin a {a}ᶜ) (nhds 0))
    (hfg : ∀ᶠ x in nhdsWithin a {a}ᶜ, |f x - L| ≤ g x) :
    Filter.Tendsto f (nhdsWithin a {a}ᶜ) (nhds L) := by
  rw [tendsto_nhdsWithin_neq_iff_eps_delta] at hg ⊢
  obtain ⟨δ₁, hδ₁, hle⟩ := eventually_nhdsWithin_neq_iff_eps_delta.mp hfg
  intro ε hε
  obtain ⟨δ₂, hδ₂, hgδ⟩ := hg ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx0 hxd ↦ ?_⟩
  have h1 : |f x - L| ≤ g x := hle x hx0 (hxd.trans_le (min_le_left _ _))
  have h2 : |g x - 0| < ε := hgδ x hx0 (hxd.trans_le (min_le_right _ _))
  rw [sub_zero] at h2
  exact h1.trans_lt ((le_abs_self (g x)).trans_lt h2)

/-- Linear pinch lemma: if `|g x| ≤ C * |x - a|` near `a`, then `g x → 0` as `x → a`. -/
theorem tendsto_nhdsWithin_neq_zero_of_abs_le_mul_abs_sub {g : F → F} {a C : F}
    (h : ∀ᶠ x in nhdsWithin a {a}ᶜ, |g x| ≤ C * |x - a|) :
    Filter.Tendsto g (nhdsWithin a {a}ᶜ) (nhds 0) := by
  have hM : (0 : F) < max C 1 := lt_of_lt_of_le one_pos (le_max_right C 1)
  have h' : ∀ᶠ x in nhdsWithin a {a}ᶜ, |g x - 0| ≤ max C 1 * |x - a| :=
    h.mono fun _ hx ↦ by
      rw [sub_zero]; exact hx.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (abs_nonneg _))
  refine tendsto_nhdsWithin_neq_of_abs_sub_le ?_ h'
  rw [tendsto_nhdsWithin_neq_iff_eps_delta]
  intro ε hε
  refine ⟨ε / max C 1, div_pos hε hM, fun x _ hxd ↦ ?_⟩
  rw [sub_zero, abs_of_nonneg (mul_nonneg hM.le (abs_nonneg _))]
  exact (mul_lt_mul_of_pos_left hxd hM).trans_eq (mul_div_cancel₀ ε hM.ne')

end OrderLimits

/-! ### 2. First-order calculus over an ordered field -/

section FirstDerivDefs

variable {F : Type*} [Field F] [TopologicalSpace F]

/-- `f : F → F` has derivative `f'` at `a` when `(f x - f a) / (x - a) → f'` on `𝓝[≠] a`. -/
def HasOrderedDerivAt (f : F → F) (f' a : F) : Prop :=
  Filter.Tendsto (fun x ↦ (f x - f a) / (x - a)) (nhdsWithin a {a}ᶜ) (nhds f')

theorem hasOrderedDerivAt_def (f : F → F) (f' a : F) :
    HasOrderedDerivAt f f' a =
      Filter.Tendsto (fun x ↦ (f x - f a) / (x - a)) (nhdsWithin a {a}ᶜ) (nhds f') := by rfl

theorem hasOrderedDerivAt_iff {f : F → F} {f' a : F} :
    HasOrderedDerivAt f f' a ↔
      Filter.Tendsto (fun x ↦ (f x - f a) / (x - a)) (nhdsWithin a {a}ᶜ) (nhds f') := Iff.rfl

/-- `f : F → F` is differentiable at `a` when it admits some derivative `f'` at `a`. -/
def OrderedDifferentiableAt (f : F → F) (a : F) : Prop :=
  ∃ f' : F, HasOrderedDerivAt f f' a

theorem orderedDifferentiableAt_def (f : F → F) (a : F) :
    OrderedDifferentiableAt f a = (∃ f' : F, HasOrderedDerivAt f f' a) := by rfl

theorem orderedDifferentiableAt_iff {f : F → F} {a : F} :
    OrderedDifferentiableAt f a ↔ ∃ f' : F, HasOrderedDerivAt f f' a := Iff.rfl

/-- Any witness `HasOrderedDerivAt f f' a` certifies `OrderedDifferentiableAt f a`. -/
theorem HasOrderedDerivAt.orderedDifferentiableAt {f : F → F} {f' a : F}
    (h : HasOrderedDerivAt f f' a) : OrderedDifferentiableAt f a := ⟨f', h⟩

/-- The derivative of `f : F → F` at `a`, taking value `0` if `f` is not differentiable at `a`. -/
noncomputable def orderedDeriv (f : F → F) (a : F) : F :=
  @dite F (OrderedDifferentiableAt f a) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (orderedDifferentiableAt_iff.mp h)) (fun _ ↦ 0)

theorem orderedDeriv_def (f : F → F) (a : F) :
    orderedDeriv f a = @dite F (OrderedDifferentiableAt f a) (Classical.propDecidable _)
      (fun h ↦ Classical.choose (orderedDifferentiableAt_iff.mp h)) (fun _ ↦ 0) := by rfl

/-- If `f` is differentiable at `a`, then `orderedDeriv f a` is a derivative of `f` at `a`. -/
theorem OrderedDifferentiableAt.hasOrderedDerivAt {f : F → F} {a : F}
    (h : OrderedDifferentiableAt f a) : HasOrderedDerivAt f (orderedDeriv f a) a := by
  classical
  rw [orderedDeriv_def, dite_eq_left h]
  exact Classical.choose_spec (orderedDifferentiableAt_iff.mp h)

/-- If `f` is not differentiable at `a`, then `orderedDeriv f a = 0`. -/
theorem orderedDeriv_eq_zero_of_not_orderedDifferentiableAt {f : F → F} {a : F}
    (h : ¬OrderedDifferentiableAt f a) : orderedDeriv f a = 0 := by
  classical rw [orderedDeriv_def, dite_eq_right h]

/-- `HasOrderedDerivAt` depends only on the punctured neighborhood of `a` and the value at `a`. -/
theorem HasOrderedDerivAt.congr_of_nhdsWithin_neq {f₁ f : F → F} {f' a : F}
    (h : HasOrderedDerivAt f f' a) (heq : f₁ =ᶠ[nhdsWithin a {a}ᶜ] f) (ha : f₁ a = f a) :
    HasOrderedDerivAt f₁ f' a :=
  Filter.Tendsto.congr' (by filter_upwards [heq] with x hx; rw [hx, ha]) h

/-- `HasOrderedDerivAt` is invariant under eventual equality on `nhds a`. -/
theorem HasOrderedDerivAt.congr_of_eventuallyEq {f₁ f : F → F} {f' a : F}
    (h : HasOrderedDerivAt f f' a) (heq : f₁ =ᶠ[nhds a] f) : HasOrderedDerivAt f₁ f' a :=
  h.congr_of_nhdsWithin_neq (heq.filter_mono nhdsWithin_le_nhds) heq.self_of_nhds

theorem hasOrderedDerivAt_congr_of_eventuallyEq {f₁ f : F → F} {f' a : F}
    (heq : f₁ =ᶠ[nhds a] f) : HasOrderedDerivAt f₁ f' a ↔ HasOrderedDerivAt f f' a :=
  ⟨fun h ↦ h.congr_of_eventuallyEq heq.symm, fun h ↦ h.congr_of_eventuallyEq heq⟩

/-- `OrderedDifferentiableAt` is invariant under eventual equality on `nhds a`. -/
theorem OrderedDifferentiableAt.congr_of_eventuallyEq {f₁ f : F → F} {a : F}
    (h : OrderedDifferentiableAt f a) (heq : f₁ =ᶠ[nhds a] f) : OrderedDifferentiableAt f₁ a :=
  let ⟨f', hf'⟩ := h; ⟨f', hf'.congr_of_eventuallyEq heq⟩

theorem orderedDifferentiableAt_congr_of_eventuallyEq {f₁ f : F → F} {a : F}
    (heq : f₁ =ᶠ[nhds a] f) : OrderedDifferentiableAt f₁ a ↔ OrderedDifferentiableAt f a :=
  ⟨fun h ↦ h.congr_of_eventuallyEq heq.symm, fun h ↦ h.congr_of_eventuallyEq heq⟩

/-- A constant function has derivative `0` at every point. -/
theorem hasOrderedDerivAt_const (c a : F) : HasOrderedDerivAt (fun _ ↦ c) 0 a := by
  simpa only [HasOrderedDerivAt, sub_self, zero_div] using
    (tendsto_const_nhds : Filter.Tendsto (fun _ : F ↦ (0 : F)) (nhdsWithin a {a}ᶜ) (nhds 0))

/-- If `f` is eventually constant on `nhds a`, then `HasOrderedDerivAt f 0 a`. -/
theorem hasOrderedDerivAt_of_eventually_const {f : F → F} {a c : F}
    (h : ∀ᶠ x in nhds a, f x = c) : HasOrderedDerivAt f 0 a :=
  (hasOrderedDerivAt_const c a).congr_of_eventuallyEq (h : f =ᶠ[nhds a] fun _ ↦ c)

/-- If `f` is constant on an open neighborhood `U` of `a`, then `HasOrderedDerivAt f 0 a`. -/
theorem hasOrderedDerivAt_of_isOpen_const {f : F → F} {U : Set F} {a : F}
    (hU : IsOpen U) (ha : a ∈ U) (hc : ∀ x ∈ U, f x = f a) : HasOrderedDerivAt f 0 a :=
  hasOrderedDerivAt_of_eventually_const (Filter.eventually_of_mem (hU.mem_nhds ha) hc)

/-- A constant function is differentiable at every point. -/
theorem orderedDifferentiableAt_const (c a : F) : OrderedDifferentiableAt (fun _ ↦ c) a :=
  (hasOrderedDerivAt_const c a).orderedDifferentiableAt

/-- The identity function `x ↦ x` has derivative `1` at every point. -/
theorem hasOrderedDerivAt_id (a : F) : HasOrderedDerivAt (fun x ↦ x) 1 a :=
  (tendsto_const_nhds : Filter.Tendsto (fun _ : F ↦ (1 : F)) (nhdsWithin a {a}ᶜ) (nhds 1)).congr'
    (by filter_upwards [self_mem_nhdsWithin] with _ hx using (div_self (sub_ne_zero.mpr hx)).symm)

/-- The identity function `id` has derivative `1` at every point. -/
theorem hasOrderedDerivAt_id' (a : F) : HasOrderedDerivAt id 1 a := hasOrderedDerivAt_id a

/-- The identity function is differentiable at every point. -/
theorem orderedDifferentiableAt_id (a : F) : OrderedDifferentiableAt (fun x ↦ x) a :=
  (hasOrderedDerivAt_id a).orderedDifferentiableAt

/-- The translation `x ↦ x - c` has derivative `1` at every point `a`. -/
theorem hasOrderedDerivAt_sub_const (c a : F) : HasOrderedDerivAt (fun x ↦ x - c) 1 a :=
  (tendsto_const_nhds : Filter.Tendsto (fun _ : F ↦ (1 : F)) (nhdsWithin a {a}ᶜ) (nhds 1)).congr'
    (by filter_upwards [self_mem_nhdsWithin] with _ hx
        rw [sub_sub_sub_cancel_right, div_self (sub_ne_zero.mpr hx)])

/-- The translation `x ↦ x - c` is differentiable at every point `a`. -/
theorem orderedDifferentiableAt_sub_const (c a : F) :
    OrderedDifferentiableAt (fun x ↦ x - c) a :=
  (hasOrderedDerivAt_sub_const c a).orderedDifferentiableAt

end FirstDerivDefs

section UpdateCongr

variable {F : Type*} [Field F] [TopologicalSpace F] [T1Space F] [DecidableEq F]

/-- Updating `f` at a point `b ≠ a` does not affect `HasOrderedDerivAt` at `a`. -/
theorem hasOrderedDerivAt_update_of_ne {f : F → F} {a b val f' : F} (hab : a ≠ b) :
    HasOrderedDerivAt (Function.update f b val) f' a ↔ HasOrderedDerivAt f f' a :=
  hasOrderedDerivAt_congr_of_eventuallyEq <| by
    filter_upwards [isOpen_ne.mem_nhds hab] with x hx using Function.update_of_ne hx val f

/-- Updating `f` at a point `b ≠ a` does not affect `OrderedDifferentiableAt` at `a`. -/
theorem orderedDifferentiableAt_update_of_ne {f : F → F} {a b val : F} (hab : a ≠ b) :
    OrderedDifferentiableAt (Function.update f b val) a ↔ OrderedDifferentiableAt f a :=
  exists_congr fun _ ↦ hasOrderedDerivAt_update_of_ne hab

end UpdateCongr

section FirstDerivOrderedField

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [TopologicalSpace F] [OrderTopology F]

/-- `ε`-`δ` characterization of `HasOrderedDerivAt` in an ordered field. -/
theorem hasOrderedDerivAt_iff_eps_delta {f : F → F} {f' a : F} :
    HasOrderedDerivAt f f' a ↔ ∀ ε : F, 0 < ε → ∃ δ : F, 0 < δ ∧
      ∀ x : F, 0 < |x - a| → |x - a| < δ → |(f x - f a) / (x - a) - f'| < ε :=
  tendsto_nhdsWithin_neq_iff_eps_delta

/-- Increment-limit (`h → 0`, `h ≠ 0`) characterization of `HasOrderedDerivAt`. -/
theorem hasOrderedDerivAt_iff_tendsto_sub_zero {f : F → F} {f' a : F} :
    HasOrderedDerivAt f f' a ↔
      Filter.Tendsto (fun h ↦ (f (a + h) - f a) / h) (nhdsWithin 0 {0}ᶜ) (nhds f') := by
  rw [hasOrderedDerivAt_iff_eps_delta, tendsto_nhdsWithin_neq_iff_eps_delta]
  refine forall₂_congr fun _ _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun H h hh0 hhd ↦ ?_, fun H x hx0 hxd ↦ ?_⟩
  · rw [sub_zero] at hh0 hhd
    simpa [add_sub_cancel_left] using H (a + h) (by simpa using hh0) (by simpa using hhd)
  · simpa [add_sub_cancel] using H (x - a) (by simpa using hx0) (by simpa using hxd)

/-- First-order Peano-quotient characterization of `HasOrderedDerivAt`. -/
theorem hasOrderedDerivAt_iff_tendsto_peano_one {f : F → F} {f' a : F} :
    HasOrderedDerivAt f f' a ↔
      Filter.Tendsto (fun x ↦ (f x - f a) / (x - a) - f') (nhdsWithin a {a}ᶜ) (nhds 0) := by
  rw [hasOrderedDerivAt_iff_eps_delta, tendsto_nhdsWithin_neq_iff_eps_delta]; simp only [sub_zero]

/-- First-order linear-remainder characterization of `HasOrderedDerivAt`. -/
theorem hasOrderedDerivAt_iff_tendsto_linear_rem {f : F → F} {f' a : F} :
    HasOrderedDerivAt f f' a ↔
      Filter.Tendsto (fun x ↦ (1 / (x - a)) * (f x - f a - f' * (x - a)))
        (nhdsWithin a {a}ᶜ) (nhds 0) := by
  rw [hasOrderedDerivAt_iff_tendsto_peano_one]; refine Filter.tendsto_congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxa : x - a ≠ 0 := sub_ne_zero.mpr hx; field_simp [hxa]

/-- Derivatives in an ordered field are unique. -/
theorem HasOrderedDerivAt.unique {f : F → F} {f₁ f₂ a : F}
    (h₁ : HasOrderedDerivAt f f₁ a) (h₂ : HasOrderedDerivAt f f₂ a) : f₁ = f₂ :=
  let _ : (nhdsWithin a {a}ᶜ).NeBot := nhdsWithin_compl_singleton_neBot a
  tendsto_nhds_unique h₁ h₂

/-- If `HasOrderedDerivAt f f' a`, then `orderedDeriv f a = f'`. -/
theorem HasOrderedDerivAt.orderedDeriv {f : F → F} {f' a : F}
    (h : HasOrderedDerivAt f f' a) : orderedDeriv f a = f' :=
  h.orderedDifferentiableAt.hasOrderedDerivAt.unique h

/-- `HasOrderedDerivAt f f' a` iff `OrderedDifferentiableAt f a` and `orderedDeriv f a = f'`. -/
theorem hasOrderedDerivAt_iff_orderedDeriv {f : F → F} {f' a : F} :
    HasOrderedDerivAt f f' a ↔ OrderedDifferentiableAt f a ∧ orderedDeriv f a = f' :=
  ⟨fun h ↦ ⟨h.orderedDifferentiableAt, h.orderedDeriv⟩,
    fun ⟨hd, heq⟩ ↦ heq ▸ hd.hasOrderedDerivAt⟩

/-- `orderedDeriv` depends only on the germ of `f` at `a`. -/
theorem orderedDeriv_congr_of_eventuallyEq {f₁ f : F → F} {a : F}
    (heq : f₁ =ᶠ[nhds a] f) : orderedDeriv f₁ a = orderedDeriv f a := by
  by_cases hf : OrderedDifferentiableAt f a
  · exact (hf.hasOrderedDerivAt.congr_of_eventuallyEq heq).orderedDeriv
  · have hf₁ : ¬OrderedDifferentiableAt f₁ a :=
      fun h ↦ hf ((orderedDifferentiableAt_congr_of_eventuallyEq heq).mp h)
    rw [orderedDeriv_eq_zero_of_not_orderedDifferentiableAt hf₁,
      orderedDeriv_eq_zero_of_not_orderedDifferentiableAt hf]

/-- Updating `f` at a point `b ≠ a` leaves `orderedDeriv` at `a` unchanged. -/
theorem orderedDeriv_update_of_ne [DecidableEq F] {f : F → F} {a b val : F} (hab : a ≠ b) :
    orderedDeriv (Function.update f b val) a = orderedDeriv f a :=
  orderedDeriv_congr_of_eventuallyEq <| by
    filter_upwards [isOpen_ne.mem_nhds hab] with x hx using Function.update_of_ne hx val f

/-- Differentiability at `a` implies continuity at `a`. -/
theorem HasOrderedDerivAt.continuousAt {f : F → F} {f' a : F}
    (h : HasOrderedDerivAt f f' a) : ContinuousAt f a := by
  rw [continuousAt_iff_tendsto_nhdsWithin_neq]
  have hsub : Filter.Tendsto (fun x : F ↦ x - a) (nhdsWithin a {a}ᶜ) (nhds 0) :=
    tendsto_nhdsWithin_neq_iff_eps_delta.mpr fun ε hε ↦
      ⟨ε, hε, fun x _ hxd ↦ by simpa only [sub_zero] using hxd⟩
  have hmul : Filter.Tendsto (fun x ↦ ((f x - f a) / (x - a)) * (x - a) + f a)
      (nhdsWithin a {a}ᶜ) (nhds (f' * 0 + f a)) :=
    (Filter.Tendsto.mul h hsub).add tendsto_const_nhds
  rw [mul_zero, zero_add] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hx), sub_add_cancel]

/-- Any function differentiable at `a` is continuous at `a`. -/
theorem OrderedDifferentiableAt.continuousAt {f : F → F} {a : F}
    (h : OrderedDifferentiableAt f a) : ContinuousAt f a := h.hasOrderedDerivAt.continuousAt

@[simp]
theorem orderedDeriv_const (c a : F) : orderedDeriv (fun _ ↦ c) a = 0 :=
  (hasOrderedDerivAt_const c a).orderedDeriv

@[simp, grind =]
theorem orderedDeriv_id (a : F) : orderedDeriv (fun x ↦ x) a = 1 :=
  (hasOrderedDerivAt_id a).orderedDeriv

/-- Derivative of `id` at `a`. -/
theorem orderedDeriv_id' (a : F) : orderedDeriv id a = 1 := (hasOrderedDerivAt_id' a).orderedDeriv

/-- Derivative of `x ↦ x - c`. -/
theorem orderedDeriv_sub_const (c a : F) : orderedDeriv (fun x ↦ x - c) a = 1 :=
  (hasOrderedDerivAt_sub_const c a).orderedDeriv

/-- Linearity of `HasOrderedDerivAt` under addition. -/
theorem HasOrderedDerivAt.add {f g : F → F} {f' g' a : F}
    (hf : HasOrderedDerivAt f f' a) (hg : HasOrderedDerivAt g g' a) :
    HasOrderedDerivAt (fun x ↦ f x + g x) (f' + g') a :=
  (Filter.Tendsto.add hf hg).congr' (by filter_upwards [self_mem_nhdsWithin] with _ _; ring)

/-- Differentiability is preserved under addition. -/
theorem OrderedDifferentiableAt.add {f g : F → F} {a : F}
    (hf : OrderedDifferentiableAt f a) (hg : OrderedDifferentiableAt g a) :
    OrderedDifferentiableAt (fun x ↦ f x + g x) a :=
  (hf.hasOrderedDerivAt.add hg.hasOrderedDerivAt).orderedDifferentiableAt

/-- Derivative of a sum of differentiable functions. -/
theorem orderedDeriv_add {f g : F → F} {a : F}
    (hf : OrderedDifferentiableAt f a) (hg : OrderedDifferentiableAt g a) :
    orderedDeriv (fun x ↦ f x + g x) a = orderedDeriv f a + orderedDeriv g a :=
  (hf.hasOrderedDerivAt.add hg.hasOrderedDerivAt).orderedDeriv

/-- Compatibility of `HasOrderedDerivAt` with negation. -/
theorem HasOrderedDerivAt.neg {f : F → F} {f' a : F}
    (hf : HasOrderedDerivAt f f' a) : HasOrderedDerivAt (fun x ↦ -f x) (-f') a :=
  (Filter.Tendsto.neg hf).congr' (by filter_upwards [self_mem_nhdsWithin] with _ _; ring)

/-- Differentiability is preserved under negation. -/
theorem OrderedDifferentiableAt.neg {f : F → F} {a : F}
    (hf : OrderedDifferentiableAt f a) : OrderedDifferentiableAt (fun x ↦ -f x) a :=
  hf.hasOrderedDerivAt.neg.orderedDifferentiableAt

@[simp]
theorem orderedDeriv_neg (f : F → F) (a : F) :
    orderedDeriv (fun x ↦ -f x) a = -orderedDeriv f a := by
  by_cases hf : OrderedDifferentiableAt f a
  · exact hf.hasOrderedDerivAt.neg.orderedDeriv
  · have hnf : ¬OrderedDifferentiableAt (fun x ↦ -f x) a :=
      fun h ↦ hf (by simpa only [neg_neg] using h.neg)
    rw [orderedDeriv_eq_zero_of_not_orderedDifferentiableAt hnf,
      orderedDeriv_eq_zero_of_not_orderedDifferentiableAt hf, neg_zero]

/-- Linearity of `HasOrderedDerivAt` under subtraction. -/
theorem HasOrderedDerivAt.sub {f g : F → F} {f' g' a : F}
    (hf : HasOrderedDerivAt f f' a) (hg : HasOrderedDerivAt g g' a) :
    HasOrderedDerivAt (fun x ↦ f x - g x) (f' - g') a := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Differentiability is preserved under subtraction. -/
theorem OrderedDifferentiableAt.sub {f g : F → F} {a : F}
    (hf : OrderedDifferentiableAt f a) (hg : OrderedDifferentiableAt g a) :
    OrderedDifferentiableAt (fun x ↦ f x - g x) a :=
  (hf.hasOrderedDerivAt.sub hg.hasOrderedDerivAt).orderedDifferentiableAt

/-- Derivative of a difference of differentiable functions. -/
theorem orderedDeriv_sub {f g : F → F} {a : F}
    (hf : OrderedDifferentiableAt f a) (hg : OrderedDifferentiableAt g a) :
    orderedDeriv (fun x ↦ f x - g x) a = orderedDeriv f a - orderedDeriv g a :=
  (hf.hasOrderedDerivAt.sub hg.hasOrderedDerivAt).orderedDeriv

/-- Left scalar multiplication rule for `HasOrderedDerivAt`. -/
theorem HasOrderedDerivAt.const_mul {f : F → F} {f' a : F} (c : F)
    (hf : HasOrderedDerivAt f f' a) : HasOrderedDerivAt (fun x ↦ c * f x) (c * f') a :=
  (Filter.Tendsto.mul tendsto_const_nhds hf).congr'
    (by filter_upwards [self_mem_nhdsWithin] with _ _; ring)

/-- Differentiability is preserved under left multiplication by a constant. -/
theorem OrderedDifferentiableAt.const_mul {f : F → F} {a : F} (c : F)
    (hf : OrderedDifferentiableAt f a) : OrderedDifferentiableAt (fun x ↦ c * f x) a :=
  (hf.hasOrderedDerivAt.const_mul c).orderedDifferentiableAt

/-- Left scalar multiplication commutes unconditionally with `orderedDeriv`. -/
theorem orderedDeriv_const_mul (c : F) (f : F → F) (a : F) :
    orderedDeriv (fun x ↦ c * f x) a = c * orderedDeriv f a := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · by_cases hf : OrderedDifferentiableAt f a
    · exact (hf.hasOrderedDerivAt.const_mul c).orderedDeriv
    · have hcf : ¬OrderedDifferentiableAt (fun x ↦ c * f x) a :=
        fun h ↦ hf (by simpa [inv_mul_cancel_left₀ hc] using h.const_mul c⁻¹)
      rw [orderedDeriv_eq_zero_of_not_orderedDifferentiableAt hcf,
        orderedDeriv_eq_zero_of_not_orderedDifferentiableAt hf, mul_zero]

/-- Right scalar multiplication rule for `HasOrderedDerivAt`. -/
theorem HasOrderedDerivAt.mul_const {f : F → F} {f' a : F} (c : F)
    (hf : HasOrderedDerivAt f f' a) : HasOrderedDerivAt (fun x ↦ f x * c) (f' * c) a := by
  simpa only [mul_comm] using hf.const_mul c

/-- Differentiability is preserved under right multiplication by a constant. -/
theorem OrderedDifferentiableAt.mul_const {f : F → F} {a : F} (c : F)
    (hf : OrderedDifferentiableAt f a) : OrderedDifferentiableAt (fun x ↦ f x * c) a :=
  (hf.hasOrderedDerivAt.mul_const c).orderedDifferentiableAt

/-- Right scalar multiplication commutes unconditionally with `orderedDeriv`. -/
theorem orderedDeriv_mul_const (c : F) (f : F → F) (a : F) :
    orderedDeriv (fun x ↦ f x * c) a = orderedDeriv f a * c := by
  simpa only [mul_comm] using orderedDeriv_const_mul c f a

/-- Division by a constant rule for `HasOrderedDerivAt`. -/
theorem HasOrderedDerivAt.div_const {f : F → F} {f' a : F} (c : F)
    (hf : HasOrderedDerivAt f f' a) : HasOrderedDerivAt (fun x ↦ f x / c) (f' / c) a := by
  simpa only [div_eq_mul_inv] using hf.mul_const c⁻¹

/-- Differentiability is preserved under division by a constant. -/
theorem OrderedDifferentiableAt.div_const {f : F → F} {a : F} (c : F)
    (hf : OrderedDifferentiableAt f a) : OrderedDifferentiableAt (fun x ↦ f x / c) a :=
  (hf.hasOrderedDerivAt.div_const c).orderedDifferentiableAt

/-- Division by a constant commutes unconditionally with `orderedDeriv`. -/
theorem orderedDeriv_div_const (c : F) (f : F → F) (a : F) :
    orderedDeriv (fun x ↦ f x / c) a = orderedDeriv f a / c := by
  simpa only [div_eq_mul_inv] using orderedDeriv_mul_const c⁻¹ f a

/-- Product rule for `HasOrderedDerivAt` over an ordered field. -/
theorem HasOrderedDerivAt.mul {f g : F → F} {f' g' a : F}
    (hf : HasOrderedDerivAt f f' a) (hg : HasOrderedDerivAt g g' a) :
    HasOrderedDerivAt (fun x ↦ f x * g x) (f' * g a + f a * g') a := by
  have hg_cont : Filter.Tendsto g (nhdsWithin a {a}ᶜ) (nhds (g a)) :=
    continuousAt_iff_tendsto_nhdsWithin_neq.mp hg.continuousAt
  refine ((Filter.Tendsto.mul hf hg_cont).add
    (Filter.Tendsto.mul tendsto_const_nhds hg)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxa : x - a ≠ 0 := sub_ne_zero.mpr hx
  field_simp [hxa]; ring

/-- Differentiability is preserved under pointwise multiplication. -/
theorem OrderedDifferentiableAt.mul {f g : F → F} {a : F}
    (hf : OrderedDifferentiableAt f a) (hg : OrderedDifferentiableAt g a) :
    OrderedDifferentiableAt (fun x ↦ f x * g x) a :=
  (hf.hasOrderedDerivAt.mul hg.hasOrderedDerivAt).orderedDifferentiableAt

/-- Product rule for `orderedDeriv`. -/
theorem orderedDeriv_mul {f g : F → F} {a : F}
    (hf : OrderedDifferentiableAt f a) (hg : OrderedDifferentiableAt g a) :
    orderedDeriv (fun x ↦ f x * g x) a = orderedDeriv f a * g a + f a * orderedDeriv g a :=
  (hf.hasOrderedDerivAt.mul hg.hasOrderedDerivAt).orderedDeriv

/-- Power rule for `HasOrderedDerivAt` with natural exponent `n`. -/
theorem HasOrderedDerivAt.pow {f : F → F} {f' a : F}
    (hf : HasOrderedDerivAt f f' a) (n : ℕ) :
    HasOrderedDerivAt (fun x ↦ f x ^ n) ((n : F) * f a ^ (n - 1) * f') a := by
  induction n with
  | zero => simpa using hasOrderedDerivAt_const (1 : F) a
  | succ k ih =>
    rcases k with _ | m
    · simpa [pow_one] using hf
    · have hmul := ih.mul hf
      simp only [pow_succ, Nat.add_sub_cancel] at hmul ⊢
      convert hmul using 1; push_cast; ring

/-- Differentiability is preserved under natural powers. -/
theorem OrderedDifferentiableAt.pow {f : F → F} {a : F}
    (hf : OrderedDifferentiableAt f a) (n : ℕ) : OrderedDifferentiableAt (fun x ↦ f x ^ n) a :=
  (hf.hasOrderedDerivAt.pow n).orderedDifferentiableAt

/-- Power rule for `orderedDeriv`. -/
theorem orderedDeriv_pow {f : F → F} {a : F}
    (hf : OrderedDifferentiableAt f a) (n : ℕ) :
    orderedDeriv (fun x ↦ f x ^ n) a = (n : F) * f a ^ (n - 1) * orderedDeriv f a :=
  (hf.hasOrderedDerivAt.pow n).orderedDeriv

/-- Derivative of the shifted monomial `t ↦ (t - c) ^ k` at `x`. -/
theorem hasOrderedDerivAt_sub_const_pow (c : F) (k : ℕ) (x : F) :
    HasOrderedDerivAt (fun t ↦ (t - c) ^ k) ((k : F) * (x - c) ^ (k - 1)) x := by
  simpa [mul_one] using (hasOrderedDerivAt_sub_const c x).pow k

/-- Shifted monomials `t ↦ (t - c) ^ k` are differentiable everywhere. -/
theorem orderedDifferentiableAt_sub_const_pow (c : F) (k : ℕ) (x : F) :
    OrderedDifferentiableAt (fun t ↦ (t - c) ^ k) x :=
  (hasOrderedDerivAt_sub_const_pow c k x).orderedDifferentiableAt

/-- `orderedDeriv` of the shifted monomial `t ↦ (t - c) ^ k` at `x`. -/
theorem orderedDeriv_sub_const_pow (c : F) (k : ℕ) (x : F) :
    orderedDeriv (fun t ↦ (t - c) ^ k) x = (k : F) * (x - c) ^ (k - 1) :=
  (hasOrderedDerivAt_sub_const_pow c k x).orderedDeriv

/-- Finite-sum rule for `HasOrderedDerivAt`. -/
theorem HasOrderedDerivAt.sum {ι : Type*} {s : Finset ι} {f : ι → F → F} {f' : ι → F} {a : F}
    (h : ∀ i ∈ s, HasOrderedDerivAt (f i) (f' i) a) :
    HasOrderedDerivAt (fun x ↦ ∑ i ∈ s, f i x) (∑ i ∈ s, f' i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasOrderedDerivAt_const (0 : F) a
  | insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j t)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Finite sums of differentiable functions are differentiable. -/
theorem OrderedDifferentiableAt.sum {ι : Type*} {s : Finset ι} {f : ι → F → F} {a : F}
    (h : ∀ i ∈ s, OrderedDifferentiableAt (f i) a) :
    OrderedDifferentiableAt (fun x ↦ ∑ i ∈ s, f i x) a :=
  (HasOrderedDerivAt.sum fun i hi ↦ (h i hi).hasOrderedDerivAt).orderedDifferentiableAt

/-- `orderedDeriv` commutes with finite sums of differentiable functions. -/
theorem orderedDeriv_sum {ι : Type*} {s : Finset ι} {f : ι → F → F} {a : F}
    (h : ∀ i ∈ s, OrderedDifferentiableAt (f i) a) :
    orderedDeriv (fun x ↦ ∑ i ∈ s, f i x) a = ∑ i ∈ s, orderedDeriv (f i) a :=
  (HasOrderedDerivAt.sum fun i hi ↦ (h i hi).hasOrderedDerivAt).orderedDeriv

end FirstDerivOrderedField

/-! ### 3. Iterated derivatives and `n`-fold differentiability -/

section IteratedDefs

variable {F : Type*} [Field F] [TopologicalSpace F]

/-- The `k`-th iterated derivative of `f : F → F`, defined recursively by `f^{(0)} = f` and
`f^{(k+1)} = (f^{(k)})'`. -/
noncomputable def iteratedOrderedDeriv : ℕ → (F → F) → F → F
  | 0, f => f
  | k + 1, f => orderedDeriv (iteratedOrderedDeriv k f)

@[simp, grind =]
theorem iteratedOrderedDeriv_zero (f : F → F) : iteratedOrderedDeriv 0 f = f := by rfl

@[simp, grind =]
theorem iteratedOrderedDeriv_succ (k : ℕ) (f : F → F) :
    iteratedOrderedDeriv (k + 1) f = orderedDeriv (iteratedOrderedDeriv k f) := by rfl

/-- First iterated derivative equals `orderedDeriv`. -/
theorem iteratedOrderedDeriv_one (f : F → F) : iteratedOrderedDeriv 1 f = orderedDeriv f := by rfl

theorem iteratedOrderedDeriv_def (k : ℕ) (f : F → F) :
    iteratedOrderedDeriv k f = orderedDeriv^[k] f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [iteratedOrderedDeriv_succ, ih, Function.iterate_succ_apply']

/-- `(k + 1)`-th iterated derivative of `f` equals `k`-th iterated derivative of `f'`. -/
theorem iteratedOrderedDeriv_succ' (k : ℕ) (f : F → F) :
    iteratedOrderedDeriv (k + 1) f = iteratedOrderedDeriv k (orderedDeriv f) := by
  rw [iteratedOrderedDeriv_def, iteratedOrderedDeriv_def, Function.iterate_succ_apply]

/-- `n`-fold differentiability of `f : F → F` at `a` in the order topology. -/
def OrderedDifferentiableAtN : ℕ → (F → F) → F → Prop
  | 0, _, _ => True
  | 1, f, a => OrderedDifferentiableAt f a
  | m + 2, f, a =>
      (∀ᶠ x in nhds a, OrderedDifferentiableAtN (m + 1) f x) ∧
        OrderedDifferentiableAt (iteratedOrderedDeriv (m + 1) f) a

@[simp]
theorem orderedDifferentiableAtN_zero (f : F → F) (a : F) : OrderedDifferentiableAtN 0 f a :=
  trivial

@[simp, grind =]
theorem orderedDifferentiableAtN_one (f : F → F) (a : F) :
    OrderedDifferentiableAtN 1 f a ↔ OrderedDifferentiableAt f a := Iff.rfl

@[simp, grind =]
theorem orderedDifferentiableAtN_succ_succ (m : ℕ) (f : F → F) (a : F) :
    OrderedDifferentiableAtN (m + 2) f a ↔
      (∀ᶠ x in nhds a, OrderedDifferentiableAtN (m + 1) f x) ∧
        OrderedDifferentiableAt (iteratedOrderedDeriv (m + 1) f) a := Iff.rfl

/-- Single-step downward monotonicity of `OrderedDifferentiableAtN`. -/
theorem OrderedDifferentiableAtN.of_succ {n : ℕ} {f : F → F} {a : F}
    (h : OrderedDifferentiableAtN (n + 1) f a) : OrderedDifferentiableAtN n f a := by
  cases n with
  | zero => exact trivial
  | succ _ => exact h.1.self_of_nhds

/-- Monotonicity of `OrderedDifferentiableAtN` in the differentiation order. -/
theorem OrderedDifferentiableAtN.mono {m n : ℕ} {f : F → F} {a : F}
    (hmn : m ≤ n) (h : OrderedDifferentiableAtN n f a) : OrderedDifferentiableAtN m f a := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact ih h.of_succ

/-- If `f` is `n` times differentiable at `a`, then `f^{(k)}` is differentiable at `a` (`k < n`). -/
theorem OrderedDifferentiableAtN.orderedDifferentiableAt_iterated {k n : ℕ} {f : F → F} {a : F}
    (hkn : k < n) (h : OrderedDifferentiableAtN n f a) :
    OrderedDifferentiableAt (iteratedOrderedDeriv k f) a := by
  have hk1 : OrderedDifferentiableAtN (k + 1) f a := h.mono (Nat.succ_le_of_lt hkn)
  cases k with
  | zero => exact hk1
  | succ _ => exact hk1.2

/-- If `f` is `n` times differentiable at `a` (`1 ≤ n`), `f^{(n-1)}` has derivative `f^{(n)}(a)`. -/
theorem OrderedDifferentiableAtN.hasOrderedDerivAt_pred {n : ℕ} {f : F → F} {a : F}
    (hn : 1 ≤ n) (h : OrderedDifferentiableAtN n f a) :
    HasOrderedDerivAt (iteratedOrderedDeriv (n - 1) f) (iteratedOrderedDeriv n f a) a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using (h.orderedDifferentiableAt_iterated (Nat.lt_succ_self m)).hasOrderedDerivAt

/-- Inductive characterization of `(n + 1)`-fold differentiability via `orderedDeriv f`. -/
theorem orderedDifferentiableAtN_succ_iff_orderedDeriv {n : ℕ} (hn : 1 ≤ n) {f : F → F} {a : F} :
    OrderedDifferentiableAtN (n + 1) f a ↔
      (∀ᶠ x in nhds a, OrderedDifferentiableAt f x) ∧
        OrderedDifferentiableAtN n (orderedDeriv f) a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m generalizing a with
  | zero => simp
  | succ k ih =>
    have h_ev : (∀ᶠ x in nhds a, OrderedDifferentiableAtN (k + 2) f x) ↔
        (∀ᶠ x in nhds a, OrderedDifferentiableAt f x) ∧
          (∀ᶠ x in nhds a, OrderedDifferentiableAtN (k + 1) (orderedDeriv f) x) := by
      rw [Filter.eventually_congr (Filter.Eventually.of_forall fun _ ↦ ih (Nat.succ_pos k)),
        Filter.eventually_and, eventually_eventually_nhds]
    change ((∀ᶠ x in nhds a, OrderedDifferentiableAtN (k + 2) f x) ∧
        OrderedDifferentiableAt (iteratedOrderedDeriv (k + 2) f) a) ↔
      (∀ᶠ x in nhds a, OrderedDifferentiableAt f x) ∧
        ((∀ᶠ x in nhds a, OrderedDifferentiableAtN (k + 1) (orderedDeriv f) x) ∧
          OrderedDifferentiableAt (iteratedOrderedDeriv (k + 1) (orderedDeriv f)) a)
    rw [h_ev, iteratedOrderedDeriv_succ' (k + 1) f, and_assoc]

end IteratedDefs

section IteratedOrderedField

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [TopologicalSpace F] [OrderTopology F]

/-- `iteratedOrderedDeriv` depends only on the germ of `f` at `a`. -/
theorem iteratedOrderedDeriv_congr_of_eventuallyEq {k : ℕ} {f₁ f : F → F} {a : F}
    (heq : f₁ =ᶠ[nhds a] f) : iteratedOrderedDeriv k f₁ a = iteratedOrderedDeriv k f a := by
  induction k generalizing a with
  | zero => exact heq.self_of_nhds
  | succ k ih =>
    rw [iteratedOrderedDeriv_succ, iteratedOrderedDeriv_succ]
    exact orderedDeriv_congr_of_eventuallyEq (heq.eventuallyEq_nhds.mono fun _ hx ↦ ih hx)

/-- `OrderedDifferentiableAtN` is invariant under eventual equality on `nhds a`. -/
theorem OrderedDifferentiableAtN.congr_of_eventuallyEq {n : ℕ} {f₁ f : F → F} {a : F}
    (h : OrderedDifferentiableAtN n f a) (heq : f₁ =ᶠ[nhds a] f) :
    OrderedDifferentiableAtN n f₁ a := by
  induction n generalizing a with
  | zero => exact trivial
  | succ m ih =>
    cases m with
    | zero => exact OrderedDifferentiableAt.congr_of_eventuallyEq h heq
    | succ k =>
      exact ⟨(h.1.and heq.eventuallyEq_nhds).mono fun _ ⟨hx, hx_eq⟩ ↦ ih hx hx_eq,
        OrderedDifferentiableAt.congr_of_eventuallyEq h.2
          (heq.eventuallyEq_nhds.mono fun _ hx ↦ iteratedOrderedDeriv_congr_of_eventuallyEq hx)⟩

theorem orderedDifferentiableAtN_congr_of_eventuallyEq {n : ℕ} {f₁ f : F → F} {a : F}
    (heq : f₁ =ᶠ[nhds a] f) : OrderedDifferentiableAtN n f₁ a ↔ OrderedDifferentiableAtN n f a :=
  ⟨fun h ↦ h.congr_of_eventuallyEq heq.symm, fun h ↦ h.congr_of_eventuallyEq heq⟩

/-- Iterated derivative of a constant function for positive order `1 ≤ k`. -/
theorem iteratedOrderedDeriv_const_of_pos {k : ℕ} (hk : 1 ≤ k) (c : F) :
    iteratedOrderedDeriv k (fun _ ↦ c) = fun _ ↦ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => ext x; simp
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, iteratedOrderedDeriv_succ, ih (Nat.succ_pos m)]
    ext x; simp

@[simp, grind =]
theorem iteratedOrderedDeriv_zero_fun (k : ℕ) :
    iteratedOrderedDeriv k (fun _ : F ↦ (0 : F)) = fun _ ↦ 0 := by
  cases k with
  | zero => rfl
  | succ m => exact iteratedOrderedDeriv_const_of_pos (Nat.succ_pos m) 0

/-- Constant functions are `n` times differentiable at every point for all `n`. -/
theorem orderedDifferentiableAtN_const (n : ℕ) (c a : F) :
    OrderedDifferentiableAtN n (fun _ ↦ c) a := by
  induction n generalizing c a with
  | zero => exact trivial
  | succ m ih =>
    cases m with
    | zero => exact orderedDifferentiableAt_const c a
    | succ k =>
      rw [orderedDifferentiableAtN_succ_iff_orderedDeriv (Nat.succ_pos k)]
      refine ⟨Filter.Eventually.of_forall (orderedDifferentiableAt_const c), ?_⟩
      have h0 : orderedDeriv (fun _ : F ↦ c) = fun _ ↦ 0 := by ext x; simp
      rw [h0]; exact ih 0 a

/-- If `f` has derivative `0` everywhere, all positive-order iterated derivatives vanish. -/
theorem iteratedOrderedDeriv_eq_zero_of_forall_hasOrderedDerivAt_zero {f : F → F}
    (h : ∀ x : F, HasOrderedDerivAt f 0 x) {k : ℕ} (hk : 1 ≤ k) (a : F) :
    iteratedOrderedDeriv k f a = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hdf : orderedDeriv f = fun _ ↦ 0 := funext fun x ↦ (h x).orderedDeriv
  rw [iteratedOrderedDeriv_succ', hdf, iteratedOrderedDeriv_zero_fun]

/-- If `f` has derivative `0` everywhere, `f` is `n` times differentiable everywhere. -/
theorem orderedDifferentiableAtN_of_forall_hasOrderedDerivAt_zero {f : F → F}
    (h : ∀ x : F, HasOrderedDerivAt f 0 x) (n : ℕ) (a : F) : OrderedDifferentiableAtN n f a := by
  cases n with
  | zero => exact trivial
  | succ m =>
    cases m with
    | zero => exact (h a).orderedDifferentiableAt
    | succ k =>
      rw [orderedDifferentiableAtN_succ_iff_orderedDeriv (Nat.succ_pos k)]
      have hdf : orderedDeriv f = fun _ ↦ 0 := funext fun x ↦ (h x).orderedDeriv
      refine ⟨Filter.Eventually.of_forall fun x ↦ (h x).orderedDifferentiableAt, ?_⟩
      rw [hdf]; exact orderedDifferentiableAtN_const (k + 1) 0 a

/-- Negation commutes unconditionally with `iteratedOrderedDeriv`. -/
theorem iteratedOrderedDeriv_neg (k : ℕ) (f : F → F) :
    iteratedOrderedDeriv k (fun x ↦ -f x) = fun x ↦ -iteratedOrderedDeriv k f x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext x; rw [iteratedOrderedDeriv_succ, ih, orderedDeriv_neg, iteratedOrderedDeriv_succ]

/-- Left multiplication by a constant commutes unconditionally with `iteratedOrderedDeriv`. -/
theorem iteratedOrderedDeriv_const_mul (k : ℕ) (c : F) (f : F → F) :
    iteratedOrderedDeriv k (fun x ↦ c * f x) = fun x ↦ c * iteratedOrderedDeriv k f x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext x; rw [iteratedOrderedDeriv_succ, ih, orderedDeriv_const_mul, iteratedOrderedDeriv_succ]

/-- Right multiplication by a constant commutes unconditionally with `iteratedOrderedDeriv`. -/
theorem iteratedOrderedDeriv_mul_const (k : ℕ) (c : F) (f : F → F) :
    iteratedOrderedDeriv k (fun x ↦ f x * c) = fun x ↦ iteratedOrderedDeriv k f x * c := by
  simpa only [mul_comm] using iteratedOrderedDeriv_const_mul k c f

/-- Division by a constant commutes unconditionally with `iteratedOrderedDeriv`. -/
theorem iteratedOrderedDeriv_div_const (k : ℕ) (c : F) (f : F → F) :
    iteratedOrderedDeriv k (fun x ↦ f x / c) = fun x ↦ iteratedOrderedDeriv k f x / c := by
  simpa only [div_eq_mul_inv] using iteratedOrderedDeriv_mul_const k c⁻¹ f

/-- `OrderedDifferentiableAtN` is preserved under negation. -/
theorem OrderedDifferentiableAtN.neg {n : ℕ} {f : F → F} {a : F}
    (hf : OrderedDifferentiableAtN n f a) : OrderedDifferentiableAtN n (fun x ↦ -f x) a := by
  induction n generalizing f a with
  | zero => exact trivial
  | succ m ih =>
    cases m with
    | zero => exact OrderedDifferentiableAt.neg hf
    | succ k =>
      rw [orderedDifferentiableAtN_succ_iff_orderedDeriv (Nat.succ_pos k)] at hf ⊢
      refine ⟨hf.1.mono fun _ hx ↦ hx.neg, ?_⟩
      have hneg : orderedDeriv (fun x ↦ -f x) = fun x ↦ -orderedDeriv f x := by ext x; simp
      rw [hneg]; exact ih hf.2

/-- `OrderedDifferentiableAtN` is preserved under left multiplication by a constant. -/
theorem OrderedDifferentiableAtN.const_mul {n : ℕ} {f : F → F} {a : F} (c : F)
    (hf : OrderedDifferentiableAtN n f a) : OrderedDifferentiableAtN n (fun x ↦ c * f x) a := by
  induction n generalizing f a with
  | zero => exact trivial
  | succ m ih =>
    cases m with
    | zero => exact OrderedDifferentiableAt.const_mul c hf
    | succ k =>
      rw [orderedDifferentiableAtN_succ_iff_orderedDeriv (Nat.succ_pos k)] at hf ⊢
      refine ⟨hf.1.mono fun _ hx ↦ hx.const_mul c, ?_⟩
      have hcm : orderedDeriv (fun x ↦ c * f x) = fun x ↦ c * orderedDeriv f x :=
        funext (orderedDeriv_const_mul c f)
      rw [hcm]; exact ih hf.2

/-- `OrderedDifferentiableAtN` is preserved under right multiplication by a constant. -/
theorem OrderedDifferentiableAtN.mul_const {n : ℕ} {f : F → F} {a : F} (c : F)
    (hf : OrderedDifferentiableAtN n f a) : OrderedDifferentiableAtN n (fun x ↦ f x * c) a := by
  simpa only [mul_comm] using hf.const_mul c

/-- `OrderedDifferentiableAtN` is preserved under division by a constant. -/
theorem OrderedDifferentiableAtN.div_const {n : ℕ} {f : F → F} {a : F} (c : F)
    (hf : OrderedDifferentiableAtN n f a) : OrderedDifferentiableAtN n (fun x ↦ f x / c) a := by
  simpa only [div_eq_mul_inv] using hf.mul_const c⁻¹

/-- `OrderedDifferentiableAtN` is preserved under addition. -/
theorem OrderedDifferentiableAtN.add {n : ℕ} {f g : F → F} {a : F}
    (hf : OrderedDifferentiableAtN n f a) (hg : OrderedDifferentiableAtN n g a) :
    OrderedDifferentiableAtN n (fun x ↦ f x + g x) a := by
  induction n generalizing f g a with
  | zero => exact trivial
  | succ m ih =>
    cases m with
    | zero => exact OrderedDifferentiableAt.add hf hg
    | succ k =>
      rw [orderedDifferentiableAtN_succ_iff_orderedDeriv (Nat.succ_pos k)] at hf hg ⊢
      refine ⟨(hf.1.and hg.1).mono fun _ ⟨hxf, hxg⟩ ↦ hxf.add hxg, ?_⟩
      have heq : orderedDeriv (fun x ↦ f x + g x) =ᶠ[nhds a]
          fun x ↦ orderedDeriv f x + orderedDeriv g x :=
        (hf.1.and hg.1).mono fun _ ⟨hxf, hxg⟩ ↦ orderedDeriv_add hxf hxg
      exact OrderedDifferentiableAtN.congr_of_eventuallyEq (ih hf.2 hg.2) heq

/-- `OrderedDifferentiableAtN` is preserved under subtraction. -/
theorem OrderedDifferentiableAtN.sub {n : ℕ} {f g : F → F} {a : F}
    (hf : OrderedDifferentiableAtN n f a) (hg : OrderedDifferentiableAtN n g a) :
    OrderedDifferentiableAtN n (fun x ↦ f x - g x) a := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- `OrderedDifferentiableAtN` is preserved under finite sums. -/
theorem OrderedDifferentiableAtN.sum {ι : Type*} {s : Finset ι} {n : ℕ} {f : ι → F → F} {a : F}
    (h : ∀ i ∈ s, OrderedDifferentiableAtN n (f i) a) :
    OrderedDifferentiableAtN n (fun x ↦ ∑ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using orderedDifferentiableAtN_const n (0 : F) a
  | insert j t hj ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert j t, f i x) = fun x ↦ f j x + ∑ i ∈ t, f i x :=
      funext fun _ ↦ Finset.sum_insert hj
    rw [hfun]
    exact (h j (Finset.mem_insert_self j t)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Linearity of `iteratedOrderedDeriv` under addition for `k ≤ n`. -/
theorem iteratedOrderedDeriv_add {k n : ℕ} {f g : F → F} {a : F}
    (hkn : k ≤ n) (hf : OrderedDifferentiableAtN n f a) (hg : OrderedDifferentiableAtN n g a) :
    iteratedOrderedDeriv k (fun x ↦ f x + g x) a =
      iteratedOrderedDeriv k f a + iteratedOrderedDeriv k g a := by
  have hf' : OrderedDifferentiableAtN k f a := hf.mono hkn
  have hg' : OrderedDifferentiableAtN k g a := hg.mono hkn
  clear hkn hf hg
  induction k generalizing f g a with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => simpa [iteratedOrderedDeriv_one] using orderedDeriv_add hf' hg'
    | succ j =>
      rw [orderedDifferentiableAtN_succ_iff_orderedDeriv (Nat.succ_pos j)] at hf' hg'
      have heq : orderedDeriv (fun x ↦ f x + g x) =ᶠ[nhds a]
          fun x ↦ orderedDeriv f x + orderedDeriv g x :=
        (hf'.1.and hg'.1).mono fun _ ⟨hxf, hxg⟩ ↦ orderedDeriv_add hxf hxg
      rw [iteratedOrderedDeriv_succ', iteratedOrderedDeriv_congr_of_eventuallyEq heq,
        ih hf'.2 hg'.2, ← iteratedOrderedDeriv_succ', ← iteratedOrderedDeriv_succ']

/-- Linearity of `iteratedOrderedDeriv` under subtraction for `k ≤ n`. -/
theorem iteratedOrderedDeriv_sub {k n : ℕ} {f g : F → F} {a : F}
    (hkn : k ≤ n) (hf : OrderedDifferentiableAtN n f a) (hg : OrderedDifferentiableAtN n g a) :
    iteratedOrderedDeriv k (fun x ↦ f x - g x) a =
      iteratedOrderedDeriv k f a - iteratedOrderedDeriv k g a := by
  have hadd := iteratedOrderedDeriv_add hkn hf hg.neg
  have hneg := congr_fun (iteratedOrderedDeriv_neg k g) a
  simpa only [sub_eq_add_neg, hneg] using hadd

/-- Linearity of `iteratedOrderedDeriv` across finite sums of `n`-times differentiable functions. -/
theorem iteratedOrderedDeriv_sum {ι : Type*} {s : Finset ι} {k n : ℕ} {f : ι → F → F} {a : F}
    (hkn : k ≤ n) (h : ∀ i ∈ s, OrderedDifferentiableAtN n (f i) a) :
    iteratedOrderedDeriv k (fun x ↦ ∑ i ∈ s, f i x) a =
      ∑ i ∈ s, iteratedOrderedDeriv k (f i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert j t, f i x) = fun x ↦ f j x + ∑ i ∈ t, f i x :=
      funext fun _ ↦ Finset.sum_insert hj
    rw [hfun, Finset.sum_insert hj,
      iteratedOrderedDeriv_add hkn (h j (Finset.mem_insert_self j t))
        (OrderedDifferentiableAtN.sum fun i hi ↦ h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)]

/-- Closed-form `j`-th iterated derivative of `x ↦ (x - c) ^ k`. -/
theorem iteratedOrderedDeriv_sub_const_pow (j k : ℕ) (c : F) :
    iteratedOrderedDeriv j (fun x ↦ (x - c) ^ k) =
      fun x ↦ (k.descFactorial j : F) * (x - c) ^ (k - j) := by
  induction j with
  | zero => ext x; simp
  | succ j ih =>
    ext x
    rw [iteratedOrderedDeriv_succ, ih, orderedDeriv_const_mul, orderedDeriv_sub_const_pow]
    rcases le_or_gt k j with hkj | hjk
    · simp [Nat.sub_eq_zero_of_le hkj]
    · rw [Nat.sub_sub k j 1, Nat.descFactorial_succ, Nat.cast_mul]; ring

/-- Evaluation at `a` of the `j`-th iterated derivative of `x ↦ (x - a) ^ k`. -/
theorem iteratedOrderedDeriv_sub_const_pow_self (j k : ℕ) (a : F) :
    iteratedOrderedDeriv j (fun x ↦ (x - a) ^ k) a =
      if j = k then (k.factorial : F) else 0 := by
  rw [iteratedOrderedDeriv_sub_const_pow]
  split_ifs with hjk
  · subst hjk; simp [Nat.descFactorial_self]
  · rcases lt_or_gt_of_ne hjk with hlt | hgt
    · simp [sub_self, zero_pow (Nat.sub_ne_zero_of_lt hlt)]
    · simp [Nat.descFactorial_of_lt hgt]

/-- Every shifted monomial `x ↦ (x - c) ^ k` is `n` times differentiable everywhere. -/
theorem orderedDifferentiableAtN_sub_const_pow (n k : ℕ) (c a : F) :
    OrderedDifferentiableAtN n (fun x ↦ (x - c) ^ k) a := by
  induction n generalizing k a with
  | zero => exact trivial
  | succ m ih =>
    cases m with
    | zero => exact orderedDifferentiableAt_sub_const_pow c k a
    | succ j =>
      rw [orderedDifferentiableAtN_succ_iff_orderedDeriv (Nat.succ_pos j)]
      refine ⟨Filter.Eventually.of_forall (orderedDifferentiableAt_sub_const_pow c k), ?_⟩
      have hd : orderedDeriv (fun x ↦ (x - c) ^ k) = fun x ↦ (k : F) * (x - c) ^ (k - 1) :=
        funext (orderedDeriv_sub_const_pow c k)
      rw [hd]; exact (ih (k - 1) a).const_mul (k : F)

end IteratedOrderedField

/-! ### 4. Order-ring isomorphism transfer and bridge to `ℝ` -/

section OrderRingIsoAlg

variable {F K : Type*}
  [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem map_abs_orderRingIso (φ : F ≃+*o K) (x : F) : φ |x| = |φ x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (by simpa using (map_le_map_iff φ).mpr hx)]
  · rw [abs_of_nonpos hx, abs_of_nonpos (by simpa using (map_le_map_iff φ).mpr hx), map_neg]

end OrderRingIsoAlg

/-- Continuity on `Set.Icc` is preserved under conjugation by an order-ring isomorphism. -/
theorem continuousOn_Icc_orderRingIso_iff {F K : Type*}
    [Semiring F] [LinearOrder F] [TopologicalSpace F] [OrderTopology F]
    [Semiring K] [LinearOrder K] [TopologicalSpace K] [OrderTopology K]
    (φ : F ≃+*o K) {f : F → F} {a b : F} :
    ContinuousOn (fun y ↦ φ (f (φ.symm y))) (Set.Icc (φ a) (φ b)) ↔
      ContinuousOn f (Set.Icc a b) := by
  let hφ : F ≃ₜ K := φ.toOrderIso.toHomeomorph
  have himg : Set.Icc (φ a) (φ b) = hφ '' Set.Icc a b := (φ.toOrderIso.image_Icc a b).symm
  refine ⟨fun hg ↦ ?_, fun hf ↦ hφ.continuous.comp_continuousOn
    (hf.comp hφ.symm.continuous.continuousOn fun _ hy ↦
      ⟨φ.toOrderIso.le_symm_apply.mpr hy.1, φ.toOrderIso.symm_apply_le.mpr hy.2⟩)⟩
  refine (hφ.symm.continuous.comp_continuousOn
    (hg.comp hφ.continuous.continuousOn (by rw [himg]; exact Set.mapsTo_image hφ _))).congr ?_
  intro x _; change f x = φ.symm (φ (f (φ.symm (φ x)))); simp

section OrderRingIsoBridge

variable {F K : Type*}
  [Field F] [LinearOrder F] [IsStrictOrderedRing F] [TopologicalSpace F] [OrderTopology F]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K]

/-- An order-ring isomorphism `φ : F ≃+*o K` conjugates punctured limits in the order topology. -/
theorem tendsto_nhdsWithin_neq_orderRingIso_iff (φ : F ≃+*o K) {f : F → F} {a L : F} :
    Filter.Tendsto (fun y ↦ φ (f (φ.symm y))) (nhdsWithin (φ a) {φ a}ᶜ) (nhds (φ L)) ↔
      Filter.Tendsto f (nhdsWithin a {a}ᶜ) (nhds L) := by
  rw [tendsto_nhdsWithin_neq_iff_eps_delta, tendsto_nhdsWithin_neq_iff_eps_delta]
  constructor
  · intro H ε hε
    obtain ⟨δK, hδK, hδ⟩ := H (φ ε) (by simpa using (map_lt_map_iff φ).mpr hε)
    refine ⟨φ.symm δK, by simpa using (map_lt_map_iff φ.symm).mpr hδK, fun x hx0 hxd ↦ ?_⟩
    have hy0 : 0 < |φ x - φ a| := by
      rw [← map_sub, ← map_abs_orderRingIso]; simpa using (map_lt_map_iff φ).mpr hx0
    have hyd : |φ x - φ a| < δK := by
      rw [← map_sub, ← map_abs_orderRingIso]; exact φ.lt_symm_apply.mp hxd
    have hout := hδ (φ x) hy0 hyd
    rw [φ.symm_apply_apply, ← map_sub, ← map_abs_orderRingIso] at hout
    exact (map_lt_map_iff φ).mp hout
  · intro H εK hεK
    obtain ⟨δ, hδ, hδx⟩ := H (φ.symm εK) (by simpa using (map_lt_map_iff φ.symm).mpr hεK)
    refine ⟨φ δ, by simpa using (map_lt_map_iff φ).mpr hδ, fun y hy0 hyd ↦ ?_⟩
    have h1 : φ |φ.symm y - a| = |y - φ a| := by
      rw [map_abs_orderRingIso, map_sub, φ.apply_symm_apply]
    have hx0 : 0 < |φ.symm y - a| := by
      rw [← h1, ← map_zero φ] at hy0; exact (map_lt_map_iff φ).mp hy0
    have hxd : |φ.symm y - a| < δ := by rw [← h1] at hyd; exact (map_lt_map_iff φ).mp hyd
    have hout := hδx (φ.symm y) hx0 hxd
    rw [← map_sub, ← map_abs_orderRingIso]; exact φ.lt_symm_apply.mp hout

/-- Continuity at a point is preserved under conjugation by an order-ring isomorphism. -/
theorem continuousAt_orderRingIso_iff (φ : F ≃+*o K) {f : F → F} {a : F} :
    ContinuousAt (fun y ↦ φ (f (φ.symm y))) (φ a) ↔ ContinuousAt f a := by
  rw [continuousAt_iff_tendsto_nhdsWithin_neq, continuousAt_iff_tendsto_nhdsWithin_neq,
    φ.symm_apply_apply, tendsto_nhdsWithin_neq_orderRingIso_iff]

/-- An order-ring isomorphism `φ : F ≃+*o K` conjugates `HasOrderedDerivAt`. -/
theorem hasOrderedDerivAt_orderRingIso_iff (φ : F ≃+*o K) {f : F → F} {f' a : F} :
    HasOrderedDerivAt (fun y ↦ φ (f (φ.symm y))) (φ f') (φ a) ↔ HasOrderedDerivAt f f' a := by
  rw [hasOrderedDerivAt_iff, hasOrderedDerivAt_iff, ← tendsto_nhdsWithin_neq_orderRingIso_iff φ]
  refine Filter.tendsto_congr' ?_
  filter_upwards [self_mem_nhdsWithin] with _ _; simp [map_div₀, map_sub]

/-- An order-ring isomorphism `φ : F ≃+*o K` conjugates `OrderedDifferentiableAt` at `b : K`. -/
theorem orderedDifferentiableAt_orderRingIso_iff (φ : F ≃+*o K) {f : F → F} {b : K} :
    OrderedDifferentiableAt (fun y ↦ φ (f (φ.symm y))) b ↔
      OrderedDifferentiableAt f (φ.symm b) :=
  ⟨fun ⟨g', hg'⟩ ↦ ⟨φ.symm g', by
      rwa [← hasOrderedDerivAt_orderRingIso_iff φ, φ.apply_symm_apply, φ.apply_symm_apply]⟩,
    fun ⟨f', hf'⟩ ↦
      ⟨φ f', by simpa [φ.apply_symm_apply] using (hasOrderedDerivAt_orderRingIso_iff φ).mpr hf'⟩⟩

/-- An order-ring isomorphism `φ : F ≃+*o K` conjugates `orderedDeriv`. -/
theorem orderedDeriv_orderRingIso (φ : F ≃+*o K) (f : F → F) (b : K) :
    orderedDeriv (fun y ↦ φ (f (φ.symm y))) b = φ (orderedDeriv f (φ.symm b)) := by
  by_cases hf : OrderedDifferentiableAt f (φ.symm b)
  · have h := (hasOrderedDerivAt_orderRingIso_iff φ).mpr hf.hasOrderedDerivAt
    rw [φ.apply_symm_apply] at h; exact h.orderedDeriv
  · have hg : ¬OrderedDifferentiableAt (fun y ↦ φ (f (φ.symm y))) b := by
      rwa [orderedDifferentiableAt_orderRingIso_iff]
    rw [orderedDeriv_eq_zero_of_not_orderedDifferentiableAt hg,
      orderedDeriv_eq_zero_of_not_orderedDifferentiableAt hf, map_zero]

/-- An order-ring isomorphism `φ : F ≃+*o K` conjugates `iteratedOrderedDeriv` for all `k : ℕ`. -/
theorem iteratedOrderedDeriv_orderRingIso (φ : F ≃+*o K) (k : ℕ) (f : F → F) :
    iteratedOrderedDeriv k (fun y ↦ φ (f (φ.symm y))) =
      fun y ↦ φ (iteratedOrderedDeriv k f (φ.symm y)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext y; rw [iteratedOrderedDeriv_succ, ih, orderedDeriv_orderRingIso, iteratedOrderedDeriv_succ]

/-- An order-ring isomorphism `φ : F ≃+*o K` conjugates `OrderedDifferentiableAtN`. -/
theorem orderedDifferentiableAtN_orderRingIso_iff (φ : F ≃+*o K) {n : ℕ} {f : F → F} {b : K} :
    OrderedDifferentiableAtN n (fun y ↦ φ (f (φ.symm y))) b ↔
      OrderedDifferentiableAtN n f (φ.symm b) := by
  induction n generalizing b with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => exact orderedDifferentiableAt_orderRingIso_iff φ
    | succ k =>
      simp only [orderedDifferentiableAtN_succ_succ, iteratedOrderedDeriv_orderRingIso,
        orderedDifferentiableAt_orderRingIso_iff]
      refine and_congr_left' ?_
      rw [eventually_nhds_iff_eps_delta, eventually_nhds_iff_eps_delta]
      constructor
      · rintro ⟨δK, hδK, h⟩
        refine ⟨φ.symm δK, by simpa using (map_lt_map_iff φ.symm).mpr hδK, fun x hx ↦ ?_⟩
        have hy : |φ x - b| < δK := by
          have h1 : φ |x - φ.symm b| = |φ x - b| := by
            rw [map_abs_orderRingIso, map_sub, φ.apply_symm_apply]
          rw [← h1]; exact φ.lt_symm_apply.mp hx
        simpa [ih, φ.symm_apply_apply] using h (φ x) hy
      · rintro ⟨δ, hδ, h⟩
        refine ⟨φ δ, by simpa using (map_lt_map_iff φ).mpr hδ, fun y hy ↦ ?_⟩
        have hx : |φ.symm y - φ.symm b| < δ := by
          have h1 : φ |φ.symm y - φ.symm b| = |y - b| := by
            rw [map_abs_orderRingIso, map_sub, φ.apply_symm_apply, φ.apply_symm_apply]
          rw [← h1] at hy; exact (map_lt_map_iff φ).mp hy
        exact (ih (b := y)).mpr (h (φ.symm y) hx)

end OrderRingIsoBridge

section RealBridge

/-- On `ℝ`, `HasOrderedDerivAt` coincides with Mathlib's `HasDerivAt`. -/
theorem hasOrderedDerivAt_real_iff {f : ℝ → ℝ} {f' a : ℝ} :
    HasOrderedDerivAt f f' a ↔ HasDerivAt f f' a := by
  rw [hasOrderedDerivAt_iff, hasDerivAt_iff_tendsto_slope]
  exact Filter.tendsto_congr fun x ↦ (slope_def_field f a x).symm

/-- On `ℝ`, `OrderedDifferentiableAt` coincides with `DifferentiableAt ℝ`. -/
theorem orderedDifferentiableAt_real_iff {f : ℝ → ℝ} {a : ℝ} :
    OrderedDifferentiableAt f a ↔ DifferentiableAt ℝ f a :=
  ⟨fun ⟨_, hf'⟩ ↦ (hasOrderedDerivAt_real_iff.mp hf').differentiableAt,
    fun hf ↦ ⟨deriv f a, hasOrderedDerivAt_real_iff.mpr hf.hasDerivAt⟩⟩

/-- On `ℝ`, `orderedDeriv` coincides pointwise with Mathlib's `deriv`. -/
theorem orderedDeriv_real_eq (f : ℝ → ℝ) (a : ℝ) : orderedDeriv f a = deriv f a := by
  by_cases hf : DifferentiableAt ℝ f a
  · exact (hasOrderedDerivAt_real_iff.mpr hf.hasDerivAt).orderedDeriv
  · have hf' : ¬OrderedDifferentiableAt f a := by rwa [orderedDifferentiableAt_real_iff]
    rw [orderedDeriv_eq_zero_of_not_orderedDifferentiableAt hf',
      deriv_zero_of_not_differentiableAt hf]

/-- On `ℝ`, `iteratedOrderedDeriv k f` coincides with Mathlib's `iteratedDeriv k f`. -/
theorem iteratedOrderedDeriv_real_eq (k : ℕ) (f : ℝ → ℝ) :
    iteratedOrderedDeriv k f = iteratedDeriv k f := by
  induction k with
  | zero => rw [iteratedOrderedDeriv_zero, iteratedDeriv_zero]
  | succ k ih => ext x; rw [iteratedOrderedDeriv_succ, ih, orderedDeriv_real_eq, iteratedDeriv_succ]

end RealBridge

/-! ### 5. Named completeness, cofinality, and calculus properties of ordered fields -/

/-- The Least Upper Bound Property (Dedekind completeness). -/
def LeastUpperBoundProperty (F : Type*) [LinearOrder F] : Prop :=
  ∀ s : Set F, s.Nonempty → BddAbove s → ∃ x : F, IsLUB s x

theorem leastUpperBoundProperty_def (F : Type*) [LinearOrder F] :
    LeastUpperBoundProperty F =
      (∀ s : Set F, s.Nonempty → BddAbove s → ∃ x : F, IsLUB s x) := by rfl

theorem leastUpperBoundProperty_iff (F : Type*) [LinearOrder F] :
    LeastUpperBoundProperty F ↔
      ∀ s : Set F, s.Nonempty → BddAbove s → ∃ x : F, IsLUB s x := Iff.rfl

/-- The real numbers `ℝ` satisfy `LeastUpperBoundProperty`. -/
theorem leastUpperBoundProperty_real : LeastUpperBoundProperty ℝ :=
  fun s hs hb ↦ ⟨sSup s, isLUB_csSup hs hb⟩

/-- Every ordered field satisfying `LeastUpperBoundProperty` is order-ring isomorphic to `ℝ`. -/
theorem leastUpperBoundProperty_nonempty_orderRingIso_real
    {F : Type*} [Field F] [iLO : LinearOrder F] [IsStrictOrderedRing F]
    (h : LeastUpperBoundProperty F) : Nonempty (F ≃+*o ℝ) := by
  classical
  have hLUB : ∀ s : Set F, s.Nonempty → BddAbove s → ∃ x : F, IsLUB s x := h
  let sSupFn : Set F → F :=
    fun s ↦ if hs : s.Nonempty ∧ BddAbove s then Classical.choose (hLUB s hs.1 hs.2) else 0
  let sInfFn : Set F → F :=
    fun s ↦ if hs : s.Nonempty ∧ BddBelow s then
        Classical.choose (hLUB (lowerBounds s) hs.2 hs.1.bddAbove_lowerBounds) else 0
  let cclo : ConditionallyCompleteLinearOrder F :=
    { __ := iLO
      __ := LinearOrder.toLattice
      sSup := sSupFn
      sInf := sInfFn
      isLUB_csSup := fun s hne hbdd ↦ by
        change IsLUB s (sSupFn s); dsimp only [sSupFn]; rw [dite_eq_left ⟨hne, hbdd⟩]
        exact Classical.choose_spec (hLUB s hne hbdd)
      isGLB_csInf := fun s hne hbdd ↦ by
        change IsGLB s (sInfFn s); dsimp only [sInfFn]; rw [dite_eq_left ⟨hne, hbdd⟩]
        exact isLUB_lowerBounds.mp
          (Classical.choose_spec (hLUB (lowerBounds s) hbdd hne.bddAbove_lowerBounds))
      csSup_of_not_bddAbove := fun s hnb ↦ by
        dsimp only [sSupFn]
        rw [dite_eq_right (fun hs ↦ hnb hs.2), dite_eq_right (fun hs ↦ Set.not_nonempty_empty hs.1)]
      csInf_of_not_bddBelow := fun s hnb ↦ by
        dsimp only [sInfFn]
        rw [dite_eq_right (fun hs ↦ hnb hs.2),
          dite_eq_right (fun hs ↦ Set.not_nonempty_empty hs.1)] }
  exact ⟨@ConditionallyCompleteLinearOrderedField.inducedOrderRingIso F ℝ _ cclo _ _ _ _⟩

/-- An order-ring isomorphism transports `LeastUpperBoundProperty`. -/
theorem LeastUpperBoundProperty.of_orderRingIso {F K : Type*} [Semiring F] [LinearOrder F]
    [Semiring K] [LinearOrder K] (φ : F ≃+*o K) (hK : LeastUpperBoundProperty K) :
    LeastUpperBoundProperty F := by
  intro s hne hbdd
  obtain ⟨y, hy⟩ := hK (φ.toOrderIso '' s) (hne.image _) (φ.toOrderIso.monotone.map_bddAbove hbdd)
  exact ⟨φ.symm y, φ.toOrderIso.isLUB_image.mp (by simpa [φ.apply_symm_apply] using hy)⟩

/-- `LeastUpperBoundProperty F` holds if and only if `F` is order-ring isomorphic to `ℝ`. -/
theorem leastUpperBoundProperty_iff_nonempty_orderRingIso_real
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    LeastUpperBoundProperty F ↔ Nonempty (F ≃+*o ℝ) :=
  ⟨leastUpperBoundProperty_nonempty_orderRingIso_real,
    fun ⟨φ⟩ ↦ LeastUpperBoundProperty.of_orderRingIso φ leastUpperBoundProperty_real⟩

/-- The Archimedean Property: for every `x : F` there is an `n ≥ 1` with `x < (n : F)`. -/
def ArchimedeanProperty (F : Type*) [Field F] [LinearOrder F] : Prop :=
  ∀ x : F, ∃ n : ℕ, 1 ≤ n ∧ x < (n : F)

theorem archimedeanProperty_def (F : Type*) [Field F] [LinearOrder F] :
    ArchimedeanProperty F = (∀ x : F, ∃ n : ℕ, 1 ≤ n ∧ x < (n : F)) := by rfl

/-- `ArchimedeanProperty F` is equivalent to Mathlib's `Archimedean F` on any ordered field. -/
theorem archimedeanProperty_iff_archimedean
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    ArchimedeanProperty F ↔ Archimedean F := by
  rw [archimedeanProperty_def, archimedean_iff_nat_lt]
  exact ⟨fun h x ↦ let ⟨n, _, hxn⟩ := h x; ⟨n, hxn⟩, fun h x ↦
    let ⟨n, hxn⟩ := h x
    ⟨max n 1, le_max_right n 1, hxn.trans_le (by exact_mod_cast le_max_left n 1)⟩⟩

/-- Countable Cofinality: there exists a sequence `(lam_n)_{n ≥ 1}` cofinal in `F`. -/
def CountableCofinality (F : Type*) [LinearOrder F] : Prop :=
  ∃ lam : ℕ → F, ∀ x : F, ∃ n : ℕ, 1 ≤ n ∧ x < lam n

theorem countableCofinality_def (F : Type*) [LinearOrder F] :
    CountableCofinality F = (∃ lam : ℕ → F, ∀ x : F, ∃ n : ℕ, 1 ≤ n ∧ x < lam n) := by rfl

/-- `CountableCofinality F` is equivalent to the existence of a sequence not bounded above. -/
theorem countableCofinality_iff_exists_not_bddAbove {F : Type*} [LinearOrder F] :
    CountableCofinality F ↔ ∃ lam : ℕ → F, ¬BddAbove (Set.range lam) := by
  rw [countableCofinality_def]
  refine ⟨fun ⟨lam, hlam⟩ ↦
    ⟨lam, fun ⟨x, hx⟩ ↦ let ⟨n, _, hxn⟩ := hlam x; lt_irrefl x (hxn.trans_le (hx ⟨n, rfl⟩))⟩, ?_⟩
  rintro ⟨μ, hμ⟩; refine ⟨fun n ↦ μ (n - 1), fun x ↦ ?_⟩
  have hx : x ∉ upperBounds (Set.range μ) := fun hx ↦ hμ ⟨x, hx⟩
  rw [mem_upperBounds] at hx; push Not at hx
  obtain ⟨_, ⟨k, rfl⟩, hxk⟩ := hx; exact ⟨k + 1, Nat.succ_pos k, hxk⟩

/-- `CountableCofinality F` is equivalent to a sequence unbounded in absolute value. -/
theorem countableCofinality_iff_exists_lt_abs {F : Type*} [AddGroup F] [LinearOrder F] :
    CountableCofinality F ↔ ∃ lam : ℕ → F, ∀ x : F, ∃ n : ℕ, x < |lam n| := by
  rw [countableCofinality_def]
  exact ⟨fun ⟨lam, hlam⟩ ↦
      ⟨lam, fun x ↦ let ⟨n, _, hxn⟩ := hlam x; ⟨n, hxn.trans_le (le_abs_self (lam n))⟩⟩,
    fun ⟨μ, hμ⟩ ↦ ⟨fun n ↦ |μ (n - 1)|, fun x ↦ let ⟨k, hxk⟩ := hμ x; ⟨k + 1, Nat.succ_pos k, hxk⟩⟩⟩

/-- The Mean Value Property over a linearly ordered topological field `F`. -/
def MeanValueProperty (F : Type*) [Field F] [LinearOrder F] [TopologicalSpace F] : Prop :=
  ∀ (f : F → F) (a b : F), a < b → (∀ x ∈ Set.Ioo a b, OrderedDifferentiableAt f x) →
    ContinuousOn f (Set.Icc a b) → ∃ c ∈ Set.Ioo a b, f b - f a = orderedDeriv f c * (b - a)

theorem meanValueProperty_def (F : Type*) [Field F] [LinearOrder F] [TopologicalSpace F] :
    MeanValueProperty F =
      (∀ (f : F → F) (a b : F), a < b → (∀ x ∈ Set.Ioo a b, OrderedDifferentiableAt f x) →
        ContinuousOn f (Set.Icc a b) →
        ∃ c ∈ Set.Ioo a b, f b - f a = orderedDeriv f c * (b - a)) := by rfl

/-- Taylor's Theorem with Lagrange Remainder as a property of `F`. -/
def TaylorLagrangeProperty (F : Type*) [Field F] [LinearOrder F] [TopologicalSpace F] : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (f : F → F) (a b : F), a < b →
    (∀ x ∈ Set.Ioo a b, OrderedDifferentiableAtN n f x) →
    (∀ x ∈ Set.Icc a b, OrderedDifferentiableAtN (n - 1) f x) →
    ContinuousOn (iteratedOrderedDeriv (n - 1) f) (Set.Icc a b) →
    ∃ c ∈ Set.Ioo a b,
      f b - ∑ k ∈ Finset.range n,
          (iteratedOrderedDeriv k f a / (k.factorial : F)) * (b - a) ^ k =
        (iteratedOrderedDeriv n f c / (n.factorial : F)) * (b - a) ^ n

theorem taylorLagrangeProperty_def (F : Type*) [Field F] [LinearOrder F] [TopologicalSpace F] :
    TaylorLagrangeProperty F =
      (∀ (n : ℕ), 1 ≤ n → ∀ (f : F → F) (a b : F), a < b →
        (∀ x ∈ Set.Ioo a b, OrderedDifferentiableAtN n f x) →
        (∀ x ∈ Set.Icc a b, OrderedDifferentiableAtN (n - 1) f x) →
        ContinuousOn (iteratedOrderedDeriv (n - 1) f) (Set.Icc a b) →
        ∃ c ∈ Set.Ioo a b,
          f b - ∑ k ∈ Finset.range n,
              (iteratedOrderedDeriv k f a / (k.factorial : F)) * (b - a) ^ k =
            (iteratedOrderedDeriv n f c / (n.factorial : F)) * (b - a) ^ n) := by rfl

/-- Taylor's Theorem with Peano Remainder as a property of `F`. -/
def TaylorPeanoProperty (F : Type*) [Field F] [TopologicalSpace F] : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (f : F → F) (a : F), OrderedDifferentiableAtN n f a →
    Filter.Tendsto
      (fun x ↦ (1 / (x - a) ^ n) *
        (f x - ∑ k ∈ Finset.range (n + 1),
          (iteratedOrderedDeriv k f a / (k.factorial : F)) * (x - a) ^ k))
      (nhdsWithin a {a}ᶜ) (nhds 0)

theorem taylorPeanoProperty_def (F : Type*) [Field F] [TopologicalSpace F] :
    TaylorPeanoProperty F =
      (∀ (n : ℕ), 1 ≤ n → ∀ (f : F → F) (a : F), OrderedDifferentiableAtN n f a →
        Filter.Tendsto
          (fun x ↦ (1 / (x - a) ^ n) *
            (f x - ∑ k ∈ Finset.range (n + 1),
              (iteratedOrderedDeriv k f a / (k.factorial : F)) * (x - a) ^ k))
          (nhdsWithin a {a}ᶜ) (nhds 0)) := by rfl

/-- Standard `0 / 0` L'Hôpital's Rule on a punctured neighborhood in `F`. -/
def LHopitalRule (F : Type*) [Field F] [TopologicalSpace F] : Prop :=
  ∀ (f g : F → F) (a L : F),
    Filter.Tendsto f (nhdsWithin a {a}ᶜ) (nhds 0) →
    Filter.Tendsto g (nhdsWithin a {a}ᶜ) (nhds 0) →
    (∀ᶠ x in nhdsWithin a {a}ᶜ,
      OrderedDifferentiableAt f x ∧ OrderedDifferentiableAt g x ∧ orderedDeriv g x ≠ 0) →
    Filter.Tendsto (fun x ↦ orderedDeriv f x / orderedDeriv g x) (nhdsWithin a {a}ᶜ) (nhds L) →
    Filter.Tendsto (fun x ↦ f x / g x) (nhdsWithin a {a}ᶜ) (nhds L)

theorem lHopitalRule_def (F : Type*) [Field F] [TopologicalSpace F] :
    LHopitalRule F =
      (∀ (f g : F → F) (a L : F),
        Filter.Tendsto f (nhdsWithin a {a}ᶜ) (nhds 0) →
        Filter.Tendsto g (nhdsWithin a {a}ᶜ) (nhds 0) →
        (∀ᶠ x in nhdsWithin a {a}ᶜ,
          OrderedDifferentiableAt f x ∧ OrderedDifferentiableAt g x ∧ orderedDeriv g x ≠ 0) →
        Filter.Tendsto (fun x ↦ orderedDeriv f x / orderedDeriv g x)
          (nhdsWithin a {a}ᶜ) (nhds L) →
        Filter.Tendsto (fun x ↦ f x / g x) (nhdsWithin a {a}ᶜ) (nhds L)) := by rfl

/-- In every ordered field `F`, punctured-limit `LHopitalRule` is equivalent to the formulation
assuming `ContinuousAt f a`, `ContinuousAt g a`, and `f a = g a = 0`. -/
theorem lHopitalRule_iff_continuousAt
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [TopologicalSpace F] [OrderTopology F] :
    LHopitalRule F ↔
      ∀ (f g : F → F) (a L : F),
        ContinuousAt f a → ContinuousAt g a → f a = 0 → g a = 0 →
        (∀ᶠ x in nhdsWithin a {a}ᶜ,
          OrderedDifferentiableAt f x ∧ OrderedDifferentiableAt g x ∧ orderedDeriv g x ≠ 0) →
        Filter.Tendsto (fun x ↦ orderedDeriv f x / orderedDeriv g x)
          (nhdsWithin a {a}ᶜ) (nhds L) →
        Filter.Tendsto (fun x ↦ f x / g x) (nhdsWithin a {a}ᶜ) (nhds L) := by
  rw [lHopitalRule_def]
  constructor
  · intro hLH f g a L hcf hcg hfa hga hdiff hlim
    exact hLH f g a L (hfa ▸ continuousAt_iff_tendsto_nhdsWithin_neq.mp hcf)
      (hga ▸ continuousAt_iff_tendsto_nhdsWithin_neq.mp hcg) hdiff hlim
  · intro hLH f g a L hf0 hg0 hdiff hlim
    let f₀ : F → F := Function.update f a 0
    let g₀ : F → F := Function.update g a 0
    have hf₀a : f₀ a = 0 := Function.update_self a 0 f
    have hg₀a : g₀ a = 0 := Function.update_self a 0 g
    have hf₀_eq : f₀ =ᶠ[nhdsWithin a {a}ᶜ] f := by
      filter_upwards [self_mem_nhdsWithin] with x hx using Function.update_of_ne hx 0 f
    have hg₀_eq : g₀ =ᶠ[nhdsWithin a {a}ᶜ] g := by
      filter_upwards [self_mem_nhdsWithin] with x hx using Function.update_of_ne hx 0 g
    have hcf₀ : ContinuousAt f₀ a := by
      rw [continuousAt_iff_tendsto_nhdsWithin_neq, hf₀a]; exact hf0.congr' hf₀_eq.symm
    have hcg₀ : ContinuousAt g₀ a := by
      rw [continuousAt_iff_tendsto_nhdsWithin_neq, hg₀a]; exact hg0.congr' hg₀_eq.symm
    have hdiff₀ : ∀ᶠ x in nhdsWithin a {a}ᶜ,
        OrderedDifferentiableAt f₀ x ∧ OrderedDifferentiableAt g₀ x ∧ orderedDeriv g₀ x ≠ 0 := by
      filter_upwards [hdiff, self_mem_nhdsWithin] with x hx hxa
      refine ⟨(orderedDifferentiableAt_update_of_ne hxa).mpr hx.1,
        (orderedDifferentiableAt_update_of_ne hxa).mpr hx.2.1, ?_⟩
      rw [orderedDeriv_update_of_ne hxa]; exact hx.2.2
    have hlim₀ : Filter.Tendsto (fun x ↦ orderedDeriv f₀ x / orderedDeriv g₀ x)
        (nhdsWithin a {a}ᶜ) (nhds L) := by
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hxa
      rw [orderedDeriv_update_of_ne hxa, orderedDeriv_update_of_ne hxa]
    refine (hLH f₀ g₀ a L hcf₀ hcg₀ hf₀a hg₀a hdiff₀ hlim₀).congr' ?_
    filter_upwards [hf₀_eq, hg₀_eq] with _ hfx hgx; rw [hfx, hgx]

/-- Verbatim single-point L'Hôpital statement with `orderedDeriv g a ≠ 0` and
`f a = orderedDeriv f a = g a = 0`. -/
def LHopitalRuleVerbatim (F : Type*) [Field F] [TopologicalSpace F] : Prop :=
  ∀ (f g : F → F) (a : F),
    OrderedDifferentiableAt f a → OrderedDifferentiableAt g a →
    orderedDeriv g a ≠ 0 → f a = 0 → orderedDeriv f a = 0 → g a = 0 →
    Filter.Tendsto (fun x ↦ f x / g x) (nhdsWithin a {a}ᶜ)
      (nhds (orderedDeriv f a / orderedDeriv g a))

theorem lHopitalRuleVerbatim_def (F : Type*) [Field F] [TopologicalSpace F] :
    LHopitalRuleVerbatim F =
      (∀ (f g : F → F) (a : F),
        OrderedDifferentiableAt f a → OrderedDifferentiableAt g a →
        orderedDeriv g a ≠ 0 → f a = 0 → orderedDeriv f a = 0 → g a = 0 →
        Filter.Tendsto (fun x ↦ f x / g x) (nhdsWithin a {a}ᶜ)
          (nhds (orderedDeriv f a / orderedDeriv g a))) := by rfl

/-- The Limit of Derivatives Property over a topological field `F`. -/
def LimitOfDerivativesProperty (F : Type*) [Field F] [TopologicalSpace F] : Prop :=
  ∀ (f : F → F) (a L : F),
    ContinuousAt f a → (∀ᶠ x in nhdsWithin a {a}ᶜ, OrderedDifferentiableAt f x) →
    Filter.Tendsto (orderedDeriv f) (nhdsWithin a {a}ᶜ) (nhds L) →
    OrderedDifferentiableAt f a ∧ orderedDeriv f a = L

theorem limitOfDerivativesProperty_def (F : Type*) [Field F] [TopologicalSpace F] :
    LimitOfDerivativesProperty F =
      (∀ (f : F → F) (a L : F),
        ContinuousAt f a → (∀ᶠ x in nhdsWithin a {a}ᶜ, OrderedDifferentiableAt f x) →
        Filter.Tendsto (orderedDeriv f) (nhdsWithin a {a}ᶜ) (nhds L) →
        OrderedDifferentiableAt f a ∧ orderedDeriv f a = L) := by rfl

/-- Equivalence of `LimitOfDerivativesProperty` with the existential-limit phrasing. -/
theorem limitOfDerivativesProperty_iff_exists_limit
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [TopologicalSpace F] [OrderTopology F] :
    LimitOfDerivativesProperty F ↔
      ∀ (f : F → F) (a : F),
        ContinuousAt f a → (∀ᶠ x in nhdsWithin a {a}ᶜ, OrderedDifferentiableAt f x) →
        (∃ L : F, Filter.Tendsto (orderedDeriv f) (nhdsWithin a {a}ᶜ) (nhds L)) →
        OrderedDifferentiableAt f a ∧
          Filter.Tendsto (orderedDeriv f) (nhdsWithin a {a}ᶜ) (nhds (orderedDeriv f a)) := by
  rw [limitOfDerivativesProperty_def]
  let _ := fun a : F ↦ nhdsWithin_compl_singleton_neBot a
  refine ⟨fun hLD f a hcf hdiff ⟨L, hL⟩ ↦ ?_, fun hLD f a L hcf hdiff hL ↦ ?_⟩
  · obtain ⟨hfa, heq⟩ := hLD f a L hcf hdiff hL; exact ⟨hfa, heq ▸ hL⟩
  · obtain ⟨hfa, hL'⟩ := hLD f a hcf hdiff ⟨L, hL⟩; exact ⟨hfa, tendsto_nhds_unique hL' hL⟩

/-- The Monotone Convergence Property: every monotone bounded-above sequence in `F` converges. -/
def MonotoneConvergenceProperty (F : Type*) [LinearOrder F] [TopologicalSpace F] : Prop :=
  ∀ u : ℕ → F, Monotone u → BddAbove (Set.range u) → ∃ L : F, Filter.Tendsto u Filter.atTop (nhds L)

theorem monotoneConvergenceProperty_def (F : Type*) [LinearOrder F] [TopologicalSpace F] :
    MonotoneConvergenceProperty F = (∀ u : ℕ → F, Monotone u → BddAbove (Set.range u) →
      ∃ L : F, Filter.Tendsto u Filter.atTop (nhds L)) := by rfl

/-- The Intermediate Value Property over a linearly ordered topological space `F`. -/
def IntermediateValueProperty (F : Type*) [LinearOrder F] [TopologicalSpace F] : Prop :=
  ∀ (f : F → F) (a b y : F), a ≤ b → ContinuousOn f (Set.Icc a b) →
    y ∈ Set.uIcc (f a) (f b) → ∃ c ∈ Set.Icc a b, f c = y

theorem intermediateValueProperty_def (F : Type*) [LinearOrder F] [TopologicalSpace F] :
    IntermediateValueProperty F = (∀ (f : F → F) (a b y : F), a ≤ b →
      ContinuousOn f (Set.Icc a b) → y ∈ Set.uIcc (f a) (f b) → ∃ c ∈ Set.Icc a b, f c = y) := by
  rfl

/-- The Extreme Value Property: every continuous function on `[a, b]` attains max and min. -/
def ExtremeValueProperty (F : Type*) [LinearOrder F] [TopologicalSpace F] : Prop :=
  ∀ (f : F → F) (a b : F), a ≤ b → ContinuousOn f (Set.Icc a b) →
    (∃ c ∈ Set.Icc a b, ∀ x ∈ Set.Icc a b, f x ≤ f c) ∧
      ∃ d ∈ Set.Icc a b, ∀ x ∈ Set.Icc a b, f d ≤ f x

theorem extremeValueProperty_def (F : Type*) [LinearOrder F] [TopologicalSpace F] :
    ExtremeValueProperty F = (∀ (f : F → F) (a b : F), a ≤ b → ContinuousOn f (Set.Icc a b) →
      (∃ c ∈ Set.Icc a b, ∀ x ∈ Set.Icc a b, f x ≤ f c) ∧
        ∃ d ∈ Set.Icc a b, ∀ x ∈ Set.Icc a b, f d ≤ f x) := by rfl

/-- The Cauchy Completeness Property: every `F`-Cauchy sequence in `F` converges. -/
def CauchyCompleteProperty (F : Type*) [AddGroup F] [LinearOrder F] [TopologicalSpace F] : Prop :=
  ∀ u : ℕ → F, (∀ ε : F, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → |u m - u n| < ε) →
    ∃ L : F, Filter.Tendsto u Filter.atTop (nhds L)

theorem cauchyCompleteProperty_def (F : Type*) [AddGroup F] [LinearOrder F] [TopologicalSpace F] :
    CauchyCompleteProperty F = (∀ u : ℕ → F,
      (∀ ε : F, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → |u m - u n| < ε) →
      ∃ L : F, Filter.Tendsto u Filter.atTop (nhds L)) := by rfl

end Papers.arxiv_2505_23092
