module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Voutilainen, Pauliina Ilmonen, Lauri
   Viitasaari, "Characterization of continuous stationary fields as generalized
   Ornstein-Uhlenbeck fields via multi-parameter Langevin equation and multiple
   Riemann-Stieltjes integration", arXiv:2511.11110, https://arxiv.org/abs/2511.11110. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Coordinate Splicing, Rectangular Increments, and Mixed Partial Derivatives

This module develops the multi-index coordinate calculus, hyperrectangular increment operators,
alternating binomial identities, and continuous mixed partial derivative infrastructure on
`Fin N → ℝ` under standard Lean axioms, forming the foundational vocabulary for multi-parameter
Riemann-Stieltjes integration and generalized Ornstein-Uhlenbeck random fields.

## Main declarations

* `Papers.arxiv_2511_11110.IsPosParam`: componentwise positivity `∀ i, 0 < Θ i` for parameter
  vectors `Θ : Fin N → ℝ`.
* `Papers.arxiv_2511_11110.coordSplice`: coordinate splicing `s_u : t_{-u}` selecting entries of
  `s` on `u : Finset (Fin N)` and entries of `t` on `uᶜ`, together with `coordSplice_example_five`.
* `Papers.arxiv_2511_11110.sum_alternating_choose_eq_zero`,
  `Papers.arxiv_2511_11110.sum_powerset_neg_one_pow_eq_zero`, and
  `Papers.arxiv_2511_11110.sum_univ_neg_one_pow_card_eq_zero`: alternating binomial and subset
  sum cancellation identities.
* `Papers.arxiv_2511_11110.hyperrect`, `Papers.arxiv_2511_11110.orientationSign`, and
  `Papers.arxiv_2511_11110.coordDiff`: axis-aligned hyperrectangles `[s, t]`, coordinate
  inversion parity signs, and single-coordinate difference operators `Δ_j`.
* `Papers.arxiv_2511_11110.subRectIncrement` and `Papers.arxiv_2511_11110.rectIncrement`:
  sub-rectangular increments `[f(r)]_{s_u}^{t_u}` and full rectangular increments `[f]_s^t`, with
  `{0, 1}^N` expansion, coordinate difference recursion, degeneracy vanishing, orientation swap,
  single-coordinate additivity, corner inversion, and tensor-product factorization.
* `Papers.arxiv_2511_11110.coordDeriv`, `Papers.arxiv_2511_11110.mixedPartial`, and
  `Papers.arxiv_2511_11110.HasContMixedPartialsOn`: coordinatewise derivatives, ascending-order
  iterated mixed partial derivatives `f_{t_u}`, and continuous mixed differentiability on an open
  neighborhood, including disjoint-union composition (`mixedPartial_disjoint_union`), algebraic
  closure, the multivariate Leibniz rule (`mixedPartial_mul_eq_sum`), exponential linear mixed
  partials (`mixedPartial_exp_linear`), and the one-coordinate fundamental theorem of calculus
  (`intervalIntegral_mixedPartial_insert_eq_coordDiff`).

## Source correspondence

* Section 2 preliminaries (`versio6.tex`, lines 121–140): `IsPosParam`, `coordSplice`,
  `hyperrect`, `subRectIncrement`, `rectIncrement`, `coordDeriv`, `mixedPartial`.
* Example 2.1 (`versio6.tex`, lines 123–130): `coordSplice_example_five`.
* Lemma 2.2 (`\label{binomial}`, lines 143–149): `sum_alternating_choose_eq_zero`,
  `sum_powerset_neg_one_pow_eq_zero`, `sum_univ_neg_one_pow_card_eq_zero`.
* Definition 2.8 (`\label{defi:increments}`, lines 190–200):
  `rectIncrement`, `rectIncrement_eq_sum_bool`, `rectIncrement_eq_sum_bool_ite`.
* Remark 2.9 (`\label{rem:degeneracy}`, lines 207–210): `subRectIncrement_eq_zero_of_eq`,
  `rectIncrement_eq_zero_of_eq`.
* Remark 2.10 (`\label{rem:extension}`, lines 212–216): `orientationSign`,
  `subRectIncrement_eq_orientationSign_mul_inf_sup`,
  `rectIncrement_eq_orientationSign_mul_inf_sup`.
* Coordinate difference identity (`\label{difference}`, lines 273–285): `coordDiff`,
  `subRectIncrement_insert`, `subRectIncrement_insert_coordDiff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_11110

/-! ### Parameter vectors and coordinate splicing -/

section CoordSplice

/-- Componentwise strict positivity `Θ ∈ (0, ∞)^N` for an `N`-dimensional parameter vector. -/
def IsPosParam {N : ℕ} (Θ : Fin N → ℝ) : Prop :=
  ∀ i, 0 < Θ i

theorem isPosParam_def {N : ℕ} (Θ : Fin N → ℝ) : IsPosParam Θ = ∀ i, 0 < Θ i := by rfl

@[simp, grind =]
theorem isPosParam_iff {N : ℕ} {Θ : Fin N → ℝ} : IsPosParam Θ ↔ ∀ i, 0 < Θ i := by rfl

theorem IsPosParam.pos {N : ℕ} {Θ : Fin N → ℝ} (hΘ : IsPosParam Θ) (i : Fin N) : 0 < Θ i := by
  exact hΘ i

theorem IsPosParam.ne_zero {N : ℕ} {Θ : Fin N → ℝ} (hΘ : IsPosParam Θ) (i : Fin N) : Θ i ≠ 0 := by
  exact (hΘ i).ne'

/-- Coordinate splicing `s_u : t_{-u}`, taking coordinate `i` from `s` when `i ∈ u` and from `t`
when `i ∉ u`. -/
def coordSplice {N : ℕ} (u : Finset (Fin N)) (s t : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ if i ∈ u then s i else t i

theorem coordSplice_def {N : ℕ} (u : Finset (Fin N)) (s t : Fin N → ℝ) :
    coordSplice u s t = fun i ↦ if i ∈ u then s i else t i := by
  rfl

@[grind =]
theorem coordSplice_apply {N : ℕ} (u : Finset (Fin N)) (s t : Fin N → ℝ) (i : Fin N) :
    coordSplice u s t i = if i ∈ u then s i else t i := by
  rfl

@[simp, grind =]
theorem coordSplice_of_mem {N : ℕ} {u : Finset (Fin N)} (s t : Fin N → ℝ) {i : Fin N}
    (hi : i ∈ u) : coordSplice u s t i = s i := by
  simp [coordSplice_apply, hi]

@[simp, grind =]
theorem coordSplice_of_notMem {N : ℕ} {u : Finset (Fin N)} (s t : Fin N → ℝ) {i : Fin N}
    (hi : i ∉ u) : coordSplice u s t i = t i := by
  simp [coordSplice_apply, hi]

@[simp, grind =]
theorem coordSplice_empty {N : ℕ} (s t : Fin N → ℝ) : coordSplice ∅ s t = t := by
  ext i
  simp

@[simp, grind =]
theorem coordSplice_univ {N : ℕ} (s t : Fin N → ℝ) : coordSplice Finset.univ s t = s := by
  ext i
  simp

@[simp, grind =]
theorem coordSplice_self {N : ℕ} (u : Finset (Fin N)) (s : Fin N → ℝ) :
    coordSplice u s s = s := by
  ext i
  simp [coordSplice_apply]

@[simp, grind =]
theorem coordSplice_compl {N : ℕ} (u : Finset (Fin N)) (s t : Fin N → ℝ) :
    coordSplice uᶜ s t = coordSplice u t s := by
  ext i
  by_cases hi : i ∈ u <;> simp [hi]

@[simp, grind =]
theorem coordSplice_coordSplice_left {N : ℕ} (u : Finset (Fin N)) (s t' t : Fin N → ℝ) :
    coordSplice u (coordSplice u s t') t = coordSplice u s t := by
  ext i
  by_cases hi : i ∈ u <;> simp [hi]

@[simp, grind =]
theorem coordSplice_coordSplice_right {N : ℕ} (u : Finset (Fin N)) (s s' t : Fin N → ℝ) :
    coordSplice u s (coordSplice u s' t) = coordSplice u s t := by
  ext i
  by_cases hi : i ∈ u <;> simp [hi]

theorem coordSplice_coordSplice_of_subset {N : ℕ} {u v : Finset (Fin N)} (hvu : v ⊆ u)
    (s t r : Fin N → ℝ) :
    coordSplice u (coordSplice v s t) r = coordSplice v s (coordSplice (u \ v) t r) := by
  ext i
  by_cases hiv : i ∈ v
  · have hiu : i ∈ u := hvu hiv
    simp [hiv, hiu]
  · by_cases hiu : i ∈ u <;> simp [hiv, hiu]

theorem coordSplice_congr {N : ℕ} {u : Finset (Fin N)} {s₁ s₂ t₁ t₂ : Fin N → ℝ}
    (hs : ∀ i ∈ u, s₁ i = s₂ i) (ht : ∀ i ∉ u, t₁ i = t₂ i) :
    coordSplice u s₁ t₁ = coordSplice u s₂ t₂ := by
  ext i
  by_cases hi : i ∈ u
  · simp [hi, hs i hi]
  · simp [hi, ht i hi]

/-- Updating a single coordinate `i` of `t` to `c` coincides with splicing the constant vector
`fun _ ↦ c` over the singleton `{i}`. -/
theorem update_eq_coordSplice {N : ℕ} (t : Fin N → ℝ) (i : Fin N) (c : ℝ) :
    Function.update t i c = coordSplice {i} (fun _ ↦ c) t := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [Function.update, hj]

theorem update_coordSplice_of_mem {N : ℕ} {u : Finset (Fin N)} (s t : Fin N → ℝ) {i : Fin N}
    (hi : i ∈ u) (c : ℝ) :
    Function.update (coordSplice u s t) i c = coordSplice u (Function.update s i c) t := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp [hi]
  · by_cases hju : j ∈ u <;> simp [Function.update, hj, hju]

theorem update_coordSplice_of_notMem {N : ℕ} {u : Finset (Fin N)} (s t : Fin N → ℝ) {i : Fin N}
    (hi : i ∉ u) (c : ℝ) :
    Function.update (coordSplice u s t) i c = coordSplice u s (Function.update t i c) := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp [hi]
  · by_cases hju : j ∈ u <;> simp [Function.update, hj, hju]

/-- Coordinate splicing preserves continuity with respect to any topological parameter space. -/
@[fun_prop]
theorem continuous_coordSplice {X : Type*} [TopologicalSpace X] {N : ℕ} (u : Finset (Fin N))
    {s t : X → Fin N → ℝ} (hs : Continuous s) (ht : Continuous t) :
    Continuous (fun x ↦ coordSplice u (s x) (t x)) := by
  rw [continuous_pi_iff]
  intro i
  by_cases hi : i ∈ u
  · have h : (fun x ↦ coordSplice u (s x) (t x) i) = fun x ↦ s x i :=
      funext fun x ↦ coordSplice_of_mem (s x) (t x) hi
    rw [h]
    exact (continuous_apply i).comp hs
  · have h : (fun x ↦ coordSplice u (s x) (t x) i) = fun x ↦ t x i :=
      funext fun x ↦ coordSplice_of_notMem (s x) (t x) hi
    rw [h]
    exact (continuous_apply i).comp ht

theorem continuous_coordSplice_left {N : ℕ} (u : Finset (Fin N)) (t : Fin N → ℝ) :
    Continuous (fun s : Fin N → ℝ ↦ coordSplice u s t) :=
  continuous_coordSplice u continuous_id continuous_const

theorem continuous_coordSplice_right {N : ℕ} (u : Finset (Fin N)) (s : Fin N → ℝ) :
    Continuous (fun t : Fin N → ℝ ↦ coordSplice u s t) :=
  continuous_coordSplice u continuous_const continuous_id

/-- Coordinate splicing preserves measurability with respect to any measurable parameter space. -/
@[fun_prop]
theorem measurable_coordSplice {X : Type*} [MeasurableSpace X] {N : ℕ} (u : Finset (Fin N))
    {s t : X → Fin N → ℝ} (hs : Measurable s) (ht : Measurable t) :
    Measurable (fun x ↦ coordSplice u (s x) (t x)) := by
  rw [measurable_pi_iff]
  intro i
  by_cases hi : i ∈ u
  · have h : (fun x ↦ coordSplice u (s x) (t x) i) = fun x ↦ s x i :=
      funext fun x ↦ coordSplice_of_mem (s x) (t x) hi
    rw [h]
    exact (measurable_pi_apply i).comp hs
  · have h : (fun x ↦ coordSplice u (s x) (t x) i) = fun x ↦ t x i :=
      funext fun x ↦ coordSplice_of_notMem (s x) (t x) hi
    rw [h]
    exact (measurable_pi_apply i).comp ht

theorem measurable_coordSplice_left {N : ℕ} (u : Finset (Fin N)) (t : Fin N → ℝ) :
    Measurable (fun s : Fin N → ℝ ↦ coordSplice u s t) :=
  measurable_coordSplice u measurable_id measurable_const

theorem measurable_coordSplice_right {N : ℕ} (u : Finset (Fin N)) (s : Fin N → ℝ) :
    Measurable (fun t : Fin N → ℝ ↦ coordSplice u s t) :=
  measurable_coordSplice u measurable_const measurable_id

/-- Concrete five-coordinate splicing evaluation verifying nested three-vector splicing on
`Fin 5` with index subsets `u = {1, 3, 4}` and `w = {2}`. -/
theorem coordSplice_example_five (t s r : Fin 5 → ℝ) :
    coordSplice ({1, 3, 4} : Finset (Fin 5)) t (coordSplice ({2} : Finset (Fin 5)) s r) =
      ![r 0, t 1, s 2, t 3, t 4] := by
  ext i
  fin_cases i <;> simp

end CoordSplice

/-! ### Alternating binomial and powerset identities -/

section Binomial

/-- For every positive integer `M`, the alternating sum of binomial coefficients
`∑_{m = 0}^M (-1)^m (M.choose m)` vanishes. -/
theorem sum_alternating_choose_eq_zero {M : ℕ} (hM : 0 < M) :
    ∑ m ∈ Finset.range (M + 1), (-1 : ℝ) ^ m * (M.choose m : ℝ) = 0 := by
  have h := add_pow (-1 : ℝ) 1 M
  rw [neg_add_cancel, zero_pow hM.ne'] at h
  simpa using h.symm

/-- For every nonempty finite set `u`, the alternating sum `∑_{v ⊆ u} (-1)^{|v|}` vanishes. -/
theorem sum_powerset_neg_one_pow_eq_zero {α : Type*} {u : Finset α} (hu : u.Nonempty) :
    ∑ v ∈ u.powerset, (-1 : ℝ) ^ v.card = 0 := by
  rw [Finset.sum_powerset]
  have hcard : ∀ m ∈ Finset.range (u.card + 1),
      (∑ v ∈ u.powersetCard m, (-1 : ℝ) ^ v.card) = (-1 : ℝ) ^ m * (u.card.choose m : ℝ) := by
    intro m _
    have hcongr : ∀ v ∈ u.powersetCard m, (-1 : ℝ) ^ v.card = (-1 : ℝ) ^ m := by
      intro v hv
      rw [(Finset.mem_powersetCard.mp hv).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul,
      mul_comm]
  rw [Finset.sum_congr rfl hcard]
  exact sum_alternating_choose_eq_zero (Finset.card_pos.mpr hu)

/-- Over any nonempty finite index type, the alternating sum of `(-1)^{|v|}` over all subsets `v`
vanishes. -/
theorem sum_univ_neg_one_pow_card_eq_zero {α : Type*} [Fintype α] [Nonempty α] :
    ∑ v : Finset α, (-1 : ℝ) ^ v.card = 0 := by
  rw [← Finset.powerset_univ]
  exact sum_powerset_neg_one_pow_eq_zero Finset.univ_nonempty

end Binomial

/-! ### Hyperrectangles, orientation signs, difference operators, and rectangular increments -/

section RectIncrement

/-- The axis-aligned hyperrectangle `[s, t] = {x : Fin N → ℝ | ∀ i, s i ≤ x i ∧ x i ≤ t i}`. -/
def hyperrect {N : ℕ} (s t : Fin N → ℝ) : Set (Fin N → ℝ) :=
  Set.Icc s t

theorem hyperrect_def {N : ℕ} (s t : Fin N → ℝ) : hyperrect s t = Set.Icc s t := by rfl

@[simp, grind =]
theorem mem_hyperrect_iff {N : ℕ} {s t x : Fin N → ℝ} :
    x ∈ hyperrect s t ↔ ∀ i, s i ≤ x i ∧ x i ≤ t i := by
  simp [hyperrect, Pi.le_def, forall_and]

theorem isCompact_hyperrect {N : ℕ} (s t : Fin N → ℝ) : IsCompact (hyperrect s t) := by
  exact isCompact_Icc

theorem convex_hyperrect {N : ℕ} (s t : Fin N → ℝ) : Convex ℝ (hyperrect s t) := by
  exact convex_Icc s t

theorem left_mem_hyperrect {N : ℕ} {s t : Fin N → ℝ} (hst : ∀ i, s i ≤ t i) :
    s ∈ hyperrect s t :=
  mem_hyperrect_iff.mpr fun i ↦ ⟨le_rfl, hst i⟩

theorem right_mem_hyperrect {N : ℕ} {s t : Fin N → ℝ} (hst : ∀ i, s i ≤ t i) :
    t ∈ hyperrect s t :=
  mem_hyperrect_iff.mpr fun i ↦ ⟨hst i, le_rfl⟩

theorem left_mem_hyperrect_inf_sup {N : ℕ} (s t : Fin N → ℝ) :
    s ∈ hyperrect (s ⊓ t) (s ⊔ t) :=
  mem_hyperrect_iff.mpr fun _ ↦ ⟨inf_le_left, le_sup_left⟩

theorem right_mem_hyperrect_inf_sup {N : ℕ} (s t : Fin N → ℝ) :
    t ∈ hyperrect (s ⊓ t) (s ⊔ t) :=
  mem_hyperrect_iff.mpr fun _ ↦ ⟨inf_le_right, le_sup_right⟩

theorem coordSplice_mem_hyperrect {N : ℕ} (u : Finset (Fin N)) {a b x y : Fin N → ℝ}
    (hx : x ∈ hyperrect a b) (hy : y ∈ hyperrect a b) :
    coordSplice u x y ∈ hyperrect a b := by
  rw [mem_hyperrect_iff] at hx hy ⊢
  intro i
  by_cases hi : i ∈ u
  · simpa [hi] using hx i
  · simpa [hi] using hy i

theorem update_mem_hyperrect {N : ℕ} {a b x : Fin N → ℝ} (hx : x ∈ hyperrect a b) (i : Fin N)
    {c : ℝ} (hc : c ∈ Set.Icc (a i) (b i)) :
    Function.update x i c ∈ hyperrect a b := by
  rw [mem_hyperrect_iff] at hx ⊢
  intro j
  by_cases hj : j = i
  · subst hj
    simpa using hc
  · simpa [Function.update, hj] using hx j

theorem update_mem_hyperrect_inf_sup {N : ℕ} {s t x : Fin N → ℝ}
    (hx : x ∈ hyperrect (s ⊓ t) (s ⊔ t)) (i : Fin N) {c : ℝ} (hc : c ∈ Set.uIcc (s i) (t i)) :
    Function.update x i c ∈ hyperrect (s ⊓ t) (s ⊔ t) :=
  update_mem_hyperrect hx i hc

/-- Parity sign `(-1)^m` counting coordinates `i ∈ u` where `t i < s i`. -/
noncomputable def orientationSign {N : ℕ} (u : Finset (Fin N)) (s t : Fin N → ℝ) : ℝ :=
  (-1 : ℝ) ^ {i ∈ u | t i < s i}.card

theorem orientationSign_def {N : ℕ} (u : Finset (Fin N)) (s t : Fin N → ℝ) :
    orientationSign u s t = (-1 : ℝ) ^ {i ∈ u | t i < s i}.card := by
  rfl

@[simp]
theorem orientationSign_empty {N : ℕ} (s t : Fin N → ℝ) :
    orientationSign ∅ s t = 1 := by
  simp [orientationSign]

/-- When `s i ≤ t i` for every `i ∈ u`, the orientation sign on `u` equals `1`. -/
theorem orientationSign_of_le {N : ℕ} {u : Finset (Fin N)} {s t : Fin N → ℝ}
    (h : ∀ i ∈ u, s i ≤ t i) : orientationSign u s t = 1 := by
  have hempty : {i ∈ u | t i < s i} = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i hi
    exact not_lt_of_ge (h i hi)
  simp [orientationSign, hempty]

theorem orientationSign_ne_zero {N : ℕ} (u : Finset (Fin N)) (s t : Fin N → ℝ) :
    orientationSign u s t ≠ 0 := by
  exact pow_ne_zero _ (by norm_num)

@[simp]
theorem orientationSign_mul_self {N : ℕ} (u : Finset (Fin N)) (s t : Fin N → ℝ) :
    orientationSign u s t * orientationSign u s t = 1 := by
  rw [orientationSign, ← mul_pow]
  norm_num

@[simp]
theorem abs_orientationSign {N : ℕ} (u : Finset (Fin N)) (s t : Fin N → ℝ) :
    |orientationSign u s t| = 1 := by
  simp [orientationSign]

theorem orientationSign_insert {N : ℕ} {u : Finset (Fin N)} {j : Fin N} (hj : j ∉ u)
    (s t : Fin N → ℝ) :
    orientationSign (insert j u) s t = (if t j < s j then -1 else 1) * orientationSign u s t := by
  rw [orientationSign, orientationSign, Finset.filter_insert]
  split_ifs with hlt
  · have hnotMem : j ∉ {i ∈ u | t i < s i} := fun h ↦ hj (Finset.mem_filter.mp h).1
    rw [Finset.card_insert_of_notMem hnotMem, pow_succ']
  · ring

/-- Single-coordinate difference operator `Δ_j` evaluating `f` between `a` and `b` in coordinate
`j` while keeping all remaining coordinates fixed to `x`. -/
def coordDiff {N : ℕ} (j : Fin N) (a b : ℝ) (f : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) : ℝ :=
  f (Function.update x j b) - f (Function.update x j a)

theorem coordDiff_def {N : ℕ} (j : Fin N) (a b : ℝ) (f : (Fin N → ℝ) → ℝ) :
    coordDiff j a b f = fun x ↦ f (Function.update x j b) - f (Function.update x j a) := by
  rfl

@[grind =]
theorem coordDiff_apply {N : ℕ} (j : Fin N) (a b : ℝ) (f : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    coordDiff j a b f x = f (Function.update x j b) - f (Function.update x j a) := by
  rfl

@[simp, grind =]
theorem coordDiff_self {N : ℕ} (j : Fin N) (a : ℝ) (f : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    coordDiff j a a f x = 0 := by
  exact sub_self _

theorem coordDiff_swap {N : ℕ} (j : Fin N) (a b : ℝ) (f : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    coordDiff j b a f x = -coordDiff j a b f x := by
  simp [coordDiff, neg_sub]

theorem coordDiff_add_coordDiff {N : ℕ} (j : Fin N) (a m b : ℝ) (f : (Fin N → ℝ) → ℝ)
    (x : Fin N → ℝ) :
    coordDiff j a m f x + coordDiff j m b f x = coordDiff j a b f x := by
  simp only [coordDiff]
  ring

theorem coordDiff_comm {N : ℕ} {i j : Fin N} (hij : i ≠ j) (a b c d : ℝ)
    (f : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    coordDiff i a b (coordDiff j c d f) x = coordDiff j c d (coordDiff i a b f) x := by
  simp only [coordDiff, Function.update_comm hij]
  ring

/-- Sub-rectangular increment `[f(r)]_{s_u}^{t_u}` over the coordinate subset `u`, holding
coordinates outside `u` fixed at `r`. -/
def subRectIncrement {N : ℕ} (u : Finset (Fin N)) (f : (Fin N → ℝ) → ℝ)
    (s t r : Fin N → ℝ) : ℝ :=
  ∑ v ∈ u.powerset, (-1 : ℝ) ^ v.card * f (coordSplice u (coordSplice v s t) r)

theorem subRectIncrement_def {N : ℕ} (u : Finset (Fin N)) (f : (Fin N → ℝ) → ℝ)
    (s t r : Fin N → ℝ) :
    subRectIncrement u f s t r =
      ∑ v ∈ u.powerset, (-1 : ℝ) ^ v.card * f (coordSplice u (coordSplice v s t) r) := by
  rfl

/-- Full `N`-dimensional rectangular increment `[f]_s^t` across all `2^N` corners between `s`
and `t`. -/
def rectIncrement {N : ℕ} (f : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) : ℝ :=
  ∑ v : Finset (Fin N), (-1 : ℝ) ^ v.card * f (coordSplice v s t)

theorem rectIncrement_def {N : ℕ} (f : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) :
    rectIncrement f s t = ∑ v : Finset (Fin N), (-1 : ℝ) ^ v.card * f (coordSplice v s t) := by
  rfl

@[simp]
theorem subRectIncrement_empty {N : ℕ} (f : (Fin N → ℝ) → ℝ) (s t r : Fin N → ℝ) :
    subRectIncrement ∅ f s t r = f r := by
  simp [subRectIncrement]

@[simp]
theorem subRectIncrement_univ {N : ℕ} (f : (Fin N → ℝ) → ℝ) (s t r : Fin N → ℝ) :
    subRectIncrement Finset.univ f s t r = rectIncrement f s t := by
  simp [subRectIncrement, rectIncrement, Finset.powerset_univ]

/-- Boolean-cube `{0, 1}^N` representation of the rectangular increment using `if-then-else`
corner selection. -/
theorem rectIncrement_eq_sum_bool_ite {N : ℕ} (f : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) :
    rectIncrement f s t =
      ∑ i : Fin N → Bool,
        (-1 : ℝ) ^ (Finset.univ.filter fun l ↦ i l).card *
          f (fun l ↦ if i l then s l else t l) := by
  rw [rectIncrement]
  let e : Finset (Fin N) ≃ (Fin N → Bool) :=
    { toFun := fun v l ↦ decide (l ∈ v)
      invFun := fun i ↦ Finset.univ.filter fun l ↦ i l
      left_inv := fun v ↦ by
        ext l
        simp
      right_inv := fun i ↦ by
        ext l
        cases h : i l <;> simp [h] }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hcard : (Finset.univ.filter fun l ↦ e v l) = v := by
    ext l
    simp [e]
  have hfun : (fun l ↦ if e v l then s l else t l) = coordSplice v s t := by
    ext l
    by_cases hl : l ∈ v <;> simp [e, hl]
  rw [hcard, hfun]

/-- Equivalence between subset-sum rectangular increments and the `{0, 1}^N` affine-combination
sum `∑_{i ∈ {0, 1}^N} (-1)^{∑_l i_l} f(t_1 - i_1(t_1 - s_1), …, t_N - i_N(t_N - s_N))`. -/
theorem rectIncrement_eq_sum_bool {N : ℕ} (f : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) :
    rectIncrement f s t =
      ∑ i : Fin N → Bool,
        (-1 : ℝ) ^ (∑ l : Fin N, (i l).toNat) *
          f (fun l ↦ t l - ((i l).toNat : ℝ) * (t l - s l)) := by
  rw [rectIncrement_eq_sum_bool_ite]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hexp : (Finset.univ.filter fun l ↦ i l).card = ∑ l : Fin N, (i l).toNat := by
    have hsum : (∑ l : Fin N, (i l).toNat) = ∑ l : Fin N, if i l = true then 1 else 0 := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      cases i l <;> rfl
    rw [hsum, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have harg : (fun l ↦ if i l then s l else t l) =
      fun l ↦ t l - ((i l).toNat : ℝ) * (t l - s l) := by
    ext l
    cases i l <;> simp
  rw [hexp, harg]

/-- `subRectIncrement u f s t r` depends on `r` only through the complementary coordinates
`j ∉ u`. -/
theorem subRectIncrement_congr_compl {N : ℕ} {u : Finset (Fin N)} (f : (Fin N → ℝ) → ℝ)
    (s t : Fin N → ℝ) {r₁ r₂ : Fin N → ℝ} (hr : ∀ j ∉ u, r₁ j = r₂ j) :
    subRectIncrement u f s t r₁ = subRectIncrement u f s t r₂ := by
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [coordSplice_congr (fun _ _ ↦ rfl) hr]

theorem subRectIncrement_congr {N : ℕ} {u : Finset (Fin N)} {f₁ f₂ : (Fin N → ℝ) → ℝ}
    {s₁ s₂ t₁ t₂ r₁ r₂ : Fin N → ℝ} (hf : ∀ x, f₁ x = f₂ x) (hs : ∀ j ∈ u, s₁ j = s₂ j)
    (ht : ∀ j ∈ u, t₁ j = t₂ j) (hr : ∀ j ∉ u, r₁ j = r₂ j) :
    subRectIncrement u f₁ s₁ t₁ r₁ = subRectIncrement u f₂ s₂ t₂ r₂ := by
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hvu : v ⊆ u := Finset.mem_powerset.mp hv
  have harg : coordSplice u (coordSplice v s₁ t₁) r₁ =
      coordSplice u (coordSplice v s₂ t₂) r₂ := by
    refine coordSplice_congr (fun j hj ↦ ?_) hr
    by_cases hjv : j ∈ v
    · simp [hjv, hs j hj]
    · simp [hjv, ht j hj]
  rw [harg, hf]

@[simp]
theorem subRectIncrement_coordSplice_right {N : ℕ} (u : Finset (Fin N)) (f : (Fin N → ℝ) → ℝ)
    (s t x r : Fin N → ℝ) :
    subRectIncrement u f s t (coordSplice u x r) = subRectIncrement u f s t r :=
  subRectIncrement_congr_compl f s t fun j hj ↦ by simp [hj]

@[simp]
theorem subRectIncrement_zero {N : ℕ} (u : Finset (Fin N)) (s t r : Fin N → ℝ) :
    subRectIncrement u (0 : (Fin N → ℝ) → ℝ) s t r = 0 := by
  simp [subRectIncrement]

@[simp]
theorem rectIncrement_zero {N : ℕ} (s t : Fin N → ℝ) :
    rectIncrement (0 : (Fin N → ℝ) → ℝ) s t = 0 := by
  simp [rectIncrement]

theorem subRectIncrement_add {N : ℕ} (u : Finset (Fin N)) (f g : (Fin N → ℝ) → ℝ)
    (s t r : Fin N → ℝ) :
    subRectIncrement u (fun x ↦ f x + g x) s t r =
      subRectIncrement u f s t r + subRectIncrement u g s t r := by
  simp only [subRectIncrement, mul_add, Finset.sum_add_distrib]

theorem rectIncrement_add {N : ℕ} (f g : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) :
    rectIncrement (fun x ↦ f x + g x) s t = rectIncrement f s t + rectIncrement g s t := by
  simpa using subRectIncrement_add Finset.univ f g s t s

theorem subRectIncrement_neg {N : ℕ} (u : Finset (Fin N)) (f : (Fin N → ℝ) → ℝ)
    (s t r : Fin N → ℝ) :
    subRectIncrement u (fun x ↦ -f x) s t r = -subRectIncrement u f s t r := by
  simp [subRectIncrement, mul_neg, Finset.sum_neg_distrib]

theorem rectIncrement_neg {N : ℕ} (f : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) :
    rectIncrement (fun x ↦ -f x) s t = -rectIncrement f s t := by
  simpa using subRectIncrement_neg Finset.univ f s t s

theorem subRectIncrement_sub {N : ℕ} (u : Finset (Fin N)) (f g : (Fin N → ℝ) → ℝ)
    (s t r : Fin N → ℝ) :
    subRectIncrement u (fun x ↦ f x - g x) s t r =
      subRectIncrement u f s t r - subRectIncrement u g s t r := by
  simp only [sub_eq_add_neg, subRectIncrement_add, subRectIncrement_neg]

theorem rectIncrement_sub {N : ℕ} (f g : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) :
    rectIncrement (fun x ↦ f x - g x) s t = rectIncrement f s t - rectIncrement g s t := by
  simpa using subRectIncrement_sub Finset.univ f g s t s

theorem subRectIncrement_const_mul {N : ℕ} (u : Finset (Fin N)) (c : ℝ) (f : (Fin N → ℝ) → ℝ)
    (s t r : Fin N → ℝ) :
    subRectIncrement u (fun x ↦ c * f x) s t r = c * subRectIncrement u f s t r := by
  rw [subRectIncrement, subRectIncrement, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  ring

theorem rectIncrement_const_mul {N : ℕ} (c : ℝ) (f : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) :
    rectIncrement (fun x ↦ c * f x) s t = c * rectIncrement f s t := by
  simpa using subRectIncrement_const_mul Finset.univ c f s t s

theorem subRectIncrement_mul_const {N : ℕ} (u : Finset (Fin N)) (f : (Fin N → ℝ) → ℝ) (c : ℝ)
    (s t r : Fin N → ℝ) :
    subRectIncrement u (fun x ↦ f x * c) s t r = subRectIncrement u f s t r * c := by
  rw [subRectIncrement, subRectIncrement, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  ring

theorem rectIncrement_mul_const {N : ℕ} (f : (Fin N → ℝ) → ℝ) (c : ℝ) (s t : Fin N → ℝ) :
    rectIncrement (fun x ↦ f x * c) s t = rectIncrement f s t * c := by
  simpa using subRectIncrement_mul_const Finset.univ f c s t s

theorem subRectIncrement_sum {ι : Type*} {N : ℕ} (u : Finset (Fin N)) (I : Finset ι)
    (F : ι → (Fin N → ℝ) → ℝ) (s t r : Fin N → ℝ) :
    subRectIncrement u (fun x ↦ ∑ k ∈ I, F k x) s t r =
      ∑ k ∈ I, subRectIncrement u (F k) s t r := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [subRectIncrement]
  | insert a I ha ih =>
      simp only [Finset.sum_insert ha, subRectIncrement_add, ih]

theorem rectIncrement_sum {ι : Type*} {N : ℕ} (I : Finset ι) (F : ι → (Fin N → ℝ) → ℝ)
    (s t : Fin N → ℝ) :
    rectIncrement (fun x ↦ ∑ k ∈ I, F k x) s t = ∑ k ∈ I, rectIncrement (F k) s t := by
  simpa using subRectIncrement_sum Finset.univ I F s t s

theorem subRectIncrement_const_of_nonempty {N : ℕ} {u : Finset (Fin N)} (hu : u.Nonempty)
    (c : ℝ) (s t r : Fin N → ℝ) :
    subRectIncrement u (fun _ ↦ c) s t r = 0 := by
  rw [subRectIncrement, ← Finset.sum_mul, sum_powerset_neg_one_pow_eq_zero hu, zero_mul]

/-- Recursive expansion of `subRectIncrement` upon inserting a fresh coordinate `j ∉ u` as the
coordinate difference operator `coordDiff j (s j) (t j)` applied to `subRectIncrement u f s t`. -/
theorem subRectIncrement_insert {N : ℕ} {u : Finset (Fin N)} {j : Fin N} (hj : j ∉ u)
    (f : (Fin N → ℝ) → ℝ) (s t r : Fin N → ℝ) :
    subRectIncrement (insert j u) f s t r =
      coordDiff j (s j) (t j) (subRectIncrement u f s t) r := by
  rw [subRectIncrement, Finset.sum_powerset_insert hj, coordDiff, subRectIncrement,
    subRectIncrement]
  have h₁ : ∀ v ∈ u.powerset,
      coordSplice (insert j u) (coordSplice v s t) r =
        coordSplice u (coordSplice v s t) (Function.update r j (t j)) := by
    intro v hv
    have hjv : j ∉ v := fun h ↦ hj (Finset.mem_powerset.mp hv h)
    ext k
    by_cases hkj : k = j
    · subst hkj
      simp [hj, hjv]
    · by_cases hku : k ∈ u <;> simp [Function.update, hkj, hku]
  have h₂ : ∀ v ∈ u.powerset,
      (-1 : ℝ) ^ (insert j v).card *
          f (coordSplice (insert j u) (coordSplice (insert j v) s t) r) =
        -((-1 : ℝ) ^ v.card *
          f (coordSplice u (coordSplice v s t) (Function.update r j (s j)))) := by
    intro v hv
    have hjv : j ∉ v := fun h ↦ hj (Finset.mem_powerset.mp hv h)
    have harg : coordSplice (insert j u) (coordSplice (insert j v) s t) r =
        coordSplice u (coordSplice v s t) (Function.update r j (s j)) := by
      ext k
      by_cases hkj : k = j
      · subst hkj
        simp [hj]
      · by_cases hku : k ∈ u
        · by_cases hkv : k ∈ v <;> simp [hkj, hku, hkv]
        · simp [Function.update, hkj, hku]
    rw [Finset.card_insert_of_notMem hjv, pow_succ, harg]
    ring
  rw [Finset.sum_congr rfl fun v hv ↦ by rw [h₁ v hv], Finset.sum_congr rfl h₂,
    Finset.sum_neg_distrib, ← sub_eq_add_neg]

/-- Dual coordinate-difference recursion pushing `coordDiff j (s j) (t j)` inside `f`. -/
theorem subRectIncrement_insert_coordDiff {N : ℕ} {u : Finset (Fin N)} {j : Fin N} (hj : j ∉ u)
    (f : (Fin N → ℝ) → ℝ) (s t r : Fin N → ℝ) :
    subRectIncrement (insert j u) f s t r =
      subRectIncrement u (coordDiff j (s j) (t j) f) s t r := by
  rw [subRectIncrement_insert hj, coordDiff]
  have hcd : coordDiff j (s j) (t j) f =
      fun x ↦ f (Function.update x j (t j)) - f (Function.update x j (s j)) := rfl
  rw [hcd, subRectIncrement_sub]
  congr 1 <;> refine Finset.sum_congr rfl fun v _ ↦ ?_
  · rw [← update_coordSplice_of_notMem _ _ hj]
  · rw [← update_coordSplice_of_notMem _ _ hj]

@[simp]
theorem subRectIncrement_singleton {N : ℕ} (j : Fin N) (f : (Fin N → ℝ) → ℝ)
    (s t r : Fin N → ℝ) :
    subRectIncrement {j} f s t r = coordDiff j (s j) (t j) f r := by
  simpa [coordDiff_apply] using subRectIncrement_insert (Finset.notMem_empty j) f s t r

/-- Composing sub-rectangular increments over disjoint index sets `u` and `v` yields the
sub-rectangular increment over `u ∪ v`. -/
theorem subRectIncrement_disjoint_union {N : ℕ} {u v : Finset (Fin N)} (huv : Disjoint u v)
    (f : (Fin N → ℝ) → ℝ) (s t r : Fin N → ℝ) :
    subRectIncrement v (subRectIncrement u f s t) s t r =
      subRectIncrement (u ∪ v) f s t r := by
  induction v using Finset.induction_on generalizing r with
  | empty => simp
  | insert j v hj ih =>
      have hju : j ∉ u := Finset.disjoint_right.mp huv (Finset.mem_insert_self j v)
      have huv' : Disjoint u v := huv.mono_right (Finset.subset_insert j v)
      have hj_union : j ∉ u ∪ v := by simp [hju, hj]
      rw [Finset.union_insert, subRectIncrement_insert hj, subRectIncrement_insert hj_union]
      simp only [coordDiff, ih huv']

/-- Degenerate sub-rectangular increments with `s j = t j` for some `j ∈ u` vanish. -/
theorem subRectIncrement_eq_zero_of_eq {N : ℕ} {u : Finset (Fin N)} (f : (Fin N → ℝ) → ℝ)
    {s t : Fin N → ℝ} (r : Fin N → ℝ) (h : ∃ j ∈ u, s j = t j) :
    subRectIncrement u f s t r = 0 := by
  obtain ⟨j, hju, hst⟩ := h
  rw [← Finset.insert_erase hju, subRectIncrement_insert (Finset.notMem_erase j u), hst,
    coordDiff_self]

/-- Degenerate full rectangular increments with `s j = t j` for some coordinate `j` vanish. -/
theorem rectIncrement_eq_zero_of_eq {N : ℕ} (f : (Fin N → ℝ) → ℝ) {s t : Fin N → ℝ}
    (h : ∃ j, s j = t j) : rectIncrement f s t = 0 := by
  obtain ⟨j, hst⟩ := h
  rw [← subRectIncrement_univ f s t s]
  exact subRectIncrement_eq_zero_of_eq f s ⟨j, Finset.mem_univ j, hst⟩

/-- If `f` is independent of a coordinate `j ∈ u`, its sub-rectangular increment over `u`
vanishes. -/
theorem subRectIncrement_eq_zero_of_indep {N : ℕ} {u : Finset (Fin N)} {j : Fin N} (hju : j ∈ u)
    {f : (Fin N → ℝ) → ℝ} (hf : ∀ x c, f (Function.update x j c) = f x) (s t r : Fin N → ℝ) :
    subRectIncrement u f s t r = 0 := by
  rw [← Finset.insert_erase hju, subRectIncrement_insert_coordDiff (Finset.notMem_erase j u)]
  have hzero : coordDiff j (s j) (t j) f = 0 := by
    ext x
    simp [coordDiff, hf]
  rw [hzero, subRectIncrement_zero]

/-- If `f` is independent of coordinate `j`, its full rectangular increment vanishes. -/
theorem rectIncrement_eq_zero_of_indep {N : ℕ} (j : Fin N) {f : (Fin N → ℝ) → ℝ}
    (hf : ∀ x c, f (Function.update x j c) = f x) (s t : Fin N → ℝ) :
    rectIncrement f s t = 0 := by
  rw [← subRectIncrement_univ f s t s]
  exact subRectIncrement_eq_zero_of_indep (Finset.mem_univ j) hf s t s

/-- Orientation swap rule expressing `subRectIncrement u f s t r` as `orientationSign u s t` times
the ordered sub-rectangular increment on `[s ⊓ t, s ⊔ t]`. -/
theorem subRectIncrement_eq_orientationSign_mul_inf_sup {N : ℕ} (u : Finset (Fin N))
    (f : (Fin N → ℝ) → ℝ) (s t r : Fin N → ℝ) :
    subRectIncrement u f s t r =
      orientationSign u s t * subRectIncrement u f (s ⊓ t) (s ⊔ t) r := by
  induction u using Finset.induction_on generalizing r with
  | empty => simp
  | insert j u hj ih =>
      rw [subRectIncrement_insert hj, subRectIncrement_insert hj, orientationSign_insert hj]
      simp only [coordDiff, ih, Pi.inf_apply, Pi.sup_apply]
      split_ifs with hlt
      · have hinf : s j ⊓ t j = t j := inf_eq_right.mpr hlt.le
        have hsup : s j ⊔ t j = s j := sup_eq_left.mpr hlt.le
        rw [hinf, hsup]
        ring
      · have hle : s j ≤ t j := not_lt.mp hlt
        have hinf : s j ⊓ t j = s j := inf_eq_left.mpr hle
        have hsup : s j ⊔ t j = t j := sup_eq_right.mpr hle
        rw [hinf, hsup]
        ring

/-- Orientation swap rule for full rectangular increments across arbitrary endpoints `s` and
`t`. -/
theorem rectIncrement_eq_orientationSign_mul_inf_sup {N : ℕ} (f : (Fin N → ℝ) → ℝ)
    (s t : Fin N → ℝ) :
    rectIncrement f s t =
      orientationSign Finset.univ s t * rectIncrement f (s ⊓ t) (s ⊔ t) := by
  simpa using subRectIncrement_eq_orientationSign_mul_inf_sup Finset.univ f s t s

theorem abs_subRectIncrement_eq_inf_sup {N : ℕ} (u : Finset (Fin N)) (f : (Fin N → ℝ) → ℝ)
    (s t r : Fin N → ℝ) :
    |subRectIncrement u f s t r| = |subRectIncrement u f (s ⊓ t) (s ⊔ t) r| := by
  rw [subRectIncrement_eq_orientationSign_mul_inf_sup, abs_mul, abs_orientationSign, one_mul]

theorem abs_rectIncrement_eq_inf_sup {N : ℕ} (f : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) :
    |rectIncrement f s t| = |rectIncrement f (s ⊓ t) (s ⊔ t)| := by
  rw [rectIncrement_eq_orientationSign_mul_inf_sup, abs_mul, abs_orientationSign, one_mul]

/-- Single-coordinate additivity of `subRectIncrement` when splitting `[s j, t j]` at an
intermediate point `m` for `j ∈ u`. -/
theorem subRectIncrement_split {N : ℕ} {u : Finset (Fin N)} {j : Fin N} (hju : j ∈ u)
    (f : (Fin N → ℝ) → ℝ) (s t r : Fin N → ℝ) (m : ℝ) :
    subRectIncrement u f (Function.update s j m) t r +
        subRectIncrement u f s (Function.update t j m) r =
      subRectIncrement u f s t r := by
  have hj : j ∉ u.erase j := Finset.notMem_erase j u
  rw [← Finset.insert_erase hju, subRectIncrement_insert hj, subRectIncrement_insert hj,
    subRectIncrement_insert hj]
  have hs_eq : subRectIncrement (u.erase j) f (Function.update s j m) t =
      subRectIncrement (u.erase j) f s t := by
    ext x
    refine subRectIncrement_congr (fun _ ↦ rfl) (fun k hk ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    have hkj : k ≠ j := fun h ↦ hj (h ▸ hk)
    simp [Function.update, hkj]
  have ht_eq : subRectIncrement (u.erase j) f s (Function.update t j m) =
      subRectIncrement (u.erase j) f s t := by
    ext x
    refine subRectIncrement_congr (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
    have hkj : k ≠ j := fun h ↦ hj (h ▸ hk)
    simp [Function.update, hkj]
  simp only [hs_eq, ht_eq, Function.update_self]
  rw [add_comm]
  exact coordDiff_add_coordDiff j (s j) m (t j) (subRectIncrement (u.erase j) f s t) r

/-- Single-coordinate additivity of `rectIncrement` when splitting `[s j, t j]` at `m`. -/
theorem rectIncrement_split {N : ℕ} (j : Fin N) (f : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) (m : ℝ) :
    rectIncrement f (Function.update s j m) t + rectIncrement f s (Function.update t j m) =
      rectIncrement f s t := by
  simpa using subRectIncrement_split (Finset.mem_univ j) f s t s m

/-- Corner inversion identity recovering `f (coordSplice u x r)` from sub-rectangular increments
around `t` whenever `r` agrees with `t` on `u`. -/
theorem sum_powerset_neg_one_pow_mul_subRectIncrement {N : ℕ} {u : Finset (Fin N)}
    (f : (Fin N → ℝ) → ℝ) (x t r : Fin N → ℝ) (hr : ∀ i ∈ u, r i = t i) :
    ∑ v ∈ u.powerset, (-1 : ℝ) ^ v.card * subRectIncrement v f x t r =
      f (coordSplice u x r) := by
  induction u using Finset.induction_on generalizing r with
  | empty => simp
  | insert j u hj ih =>
      have hr_u : ∀ i ∈ u, r i = t i := fun i hi ↦ hr i (Finset.mem_insert_of_mem hi)
      have hr_j : r j = t j := hr j (Finset.mem_insert_self j u)
      rw [Finset.sum_powerset_insert hj]
      have hterm : ∀ v ∈ u.powerset,
          (-1 : ℝ) ^ (insert j v).card * subRectIncrement (insert j v) f x t r =
            (-1 : ℝ) ^ v.card * subRectIncrement v f x t (Function.update r j (x j)) -
              (-1 : ℝ) ^ v.card * subRectIncrement v f x t (Function.update r j (t j)) := by
        intro v hv
        have hjv : j ∉ v := fun h ↦ hj (Finset.mem_powerset.mp hv h)
        rw [Finset.card_insert_of_notMem hjv, pow_succ, subRectIncrement_insert hjv, coordDiff]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
      have hupdate_t : Function.update r j (t j) = r := by
        ext k
        by_cases hk : k = j
        · subst hk
          simp [hr_j]
        · simp [Function.update, hk]
      have hr_ux : ∀ i ∈ u, Function.update r j (x j) i = t i := by
        intro i hi
        have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
        simpa [Function.update, hij] using hr_u i hi
      rw [hupdate_t]
      have hcancel :
          (∑ v ∈ u.powerset, (-1 : ℝ) ^ v.card * subRectIncrement v f x t r) +
              ((∑ v ∈ u.powerset,
                  (-1 : ℝ) ^ v.card * subRectIncrement v f x t (Function.update r j (x j))) -
                ∑ v ∈ u.powerset, (-1 : ℝ) ^ v.card * subRectIncrement v f x t r) =
            ∑ v ∈ u.powerset,
              (-1 : ℝ) ^ v.card * subRectIncrement v f x t (Function.update r j (x j)) := by
        ring
      rw [hcancel, ih (Function.update r j (x j)) hr_ux]
      congr 1
      ext k
      by_cases hkj : k = j
      · subst hkj
        simp [hj]
      · by_cases hku : k ∈ u <;> simp [Function.update, hkj, hku]

/-- Unconditional corner expansion of `f (coordSplice u x t)` around basepoint `t`. -/
theorem sum_powerset_neg_one_pow_mul_subRectIncrement_self {N : ℕ} (u : Finset (Fin N))
    (f : (Fin N → ℝ) → ℝ) (x t : Fin N → ℝ) :
    ∑ v ∈ u.powerset, (-1 : ℝ) ^ v.card * subRectIncrement v f x t t =
      f (coordSplice u x t) :=
  sum_powerset_neg_one_pow_mul_subRectIncrement f x t t fun _ _ ↦ rfl

/-- Full-dimensional corner expansion recovering `f x` from all sub-rectangular increments around
basepoint `t`. -/
theorem sum_univ_neg_one_pow_mul_subRectIncrement {N : ℕ} (f : (Fin N → ℝ) → ℝ)
    (x t : Fin N → ℝ) :
    ∑ v : Finset (Fin N), (-1 : ℝ) ^ v.card * subRectIncrement v f x t t = f x := by
  simpa using sum_powerset_neg_one_pow_mul_subRectIncrement_self Finset.univ f x t

/-- Tensor-product factorization of `subRectIncrement` for multiplicative coordinate functions
`x ↦ ∏ i, φ i (x i)`. -/
theorem subRectIncrement_prod {N : ℕ} (u : Finset (Fin N)) (φ : Fin N → ℝ → ℝ)
    (s t r : Fin N → ℝ) :
    subRectIncrement u (fun x ↦ ∏ i, φ i (x i)) s t r =
      (∏ i ∈ u, (φ i (t i) - φ i (s i))) * ∏ i ∈ uᶜ, φ i (r i) := by
  induction u using Finset.induction_on generalizing r with
  | empty => simp
  | insert j u hj ih =>
      rw [subRectIncrement_insert hj, coordDiff, ih, ih]
      have hju_compl : j ∈ uᶜ := Finset.mem_compl.mpr hj
      have herase : uᶜ.erase j = (insert j u)ᶜ := by
        ext k
        simp
      have hprod : ∀ c : ℝ,
          (∏ i ∈ uᶜ, φ i (Function.update r j c i)) =
            φ j c * ∏ i ∈ (insert j u)ᶜ, φ i (r i) := by
        intro c
        rw [← Finset.mul_prod_erase uᶜ _ hju_compl, Function.update_self, herase]
        congr 1
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hkj : k ≠ j := fun h ↦ by
          rw [h] at hk
          exact Finset.mem_compl.mp hk (Finset.mem_insert_self j u)
        simp [Function.update, hkj]
      rw [hprod (t j), hprod (s j), Finset.prod_insert hj]
      ring

/-- Tensor-product factorization of `rectIncrement` for `x ↦ ∏ i, φ i (x i)`. -/
theorem rectIncrement_prod {N : ℕ} (φ : Fin N → ℝ → ℝ) (s t : Fin N → ℝ) :
    rectIncrement (fun x ↦ ∏ i, φ i (x i)) s t = ∏ i, (φ i (t i) - φ i (s i)) := by
  simpa using subRectIncrement_prod Finset.univ φ s t s

/-- Sub-rectangular increment factorization for exponential linear functions
`x ↦ exp (∑ i, α i * x i)`. -/
theorem subRectIncrement_exp_linear {N : ℕ} (u : Finset (Fin N)) (α s t r : Fin N → ℝ) :
    subRectIncrement u (fun x ↦ Real.exp (∑ i, α i * x i)) s t r =
      (∏ i ∈ u, (Real.exp (α i * t i) - Real.exp (α i * s i))) *
        Real.exp (∑ i ∈ uᶜ, α i * r i) := by
  have hexp : (fun x : Fin N → ℝ ↦ Real.exp (∑ i, α i * x i)) =
      fun x ↦ ∏ i, Real.exp (α i * x i) := by
    ext x
    exact Real.exp_sum Finset.univ fun i ↦ α i * x i
  rw [hexp, subRectIncrement_prod u (fun i c ↦ Real.exp (α i * c)) s t r, Real.exp_sum]

/-- Full rectangular increment factorization for `x ↦ exp (∑ i, α i * x i)`. -/
theorem rectIncrement_exp_linear {N : ℕ} (α s t : Fin N → ℝ) :
    rectIncrement (fun x ↦ Real.exp (∑ i, α i * x i)) s t =
      ∏ i, (Real.exp (α i * t i) - Real.exp (α i * s i)) := by
  simpa using subRectIncrement_exp_linear Finset.univ α s t s

end RectIncrement

/-! ### Coordinatewise and mixed partial derivatives -/

section MixedPartial

/-- Coordinatewise partial derivative `∂_i f(x)` defined via the univariate `deriv` along
coordinate `i`. -/
noncomputable def coordDeriv {N : ℕ} (i : Fin N) (f : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) : ℝ :=
  deriv (fun c : ℝ ↦ f (Function.update x i c)) (x i)

theorem coordDeriv_def {N : ℕ} (i : Fin N) (f : (Fin N → ℝ) → ℝ) :
    coordDeriv i f = fun x ↦ deriv (fun c : ℝ ↦ f (Function.update x i c)) (x i) := by
  rfl

@[grind =]
theorem coordDeriv_apply {N : ℕ} (i : Fin N) (f : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    coordDeriv i f x = deriv (fun c : ℝ ↦ f (Function.update x i c)) (x i) := by
  rfl

/-- Iterated mixed partial derivative `f_{t_u}` obtained by applying `coordDeriv i` along the
elements of `u` sorted in ascending order. -/
noncomputable def mixedPartial {N : ℕ} (u : Finset (Fin N)) (f : (Fin N → ℝ) → ℝ) :
    (Fin N → ℝ) → ℝ :=
  (u.sort (· ≤ ·)).foldl (fun g i ↦ coordDeriv i g) f

theorem mixedPartial_def {N : ℕ} (u : Finset (Fin N)) (f : (Fin N → ℝ) → ℝ) :
    mixedPartial u f = (u.sort (· ≤ ·)).foldl (fun g i ↦ coordDeriv i g) f := by
  rfl

@[simp]
theorem mixedPartial_empty {N : ℕ} (f : (Fin N → ℝ) → ℝ) : mixedPartial ∅ f = f := by
  simp [mixedPartial]

@[simp]
theorem mixedPartial_singleton {N : ℕ} (i : Fin N) (f : (Fin N → ℝ) → ℝ) :
    mixedPartial {i} f = coordDeriv i f := by
  simp [mixedPartial]

private theorem sort_insert_of_gt {N : ℕ} {w : Finset (Fin N)} {m : Fin N}
    (hm : ∀ j ∈ w, j < m) :
    (insert m w).sort (· ≤ ·) = w.sort (· ≤ ·) ++ [m] := by
  refine List.Subset.antisymm_of_sortedLT ?_ ?_ (Finset.sortedLT_sort _) ?_
  · intro a ha
    rcases Finset.mem_insert.mp ((Finset.mem_sort (· ≤ ·)).mp ha) with rfl | haw
    · simp
    · exact List.mem_append_left _ ((Finset.mem_sort (· ≤ ·)).mpr haw)
  · intro a ha
    rw [Finset.mem_sort]
    rcases List.mem_append.mp ha with haw | ham
    · exact Finset.mem_insert_of_mem ((Finset.mem_sort (· ≤ ·)).mp haw)
    · rw [List.mem_singleton.mp ham]
      exact Finset.mem_insert_self m w
  · rw [List.sortedLT_iff_pairwise, List.pairwise_append]
    refine ⟨(Finset.sortedLT_sort w).pairwise, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
    rw [List.mem_singleton.mp hb]
    exact hm a ((Finset.mem_sort (· ≤ ·)).mp ha)

/-- Inserting an index `m` strictly greater than all elements of `w` applies `coordDeriv m` after
`mixedPartial w f`. -/
theorem mixedPartial_insert_of_gt {N : ℕ} {w : Finset (Fin N)} {m : Fin N}
    (hm : ∀ j ∈ w, j < m) (f : (Fin N → ℝ) → ℝ) :
    mixedPartial (insert m w) f = coordDeriv m (mixedPartial w f) := by
  rw [mixedPartial, sort_insert_of_gt hm, List.foldl_append]
  rfl

/-- Inserting an index `m` strictly smaller than all elements of `w` applies `coordDeriv m` before
`mixedPartial w`. -/
theorem mixedPartial_insert_of_lt {N : ℕ} {w : Finset (Fin N)} {m : Fin N}
    (hm : ∀ j ∈ w, m < j) (f : (Fin N → ℝ) → ℝ) :
    mixedPartial (insert m w) f = mixedPartial w (coordDeriv m f) := by
  have hnotMem : m ∉ w := fun h ↦ lt_irrefl m (hm m h)
  have hle : ∀ j ∈ w, m ≤ j := fun j hj ↦ (hm j hj).le
  rw [mixedPartial, Finset.sort_insert (· ≤ ·) hle hnotMem, List.foldl_cons]
  rfl

/-- Continuous mixed partial differentiability on a set `A` with respect to coordinate indices in
`u`: there exists an open neighborhood `U ⊇ A` on which every `mixedPartial w f` (`w ⊆ u`) is
continuous and has one-dimensional derivative `mixedPartial (insert i w) f` along each coordinate
`i ∈ u \ w`. -/
def HasContMixedPartialsOn {N : ℕ} (u : Finset (Fin N)) (f : (Fin N → ℝ) → ℝ)
    (A : Set (Fin N → ℝ)) : Prop :=
  ∃ U : Set (Fin N → ℝ), IsOpen U ∧ A ⊆ U ∧
    (∀ w ⊆ u, ContinuousOn (mixedPartial w f) U) ∧
    (∀ w ⊆ u, ∀ i ∈ u, i ∉ w → ∀ x ∈ U,
      HasDerivAt (fun c ↦ mixedPartial w f (Function.update x i c))
        (mixedPartial (insert i w) f x) (x i))

theorem hasContMixedPartialsOn_def {N : ℕ} (u : Finset (Fin N)) (f : (Fin N → ℝ) → ℝ)
    (A : Set (Fin N → ℝ)) :
    HasContMixedPartialsOn u f A =
      ∃ U : Set (Fin N → ℝ), IsOpen U ∧ A ⊆ U ∧
        (∀ w ⊆ u, ContinuousOn (mixedPartial w f) U) ∧
        (∀ w ⊆ u, ∀ i ∈ u, i ∉ w → ∀ x ∈ U,
          HasDerivAt (fun c ↦ mixedPartial w f (Function.update x i c))
            (mixedPartial (insert i w) f x) (x i)) := by
  rfl

theorem hasContMixedPartialsOn_iff {N : ℕ} {u : Finset (Fin N)} {f : (Fin N → ℝ) → ℝ}
    {A : Set (Fin N → ℝ)} :
    HasContMixedPartialsOn u f A ↔
      ∃ U : Set (Fin N → ℝ), IsOpen U ∧ A ⊆ U ∧
        (∀ w ⊆ u, ContinuousOn (mixedPartial w f) U) ∧
        (∀ w ⊆ u, ∀ i ∈ u, i ∉ w → ∀ x ∈ U,
          HasDerivAt (fun c ↦ mixedPartial w f (Function.update x i c))
            (mixedPartial (insert i w) f x) (x i)) := by
  rfl

theorem HasContMixedPartialsOn.mono_set {N : ℕ} {u : Finset (Fin N)} {f : (Fin N → ℝ) → ℝ}
    {A B : Set (Fin N → ℝ)} (hf : HasContMixedPartialsOn u f A) (hBA : B ⊆ A) :
    HasContMixedPartialsOn u f B := by
  obtain ⟨U, hUopen, hAU, hcont, hderiv⟩ := hf
  exact ⟨U, hUopen, hBA.trans hAU, hcont, hderiv⟩

theorem HasContMixedPartialsOn.mono_finset {N : ℕ} {u v : Finset (Fin N)} {f : (Fin N → ℝ) → ℝ}
    {A : Set (Fin N → ℝ)} (hf : HasContMixedPartialsOn u f A) (hvu : v ⊆ u) :
    HasContMixedPartialsOn v f A := by
  obtain ⟨U, hUopen, hAU, hcont, hderiv⟩ := hf
  exact ⟨U, hUopen, hAU, fun w hw ↦ hcont w (hw.trans hvu),
    fun w hw i hi hiw x hx ↦ hderiv w (hw.trans hvu) i (hvu hi) hiw x hx⟩

theorem HasContMixedPartialsOn.continuousOn_mixedPartial {N : ℕ} {u : Finset (Fin N)}
    {f : (Fin N → ℝ) → ℝ} {A : Set (Fin N → ℝ)} (hf : HasContMixedPartialsOn u f A)
    {w : Finset (Fin N)} (hw : w ⊆ u) :
    ContinuousOn (mixedPartial w f) A := by
  obtain ⟨U, _, hAU, hcont, _⟩ := hf
  exact (hcont w hw).mono hAU

theorem HasContMixedPartialsOn.continuousOn {N : ℕ} {u : Finset (Fin N)} {f : (Fin N → ℝ) → ℝ}
    {A : Set (Fin N → ℝ)} (hf : HasContMixedPartialsOn u f A) :
    ContinuousOn f A := by
  simpa using hf.continuousOn_mixedPartial (Finset.empty_subset u)

theorem HasContMixedPartialsOn.hasDerivAt_mixedPartial {N : ℕ} {u : Finset (Fin N)}
    {f : (Fin N → ℝ) → ℝ} {A : Set (Fin N → ℝ)} (hf : HasContMixedPartialsOn u f A)
    {w : Finset (Fin N)} (hw : w ⊆ u) {i : Fin N} (hi : i ∈ u) (hiw : i ∉ w)
    {x : Fin N → ℝ} (hx : x ∈ A) :
    HasDerivAt (fun c ↦ mixedPartial w f (Function.update x i c))
      (mixedPartial (insert i w) f x) (x i) := by
  obtain ⟨U, _, hAU, _, hderiv⟩ := hf
  exact hderiv w hw i hi hiw x (hAU hx)

theorem HasContMixedPartialsOn.coordDeriv_mixedPartial_eq {N : ℕ} {u : Finset (Fin N)}
    {f : (Fin N → ℝ) → ℝ} {A : Set (Fin N → ℝ)} (hf : HasContMixedPartialsOn u f A)
    {w : Finset (Fin N)} (hw : w ⊆ u) {i : Fin N} (hi : i ∈ u) (hiw : i ∉ w)
    {x : Fin N → ℝ} (hx : x ∈ A) :
    coordDeriv i (mixedPartial w f) x = mixedPartial (insert i w) f x :=
  (hf.hasDerivAt_mixedPartial hw hi hiw hx).deriv

private theorem eventually_update_mem_of_isOpen {N : ℕ} {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {x : Fin N → ℝ} (hx : x ∈ U) (i : Fin N) :
    ∀ᶠ c : ℝ in nhds (x i), Function.update x i c ∈ U := by
  have hcont : Continuous (fun c : ℝ ↦ Function.update x i c) :=
    continuous_const.update i continuous_id
  have hmem : x i ∈ (fun c : ℝ ↦ Function.update x i c) ⁻¹' U := by
    simpa [Function.update_self] using hx
  exact (hU.preimage hcont).mem_nhds hmem

/-- General identification principle for mixed partial derivatives: if a family `D w` agrees with
`f` at `w = ∅` on an open set `U` and satisfies the coordinatewise derivative recursion for all
`w ⊆ u` and `i ∈ u \ w`, then `mixedPartial w f` coincides with `D w` on `U` for every `w ⊆ u`. -/
theorem mixedPartial_eq_of_family {N : ℕ} {u : Finset (Fin N)} {f : (Fin N → ℝ) → ℝ}
    {U : Set (Fin N → ℝ)} (hU : IsOpen U) {D : Finset (Fin N) → (Fin N → ℝ) → ℝ}
    (h0 : ∀ x ∈ U, D ∅ x = f x)
    (hstep : ∀ w ⊆ u, ∀ i ∈ u, i ∉ w → ∀ x ∈ U,
      HasDerivAt (fun c ↦ D w (Function.update x i c)) (D (insert i w) x) (x i)) :
    ∀ w ⊆ u, ∀ x ∈ U, mixedPartial w f x = D w x := by
  intro w
  induction hn : w.card generalizing w with
  | zero =>
      rw [Finset.card_eq_zero.mp hn]
      intro _ x hx
      simpa using (h0 x hx).symm
  | succ k ih =>
      intro hwu x hx
      have hw_ne : w.Nonempty := Finset.card_pos.mp (by omega)
      let m : Fin N := w.max' hw_ne
      have hm_mem : m ∈ w := w.max'_mem hw_ne
      let w' : Finset (Fin N) := w.erase m
      have hm_notMem : m ∉ w' := Finset.notMem_erase m w
      have hw_eq : insert m w' = w := Finset.insert_erase hm_mem
      have hm_gt : ∀ j ∈ w', j < m := by
        intro j hj
        have hj_mem : j ∈ w := Finset.mem_of_mem_erase hj
        have hj_ne : j ≠ m := Finset.ne_of_mem_erase hj
        exact lt_of_le_of_ne (w.le_max' j hj_mem) hj_ne
      have hw'_card : w'.card = k := by
        rw [Finset.card_erase_of_mem hm_mem, hn]
        rfl
      have hw'_sub : w' ⊆ u := (Finset.erase_subset m w).trans hwu
      have hm_u : m ∈ u := hwu hm_mem
      have hev : (fun c ↦ mixedPartial w' f (Function.update x m c)) =ᶠ[nhds (x m)]
          fun c ↦ D w' (Function.update x m c) := by
        filter_upwards [eventually_update_mem_of_isOpen hU hx m] with c hc
        exact ih w' hw'_card hw'_sub (Function.update x m c) hc
      have hderiv_w' : HasDerivAt (fun c ↦ mixedPartial w' f (Function.update x m c))
          (D w x) (x m) := by
        rw [← hw_eq]
        exact (hstep w' hw'_sub m hm_u hm_notMem x hx).congr_of_eventuallyEq hev
      rw [← hw_eq, mixedPartial_insert_of_gt hm_gt, coordDeriv, hderiv_w'.deriv, hw_eq]

/-- General constructor for `HasContMixedPartialsOn`: exhibiting an open neighborhood `U ⊇ A` and
a continuous candidate family `D` satisfying the coordinate derivative recursion proves
`HasContMixedPartialsOn u f A`. -/
theorem hasContMixedPartialsOn_of_family {N : ℕ} {u : Finset (Fin N)} {f : (Fin N → ℝ) → ℝ}
    {A U : Set (Fin N → ℝ)} (hU : IsOpen U) (hAU : A ⊆ U)
    {D : Finset (Fin N) → (Fin N → ℝ) → ℝ}
    (h0 : ∀ x ∈ U, D ∅ x = f x)
    (hcont : ∀ w ⊆ u, ContinuousOn (D w) U)
    (hstep : ∀ w ⊆ u, ∀ i ∈ u, i ∉ w → ∀ x ∈ U,
      HasDerivAt (fun c ↦ D w (Function.update x i c)) (D (insert i w) x) (x i)) :
    HasContMixedPartialsOn u f A := by
  have heq := mixedPartial_eq_of_family hU h0 hstep
  refine ⟨U, hU, hAU, ?_, ?_⟩
  · intro w hwu
    exact (hcont w hwu).congr fun x hx ↦ heq w hwu x hx
  · intro w hwu i hiu hiw x hx
    have hev : (fun c ↦ mixedPartial w f (Function.update x i c)) =ᶠ[nhds (x i)]
        fun c ↦ D w (Function.update x i c) := by
      filter_upwards [eventually_update_mem_of_isOpen hU hx i] with c hc
      exact heq w hwu (Function.update x i c) hc
    have hins_sub : insert i w ⊆ u := Finset.insert_subset hiu hwu
    rw [heq (insert i w) hins_sub x hx]
    exact (hstep w hwu i hiu hiw x hx).congr_of_eventuallyEq hev

/-- Under continuous mixed partial differentiability on `u ∪ v` for disjoint `u` and `v`,
`mixedPartial u f` retains continuous mixed partial derivatives along `v`. -/
theorem HasContMixedPartialsOn.mixedPartial_disjoint {N : ℕ} {u v : Finset (Fin N)}
    {f : (Fin N → ℝ) → ℝ} {A : Set (Fin N → ℝ)}
    (hf : HasContMixedPartialsOn (u ∪ v) f A) (huv : Disjoint u v) :
    HasContMixedPartialsOn v (mixedPartial u f) A := by
  obtain ⟨U, hU, hAU, hcont, hderiv⟩ := hf
  refine hasContMixedPartialsOn_of_family hU hAU (D := fun w ↦ mixedPartial (u ∪ w) f)
    (fun x _ ↦ by simp)
    (fun w hw ↦ hcont (u ∪ w) (Finset.union_subset_union_right hw))
    (fun w hw i hiv hiw x hx ↦ ?_)
  have hiu : i ∉ u := Finset.disjoint_right.mp huv hiv
  have hi_union : i ∉ u ∪ w := by simp [hiu, hiw]
  have hsub : u ∪ w ⊆ u ∪ v := Finset.union_subset_union_right hw
  have hi_mem : i ∈ u ∪ v := Finset.mem_union_right u hiv
  rw [Finset.union_insert]
  exact hderiv (u ∪ w) hsub i hi_mem hi_union x hx

/-- Disjoint-subset composition law for mixed partial derivatives: if `f` has continuous mixed
partials on `u ∪ v` with `Disjoint u v`, then `mixedPartial v (mixedPartial u f)` agrees with
`mixedPartial (u ∪ v) f` on `A`. -/
theorem mixedPartial_disjoint_union {N : ℕ} {u v : Finset (Fin N)} {f : (Fin N → ℝ) → ℝ}
    {A : Set (Fin N → ℝ)} (hf : HasContMixedPartialsOn (u ∪ v) f A) (huv : Disjoint u v) :
    ∀ x ∈ A, mixedPartial v (mixedPartial u f) x = mixedPartial (u ∪ v) f x := by
  obtain ⟨U, hU, hAU, _, hderiv⟩ := hf
  have heq := mixedPartial_eq_of_family (u := v) (f := mixedPartial u f) hU
    (D := fun w ↦ mixedPartial (u ∪ w) f) (fun x _ ↦ by simp) (fun w hw i hiv hiw x hx ↦ by
      have hiu : i ∉ u := Finset.disjoint_right.mp huv hiv
      have hi_union : i ∉ u ∪ w := by simp [hiu, hiw]
      have hsub : u ∪ w ⊆ u ∪ v := Finset.union_subset_union_right hw
      have hi_mem : i ∈ u ∪ v := Finset.mem_union_right u hiv
      rw [Finset.union_insert]
      exact hderiv (u ∪ w) hsub i hi_mem hi_union x hx)
  exact fun x hx ↦ heq v (Finset.Subset.refl v) x (hAU hx)

/-- Mixed partial derivative of a constant function: equal to `c` for `w = ∅` and `0` for every
nonempty index set `w`. -/
theorem mixedPartial_const {N : ℕ} (w : Finset (Fin N)) (c : ℝ) :
    mixedPartial w (fun _ ↦ c) = if w = ∅ then (fun _ ↦ c) else fun _ ↦ 0 := by
  ext x
  have heq := mixedPartial_eq_of_family (u := w) (f := fun _ ↦ c) isOpen_univ
    (D := fun q ↦ if q = ∅ then (fun _ ↦ c) else fun _ ↦ 0) (fun _ _ ↦ by simp)
    (fun q _ i _ _ y _ ↦ by
      have hne : insert i q ≠ ∅ := Finset.insert_ne_empty i q
      simp only [hne, ↓reduceIte]
      by_cases hq : q = ∅
      · subst hq
        simpa using hasDerivAt_const (y i) c
      · simpa [hq] using hasDerivAt_const (y i) (0 : ℝ))
  exact heq w (Finset.Subset.refl w) x trivial

/-- Constant functions have continuous mixed partial derivatives of every order on any set. -/
theorem hasContMixedPartialsOn_const {N : ℕ} (u : Finset (Fin N)) (c : ℝ)
    (A : Set (Fin N → ℝ)) :
    HasContMixedPartialsOn u (fun _ ↦ c) A := by
  refine hasContMixedPartialsOn_of_family isOpen_univ (Set.subset_univ A)
    (D := fun q ↦ if q = ∅ then (fun _ ↦ c) else fun _ ↦ 0) (fun _ _ ↦ by simp)
    (fun q _ ↦ by
      by_cases hq : q = ∅ <;> simp only [hq, ↓reduceIte] <;> exact continuousOn_const)
    (fun q _ i _ _ y _ ↦ ?_)
  have hne : insert i q ≠ ∅ := Finset.insert_ne_empty i q
  simp only [hne, ↓reduceIte]
  by_cases hq : q = ∅
  · subst hq
    simpa using hasDerivAt_const (y i) c
  · simpa [hq] using hasDerivAt_const (y i) (0 : ℝ)

theorem mixedPartial_const_mul {N : ℕ} {u : Finset (Fin N)} {f : (Fin N → ℝ) → ℝ}
    {A : Set (Fin N → ℝ)} (hf : HasContMixedPartialsOn u f A) (c : ℝ)
    {w : Finset (Fin N)} (hw : w ⊆ u) {x : Fin N → ℝ} (hx : x ∈ A) :
    mixedPartial w (fun y ↦ c * f y) x = c * mixedPartial w f x := by
  obtain ⟨U, hU, hAU, _, hderiv⟩ := hf
  exact mixedPartial_eq_of_family (u := u) hU (D := fun q y ↦ c * mixedPartial q f y)
    (fun _ _ ↦ by simp)
    (fun q hqu i hiu hiq y hy ↦ (hderiv q hqu i hiu hiq y hy).const_mul c) w hw x (hAU hx)

theorem HasContMixedPartialsOn.const_mul {N : ℕ} {u : Finset (Fin N)} {f : (Fin N → ℝ) → ℝ}
    {A : Set (Fin N → ℝ)} (hf : HasContMixedPartialsOn u f A) (c : ℝ) :
    HasContMixedPartialsOn u (fun x ↦ c * f x) A := by
  obtain ⟨U, hU, hAU, hcont, hderiv⟩ := hf
  exact hasContMixedPartialsOn_of_family hU hAU (D := fun q y ↦ c * mixedPartial q f y)
    (fun _ _ ↦ by simp)
    (fun q hqu ↦ continuousOn_const.mul (hcont q hqu))
    (fun q hqu i hiu hiq y hy ↦ (hderiv q hqu i hiu hiq y hy).const_mul c)

theorem mixedPartial_neg {N : ℕ} {u : Finset (Fin N)} {f : (Fin N → ℝ) → ℝ}
    {A : Set (Fin N → ℝ)} (hf : HasContMixedPartialsOn u f A)
    {w : Finset (Fin N)} (hw : w ⊆ u) {x : Fin N → ℝ} (hx : x ∈ A) :
    mixedPartial w (fun y ↦ -f y) x = -mixedPartial w f x := by
  simpa using mixedPartial_const_mul hf (-1) hw hx

theorem HasContMixedPartialsOn.neg {N : ℕ} {u : Finset (Fin N)} {f : (Fin N → ℝ) → ℝ}
    {A : Set (Fin N → ℝ)} (hf : HasContMixedPartialsOn u f A) :
    HasContMixedPartialsOn u (fun x ↦ -f x) A := by
  simpa using hf.const_mul (-1)

theorem mixedPartial_add {N : ℕ} {u : Finset (Fin N)} {f g : (Fin N → ℝ) → ℝ}
    {A : Set (Fin N → ℝ)} (hf : HasContMixedPartialsOn u f A)
    (hg : HasContMixedPartialsOn u g A) {w : Finset (Fin N)} (hw : w ⊆ u)
    {x : Fin N → ℝ} (hx : x ∈ A) :
    mixedPartial w (fun y ↦ f y + g y) x = mixedPartial w f x + mixedPartial w g x := by
  obtain ⟨U₁, hU₁, hAU₁, _, hderiv₁⟩ := hf
  obtain ⟨U₂, hU₂, hAU₂, _, hderiv₂⟩ := hg
  exact mixedPartial_eq_of_family (u := u) (hU₁.inter hU₂)
    (D := fun q y ↦ mixedPartial q f y + mixedPartial q g y) (fun _ _ ↦ by simp)
    (fun q hqu i hiu hiq y hy ↦
      (hderiv₁ q hqu i hiu hiq y hy.1).add (hderiv₂ q hqu i hiu hiq y hy.2))
    w hw x ⟨hAU₁ hx, hAU₂ hx⟩

theorem HasContMixedPartialsOn.add {N : ℕ} {u : Finset (Fin N)} {f g : (Fin N → ℝ) → ℝ}
    {A : Set (Fin N → ℝ)} (hf : HasContMixedPartialsOn u f A)
    (hg : HasContMixedPartialsOn u g A) :
    HasContMixedPartialsOn u (fun x ↦ f x + g x) A := by
  obtain ⟨U₁, hU₁, hAU₁, hcont₁, hderiv₁⟩ := hf
  obtain ⟨U₂, hU₂, hAU₂, hcont₂, hderiv₂⟩ := hg
  exact hasContMixedPartialsOn_of_family (hU₁.inter hU₂) (Set.subset_inter hAU₁ hAU₂)
    (D := fun q y ↦ mixedPartial q f y + mixedPartial q g y) (fun _ _ ↦ by simp)
    (fun q hqu ↦ ((hcont₁ q hqu).mono Set.inter_subset_left).add
      ((hcont₂ q hqu).mono Set.inter_subset_right))
    (fun q hqu i hiu hiq y hy ↦
      (hderiv₁ q hqu i hiu hiq y hy.1).add (hderiv₂ q hqu i hiu hiq y hy.2))

theorem mixedPartial_sub {N : ℕ} {u : Finset (Fin N)} {f g : (Fin N → ℝ) → ℝ}
    {A : Set (Fin N → ℝ)} (hf : HasContMixedPartialsOn u f A)
    (hg : HasContMixedPartialsOn u g A) {w : Finset (Fin N)} (hw : w ⊆ u)
    {x : Fin N → ℝ} (hx : x ∈ A) :
    mixedPartial w (fun y ↦ f y - g y) x = mixedPartial w f x - mixedPartial w g x := by
  simp only [sub_eq_add_neg]
  rw [mixedPartial_add hf hg.neg hw hx, mixedPartial_neg hg hw hx]

theorem HasContMixedPartialsOn.sub {N : ℕ} {u : Finset (Fin N)} {f g : (Fin N → ℝ) → ℝ}
    {A : Set (Fin N → ℝ)} (hf : HasContMixedPartialsOn u f A)
    (hg : HasContMixedPartialsOn u g A) :
    HasContMixedPartialsOn u (fun x ↦ f x - g x) A := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

private theorem continuousOn_finset_sum_aux {ι X : Type*} [TopologicalSpace X] (I : Finset ι)
    {F : ι → X → ℝ} {U : Set X} (hF : ∀ k ∈ I, ContinuousOn (F k) U) :
    ContinuousOn (fun x ↦ ∑ k ∈ I, F k x) U := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a I ha ih =>
      have ha_cont := hF a (Finset.mem_insert_self a I)
      have hI_cont := ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)
      have hfun : (fun x ↦ ∑ k ∈ insert a I, F k x) = fun x ↦ F a x + ∑ k ∈ I, F k x :=
        funext fun _ ↦ Finset.sum_insert ha
      rw [hfun]
      exact ha_cont.add hI_cont

private theorem leibniz_hasDerivAt_step {N : ℕ} {u w : Finset (Fin N)} {f g : (Fin N → ℝ) → ℝ}
    {U₁ U₂ : Set (Fin N → ℝ)}
    (hderiv₁ : ∀ q ⊆ u, ∀ i ∈ u, i ∉ q → ∀ y ∈ U₁,
      HasDerivAt (fun c ↦ mixedPartial q f (Function.update y i c))
        (mixedPartial (insert i q) f y) (y i))
    (hderiv₂ : ∀ q ⊆ u, ∀ i ∈ u, i ∉ q → ∀ y ∈ U₂,
      HasDerivAt (fun c ↦ mixedPartial q g (Function.update y i c))
        (mixedPartial (insert i q) g y) (y i))
    (hw : w ⊆ u) {i : Fin N} (hi : i ∈ u) (hiw : i ∉ w) {y : Fin N → ℝ} (hy : y ∈ U₁ ∩ U₂) :
    HasDerivAt
      (fun c ↦ ∑ q ∈ w.powerset,
        mixedPartial q f (Function.update y i c) *
          mixedPartial (w \ q) g (Function.update y i c))
      (∑ q ∈ (insert i w).powerset,
        mixedPartial q f y * mixedPartial (insert i w \ q) g y) (y i) := by
  have hsum := HasDerivAt.fun_sum fun q hq ↦ by
    have hqw : q ⊆ w := Finset.mem_powerset.mp hq
    have hqu : q ⊆ u := hqw.trans hw
    have hiq : i ∉ q := fun h ↦ hiw (hqw h)
    have hdiff_u : w \ q ⊆ u := sdiff_le.trans hw
    have hi_diff : i ∉ w \ q := fun h ↦ hiw (Finset.mem_sdiff.mp h).1
    exact (hderiv₁ q hqu i hi hiq y hy.1).mul (hderiv₂ (w \ q) hdiff_u i hi hi_diff y hy.2)
  refine hsum.congr_deriv ?_
  rw [Finset.sum_powerset_insert hiw, Finset.sum_add_distrib, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hiq : i ∉ q := fun h ↦ hiw (Finset.mem_powerset.mp hq h)
    have hsdiff : insert i w \ q = insert i (w \ q) := by
      ext k
      by_cases hki : k = i
      · subst hki
        simp [hiq]
      · simp [hki]
    rw [hsdiff, Function.update_eq_self]
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hsdiff : insert i w \ insert i q = w \ q := by
      ext k
      by_cases hki : k = i
      · subst hki
        simp [hiw]
      · simp [hki]
    rw [hsdiff, Function.update_eq_self]

/-- Multivariate Leibniz product rule: if `f` and `g` have continuous mixed partials along `u` on
`A`, then for every `w ⊆ u` and `x ∈ A`,
`mixedPartial w (f * g) x = ∑_{q ⊆ w} mixedPartial q f x * mixedPartial (w \ q) g x`. -/
theorem mixedPartial_mul_eq_sum {N : ℕ} {u : Finset (Fin N)} {f g : (Fin N → ℝ) → ℝ}
    {A : Set (Fin N → ℝ)} (hf : HasContMixedPartialsOn u f A)
    (hg : HasContMixedPartialsOn u g A) {w : Finset (Fin N)} (hw : w ⊆ u)
    {x : Fin N → ℝ} (hx : x ∈ A) :
    mixedPartial w (fun y ↦ f y * g y) x =
      ∑ q ∈ w.powerset, mixedPartial q f x * mixedPartial (w \ q) g x := by
  obtain ⟨U₁, hU₁, hAU₁, _, hderiv₁⟩ := hf
  obtain ⟨U₂, hU₂, hAU₂, _, hderiv₂⟩ := hg
  exact mixedPartial_eq_of_family (u := u) (hU₁.inter hU₂)
    (D := fun r y ↦ ∑ q ∈ r.powerset, mixedPartial q f y * mixedPartial (r \ q) g y)
    (fun _ _ ↦ by simp)
    (fun r hru i hiu hir y hy ↦ leibniz_hasDerivAt_step hderiv₁ hderiv₂ hru hiu hir hy)
    w hw x ⟨hAU₁ hx, hAU₂ hx⟩

/-- Product closure of `HasContMixedPartialsOn`: the pointwise product of two functions with
continuous mixed partials along `u` also has continuous mixed partials along `u`. -/
theorem HasContMixedPartialsOn.mul {N : ℕ} {u : Finset (Fin N)} {f g : (Fin N → ℝ) → ℝ}
    {A : Set (Fin N → ℝ)} (hf : HasContMixedPartialsOn u f A)
    (hg : HasContMixedPartialsOn u g A) :
    HasContMixedPartialsOn u (fun x ↦ f x * g x) A := by
  obtain ⟨U₁, hU₁, hAU₁, hcont₁, hderiv₁⟩ := hf
  obtain ⟨U₂, hU₂, hAU₂, hcont₂, hderiv₂⟩ := hg
  refine hasContMixedPartialsOn_of_family (hU₁.inter hU₂) (Set.subset_inter hAU₁ hAU₂)
    (D := fun r y ↦ ∑ q ∈ r.powerset, mixedPartial q f y * mixedPartial (r \ q) g y)
    (fun _ _ ↦ by simp) (fun r hru ↦ ?_)
    (fun r hru i hiu hir y hy ↦ leibniz_hasDerivAt_step hderiv₁ hderiv₂ hru hiu hir hy)
  refine continuousOn_finset_sum_aux r.powerset fun q hq ↦ ?_
  have hqr : q ⊆ r := Finset.mem_powerset.mp hq
  exact ((hcont₁ q (hqr.trans hru)).mono Set.inter_subset_left).mul
    ((hcont₂ (r \ q) (sdiff_le.trans hru)).mono Set.inter_subset_right)

private theorem hasDerivAt_exp_linear_step {N : ℕ} (α : Fin N → ℝ) (w : Finset (Fin N))
    {i : Fin N} (hiw : i ∉ w) (x : Fin N → ℝ) :
    HasDerivAt
      (fun c ↦ (∏ j ∈ w, α j) * Real.exp (∑ j, α j * Function.update x i c j))
      ((∏ j ∈ insert i w, α j) * Real.exp (∑ j, α j * x j)) (x i) := by
  have hlin_eq : ∀ c : ℝ,
      (∑ j, α j * Function.update x i c j) =
        α i * c + ∑ j ∈ Finset.univ.erase i, α j * x j := by
    intro c
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp [Function.update, hji]
  have hlin : HasDerivAt (fun c : ℝ ↦ ∑ j, α j * Function.update x i c j) (α i) (x i) := by
    simp_rw [hlin_eq]
    simpa using ((hasDerivAt_id (x i)).const_mul (α i)).add_const
      (∑ j ∈ Finset.univ.erase i, α j * x j)
  have hexp : HasDerivAt (fun c : ℝ ↦ Real.exp (∑ j, α j * Function.update x i c j))
      (Real.exp (∑ j, α j * x j) * α i) (x i) := by
    simpa [Function.update_self] using hlin.exp
  refine (hexp.const_mul (∏ j ∈ w, α j)).congr_deriv ?_
  rw [Finset.prod_insert hiw]
  ring

/-- Mixed partial derivative formula for an exponential linear function
`x ↦ exp (∑ i, α i * x i)`. -/
theorem mixedPartial_exp_linear {N : ℕ} (w : Finset (Fin N)) (α : Fin N → ℝ) (x : Fin N → ℝ) :
    mixedPartial w (fun y ↦ Real.exp (∑ i, α i * y i)) x =
      (∏ i ∈ w, α i) * Real.exp (∑ i, α i * x i) := by
  have heq := mixedPartial_eq_of_family (u := w) (f := fun y ↦ Real.exp (∑ i, α i * y i))
    isOpen_univ (D := fun q y ↦ (∏ i ∈ q, α i) * Real.exp (∑ i, α i * y i))
    (fun _ _ ↦ by simp) (fun q _ i _ hiq y _ ↦ hasDerivAt_exp_linear_step α q hiq y)
  exact heq w (Finset.Subset.refl w) x trivial

/-- Exponential linear functions `x ↦ exp (∑ i, α i * x i)` have continuous mixed partial
derivatives of every order on every set `A`. -/
theorem hasContMixedPartialsOn_exp_linear {N : ℕ} (u : Finset (Fin N)) (α : Fin N → ℝ)
    (A : Set (Fin N → ℝ)) :
    HasContMixedPartialsOn u (fun x ↦ Real.exp (∑ i, α i * x i)) A := by
  refine hasContMixedPartialsOn_of_family isOpen_univ (Set.subset_univ A)
    (D := fun q y ↦ (∏ i ∈ q, α i) * Real.exp (∑ i, α i * y i))
    (fun _ _ ↦ by simp) (fun q _ ↦ ?_)
    (fun q _ i _ hiq y _ ↦ hasDerivAt_exp_linear_step α q hiq y)
  refine continuousOn_const.mul (Real.continuous_exp.comp_continuousOn ?_)
  exact continuousOn_finset_sum_aux Finset.univ fun i _ ↦
    continuousOn_const.mul (continuous_apply i).continuousOn

/-- One-coordinate fundamental theorem of calculus for mixed partial derivatives on an oriented
hyperrectangle: integrating `mixedPartial (insert i w) f` along coordinate `i` from `s i` to `t i`
equals `coordDiff i (s i) (t i)` of `mixedPartial w f` at any `x ∈ hyperrect (s ⊓ t) (s ⊔ t)`. -/
theorem intervalIntegral_mixedPartial_insert_eq_coordDiff {N : ℕ} {u w : Finset (Fin N)}
    {i : Fin N} {f : (Fin N → ℝ) → ℝ} {s t x : Fin N → ℝ}
    (hf : HasContMixedPartialsOn u f (hyperrect (s ⊓ t) (s ⊔ t)))
    (hiw : i ∉ w) (hins : insert i w ⊆ u) (hx : x ∈ hyperrect (s ⊓ t) (s ⊔ t)) :
    (∫ c in s i..t i, mixedPartial (insert i w) f (Function.update x i c)) =
      coordDiff i (s i) (t i) (mixedPartial w f) x := by
  have hw : w ⊆ u := (Finset.subset_insert i w).trans hins
  have hi : i ∈ u := hins (Finset.mem_insert_self i w)
  have hderiv : ∀ c ∈ Set.uIcc (s i) (t i),
      HasDerivAt (fun y ↦ mixedPartial w f (Function.update x i y))
        (mixedPartial (insert i w) f (Function.update x i c)) c := by
    intro c hc
    have hxc : Function.update x i c ∈ hyperrect (s ⊓ t) (s ⊔ t) :=
      update_mem_hyperrect_inf_sup hx i hc
    have hd := hf.hasDerivAt_mixedPartial hw hi hiw hxc
    simpa [Function.update_self] using hd
  have hcont : ContinuousOn
      (fun c ↦ mixedPartial (insert i w) f (Function.update x i c))
      (Set.uIcc (s i) (t i)) := by
    have hupd_cont : Continuous (fun c : ℝ ↦ Function.update x i c) :=
      continuous_const.update i continuous_id
    exact (hf.continuousOn_mixedPartial hins).comp hupd_cont.continuousOn
      fun c hc ↦ update_mem_hyperrect_inf_sup hx i hc
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable

/-- Ordered-endpoint specialization of `intervalIntegral_mixedPartial_insert_eq_coordDiff` when
`s ≤ t` componentwise and `x ∈ hyperrect s t`. -/
theorem intervalIntegral_mixedPartial_insert_eq_coordDiff_of_le {N : ℕ} {u w : Finset (Fin N)}
    {i : Fin N} {f : (Fin N → ℝ) → ℝ} {s t x : Fin N → ℝ} (hst : ∀ j, s j ≤ t j)
    (hf : HasContMixedPartialsOn u f (hyperrect s t))
    (hiw : i ∉ w) (hins : insert i w ⊆ u) (hx : x ∈ hyperrect s t) :
    (∫ c in s i..t i, mixedPartial (insert i w) f (Function.update x i c)) =
      coordDiff i (s i) (t i) (mixedPartial w f) x := by
  have hinf : s ⊓ t = s := inf_eq_left.mpr hst
  have hsup : s ⊔ t = t := sup_eq_right.mpr hst
  refine intervalIntegral_mixedPartial_insert_eq_coordDiff ?_ hiw hins ?_
  · rwa [hinf, hsup]
  · rwa [hinf, hsup]

end MixedPartial

end Papers.arxiv_2511_11110

end
