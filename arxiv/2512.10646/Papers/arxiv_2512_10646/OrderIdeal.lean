module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Monod, "Eigenfunctionals for
   positive operators", arXiv:2512.10646, https://arxiv.org/abs/2512.10646v5. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.Algebra.Module.Submodule.Order
public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Data.Set.Countable
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Order.Interval.Set.OrdConnected
public import Papers.arxiv_2512_10646.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Order

/-!
# Order Ideals, Non-Singular Ordered Vector Spaces, and Positive Operator Orbits

This module develops the algebraic and order-theoretic foundations for eigenfunctionals of positive
linear operators and commutative semigroups of positive linear maps on ordered real vector spaces:

1. **Non-singular ordered modules (`Order.IsNonsingular`)**:
   concrete instances on `ℝ`, `ι → ℝ`, and `ι →₀ ℝ` (Schaefer's locally convex criterion
   `Order.isNonsingular_of_locallyConvexSpace` lives in `NonsingularLocallyConvex`, and
   `Order.instIsNonsingularBoundedContinuousFunction` for `α →ᵇ ℝ` lives in `Counterexamples`).
2. **Order-ideal subspaces (`orderIdeal`)**:
   explicit finite-sum interval characterization `(*)` for subsets of the positive cone,
   simultaneous domination of finite families, generating positive cone and proper algebraic dual
   cone properties, directed unions, and cofinality of `Submodule.span ℝ A` in `orderIdeal A`
   (Kantorovich's positive linear extension theorems `kantorovich_extension` and
   `exists_positiveLinearMap_extension_orderIdeal` live in `Kantorovich`).
3. **Single-operator, monoid, and semigroup orbits and orbit ideals**:
   positive restrictions, countable-closure exhaustion, and the `powersSubmonoid` /
   `powersSubsemigroup` bridges connecting single positive operators to commutative monoids and
   semigroups.

## Main declarations

All declarations live in `Papers.arxiv_2512_10646`:

* `Order.exists_positiveLinearMap_pos`, `Order.instIsNonsingularReal`,
  `Order.instIsNonsingularPi`, `Order.instIsNonsingularFinsupp` (with
  `Order.isNonsingular_of_locallyConvexSpace` in `NonsingularLocallyConvex` and
  `Order.instIsNonsingularBoundedContinuousFunction` in `Counterexamples`).
* `mem_orderIdeal_iff_exists_list`, `mem_orderIdeal_iff_exists_fin`,
  `exists_fin_sum_bounds_of_mem_orderIdeal`, `exists_mem_span_le_of_mem_orderIdeal`,
  `span_nonneg_orderIdeal_eq_top`, `eq_zero_of_dual_nonneg_of_neg_nonneg`,
  `mem_orderIdeal_iUnion_of_directed` (with `kantorovich_extension` and
  `exists_positiveLinearMap_extension_orderIdeal` in `Kantorovich`).
* `semigroupOrbitIdeal_eq_orderIdeal_image_of_mem`, `orbit_nonneg`, `monoidOrbit_nonneg`,
  `mapsTo_orbitIdeal`, `restrictOrbitIdeal`, `mapsTo_monoidOrbitIdeal`, `restrictMonoidOrbitIdeal`,
  `restrictSemigroupOrbitIdeal`, `powersSubmonoid_monotone`, `monoidOrbit_powersSubmonoid_eq_orbit`,
  `monoidOrbitIdeal_powersSubmonoid_eq_orbitIdeal`, `semigroupOrbit_powersSubsemigroup_eq_orbit`,
  `powersSubsemigroup_monotone`, `semigroupOrbitIdeal_powersSubsemigroup_eq_orbitIdeal`,
  `countable_submonoid_closure`.

## Source correspondence

* `eigenform_final.tex` (`arXiv:2512.10646v5`):
  * Section 1 (`\label{thm:KR}`, lines
    231–233): concrete non-singular instances (`Order.instIsNonsingularReal`,
    `Order.instIsNonsingularPi`, `Order.instIsNonsingularFinsupp`).
  * Section 2 (`\label{sec:proofs}`, equation `(*)` and lines 320–325, 357–364, 385–387,
    486): `mem_orderIdeal_iff_exists_fin`, `exists_fin_sum_bounds_of_mem_orderIdeal`,
    `span_nonneg_orderIdeal_eq_top`, `eq_zero_of_dual_nonneg_of_neg_nonneg`,
    `exists_mem_span_le_of_mem_orderIdeal`, `mapsTo_monoidOrbitIdeal`,
    `restrictMonoidOrbitIdeal`, and `mem_orderIdeal_iUnion_of_directed` (`kantorovich_extension`
    and `exists_positiveLinearMap_extension_orderIdeal` live in `Kantorovich`).
-/

@[expose] public section

namespace Papers.arxiv_2512_10646

open Set

/-! ### 1. Non-singular ordered vector spaces -/

namespace Order

section Real

variable {V : Type*} [AddCommMonoid V] [PartialOrder V] [Module ℝ V]

/-- Over `ℝ`, non-singularity yields a positive linear functional taking a strictly positive value
on any strictly positive vector `0 < v`. -/
theorem exists_positiveLinearMap_pos [IsNonsingular ℝ V] {v : V} (hv : 0 < v) :
    ∃ φ : V →ₚ[ℝ] ℝ, 0 < φ v := by
  obtain ⟨φ, hφ⟩ := exists_positiveLinearMap_ne_zero (R := ℝ) hv
  exact ⟨φ, lt_of_le_of_ne (φ.map_nonneg hv.le) hφ.symm⟩

end Real

/-- `ℝ` is a non-singular ordered real vector space. -/
instance instIsNonsingularReal : IsNonsingular ℝ ℝ where
  exists_positiveLinearMap_ne_zero _ hv := ⟨PositiveLinearMap.id ℝ ℝ, hv.ne'⟩

/-- Any product space `ι → ℝ` with the coordinatewise order is non-singular over `ℝ`. -/
instance instIsNonsingularPi {ι : Type*} : IsNonsingular ℝ (ι → ℝ) where
  exists_positiveLinearMap_ne_zero f hf := by
    have hne : f ≠ 0 := hf.ne'
    obtain ⟨i, hi⟩ : ∃ i, f i ≠ 0 := Function.ne_iff.mp hne
    refine ⟨{ toLinearMap := LinearMap.proj i, monotone' := fun _ _ h ↦ h i }, hi⟩

/-- Any finitely supported function space `ι →₀ ℝ` with the coordinatewise order is non-singular
over `ℝ`. -/
instance instIsNonsingularFinsupp {ι : Type*} : IsNonsingular ℝ (ι →₀ ℝ) where
  exists_positiveLinearMap_ne_zero f hf := by
    obtain ⟨i, hi⟩ : ∃ i, f i ≠ 0 := Finsupp.ne_iff.mp hf.ne'
    refine ⟨{ toLinearMap := Finsupp.lapply i, monotone' := fun _ _ h ↦ h i }, hi⟩

end Order

/-! ### 2. Order-ideal subspaces and explicit interval characterization `(*)` -/

section ListSum

variable {V : Type*} [AddCommMonoid V] [PartialOrder V] [IsOrderedAddMonoid V]

private lemma list_sum_nonneg {A : Set V} (hA : ∀ a ∈ A, 0 ≤ a)
    {l : List V} (hl : ∀ a ∈ l, a ∈ A) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.sum_cons]
    exact add_nonneg (hA a (hl a List.mem_cons_self))
      (ih fun b hb ↦ hl b (List.mem_cons_of_mem a hb))

end ListSum

section OrderIdeal

variable {V : Type*} [AddCommGroup V] [PartialOrder V] [Module ℝ V]

section Ordered

variable [IsOrderedAddMonoid V] [PosSMulMono ℝ V]

private lemma neg_abs_smul_le_and_smul_le_abs_smul {c : ℝ} {x s : V}
    (hle1 : -s ≤ x) (hle2 : x ≤ s) :
    -(|c| • s) ≤ c • x ∧ c • x ≤ |c| • s := by
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc]
    exact ⟨by simpa only [← smul_neg] using smul_le_smul_of_nonneg_left hle1 hc,
      smul_le_smul_of_nonneg_left hle2 hc⟩
  · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
    rw [abs_of_nonpos hc]
    refine ⟨?_, ?_⟩
    · have h := neg_le_neg (smul_le_smul_of_nonneg_left hle2 hnc)
      simpa only [neg_smul, neg_neg] using h
    · have h := neg_le_neg (smul_le_smul_of_nonneg_left hle1 hnc)
      simpa only [smul_neg, neg_smul, neg_neg] using h

/-- Explicit list-sum characterization `(*)` of the order ideal generated by `A ⊆ V⁺`. -/
theorem mem_orderIdeal_iff_exists_list {A : Set V} (hA : ∀ a ∈ A, 0 ≤ a) {u : V} :
    u ∈ orderIdeal A ↔ ∃ l : List V, (∀ a ∈ l, a ∈ A) ∧ -l.sum ≤ u ∧ u ≤ l.sum := by
  constructor
  · intro hu
    let K : Submodule ℝ V :=
      { carrier := {w : V | ∃ l : List V, (∀ a ∈ l, a ∈ A) ∧ -l.sum ≤ w ∧ w ≤ l.sum}
        zero_mem' := ⟨[], by simp, by simp, by simp⟩
        add_mem' := by
          rintro x y ⟨lx, hlx, hx1, hx2⟩ ⟨ly, hly, hy1, hy2⟩
          refine ⟨lx ++ ly, fun a ha ↦ (List.mem_append.mp ha).elim (hlx a) (hly a), ?_, ?_⟩
          · rw [List.sum_append, neg_add]
            simpa only [add_comm (-ly.sum)] using add_le_add hx1 hy1
          · rw [List.sum_append]
            exact add_le_add hx2 hy2
        smul_mem' := by
          rintro c x ⟨l, hl, hx1, hx2⟩
          obtain ⟨n, hn⟩ := exists_nat_ge |c|
          let l' : List V := (List.replicate n l).flatten
          have hl' : ∀ a ∈ l', a ∈ A := by
            intro a ha
            rw [List.mem_flatten] at ha
            obtain ⟨t, ht, hat⟩ := ha
            rw [List.mem_replicate] at ht
            exact hl a (ht.2 ▸ hat)
          have hsum' : l'.sum = (n : ℝ) • l.sum := by
            dsimp [l']
            rw [List.sum_flatten, List.map_replicate, List.sum_replicate, Nat.cast_smul_eq_nsmul]
          have hs_nonneg : 0 ≤ l.sum := list_sum_nonneg hA hl
          have hsmul_abs := neg_abs_smul_le_and_smul_le_abs_smul (c := c) hx1 hx2
          have hle_ns : |c| • l.sum ≤ (n : ℝ) • l.sum :=
            smul_le_smul_of_nonneg_right hn hs_nonneg
          refine ⟨l', hl', ?_, ?_⟩
          · rw [hsum']
            exact (neg_le_neg hle_ns).trans hsmul_abs.1
          · rw [hsum']
            exact hsmul_abs.2.trans hle_ns }
    have hAK : A ⊆ (K : Set V) := fun a ha ↦
      ⟨[a], fun b hb ↦ by simpa using List.mem_singleton.mp hb ▸ ha,
        by simpa using (neg_nonpos.mpr (hA a ha)).trans (hA a ha), by simp⟩
    have hK_ord : Set.OrdConnected (K : Set V) := by
      refine ⟨fun x hx y hy z hz ↦ ?_⟩
      obtain ⟨lx, hlx, hx1, _⟩ := hx
      obtain ⟨ly, hly, _, hy2⟩ := hy
      have hsx : 0 ≤ lx.sum := list_sum_nonneg hA hlx
      have hsy : 0 ≤ ly.sum := list_sum_nonneg hA hly
      refine ⟨lx ++ ly, fun a ha ↦ (List.mem_append.mp ha).elim (hlx a) (hly a), ?_, ?_⟩
      · rw [List.sum_append, neg_add]
        calc
          -lx.sum + -ly.sum ≤ -lx.sum + 0 := add_le_add le_rfl (neg_nonpos.mpr hsy)
          _ = -lx.sum := add_zero _
          _ ≤ x := hx1
          _ ≤ z := hz.1
      · rw [List.sum_append]
        calc
          z ≤ y := hz.2
          _ ≤ ly.sum := hy2
          _ = 0 + ly.sum := (zero_add _).symm
          _ ≤ lx.sum + ly.sum := add_le_add hsx le_rfl
    exact ((orderIdeal_le_iff hK_ord).mpr hAK) hu
  · rintro ⟨l, hl, hle1, hle2⟩
    have hsum_mem : ∀ l' : List V, (∀ a ∈ l', a ∈ A) → l'.sum ∈ orderIdeal A := by
      intro l'
      induction l' with
      | nil => intro _; simp
      | cons a t ih =>
        intro hl'
        rw [List.sum_cons]
        exact (orderIdeal A).add_mem (mem_orderIdeal_of_mem (hl' a List.mem_cons_self))
          (ih fun b hb ↦ hl' b (List.mem_cons_of_mem a hb))
    have hsum : l.sum ∈ orderIdeal A := hsum_mem l hl
    exact (ordConnected_orderIdeal A).out ((orderIdeal A).neg_mem hsum) hsum ⟨hle1, hle2⟩

/-- Explicit finite-sum characterization `(*)` of the order ideal generated by `A ⊆ V⁺`. -/
theorem mem_orderIdeal_iff_exists_fin {A : Set V} (hA : ∀ a ∈ A, 0 ≤ a) {u : V} :
    u ∈ orderIdeal A ↔
      ∃ (q : ℕ) (a : Fin q → V), (∀ i, a i ∈ A) ∧ -∑ i, a i ≤ u ∧ u ≤ ∑ i, a i := by
  rw [mem_orderIdeal_iff_exists_list hA]
  constructor
  · rintro ⟨l, hl, h1, h2⟩
    have hsum : (∑ i : Fin l.length, l[i]) = l.sum := Fin.sum_univ_getElem l
    exact ⟨l.length, fun i ↦ l[i], fun i ↦ hl _ (List.getElem_mem ..),
      by rwa [hsum], by rwa [hsum]⟩
  · rintro ⟨q, a, ha, h1, h2⟩
    refine ⟨List.ofFn a, fun b hb ↦ ?_, ?_, ?_⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_ofFn.mp hb
      exact ha i
    · simpa only [Fin.sum_ofFn] using h1
    · simpa only [Fin.sum_ofFn] using h2

/-- Simultaneous domination of any finite family of elements in `orderIdeal A` (`A ⊆ V⁺`) by a
single finite sum of elements of `A`. -/
theorem exists_fin_sum_bounds_of_mem_orderIdeal {A : Set V} (hA : ∀ a ∈ A, 0 ≤ a)
    {m : ℕ} {u : Fin m → V} (hu : ∀ j, u j ∈ orderIdeal A) :
    ∃ (q : ℕ) (a : Fin q → V), (∀ i, a i ∈ A) ∧ ∀ j, -∑ i, a i ≤ u j ∧ u j ≤ ∑ i, a i := by
  choose l hl hl1 hl2 using fun j ↦ (mem_orderIdeal_iff_exists_list hA).mp (hu j)
  let L : List V := (List.ofFn l).flatten
  have hL : ∀ b ∈ L, b ∈ A := by
    intro b hb
    dsimp only [L] at hb
    rw [List.mem_flatten] at hb
    obtain ⟨t, ht, hbt⟩ := hb
    obtain ⟨j, _, rfl⟩ := List.mem_ofFn.mp ht
    exact hl j b hbt
  have hl_nonneg : ∀ j : Fin m, 0 ≤ (l j).sum := fun j ↦ list_sum_nonneg hA (hl j)
  have hj_le_sum : ∀ j : Fin m, (l j).sum ≤ L.sum := fun j ↦ by
    dsimp only [L]
    rw [List.sum_flatten, List.map_ofFn, Fin.sum_ofFn]
    exact Finset.single_le_sum (f := fun k : Fin m ↦ (l k).sum)
      (fun k _ ↦ hl_nonneg k) (Finset.mem_univ j)
  have hL_sum : (∑ i : Fin L.length, L[i]) = L.sum := Fin.sum_univ_getElem L
  refine ⟨L.length, fun i ↦ L[i], fun i ↦ hL _ (List.getElem_mem ..), fun j ↦ ?_⟩
  rw [hL_sum]
  exact ⟨(neg_le_neg (hj_le_sum j)).trans (hl1 j), (hl2 j).trans (hj_le_sum j)⟩

/-- Every element of `orderIdeal A` (`A ⊆ V⁺`) is a difference of two nonnegative elements of
`orderIdeal A`, so `orderIdeal A` has generating positive cone. -/
theorem span_nonneg_orderIdeal_eq_top {A : Set V} (hA : ∀ a ∈ A, 0 ≤ a) :
    Submodule.span ℝ {x : orderIdeal A | (0 : orderIdeal A) ≤ x} = ⊤ := by
  rw [eq_top_iff]
  intro u _
  obtain ⟨q, a, haA, hle1, hle2⟩ := (mem_orderIdeal_iff_exists_fin hA).mp u.2
  have hs_mem : (∑ i, a i) ∈ orderIdeal A :=
    (orderIdeal A).sum_mem fun i _ ↦ mem_orderIdeal_of_mem (haA i)
  let s : orderIdeal A := ⟨∑ i, a i, hs_mem⟩
  have hs_nonneg : (0 : orderIdeal A) ≤ s :=
    show (0 : V) ≤ ∑ i, a i from Finset.sum_nonneg fun i _ ↦ hA (a i) (haA i)
  have hsu_nonneg : (0 : orderIdeal A) ≤ s - u := sub_nonneg.mpr hle2
  have hu_eq : u = s - (s - u) := (sub_sub_cancel s u).symm
  rw [hu_eq]
  exact Submodule.sub_mem _ (Submodule.subset_span hs_nonneg) (Submodule.subset_span hsu_nonneg)

/-- The algebraic dual positive cone of `orderIdeal A` (`A ⊆ V⁺`) is proper (`-C ∩ C = {0}`). -/
theorem eq_zero_of_dual_nonneg_of_neg_nonneg {A : Set V} (hA : ∀ a ∈ A, 0 ≤ a)
    {φ : Module.Dual ℝ (orderIdeal A)}
    (hφ : ∀ x : orderIdeal A, 0 ≤ x → 0 ≤ φ x)
    (hneg : ∀ x : orderIdeal A, 0 ≤ x → 0 ≤ (-φ) x) :
    φ = 0 := by
  ext x
  change φ x = 0
  have hmem : x ∈ Submodule.span ℝ {y : orderIdeal A | (0 : orderIdeal A) ≤ y} := by
    rw [span_nonneg_orderIdeal_eq_top hA]; trivial
  refine Submodule.span_induction (fun y hy ↦ ?_) (map_zero φ)
    (fun y z _ _ hy hz ↦ by rw [map_add, hy, hz, add_zero])
    (fun c y _ hy ↦ by rw [map_smul, hy, smul_zero]) hmem
  have hle : φ y ≤ 0 := by
    have h0 := hneg y hy
    simpa only [LinearMap.neg_apply, Left.nonneg_neg_iff] using h0
  exact le_antisymm hle (hφ y hy)

/-- Directed union of order ideals: for a directed family `F` of nonnegative subsets,
`orderIdeal (⋃ i, F i)` is the union of `orderIdeal (F i)`. -/
theorem mem_orderIdeal_iUnion_of_directed {ι : Type*} [Nonempty ι] {F : ι → Set V}
    (hdir : Directed (· ⊆ ·) F) (hF : ∀ i, ∀ a ∈ F i, 0 ≤ a) {u : V} :
    u ∈ orderIdeal (⋃ i, F i) ↔ ∃ i, u ∈ orderIdeal (F i) := by
  classical
  constructor
  · intro hu
    have hU : ∀ a ∈ ⋃ i, F i, 0 ≤ a := by
      rintro a ⟨_, ⟨i, rfl⟩, hai⟩
      exact hF i a hai
    obtain ⟨q, a, haU, h1, h2⟩ := (mem_orderIdeal_iff_exists_fin hU).mp hu
    choose idx hidx using fun k : Fin q ↦ mem_iUnion.mp (haU k)
    obtain ⟨i₀, hi₀⟩ := hdir.finset_le (Finset.univ.image idx)
    refine ⟨i₀, (mem_orderIdeal_iff_exists_fin (hF i₀)).mpr ⟨q, a, fun k ↦ ?_, h1, h2⟩⟩
    exact hi₀ (idx k) (Finset.mem_image_of_mem idx (Finset.mem_univ k)) (hidx k)
  · rintro ⟨i, hi⟩
    exact orderIdeal_mono (subset_iUnion F i) hi

/-- For `A ⊆ V⁺`, `Submodule.span ℝ A` majorizes (is cofinal in) `orderIdeal A` (by `(*)` in
`eigenform_final.tex`, line 385). -/
theorem exists_mem_span_le_of_mem_orderIdeal {A : Set V} (hA : ∀ a ∈ A, 0 ≤ a) {u : V}
    (hu : u ∈ orderIdeal A) :
    ∃ e ∈ Submodule.span ℝ A, u ≤ e := by
  obtain ⟨q, a, haA, -, hle⟩ := (mem_orderIdeal_iff_exists_fin hA).mp hu
  exact ⟨∑ i, a i, (Submodule.span ℝ A).sum_mem fun i _ ↦ Submodule.subset_span (haA i), hle⟩

end Ordered

end OrderIdeal

/-! ### 3. Orbits, unitalization, countable closures, and orbit ideals -/

section Orbits

section PartialOrder

variable {V : Type*} [AddCommGroup V] [PartialOrder V] [Module ℝ V]

/-- When `v` already belongs to `orderIdeal ((fun T ↦ T v) '' S)`, `semigroupOrbitIdeal S v`
agrees with `orderIdeal ((fun T ↦ T v) '' S)`. -/
theorem semigroupOrbitIdeal_eq_orderIdeal_image_of_mem {S : Subsemigroup (Module.End ℝ V)} {v : V}
    (hv : v ∈ orderIdeal ((fun T : Module.End ℝ V ↦ T v) '' (S : Set (Module.End ℝ V)))) :
    semigroupOrbitIdeal S v =
      orderIdeal ((fun T : Module.End ℝ V ↦ T v) '' (S : Set (Module.End ℝ V))) := by
  apply le_antisymm
  · rw [semigroupOrbitIdeal_def, orderIdeal_le_iff (ordConnected_orderIdeal _)]
    rintro w ⟨T, rfl | hTS, rfl⟩
    · exact hv
    · exact mem_orderIdeal_of_mem ⟨T, hTS, rfl⟩
  · refine orderIdeal_mono ?_
    rintro w ⟨T, hTS, rfl⟩
    exact ⟨T, Or.inr hTS, rfl⟩

/-- Every element of `orbit T v` is nonnegative when `0 ≤ v`. -/
theorem orbit_nonneg {T : V →ₚ[ℝ] V} {v : V} (hv : 0 ≤ v) {a : V} (ha : a ∈ orbit T v) :
    0 ≤ a := by
  obtain ⟨n, rfl⟩ := ha
  induction n with
  | zero => exact hv
  | succ n ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    exact T.map_nonneg ih

/-- Every element of `monoidOrbit S v` is nonnegative when `0 ≤ v` and all `T ∈ S` are
monotone. -/
theorem monoidOrbit_nonneg {S : Submonoid (Module.End ℝ V)} (hpos : ∀ T ∈ S, Monotone T)
    {v : V} (hv : 0 ≤ v) {a : V} (ha : a ∈ monoidOrbit S v) :
    0 ≤ a := by
  obtain ⟨T, hTS, rfl⟩ := ha
  simpa only [map_zero] using hpos T hTS hv

/-- `semigroupOrbit (powersSubsemigroup T) v` coincides with `orbit T v`. -/
theorem semigroupOrbit_powersSubsemigroup_eq_orbit (T : V →ₚ[ℝ] V) (v : V) :
    semigroupOrbit (powersSubsemigroup T) v = orbit T v := by
  rw [semigroupOrbit_eq_image_of_one_mem (one_mem_powersSubsemigroup T)]
  ext w
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    refine ⟨n, ?_⟩
    induction n with
    | zero => rfl
    | succ n ih =>
      dsimp only at ih ⊢
      rw [pow_succ', mul_apply_eq_comp, Function.iterate_succ_apply', ih]
      rfl
  · rintro ⟨n, rfl⟩
    refine ⟨T.toLinearMap ^ n, ⟨n, rfl⟩, ?_⟩
    induction n with
    | zero => rfl
    | succ n ih =>
      dsimp only at ih ⊢
      rw [pow_succ', mul_apply_eq_comp, Function.iterate_succ_apply', ih]
      rfl

/-- Every element of `powersSubsemigroup T` is monotone. -/
theorem powersSubsemigroup_monotone (T : V →ₚ[ℝ] V) {A : Module.End ℝ V}
    (hA : A ∈ powersSubsemigroup T) : Monotone A := by
  obtain ⟨n, rfl⟩ := hA
  intro x y hxy
  induction n generalizing x y with
  | zero => exact hxy
  | succ n ih =>
    dsimp only at ih ⊢
    rw [pow_succ', mul_apply_eq_comp]
    exact OrderHomClass.mono T (ih hxy)

/-- `semigroupOrbitIdeal (powersSubsemigroup T) v` coincides with `orbitIdeal T v`. -/
theorem semigroupOrbitIdeal_powersSubsemigroup_eq_orbitIdeal (T : V →ₚ[ℝ] V) (v : V) :
    semigroupOrbitIdeal (powersSubsemigroup T) v = orbitIdeal T v := by
  rw [semigroupOrbitIdeal_def, orbitIdeal_def, semigroupOrbit_powersSubsemigroup_eq_orbit]

/-- Every element of `powersSubmonoid T` is monotone. -/
theorem powersSubmonoid_monotone (T : V →ₚ[ℝ] V) {A : Module.End ℝ V}
    (hA : A ∈ powersSubmonoid T) : Monotone A :=
  powersSubsemigroup_monotone T hA

/-- `monoidOrbit (powersSubmonoid T) v` coincides with `orbit T v`. -/
theorem monoidOrbit_powersSubmonoid_eq_orbit (T : V →ₚ[ℝ] V) (v : V) :
    monoidOrbit (powersSubmonoid T) v = orbit T v := by
  rw [← semigroupOrbit_toSubsemigroup, powersSubmonoid_toSubsemigroup,
    semigroupOrbit_powersSubsemigroup_eq_orbit]

/-- `monoidOrbitIdeal (powersSubmonoid T) v` coincides with `orbitIdeal T v`. -/
theorem monoidOrbitIdeal_powersSubmonoid_eq_orbitIdeal (T : V →ₚ[ℝ] V) (v : V) :
    monoidOrbitIdeal (powersSubmonoid T) v = orbitIdeal T v := by
  rw [monoidOrbitIdeal_def, orbitIdeal_def, monoidOrbit_powersSubmonoid_eq_orbit]

end PartialOrder

section Ordered

variable {V : Type*} [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V] [Module ℝ V]
  [PosSMulMono ℝ V]

/-- A positive linear operator `T` maps its orbit ideal `orbitIdeal T v` into itself. -/
theorem mapsTo_orbitIdeal (T : V →ₚ[ℝ] V) {v : V} (hv : 0 ≤ v) :
    MapsTo T (orbitIdeal T v) (orbitIdeal T v) := by
  intro u hu
  obtain ⟨q, a, ha, h1, h2⟩ := (mem_orderIdeal_iff_exists_fin (fun _ h ↦ orbit_nonneg hv h)).mp hu
  refine (mem_orderIdeal_iff_exists_fin (fun _ h ↦ orbit_nonneg hv h)).mpr
    ⟨q, fun i ↦ T (a i), fun i ↦ ?_, ?_, ?_⟩
  · obtain ⟨n, hn⟩ := ha i
    dsimp only at hn
    refine ⟨n + 1, ?_⟩
    change (⇑T)^[n + 1] v = T (a i)
    rw [Function.iterate_succ_apply', hn]
  · have hle := OrderHomClass.mono T h1
    simpa only [map_neg, map_sum] using hle
  · have hle := OrderHomClass.mono T h2
    simpa only [map_sum] using hle

/-- The restriction of a positive linear operator `T` to its invariant orbit ideal
`orbitIdeal T v`. -/
def restrictOrbitIdeal (T : V →ₚ[ℝ] V) {v : V} (hv : 0 ≤ v) :
    orbitIdeal T v →ₚ[ℝ] orbitIdeal T v where
  toLinearMap := T.toLinearMap.restrict (mapsTo_orbitIdeal T hv)
  monotone' _ _ h := OrderHomClass.mono T h

@[simp, grind =]
theorem coe_restrictOrbitIdeal_apply (T : V →ₚ[ℝ] V) {v : V} (hv : 0 ≤ v)
    (u : orbitIdeal T v) :
    (restrictOrbitIdeal T hv u : V) = T u :=
  rfl

/-- Any `T ∈ S` maps `monoidOrbitIdeal S v` into itself. -/
theorem mapsTo_monoidOrbitIdeal {S : Submonoid (Module.End ℝ V)} (hpos : ∀ T ∈ S, Monotone T)
    {v : V} (hv : 0 ≤ v) {T : Module.End ℝ V} (hT : T ∈ S) :
    MapsTo T (monoidOrbitIdeal S v) (monoidOrbitIdeal S v) := by
  intro u hu
  obtain ⟨q, a, ha, h1, h2⟩ :=
    (mem_orderIdeal_iff_exists_fin (fun _ h ↦ monoidOrbit_nonneg hpos hv h)).mp hu
  refine (mem_orderIdeal_iff_exists_fin (fun _ h ↦ monoidOrbit_nonneg hpos hv h)).mpr
    ⟨q, fun i ↦ T (a i), fun i ↦ ?_, ?_, ?_⟩
  · obtain ⟨T', hT'S, hT'eq⟩ := ha i
    exact ⟨T * T', S.mul_mem hT hT'S, by simp [mul_apply_eq_comp, hT'eq]⟩
  · have hle := hpos T hT h1
    simpa only [map_neg, map_sum] using hle
  · have hle := hpos T hT h2
    simpa only [map_sum] using hle

/-- Positive restriction of `T ∈ S` to `monoidOrbitIdeal S v`. -/
def restrictMonoidOrbitIdeal {S : Submonoid (Module.End ℝ V)} (hpos : ∀ T ∈ S, Monotone T)
    {v : V} (hv : 0 ≤ v) {T : Module.End ℝ V} (hT : T ∈ S) :
    monoidOrbitIdeal S v →ₚ[ℝ] monoidOrbitIdeal S v where
  toLinearMap := T.restrict (mapsTo_monoidOrbitIdeal hpos hv hT)
  monotone' _ _ h := hpos T hT h

@[simp, grind =]
theorem coe_restrictMonoidOrbitIdeal_apply {S : Submonoid (Module.End ℝ V)}
    (hpos : ∀ T ∈ S, Monotone T) {v : V} (hv : 0 ≤ v) {T : Module.End ℝ V} (hT : T ∈ S)
    (u : monoidOrbitIdeal S v) :
    (restrictMonoidOrbitIdeal hpos hv hT u : V) = T u :=
  rfl

/-- Positive restriction of `T ∈ adjoinOne S` to `semigroupOrbitIdeal S v`. -/
def restrictSemigroupOrbitIdeal {S : Subsemigroup (Module.End ℝ V)}
    (hpos : ∀ T ∈ S, Monotone T) {v : V} (hv : 0 ≤ v) {T : Module.End ℝ V}
    (hT : T ∈ adjoinOne S) :
    semigroupOrbitIdeal S v →ₚ[ℝ] semigroupOrbitIdeal S v :=
  restrictMonoidOrbitIdeal (fun _ h ↦ adjoinOne_monotone hpos h) hv hT

@[simp, grind =]
theorem coe_restrictSemigroupOrbitIdeal_apply {S : Subsemigroup (Module.End ℝ V)}
    (hpos : ∀ T ∈ S, Monotone T) {v : V} (hv : 0 ≤ v) {T : Module.End ℝ V}
    (hT : T ∈ adjoinOne S) (u : semigroupOrbitIdeal S v) :
    (restrictSemigroupOrbitIdeal hpos hv hT u : V) = T u :=
  coe_restrictMonoidOrbitIdeal_apply (fun _ h ↦ adjoinOne_monotone hpos h) hv hT u

end Ordered

/-- The submonoid generated by a countable subset of a monoid is countable. -/
theorem countable_submonoid_closure {M : Type*} [Monoid M] {A : Set M} (hA : A.Countable) :
    (Submonoid.closure A : Set M).Countable := by
  have : Countable A := hA.to_subtype
  have hsub : (Submonoid.closure A : Set M) ⊆
      range (fun l : List A ↦ (l.map Subtype.val).prod) := by
    intro x hx
    refine Submonoid.closure_induction (fun a ha ↦ ⟨[⟨a, ha⟩], by simp⟩) ⟨[], by simp⟩
      (fun a b _ _ ⟨la, hla⟩ ⟨lb, hlb⟩ ↦ ⟨la ++ lb, ?_⟩) hx
    dsimp only at hla hlb ⊢
    rw [List.map_append, List.prod_append, hla, hlb]
  exact (countable_range _).mono hsub

end Orbits

end Papers.arxiv_2512_10646
