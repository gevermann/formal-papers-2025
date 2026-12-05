module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Adriaensen, Peter Sziklai, Zsuzsa
   Weiner, "A note on short minimal codes from subgeometries", arXiv:2511.15372,
   https://arxiv.org/abs/2511.15372v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_15372.Defs

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Subgeometries, `R`-Independence, and Non-Blocking Criterion (`arXiv:2511.15372`)

This module formalizes the introductory `k = 3` observation (`main.tex`, lines 190–193) and
Section 2 (`\label{Sec:General k}`, lines 215–293) of Sam Adriaensen, Peter Sziklai, and Zsuzsa
Weiner, *"A note on short minimal codes from subgeometries"* (`arXiv:2511.15372`):

1. **Two disjoint subgeometries in `PG(2, q^2)`**: in a `3`-dimensional vector space `V` over a
   quadratic extension `E / F` (`Module.finrank F E = 2`), the union of the point sets of any two
   disjoint `F`-subgeometries is a projective strong `1`-blocking set of cardinality
   `2 * (q ^ 2 + q + 1)`.
2. **Coset subgeometries and cardinalities**: for a finite extension `L / F` of degree
   `k * (k - 1)` and any nonzero `α : L`, `cosetSubgeometryPointSet F L k α` is the point set of
   an `F`-subgeometry of `ℙ (subfieldLeft F L k) L`, with cardinality `(q ^ k - 1) / (q - 1)`,
   while `r = Nat.card (subfieldProductUnits F L k)` satisfies
   `(q - 1) * r = (q ^ (k - 1) - 1) * (q ^ k - 1)` and
   `r * (bSet F L k).ncard = (r + 1) ^ (k - 1) - 1`.
3. **`R`-independence characterization (`Lm:Independent`)**: for `α : Fin (k - 1) → L`, if `α` is
   `R`-independent then `cosetSubgeometryUnion F L k α` is a projective strong `1`-blocking set in
   `ℙ (subfieldLeft F L k) L`; conversely, if `k ≤ Nat.card F` (`q ≥ k`) and
   `cosetSubgeometryUnion F L k α` is a strong `1`-blocking set, then `α` is `R`-independent.
4. **Non-blocking criterion (`Prop:Not blocking`)**: if `bSet F L k` is not a `(k - 2)`-blocking
   set in `ℙ L (Fin (k - 1) → L)` (hyperplane blocking set in `PG(k - 2, q^{k(k-1)})`), then there
   exist `k - 1` `F`-subgeometries in `ℙ (subfieldLeft F L k) L` whose union is a strong
   `1`-blocking set.

## Main declarations

* In `namespace Papers.arxiv_2511_15372`:
  * `two_disjoint_subgeometries_isStrongBlockingSet`,
  * `cosetSubgeometryPointSet_eq_linearSet`, `cosetSubgeometry_isSubgeometry`,
    `mul_ncard_cosetSubgeometryPointSet`,
  * `mul_natCard_subfieldProductUnits`, `mul_ncard_bSet_eq`,
  * `isStrongBlockingSet_cosetSubgeometryUnion_of_isSubfieldProductIndependent`,
  * `isSubfieldProductIndependent_of_isStrongBlockingSet_cosetSubgeometryUnion`,
  * `isStrongBlockingSet_cosetSubgeometryUnion_iff_isSubfieldProductIndependent`,
  * `prop_not_blocking`.

## Source correspondence

* `main.tex` (`arXiv:2511.15372`):
  * Introductory `k = 3` proposition (lines 190–193):
    `two_disjoint_subgeometries_isStrongBlockingSet`.
  * Equations (223–227): `cosetSubgeometryPointSet_eq_linearSet`,
    `cosetSubgeometry_isSubgeometry`, `mul_ncard_cosetSubgeometryPointSet`.
  * Lemma `\label{Lm:Independent}` (lines 233–268):
    `isStrongBlockingSet_cosetSubgeometryUnion_of_isSubfieldProductIndependent`,
    `isSubfieldProductIndependent_of_isStrongBlockingSet_cosetSubgeometryUnion`,
    `isStrongBlockingSet_cosetSubgeometryUnion_iff_isSubfieldProductIndependent`.
  * Proposition `\label{Prop:Not blocking}` (lines 274–284): `prop_not_blocking`.
  * Equations (289–292): `mul_natCard_subfieldProductUnits`, `mul_ncard_bSet_eq`.

## Formalization Notes

None.
-/

public section

open Projectivization
open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2511_15372

/-! ### 1. General Subgeometry Weights and Two Disjoint Subgeometries in `PG(2, q^2)` -/

section TwoDisjointSubgeometries

variable {F E V : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
  [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]

omit [Finite F] in
private lemma linearSetWeight_eq_one_of_isSubgeometry [FiniteDimensional E V]
    {U : Submodule F V} (hU : IsSubgeometry E U) {P : ℙ E V} (hP : P ∈ linearSet E U) :
    linearSetWeight E U P = 1 := by
  have : Finite V := Module.finite_of_finite E
  have : FiniteDimensional F U := Module.Finite.of_finite
  obtain ⟨hdimU, hspanU⟩ := isSubgeometry_iff.mp hU
  have hspanE : Submodule.span E (U : Set V) = ⊤ := by
    rw [span_linearSet] at hspanU
    have h1 := congrArg Subspace.submodule hspanU
    rwa [Subspace.submodule.apply_symm_apply, Subspace.submodule.map_top] at h1
  let b := Module.finBasis F U
  have hrepr_val : ∀ (u : V) (hu : u ∈ U),
      u = ∑ i, algebraMap F E (b.repr ⟨u, hu⟩ i) • (b i : V) := fun u hu ↦ by
    have hval := congrArg U.subtype (b.sum_repr ⟨u, hu⟩).symm
    rw [map_sum, Submodule.coe_subtype] at hval
    exact hval.trans (Finset.sum_congr rfl fun i _ ↦ by
      rw [SetLike.val_smul, algebraMap_smul])
  have htop_le : ⊤ ≤ Submodule.span E (Set.range fun i ↦ (b i : V)) := by
    rw [← hspanE]
    refine Submodule.span_le.mpr fun u hu ↦ ?_
    rw [hrepr_val u hu]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  have hcard : Fintype.card (Fin (Module.finrank F U)) = Module.finrank E V := by
    rw [Fintype.card_fin, hdimU]
  have hli : LinearIndependent E (fun i ↦ (b i : V)) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank htop_le hcard
  obtain ⟨u₀, hu₀U, hu₀0, rfl⟩ := hP
  have hinf_eq : ((mk E u₀ hu₀0).submodule.restrictScalars F) ⊓ U = Submodule.span F {u₀} := by
    refine le_antisymm ?_ (le_inf ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr hu₀U))
    · rintro w ⟨hwP, hwU⟩
      rw [SetLike.mem_coe, Submodule.restrictScalars_mem, submodule_mk,
        Submodule.mem_span_singleton] at hwP
      obtain ⟨c, rfl⟩ := hwP
      have hex_i : ∃ i, b.repr ⟨u₀, hu₀U⟩ i ≠ 0 := by
        by_contra hall; push Not at hall
        exact hu₀0 (congrArg Subtype.val
          (b.repr.injective (by ext i; simp [hall i]) : (⟨u₀, hu₀U⟩ : U) = 0))
      obtain ⟨i₀, hi₀⟩ := hex_i
      have hrel : ∑ i, (algebraMap F E (b.repr ⟨c • u₀, hwU⟩ i) -
          c * algebraMap F E (b.repr ⟨u₀, hu₀U⟩ i)) • (b i : V) = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib, mul_smul]
        rw [← Finset.smul_sum, ← hrepr_val (c • u₀) hwU, ← hrepr_val u₀ hu₀U, sub_self]
      have hi₀_eq : algebraMap F E (b.repr ⟨c • u₀, hwU⟩ i₀) -
          c * algebraMap F E (b.repr ⟨u₀, hu₀U⟩ i₀) = 0 :=
        Fintype.linearIndependent_iff.mp hli _ hrel i₀
      have hai₀ : algebraMap F E (b.repr ⟨u₀, hu₀U⟩ i₀) ≠ 0 := (map_ne_zero _).mpr hi₀
      let a₀ : F := b.repr ⟨c • u₀, hwU⟩ i₀ * (b.repr ⟨u₀, hu₀U⟩ i₀)⁻¹
      have hc_eq : c = algebraMap F E a₀ := by
        dsimp only [a₀]; rw [map_mul, map_inv₀]
        exact mul_right_cancel₀ hai₀
          (by rw [mul_assoc, inv_mul_cancel₀ hai₀, mul_one]; exact (sub_eq_zero.mp hi₀_eq).symm)
      exact Submodule.mem_span_singleton.mpr ⟨a₀, by rw [hc_eq, algebraMap_smul]⟩
    · intro w hw
      rw [Submodule.restrictScalars_mem, submodule_mk]
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [← algebraMap_smul E a u₀]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  rw [linearSetWeight_def, hinf_eq, finrank_span_singleton hu₀0]

omit [Finite F] in
private lemma mul_ncard_linearSet_of_isSubgeometry [FiniteDimensional E V]
    {U : Submodule F V} (hU : IsSubgeometry E U) :
    (Nat.card F - 1) * (linearSet E U).ncard = Nat.card F ^ Module.finrank E V - 1 := by
  classical
  have : Finite V := Module.finite_of_finite E
  let _ : Fintype (linearSet E U) := Fintype.ofFinite (linearSet E U)
  have hsum := sum_pow_linearSetWeight_sub_one (F := F) (E := E) U
  have hcongr : ∀ P ∈ (linearSet E U).toFinset,
      Nat.card F ^ linearSetWeight E U P - 1 = Nat.card F - 1 := fun P hP ↦ by
    rw [linearSetWeight_eq_one_of_isSubgeometry hU (Set.mem_toFinset.mp hP), pow_one]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul,
    ← Set.ncard_eq_toFinset_card' (linearSet E U), mul_comm, (isSubgeometry_iff.mp hU).1] at hsum
  exact hsum

private lemma ncard_linearSet_of_isSubgeometry_three
    (hdim : Module.finrank E V = 3) {U : Submodule F V} (hU : IsSubgeometry E U) :
    (linearSet E U).ncard = Nat.card F ^ 2 + Nat.card F + 1 := by
  have : FiniteDimensional E V := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank E V)
  have hsum := mul_ncard_linearSet_of_isSubgeometry hU
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hfac : Nat.card F ^ 3 - 1 = (Nat.card F - 1) * (Nat.card F ^ 2 + Nat.card F + 1) := by
    zify [hq.le, Nat.one_le_pow 3 (Nat.card F) (by omega)]; ring
  rw [hdim, hfac] at hsum
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < Nat.card F - 1) hsum

omit [Finite F] in
private lemma exists_mem_subspace_mem_linearSet_of_isSubgeometry_three
    (hdeg : Module.finrank F E = 2) (hdim : Module.finrank E V = 3)
    {U : Submodule F V} (hU : IsSubgeometry E U)
    {S : Submodule E V} (hS : Module.finrank E S = 2) :
    ∃ (v : V) (hv : v ≠ 0), v ∈ S ∧ mk E v hv ∈ linearSet E U := by
  have : FiniteDimensional E V := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank E V)
  have : Finite V := Module.finite_of_finite E
  have : FiniteDimensional F V := Module.Finite.of_finite
  have hFV : Module.finrank F V = 6 := by
    have h := Module.finrank_mul_finrank F E V; rw [hdeg, hdim] at h; exact h.symm
  have hFS : Module.finrank F (S.restrictScalars F) = 4 := by
    have h := Module.finrank_mul_finrank F E S; rw [hdeg, hS] at h; exact h.symm
  have hFU : Module.finrank F U = 3 := (isSubgeometry_iff.mp hU).1.trans hdim
  have hne_bot : (S.restrictScalars F) ⊓ U ≠ ⊥ := by
    intro hbot
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (S.restrictScalars F) U
    rw [hbot, finrank_bot, add_zero, hFS, hFU] at hgrass
    have hle : Module.finrank F ↥((S.restrictScalars F) ⊔ U) ≤ Module.finrank F V :=
      Submodule.finrank_le _
    omega
  obtain ⟨v, ⟨hvS, hvU⟩, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  exact ⟨v, hv0, hvS, v, hvU, hv0, rfl⟩

/-- In a `3`-dimensional vector space `V` over a quadratic extension `E / F` of finite fields
(`Module.finrank F E = 2`), the union of the point sets of any two disjoint `F`-subgeometries of
`ℙ E V` forms a projective strong `1`-blocking set of size `2 * (q ^ 2 + q + 1)`. -/
theorem two_disjoint_subgeometries_isStrongBlockingSet
    (hdeg : Module.finrank F E = 2) (hdim : Module.finrank E V = 3)
    {U₀ U₁ : Submodule F V} (hU₀ : IsSubgeometry E U₀) (hU₁ : IsSubgeometry E U₁)
    (hdisj : Disjoint (linearSet E U₀) (linearSet E U₁)) :
    IsStrongBlockingSet (linearSet E U₀ ∪ linearSet E U₁) 1 ∧
      (linearSet E U₀ ∪ linearSet E U₁).ncard = 2 * (Nat.card F ^ 2 + Nat.card F + 1) := by
  have : FiniteDimensional E V := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank E V)
  have : Finite V := Module.finite_of_finite E
  refine ⟨isStrongBlockingSet_iff.mpr fun S hS_codim ↦ ?_, ?_⟩
  · have hS_dim : Module.finrank E S = 2 := by
      have hq := Submodule.finrank_quotient_add_finrank S
      rw [hS_codim, hdim] at hq; omega
    obtain ⟨v₀, hv₀0, hv₀S, hP₀⟩ :=
      exists_mem_subspace_mem_linearSet_of_isSubgeometry_three hdeg hdim hU₀ hS_dim
    obtain ⟨v₁, hv₁0, hv₁S, hP₁⟩ :=
      exists_mem_subspace_mem_linearSet_of_isSubgeometry_three hdeg hdim hU₁ hS_dim
    have hne : mk E v₀ hv₀0 ≠ mk E v₁ hv₁0 := fun heq ↦
      Set.disjoint_left.mp hdisj hP₀ (heq ▸ hP₁)
    set T : Submodule E V := Submodule.span E
      {v : V | ∃ hv : v ≠ 0, mk E v hv ∈ linearSet E U₀ ∪ linearSet E U₁ ∧ v ∈ S}
    have hT_le : T ≤ S := Submodule.span_le.mpr fun _ ⟨_, _, hvS⟩ ↦ hvS
    have hjoin_le : (joinLine (mk E v₀ hv₀0) (mk E v₁ hv₁0)).submodule ≤ T := by
      rw [submodule_joinLine, submodule_mk, submodule_mk]
      exact sup_le
        ((Submodule.span_singleton_le_iff_mem _ _).mpr
          (Submodule.subset_span ⟨hv₀0, Or.inl hP₀, hv₀S⟩))
        ((Submodule.span_singleton_le_iff_mem _ _).mpr
          (Submodule.subset_span ⟨hv₁0, Or.inr hP₁, hv₁S⟩))
    have hjoin_dim := finrank_submodule_joinLine_eq_two_iff.mpr hne
    have hle1 := Submodule.finrank_mono hjoin_le
    have hle2 := Submodule.finrank_mono hT_le
    exact Submodule.eq_of_le_of_finrank_eq hT_le (by omega)
  · rw [Set.ncard_union_eq hdisj, ncard_linearSet_of_isSubgeometry_three hdim hU₀,
      ncard_linearSet_of_isSubgeometry_three hdim hU₁, two_mul]

end TwoDisjointSubgeometries

/-! ### 2. Coset Subgeometries in `ℙ (subfieldLeft F L k) L` -/

section CosetSubgeometryDefs

variable (F L : Type*) [Field F] [Finite F] [Field L] [Algebra F L]

/-- The `F`-subspace `α • F_{q^k} ≤ L` defining the coset subgeometry `α R^*`. -/
noncomputable def cosetSubgeometrySubmodule (k : ℕ) (α : L) : Submodule F L :=
  (subfieldRight F L k).toSubmodule.map (LinearMap.mulRight F α)

/-- Unfolding lemma for `cosetSubgeometrySubmodule`. -/
theorem cosetSubgeometrySubmodule_def {k : ℕ} {α : L} :
    cosetSubgeometrySubmodule F L k α =
      (subfieldRight F L k).toSubmodule.map (LinearMap.mulRight F α) := by rfl

end CosetSubgeometryDefs

/-- Membership in `cosetSubgeometrySubmodule F L k α`. -/
@[simp, grind =]
theorem mem_cosetSubgeometrySubmodule_iff {F L : Type*} [Field F] [Finite F] [Field L]
    [Algebra F L] {k : ℕ} {α v : L} :
    v ∈ cosetSubgeometrySubmodule F L k α ↔ ∃ y ∈ subfieldRight F L k, y * α = v := by
  simp [cosetSubgeometrySubmodule]

section SubgeometryPartition

variable {F L : Type*} [Field F] [Finite F] [Field L] [Finite L] [Algebra F L]

omit [Finite F] in
private lemma two_le_of_finrank_eq_mul_sub_one {k : ℕ}
    (hdeg : Module.finrank F L = k * (k - 1)) : 2 ≤ k := by
  have hpos : 0 < Module.finrank F L := Module.finrank_pos
  rw [hdeg] at hpos; rcases k with _ | _ | k <;> simp_all

/-- Basic degree identity for `subfieldLeft F L k` (`F_{q^{k-1}}`). -/
theorem finrank_subfieldLeft {k : ℕ} (hdeg : Module.finrank F L = k * (k - 1)) :
    Module.finrank F (subfieldLeft F L k) = k - 1 := by
  rw [subfieldLeft_def, IntermediateField.finrank_frobeniusPow_of_dvd]
  exact ⟨k, by rw [hdeg, mul_comm]⟩

/-- Degree of `subfieldRight F L k` over `F` is `k`. -/
theorem finrank_subfieldRight {k : ℕ} (hdeg : Module.finrank F L = k * (k - 1)) :
    Module.finrank F (subfieldRight F L k) = k := by
  rw [subfieldRight_def, IntermediateField.finrank_frobeniusPow_of_dvd]
  exact ⟨k - 1, hdeg⟩

/-- Degree of `L` over `subfieldLeft F L k` is `k`. -/
theorem finrank_over_subfieldLeft {k : ℕ} (hdeg : Module.finrank F L = k * (k - 1)) :
    Module.finrank (subfieldLeft F L k) L = k := by
  have hk := two_le_of_finrank_eq_mul_sub_one hdeg
  have hmul := Module.finrank_mul_finrank F (subfieldLeft F L k) L
  rw [finrank_subfieldLeft hdeg, hdeg, mul_comm] at hmul
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < k - 1) hmul

private lemma coprime_sub_one_self {k : ℕ} (hk : 2 ≤ k) : Nat.Coprime (k - 1) k := by
  have hcop : Nat.Coprime (k - 1) ((k - 1) + 1) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hcop

/-- `subfieldLeft F L k` and `subfieldRight F L k` are linearly disjoint over `F`. -/
theorem linearDisjoint_subfieldLeft_subfieldRight {k : ℕ}
    (hdeg : Module.finrank F L = k * (k - 1)) :
    (subfieldLeft F L k).LinearDisjoint (subfieldRight F L k) := by
  rw [IntermediateField.linearDisjoint_iff_coprime,
    finrank_subfieldLeft hdeg, finrank_subfieldRight hdeg]
  exact coprime_sub_one_self (two_le_of_finrank_eq_mul_sub_one hdeg)

/-- Intersection of `subfieldLeft F L k` and `subfieldRight F L k` is `⊥` (`F`). -/
theorem inf_subfieldLeft_subfieldRight_eq_bot {k : ℕ}
    (hdeg : Module.finrank F L = k * (k - 1)) :
    subfieldLeft F L k ⊓ subfieldRight F L k = ⊥ := by
  apply (IntermediateField.eq_iff_finrank_eq _ _).mpr
  rw [IntermediateField.finrank_inf_eq_gcd, IntermediateField.finrank_bot,
    finrank_subfieldLeft hdeg, finrank_subfieldRight hdeg]
  exact coprime_sub_one_self (two_le_of_finrank_eq_mul_sub_one hdeg)

/-- Composita `subfieldLeft F L k ⊔ subfieldRight F L k` equals `⊤` (`L`). -/
theorem sup_subfieldLeft_subfieldRight_eq_top {k : ℕ}
    (hdeg : Module.finrank F L = k * (k - 1)) :
    subfieldLeft F L k ⊔ subfieldRight F L k = ⊤ := by
  apply (IntermediateField.eq_iff_finrank_eq _ _).mpr
  rw [IntermediateField.finrank_sup_eq_lcm, IntermediateField.finrank_top', hdeg,
    finrank_subfieldLeft hdeg, finrank_subfieldRight hdeg,
    (coprime_sub_one_self (two_le_of_finrank_eq_mul_sub_one hdeg)).lcm_eq_mul, mul_comm]

private lemma finrank_cosetSubgeometrySubmodule {k : ℕ}
    (hdeg : Module.finrank F L = k * (k - 1)) {α : L} (hα : α ≠ 0) :
    Module.finrank F (cosetSubgeometrySubmodule F L k α) = k := by
  let f : subfieldRight F L k →ₗ[F] cosetSubgeometrySubmodule F L k α :=
    { toFun := fun y : subfieldRight F L k ↦
        ⟨(y : L) * α, mem_cosetSubgeometrySubmodule_iff.mpr ⟨(y : L), y.2, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (add_mul (x : L) (y : L) α)
      map_smul' := fun c x ↦ Subtype.ext (by
        change (c • (x : L)) * α = c • ((x : L) * α)
        rw [Algebra.smul_def, Algebra.smul_def, mul_assoc]) }
  have hbij : Function.Bijective f :=
    ⟨fun x y hxy ↦ Subtype.ext (mul_right_cancel₀ hα (Subtype.ext_iff.mp hxy)), fun ⟨v, hv⟩ ↦ by
      obtain ⟨y, hy, rfl⟩ := mem_cosetSubgeometrySubmodule_iff.mp hv; exact ⟨⟨y, hy⟩, rfl⟩⟩
  rw [← (LinearEquiv.ofBijective f hbij).finrank_eq, finrank_subfieldRight hdeg]

omit [Finite L] in
/-- For `α ≠ 0`, `cosetSubgeometryPointSet F L k α` coincides with the `F`-linear set of
`cosetSubgeometrySubmodule F L k α` in `ℙ (subfieldLeft F L k) L`. -/
theorem cosetSubgeometryPointSet_eq_linearSet {k : ℕ} {α : L} (hα : α ≠ 0) :
    cosetSubgeometryPointSet F L k α =
      linearSet (subfieldLeft F L k) (cosetSubgeometrySubmodule F L k α) := by
  let E' := subfieldLeft F L k
  change cosetSubgeometryPointSet F L k α = linearSet E' (cosetSubgeometrySubmodule F L k α)
  ext P
  simp only [mem_cosetSubgeometryPointSet_iff, mem_linearSet_iff,
    mem_cosetSubgeometrySubmodule_iff]
  constructor
  · rintro ⟨ρ, ⟨x, hx, y, hy, rfl⟩, hρ0, hmul0, rfl⟩
    have hx0 : x ≠ 0 := left_ne_zero_of_mul hρ0
    have hy0 : y ≠ 0 := right_ne_zero_of_mul hρ0
    refine ⟨y * α, ⟨y, hy, rfl⟩, mul_ne_zero hy0 hα, ?_⟩
    let uE : E'ˣ := Units.mk0 ⟨x, hx⟩ (Subtype.ext_iff.not.mpr hx0)
    have hsmul : uE • (y * α) = x * y * α := by
      rw [Units.smul_def, Algebra.smul_def]; exact (mul_assoc x y α).symm
    exact ((mk_eq_mk_iff E' (x * y * α) (y * α) hmul0
      (mul_ne_zero hy0 hα)).mpr ⟨uE, hsmul⟩).symm
  · rintro ⟨_, ⟨y, hy, rfl⟩, hya0, rfl⟩
    exact ⟨y, mem_subfieldProduct_of_mem_right F L hy, left_ne_zero_of_mul hya0, hya0, rfl⟩

private lemma linearIndependent_subfieldLeft_of_basis_right {k : ℕ}
    (hdeg : Module.finrank F L = k * (k - 1)) {ι : Type*}
    (b : Module.Basis ι F (subfieldRight F L k)) :
    LinearIndependent (subfieldLeft F L k) (fun i ↦ (b i : L)) :=
  (linearDisjoint_subfieldLeft_subfieldRight hdeg).linearIndependent_right b.linearIndependent

/-- For `α ≠ 0`, `cosetSubgeometrySubmodule F L k α` defines an `F`-subgeometry of
`ℙ (subfieldLeft F L k) L`. -/
theorem cosetSubgeometry_isSubgeometry {k : ℕ}
    (hdeg : Module.finrank F L = k * (k - 1)) {α : L} (hα : α ≠ 0) :
    IsSubgeometry (subfieldLeft F L k) (cosetSubgeometrySubmodule F L k α) := by
  rw [isSubgeometry_iff]
  refine ⟨(finrank_cosetSubgeometrySubmodule hdeg hα).trans
    (finrank_over_subfieldLeft hdeg).symm, ?_⟩
  rw [span_linearSet]
  apply Subspace.submodule.injective
  rw [Subspace.submodule.apply_symm_apply, Subspace.submodule.map_top]
  let b := Module.finBasis F (subfieldRight F L k)
  have hli0 : LinearIndependent (subfieldLeft F L k) (fun i ↦ (b i : L)) :=
    linearIndependent_subfieldLeft_of_basis_right hdeg b
  have hli : LinearIndependent (subfieldLeft F L k) (fun i ↦ (b i : L) * α) := by
    rw [Fintype.linearIndependent_iff] at hli0 ⊢
    intro g hg i
    have hg' : (∑ j, g j • (b j : L)) * α = 0 := by
      simpa only [Finset.sum_mul, Algebra.smul_def, mul_assoc] using hg
    exact hli0 g ((mul_eq_zero.mp hg').resolve_right hα) i
  have hspan_top :
      Submodule.span (subfieldLeft F L k) (Set.range fun i ↦ (b i : L) * α) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_subfieldRight hdeg,
      finrank_over_subfieldLeft hdeg]
  refine eq_top_iff.mpr (hspan_top ▸ Submodule.span_mono ?_)
  rintro _ ⟨i, rfl⟩
  exact mem_cosetSubgeometrySubmodule_iff.mpr ⟨(b i : L), (b i).2, rfl⟩

/-- Every point of a coset subgeometry (`α ≠ 0`) has weight `1` over `F`. -/
theorem linearSetWeight_cosetSubgeometry_eq_one {k : ℕ}
    (hdeg : Module.finrank F L = k * (k - 1)) {α : L} (hα : α ≠ 0)
    {P : ℙ (subfieldLeft F L k) L}
    (hP : P ∈ linearSet (subfieldLeft F L k) (cosetSubgeometrySubmodule F L k α)) :
    linearSetWeight (subfieldLeft F L k) (cosetSubgeometrySubmodule F L k α) P = 1 :=
  linearSetWeight_eq_one_of_isSubgeometry (cosetSubgeometry_isSubgeometry hdeg hα) hP

/-- Cardinality of a coset subgeometry `cosetSubgeometryPointSet F L k α` (`α ≠ 0`) satisfies
`(Nat.card F - 1) * (cosetSubgeometryPointSet F L k α).ncard = Nat.card F ^ k - 1`. -/
theorem mul_ncard_cosetSubgeometryPointSet {k : ℕ}
    (hdeg : Module.finrank F L = k * (k - 1)) {α : L} (hα : α ≠ 0) :
    (Nat.card F - 1) * (cosetSubgeometryPointSet F L k α).ncard = Nat.card F ^ k - 1 := by
  rw [cosetSubgeometryPointSet_eq_linearSet (F := F) (L := L) hα,
    mul_ncard_linearSet_of_isSubgeometry (cosetSubgeometry_isSubgeometry hdeg hα),
    finrank_over_subfieldLeft hdeg]

/-- Every coset subgeometry (`α ≠ 0`) is a `1`-blocking set (hyperplane blocking set) in
`ℙ (subfieldLeft F L k) L`. -/
theorem isBlockingSet_cosetSubgeometryPointSet {k : ℕ}
    (hdeg : Module.finrank F L = k * (k - 1)) {α : L} (hα : α ≠ 0) :
    IsBlockingSet (k - 1) (cosetSubgeometryPointSet F L k α) := by
  have hk := two_le_of_finrank_eq_mul_sub_one hdeg
  let E' := subfieldLeft F L k
  rw [cosetSubgeometryPointSet_eq_linearSet (F := F) (L := L) hα]
  intro H hH
  have hdim_sum : Module.finrank F L <
      Module.finrank F (H.submodule.restrictScalars F) +
        Module.finrank F (cosetSubgeometrySubmodule F L k α) := by
    have hH_F : Module.finrank F (H.submodule.restrictScalars F) = (k - 1) * (k - 1) := by
      have hmul := Module.finrank_mul_finrank F E' H.submodule
      rw [hH, finrank_subfieldLeft hdeg, mul_comm] at hmul; exact hmul.symm
    rw [hH_F, finrank_cosetSubgeometrySubmodule hdeg hα, hdeg]
    zify [show 1 ≤ k by omega]; nlinarith
  have hne_bot : (H.submodule.restrictScalars F) ⊓ cosetSubgeometrySubmodule F L k α ≠ ⊥ := by
    intro hbot
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
      (H.submodule.restrictScalars F) (cosetSubgeometrySubmodule F L k α)
    rw [hbot, finrank_bot, add_zero] at hgrass
    have hle : Module.finrank F ↥((H.submodule.restrictScalars F) ⊔
        cosetSubgeometrySubmodule F L k α) ≤ Module.finrank F L := Submodule.finrank_le _
    omega
  obtain ⟨v, ⟨hvH, hvU⟩, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  exact ⟨mk E' v hv0, (Subspace.mem_submodule_iff H hv0).mp hvH, ⟨v, hvU, hv0, rfl⟩⟩

end SubgeometryPartition

/-! ### 3. Cardinalities of `R^*` and `B(k, q)` -/

section CardinalityFormulas

variable {F L : Type*} [Field F] [Finite F] [Field L] [Finite L] [Algebra F L]

/-- Cardinality of `subfieldProductUnits F L k` (`r = |R^*|`):
`(Nat.card F - 1) * Nat.card (subfieldProductUnits F L k) =`
`(Nat.card F ^ (k - 1) - 1) * (Nat.card F ^ k - 1)`. -/
theorem mul_natCard_subfieldProductUnits {k : ℕ}
    (hdeg : Module.finrank F L = k * (k - 1)) :
    (Nat.card F - 1) * Nat.card (subfieldProductUnits F L k) =
      (Nat.card F ^ (k - 1) - 1) * (Nat.card F ^ k - 1) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype L := Fintype.ofFinite L
  let K₁ := subfieldLeft F L k
  let K₂ := subfieldRight F L k
  let _ : Fintype K₁ := Fintype.ofFinite K₁
  let _ : Fintype K₂ := Fintype.ofFinite K₂
  let φ : K₁ˣ × K₂ˣ →* subfieldProductUnits F L k :=
    { toFun := fun p ↦ ⟨Units.map K₁.val.toMonoidHom p.1 * Units.map K₂.val.toMonoidHom p.2,
        ⟨(p.1 : L), p.1.1.2, (p.2 : L), p.2.1.2, rfl⟩⟩
      map_one' := by ext; simp
      map_mul' := fun p q ↦ by ext; simp [mul_mul_mul_comm] }
  have hsurj : Function.Surjective φ := by
    rintro ⟨u, x, hx, y, hy, hxy⟩
    have hx0 : x ≠ 0 := left_ne_zero_of_mul (hxy ▸ u.ne_zero)
    have hy0 : y ≠ 0 := right_ne_zero_of_mul (hxy ▸ u.ne_zero)
    refine ⟨(Units.mk0 ⟨x, hx⟩ (Subtype.ext_iff.not.mpr hx0),
      Units.mk0 ⟨y, hy⟩ (Subtype.ext_iff.not.mpr hy0)), ?_⟩
    ext; exact hxy
  have hker_card : Nat.card φ.ker = Nat.card F - 1 := by
    let f : Fˣ → φ.ker := fun a ↦
      ⟨(Units.mk0 (algebraMap F K₁ a) ((map_ne_zero _).mpr a.ne_zero),
        Units.mk0 (algebraMap F K₂ a⁻¹) ((map_ne_zero _).mpr (inv_ne_zero a.ne_zero))), by
        rw [MonoidHom.mem_ker]; ext
        change (algebraMap F L a) * (algebraMap F L a⁻¹) = 1
        rw [← map_mul, mul_inv_cancel₀ a.ne_zero, map_one]⟩
    have hbij : Function.Bijective f := by
      refine ⟨fun a b hab ↦ ?_, fun p ↦ ?_⟩
      · have h1 : (((f a).1.1 : K₁) : L) = (((f b).1.1 : K₁) : L) :=
          congrArg (fun q : φ.ker ↦ ((q.1.1 : K₁) : L)) hab
        exact Units.ext ((algebraMap F L).injective h1)
      · have hprod : (p.1.1.1 : L) * (p.1.2.1 : L) = 1 :=
          congrArg (fun u : subfieldProductUnits F L k ↦ (u.1 : L)) (MonoidHom.mem_ker.mp p.2)
        have hmem : (p.1.1.1 : L) ∈ K₁ ⊓ K₂ := by
          refine ⟨p.1.1.1.2, ?_⟩
          rw [eq_inv_of_mul_eq_one_left hprod]; exact K₂.inv_mem p.1.2.1.2
        rw [inf_subfieldLeft_subfieldRight_eq_bot (F := F) (L := L) hdeg,
          IntermediateField.mem_bot] at hmem
        obtain ⟨a, ha⟩ := hmem
        have ha0 : a ≠ 0 := fun h0 ↦
          p.1.1.ne_zero (Subtype.ext (by rw [← ha, h0, map_zero]; rfl))
        refine ⟨Units.mk0 a ha0, ?_⟩
        ext
        · exact ha
        · change algebraMap F L a⁻¹ = (p.1.2.1 : L)
          rw [map_inv₀, ha]; exact (eq_inv_of_mul_eq_one_right hprod).symm
    rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card,
      Fintype.card_units, Nat.card_eq_fintype_card]
  have hquot := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  have hquot_equiv := QuotientGroup.quotientKerEquivOfSurjective φ hsurj
  rw [Nat.card_congr hquot_equiv.toEquiv, hker_card, mul_comm] at hquot
  have hprod_card : Nat.card (K₁ˣ × K₂ˣ) =
      (Nat.card F ^ (k - 1) - 1) * (Nat.card F ^ k - 1) := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_units,
      Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card]
    dsimp only [K₁, K₂]
    rw [subfieldLeft_def, subfieldRight_def,
      IntermediateField.natCard_frobeniusPow_of_dvd (K := F) (L := L)
        ⟨k, by rw [hdeg, mul_comm]⟩,
      IntermediateField.natCard_frobeniusPow_of_dvd (K := F) (L := L) ⟨k - 1, hdeg⟩]
  rw [← hprod_card, hquot]

/-- Cardinality of `bSet F L k`: letting `r = Nat.card (subfieldProductUnits F L k)`,
`r * (bSet F L k).ncard = (r + 1) ^ (k - 1) - 1`. -/
theorem mul_ncard_bSet_eq (k : ℕ) :
    Nat.card (subfieldProductUnits F L k) * (bSet F L k).ncard =
      (Nat.card (subfieldProductUnits F L k) + 1) ^ (k - 1) - 1 := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  let Rstar := subfieldProductUnits F L k
  let _ : Fintype Rstar := Fintype.ofFinite Rstar
  let _ : Fintype (bSet F L k) := Fintype.ofFinite (bSet F L k)
  let V_R := {v : Fin (k - 1) → L // (∀ i, v i ∈ subfieldProduct F L k) ∧ v ≠ 0}
  let _ : Fintype V_R := Fintype.ofFinite V_R
  let π : V_R → (bSet F L k) := fun v ↦ ⟨mk L v.1 v.2.2, ⟨v.1, v.2.1, v.2.2, rfl⟩⟩
  have hfib : ∀ P : bSet F L k, Fintype.card {v : V_R // π v = P} = Nat.card Rstar := by
    rintro ⟨P, v₀, hv₀R, hv₀0, rfl⟩
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv₀0
    let f : Rstar → {v : V_R // π v = ⟨mk L v₀ hv₀0, ⟨v₀, hv₀R, hv₀0, rfl⟩⟩} := fun u ↦
      ⟨⟨(u.1 : L) • v₀, fun i ↦ mul_mem_subfieldProduct F L u.2 (hv₀R i),
        smul_ne_zero u.1.ne_zero hv₀0⟩,
        Subtype.ext ((mk_eq_mk_iff L ((u.1 : L) • v₀) v₀
          (smul_ne_zero u.1.ne_zero hv₀0) hv₀0).mpr ⟨u.1, rfl⟩)⟩
    have hbij : Function.Bijective f := by
      refine ⟨fun u₁ u₂ h ↦ ?_, fun x ↦ ?_⟩
      · have h1 : ((u₁.1 : L) • v₀) i₀ = ((u₂.1 : L) • v₀) i₀ :=
          congrFun (congrArg (fun y ↦ y.1.1) h) i₀
        exact Subtype.ext (Units.ext (mul_right_cancel₀ hi₀ h1))
      · obtain ⟨c, hc⟩ :=
          (mk_eq_mk_iff L x.1.1 v₀ x.1.2.2 hv₀0).mp (Subtype.ext_iff.mp x.2)
        have hv_i₀ : (c : L) * v₀ i₀ = x.1.1 i₀ := congrFun hc i₀
        have hcR : (c : L) ∈ subfieldProduct F L k := by
          have h1 : (c : L) = x.1.1 i₀ * (v₀ i₀)⁻¹ :=
            mul_right_cancel₀ hi₀ (by rw [mul_assoc, inv_mul_cancel₀ hi₀, mul_one, hv_i₀])
          rw [h1]
          exact mul_mem_subfieldProduct F L (x.1.2.1 i₀) (inv_mem_subfieldProduct F L (hv₀R i₀))
        refine ⟨⟨c, hcR⟩, ?_⟩
        ext i; exact congrFun hc i
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (Equiv.ofBijective f hbij)]
  have htot : Fintype.card V_R = ∑ P : bSet F L k, Fintype.card {v : V_R // π v = P} := by
    rw [← Fintype.card_sigma]; exact Fintype.card_congr (Equiv.sigmaFiberEquiv π).symm
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at htot
  have hR_card : Nat.card (subfieldProduct F L k) = Nat.card Rstar + 1 := by
    let α_opt : Option Rstar ≃ subfieldProduct F L k :=
      { toFun := fun o ↦ match o with
          | none => ⟨0, zero_mem_subfieldProduct F L k⟩
          | some u => ⟨(u.1 : L), u.2⟩
        invFun := fun z ↦ if hz : (z : L) = 0 then none else some ⟨Units.mk0 (z : L) hz, z.2⟩
        left_inv := fun o ↦ by cases o <;> simp
        right_inv := fun z ↦ by
          by_cases hz : (z : L) = 0
          · simp only [hz, ↓reduceDIte]; ext; exact hz.symm
          · simp [hz] }
    rw [Nat.card_congr α_opt.symm, Nat.card_eq_fintype_card, Fintype.card_option,
      ← Nat.card_eq_fintype_card]
  have hVR_card : Fintype.card V_R + 1 = (Nat.card Rstar + 1) ^ (k - 1) := by
    let β_opt : Option V_R ≃ (Fin (k - 1) → subfieldProduct F L k) :=
      { toFun := fun o ↦ match o with
          | none => fun _ ↦ ⟨0, zero_mem_subfieldProduct F L k⟩
          | some v => fun i ↦ ⟨v.1 i, v.2.1 i⟩
        invFun := fun f ↦
          if hf : (fun i ↦ (f i : L)) = 0 then none
          else some ⟨fun i ↦ (f i : L), fun i ↦ (f i).2, hf⟩
        left_inv := fun o ↦ by cases o with
          | none => dsimp only; exact dite_eq_left_iff.mpr fun h ↦ absurd rfl h
          | some v => simp [v.2.2]
        right_inv := fun f ↦ by
          by_cases hf : (fun i ↦ (f i : L)) = 0
          · simp only [hf, ↓reduceDIte]; ext i; exact (congrFun hf i).symm
          · simp [hf] }
    have h1 := Nat.card_congr β_opt
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card,
      Nat.card_fun, Nat.card_fin, hR_card, Nat.card_eq_fintype_card] at h1
    exact h1
  have hbSet_card : (bSet F L k).ncard = Fintype.card (bSet F L k) :=
    (Nat.card_coe_set_eq (bSet F L k)).symm.trans Nat.card_eq_fintype_card
  rw [hbSet_card, mul_comm, ← htot, ← hVR_card, Nat.add_sub_cancel]

end CardinalityFormulas

/-! ### 4. `R`-Independence and Non-Blocking Criterion -/

section RIndependenceAndNotBlocking

variable {F L : Type*} [Field F] [Finite F] [Field L] [Finite L] [Algebra F L]

omit [Finite L] in
private lemma ne_zero_of_isSubfieldProductIndependent {k : ℕ} {α : Fin (k - 1) → L}
    (hind : IsSubfieldProductIndependent F L k α) (i : Fin (k - 1)) : α i ≠ 0 := by
  intro hi
  let eᵢ : Fin (k - 1) → L := Pi.single i 1
  have hsum0 : ∑ j : Fin (k - 1), eᵢ j * α j = 0 := by
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [eᵢ, Pi.single_eq_of_ne hji])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp [eᵢ, hi]
  have h1 : eᵢ i = 0 := hind eᵢ
    (fun j ↦ by by_cases hji : j = i <;> simp [eᵢ, hji]) hsum0 i
  simp only [eᵢ, Pi.single_eq_same] at h1
  exact one_ne_zero h1

/-- If `α : Fin (k - 1) → L` is $R$-independent over `R = subfieldProduct F L k`, then the union
`cosetSubgeometryUnion F L k α` of the corresponding coset subgeometries is a projective strong
`1`-blocking set in `ℙ (subfieldLeft F L k) L`. -/
theorem isStrongBlockingSet_cosetSubgeometryUnion_of_isSubfieldProductIndependent
    {k : ℕ} (hdeg : Module.finrank F L = k * (k - 1))
    {α : Fin (k - 1) → L} (hind : IsSubfieldProductIndependent F L k α) :
    IsStrongBlockingSet (cosetSubgeometryUnion F L k α) 1 := by
  have hα_ne : ∀ i : Fin (k - 1), α i ≠ 0 := ne_zero_of_isSubfieldProductIndependent hind
  intro H hH
  have hHdim : Module.finrank (subfieldLeft F L k) H = k - 1 := by
    have hq := Submodule.finrank_quotient_add_finrank H
    rw [hH, finrank_over_subfieldLeft hdeg] at hq; omega
  have hblk : ∀ i : Fin (k - 1), ∃ ρ : L, ρ ∈ subfieldProduct F L k ∧ ρ ≠ 0 ∧ ρ * α i ∈ H := by
    intro i
    obtain ⟨P, hPH, hPi⟩ :=
      isBlockingSet_cosetSubgeometryPointSet (F := F) (L := L) hdeg (hα_ne i)
        H.projectivization (by rw [Subspace.submodule.apply_symm_apply]; exact hHdim)
    obtain ⟨ρ, hρR, hρ0, hmul0, rfl⟩ := (mem_cosetSubgeometryPointSet_iff F L).mp hPi
    have hmem : ρ * α i ∈ H.projectivization.submodule :=
      (Subspace.mem_submodule_iff H.projectivization hmul0).mpr hPH
    rw [Subspace.submodule.apply_symm_apply] at hmem
    exact ⟨ρ, hρR, hρ0, hmem⟩
  choose ρ hρR hρ0 hρH using hblk
  have hli : LinearIndependent (subfieldLeft F L k) (fun i : Fin (k - 1) ↦ ρ i * α i) := by
    rw [Fintype.linearIndependent_iff]
    intro σ hσ i
    have hprod_mem : ∀ j : Fin (k - 1),
        ((σ j : subfieldLeft F L k) : L) * ρ j ∈ subfieldProduct F L k := fun j ↦
      mul_mem_subfieldProduct F L (mem_subfieldProduct_of_mem_left F L (σ j).2) (hρR j)
    have hsum : ∑ j : Fin (k - 1), (((σ j : subfieldLeft F L k) : L) * ρ j) * α j = 0 := by
      change ∑ j : Fin (k - 1), ((σ j : subfieldLeft F L k) : L) * (ρ j * α j) = 0 at hσ
      simpa only [mul_assoc] using hσ
    have hzero := hind (fun j ↦ ((σ j : subfieldLeft F L k) : L) * ρ j) hprod_mem hsum i
    exact Subtype.ext ((mul_eq_zero.mp hzero).resolve_right (hρ0 i))
  have hspan_le : Submodule.span (subfieldLeft F L k)
      {v : L | ∃ hv : v ≠ 0,
        mk (subfieldLeft F L k) v hv ∈ cosetSubgeometryUnion F L k α ∧ v ∈ H} ≤ H :=
    Submodule.span_le.mpr fun _ ⟨_, _, hvH⟩ ↦ hvH
  refine Submodule.eq_of_le_of_finrank_eq hspan_le ?_
  have hsub : Submodule.span (subfieldLeft F L k) (Set.range fun i : Fin (k - 1) ↦ ρ i * α i) ≤
      Submodule.span (subfieldLeft F L k)
        {v : L | ∃ hv : v ≠ 0,
          mk (subfieldLeft F L k) v hv ∈ cosetSubgeometryUnion F L k α ∧ v ∈ H} := by
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    have hmul0 : ρ i * α i ≠ 0 := mul_ne_zero (hρ0 i) (hα_ne i)
    exact ⟨hmul0, (mem_cosetSubgeometryUnion_iff F L).mpr ⟨i, ρ i, hρR i, hρ0 i, hmul0, rfl⟩,
      hρH i⟩
  have hle1 := Submodule.finrank_mono hsub
  have hle2 := Submodule.finrank_mono hspan_le
  rw [finrank_span_eq_card hli, Fintype.card_fin] at hle1
  rw [hHdim] at hle2 ⊢; omega

/-- If `k ≤ Nat.card F` (`q ≥ k`) and `cosetSubgeometryUnion F L k α` is a projective strong
`1`-blocking set in `ℙ (subfieldLeft F L k) L`, then `α` is $R$-independent. -/
theorem isSubfieldProductIndependent_of_isStrongBlockingSet_cosetSubgeometryUnion
    {k : ℕ} (hdeg : Module.finrank F L = k * (k - 1))
    (hqk : k ≤ Nat.card F) {α : Fin (k - 1) → L}
    (hstrong : IsStrongBlockingSet (cosetSubgeometryUnion F L k α) 1) :
    IsSubfieldProductIndependent F L k α := by
  classical
  have hk := two_le_of_finrank_eq_mul_sub_one hdeg
  let _ : Fintype L := Fintype.ofFinite L
  let E' := subfieldLeft F L k
  let _ : Fintype E' := Fintype.ofFinite E'
  have hE'_dim : Module.finrank E' L = k := finrank_over_subfieldLeft hdeg
  have hE'_card : Nat.card E' = Nat.card F ^ (k - 1) := by
    dsimp only [E']; rw [subfieldLeft_def,
      IntermediateField.natCard_frobeniusPow_of_dvd (K := F) (L := L) ⟨k, by rw [hdeg, mul_comm]⟩]
  intro ρ hρR hsum
  by_contra hnot; push Not at hnot
  obtain ⟨i₀, hi₀⟩ := hnot
  have hex_W₀ : ∃ W₀ : Submodule E' L, Module.finrank E' W₀ = k - 2 ∧
      ∀ i : Fin (k - 1), α i ≠ 0 → ∃ (w : L) (_ : w ∈ W₀) (hw0 : w ≠ 0),
        mk E' w hw0 ∈ cosetSubgeometryPointSet F L k (α i) := by
    let nonzeroIdx : Finset (Fin (k - 1)) := Finset.univ.filter fun i ↦ ρ i * α i ≠ 0
    let w_choice : Fin (k - 1) → L := fun i ↦ if _ : ρ i * α i ≠ 0 then ρ i * α i else α i
    have hex_erase : ∃ j₀ : Fin (k - 1), w_choice j₀ ∈ Submodule.span E'
        (w_choice '' ((Finset.univ.erase j₀ : Finset (Fin (k - 1))) : Set (Fin (k - 1)))) := by
      by_cases hnz : nonzeroIdx.Nonempty
      · obtain ⟨j₀, hj₀⟩ := hnz
        refine ⟨j₀, ?_⟩
        have hj₀_ne : ρ j₀ * α j₀ ≠ 0 := (Finset.mem_filter.mp hj₀).2
        have htot : ∑ i ∈ nonzeroIdx, ρ i * α i = 0 :=
          (Finset.sum_subset (Finset.subset_univ nonzeroIdx) fun i _ hi ↦ by
            simp only [nonzeroIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
            exact hi).trans hsum
        rw [← Finset.add_sum_erase nonzeroIdx _ hj₀, add_eq_zero_iff_eq_neg] at htot
        have hlhs : w_choice j₀ = ρ j₀ * α j₀ := dite_eq_left_iff.mpr fun h ↦ absurd hj₀_ne h
        have hrhs : ∑ i ∈ nonzeroIdx.erase j₀, w_choice i =
            ∑ i ∈ nonzeroIdx.erase j₀, ρ i * α i :=
          Finset.sum_congr rfl fun i hi ↦ dite_eq_left_iff.mpr fun h ↦
            absurd (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2 h
        rw [hlhs, htot, ← hrhs]
        exact Submodule.neg_mem _ (Submodule.sum_mem _ fun m hm ↦ Submodule.subset_span
          ⟨m, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hm).1, Finset.mem_univ m⟩, rfl⟩)
      · rw [Finset.not_nonempty_iff_eq_empty] at hnz
        have hi₀0 : ρ i₀ * α i₀ = 0 := by
          by_contra hne
          have hmem : i₀ ∈ nonzeroIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hne⟩
          rw [hnz] at hmem; exact Finset.notMem_empty i₀ hmem
        have hαi₀ : α i₀ = 0 := (mul_eq_zero.mp hi₀0).resolve_left hi₀
        exact ⟨i₀, by simp [w_choice, hαi₀]⟩
    obtain ⟨j₀, hj₀_mem⟩ := hex_erase
    let S_gen : Finset (Fin (k - 1)) := Finset.univ.erase j₀
    have hsub : Submodule.span E' (Set.range w_choice) ≤
        Submodule.span E' (w_choice '' (S_gen : Set (Fin (k - 1)))) := by
      refine Submodule.span_le.mpr ?_; rintro _ ⟨i, rfl⟩
      by_cases hij : i = j₀
      · exact hij ▸ hj₀_mem
      · exact Submodule.subset_span ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩, rfl⟩
    have hspan_le : Module.finrank E' (Submodule.span E' (Set.range w_choice)) ≤ k - 2 :=
      calc Module.finrank E' (Submodule.span E' (Set.range w_choice))
          ≤ Module.finrank E' (Submodule.span E' (w_choice '' (S_gen : Set (Fin (k - 1))))) :=
            Submodule.finrank_mono hsub
        _ ≤ (w_choice '' (S_gen : Set (Fin (k - 1)))).ncard :=
            finrank_span_le_ncard _ (Set.toFinite _)
        _ ≤ S_gen.card :=
            (Set.ncard_image_le (Set.toFinite _)).trans_eq (Set.ncard_coe_finset _)
        _ = k - 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
            omega
    set W : Submodule E' L := Submodule.span E' (Set.range w_choice)
    obtain ⟨C, hWC⟩ := Submodule.exists_isCompl W
    have hCdim : Module.finrank E' W + Module.finrank E' C = k := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq W C
      rw [hWC.sup_eq_top, hWC.inf_eq_bot, finrank_top, finrank_bot, add_zero, hE'_dim] at h1
      exact h1.symm
    let bC := Module.finBasis E' C
    let d := (k - 2) - Module.finrank E' W
    have hd_le : d ≤ Module.finrank E' C := by omega
    let C₀ : Submodule E' C := Submodule.span E' (Set.range (bC ∘ Fin.castLE hd_le))
    have hC₀_dim : Module.finrank E' C₀ = d := by
      rw [finrank_span_eq_card (bC.linearIndependent.comp _ (Fin.castLE_injective hd_le)),
        Fintype.card_fin]
    let W₀ : Submodule E' L := W ⊔ C₀.map C.subtype
    have hdisj : Disjoint W (C₀.map C.subtype) :=
      hWC.disjoint.mono_right (Submodule.map_subtype_le C C₀)
    have hW₀_dim : Module.finrank E' W₀ = k - 2 := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (C₀.map C.subtype)
      dsimp only [W₀]; dsimp only [d] at hC₀_dim
      rw [hdisj.eq_bot, finrank_bot, add_zero, Submodule.finrank_map_subtype_eq, hC₀_dim] at h1
      omega
    refine ⟨W₀, hW₀_dim, fun i hαi ↦ ?_⟩
    have hw_mem : w_choice i ∈ W₀ := Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩)
    by_cases hρiαi : ρ i * α i ≠ 0
    · have hw_eq : w_choice i = ρ i * α i := dite_eq_left_iff.mpr fun h ↦ absurd hρiαi h
      refine ⟨w_choice i, hw_mem, hw_eq ▸ hρiαi, (mem_cosetSubgeometryPointSet_iff F L).mpr
        ⟨ρ i, hρR i, left_ne_zero_of_mul hρiαi, hρiαi, by dsimp only [E']; simp only [hw_eq]⟩⟩
    · have hw_eq : w_choice i = α i := dite_eq_right_iff.mpr fun h ↦ absurd h hρiαi
      have h1α : (1 : L) * α i ≠ 0 := by rwa [one_mul]
      refine ⟨w_choice i, hw_mem, hw_eq ▸ hαi, (mem_cosetSubgeometryPointSet_iff F L).mpr
        ⟨1, one_mem_subfieldProduct F L k, one_ne_zero, h1α,
          by dsimp only [E']; simp only [one_mul, hw_eq]⟩⟩
  obtain ⟨W₀, hW₀_dim, hW₀_hit⟩ := hex_W₀
  let ℋset : Set (Projectivization.Subspace E' L) :=
    {H | W₀.projectivization ≤ H ∧ Module.finrank E' H.submodule = k - 1}
  have hW₀_le : ∀ {M : Projectivization.Subspace E' L}, M ∈ ℋset → W₀ ≤ M.submodule := fun hM ↦ by
    have h := Subspace.submodule.monotone hM.1; rwa [Subspace.submodule.apply_symm_apply] at h
  let ℋ : Finset (Projectivization.Subspace E' L) := (Set.toFinite ℋset).toFinset
  have hℋ_card : ℋ.card = qSum (Nat.card F ^ (k - 1)) 2 := by
    have h := ncard_hyperplanes_containing (K := E') (V := L) W₀.projectivization
      (by rw [hE'_dim]; omega)
    rw [Subspace.submodule.apply_symm_apply, hW₀_dim, hE'_dim, hE'_card,
      show k - (k - 2) = 2 by omega] at h
    change ℋset.ncard = qSum (Nat.card F ^ (k - 1)) 2 at h
    rwa [← Set.ncard_eq_toFinset_card ℋset (Set.toFinite ℋset)]
  have hbad_bound : ∀ i : Fin (k - 1),
      (Nat.card F - 1) *
        (ℋ.filter fun M ↦
          ∃ P ∈ cosetSubgeometryPointSet F L k (α i), P ∈ M ∧ P ∉ W₀.projectivization).card ≤
        Nat.card F ^ (k - 1) - 1 := by
    intro i
    by_cases hαi : α i = 0
    · have hemp : (ℋ.filter fun M ↦
          ∃ P ∈ cosetSubgeometryPointSet F L k (α i), P ∈ M ∧ P ∉ W₀.projectivization) = ∅ := by
        ext M; simp [hαi]
      rw [hemp, Finset.card_empty, mul_zero]; exact Nat.zero_le _
    · obtain ⟨wᵢ, hwᵢW₀, hwᵢ0, hmem_pt⟩ := hW₀_hit i hαi
      let Uᵢ := cosetSubgeometrySubmodule F L k (α i)
      have hmem_lin : mk E' wᵢ hwᵢ0 ∈ linearSet E' Uᵢ := by
        rw [← cosetSubgeometryPointSet_eq_linearSet (F := F) (L := L) hαi]; exact hmem_pt
      obtain ⟨uᵢ, huᵢUᵢ, huᵢ0, hmk_u⟩ := hmem_lin
      obtain ⟨cᵢ, hcᵢ⟩ := (mk_eq_mk_iff E' uᵢ wᵢ huᵢ0 hwᵢ0).mp hmk_u
      have huᵢW₀ : uᵢ ∈ W₀ := by rw [← hcᵢ, Units.smul_def]; exact W₀.smul_mem (cᵢ : E') hwᵢW₀
      let Iᵢ : Submodule F L := (W₀.restrictScalars F) ⊓ Uᵢ
      have hIᵢ_pos : 1 ≤ Module.finrank F Iᵢ := by
        have h1 := Submodule.finrank_mono
          ((Submodule.span_singleton_le_iff_mem uᵢ Iᵢ).mpr ⟨huᵢW₀, huᵢUᵢ⟩)
        rwa [finrank_span_singleton huᵢ0] at h1
      have hUᵢ_dim : Module.finrank F Uᵢ = k := finrank_cosetSubgeometrySubmodule hdeg hαi
      let Qᵢ := Uᵢ ⧸ (Iᵢ.comap Uᵢ.subtype)
      let _ : Fintype Qᵢ := Fintype.ofFinite Qᵢ
      let _ : Fintype (ℙ F Qᵢ) := Fintype.ofFinite (ℙ F Qᵢ)
      let badℋ := ℋ.filter fun M ↦
        ∃ P ∈ cosetSubgeometryPointSet F L k (α i), P ∈ M ∧ P ∉ W₀.projectivization
      have hex_coset : ∀ M ∈ badℋ, ∃ q : Qᵢ, q ≠ 0 ∧
          ∃ v : Uᵢ, Submodule.Quotient.mk v = q ∧ (v : L) ∈ M.submodule := by
        intro M hM
        obtain ⟨_, P, hPPt, hPM, hPW₀⟩ := Finset.mem_filter.mp hM
        rw [cosetSubgeometryPointSet_eq_linearSet (F := F) (L := L) hαi] at hPPt
        obtain ⟨v, hvU, hv0, rfl⟩ := hPPt
        have hv_not_W₀ : v ∉ W₀ := fun hvW ↦
          hPW₀ ((Submodule.mem_projectivization_iff_submodule_le W₀ (mk E' v hv0)).mpr
            (by rw [submodule_mk]; exact (Submodule.span_singleton_le_iff_mem _ _).mpr hvW))
        let vU : Uᵢ := ⟨v, hvU⟩
        refine ⟨Submodule.Quotient.mk vU, fun hq0 ↦ hv_not_W₀ ?_, vU, rfl,
          (Subspace.mem_submodule_iff M hv0).mpr hPM⟩
        rw [Submodule.Quotient.mk_eq_zero] at hq0; exact hq0.1
      choose qOf hqOf_ne vOf hvOf_eq hvOf_mem using hex_coset
      have hqOf_line_inj : ∀ M₁ (h₁ : M₁ ∈ badℋ) M₂ (h₂ : M₂ ∈ badℋ) (a : Fˣ),
          (a : F) • qOf M₁ h₁ = qOf M₂ h₂ → M₁ = M₂ := by
        intro M₁ h₁ M₂ h₂ a ha
        have hM₁_mem := (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp h₁).1
        have hM₂_mem := (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp h₂).1
        have hdiff_I : (vOf M₂ h₂ : L) - (a : F) • (vOf M₁ h₁ : L) ∈ W₀ := by
          have hsub : vOf M₂ h₂ - (a : F) • vOf M₁ h₁ ∈ Iᵢ.comap Uᵢ.subtype := by
            rw [← Submodule.Quotient.eq, Submodule.Quotient.mk_smul, hvOf_eq, hvOf_eq]
            exact ha.symm
          exact hsub.1
        have hv₁_not_W₀ : (vOf M₁ h₁ : L) ∉ W₀ := fun hvW ↦
          hqOf_ne M₁ h₁ (hvOf_eq M₁ h₁ ▸
            (Submodule.Quotient.mk_eq_zero _).mpr ⟨hvW, (vOf M₁ h₁).2⟩)
        have hspan₁ : W₀ ⊔ Submodule.span E' {(vOf M₁ h₁ : L)} = M₁.submodule := by
          refine Submodule.eq_of_le_of_finrank_eq
            (sup_le (hW₀_le hM₁_mem)
              ((Submodule.span_singleton_le_iff_mem _ _).mpr (hvOf_mem M₁ h₁))) ?_
          have hinf0 : W₀ ⊓ Submodule.span E' {(vOf M₁ h₁ : L)} = ⊥ := by
            rw [eq_bot_iff]; rintro x ⟨hxW, hxS⟩
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxS
            by_cases hc : c = 0
            · simp [hc]
            · exfalso; apply hv₁_not_W₀
              have : c⁻¹ • (c • (vOf M₁ h₁ : L)) ∈ W₀ := W₀.smul_mem c⁻¹ hxW
              rwa [inv_smul_smul₀ hc] at this
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq W₀
            (Submodule.span E' {(vOf M₁ h₁ : L)})
          have hv₁0 : (vOf M₁ h₁ : L) ≠ 0 := fun h0 ↦ hv₁_not_W₀ (h0 ▸ W₀.zero_mem)
          rw [hinf0, finrank_bot, add_zero, finrank_span_singleton hv₁0, hW₀_dim] at h1
          rw [hM₁_mem.2]; omega
        have hv₁_in_M₂ : (vOf M₁ h₁ : L) ∈ M₂.submodule := by
          have hv_scaled : (a : F) • (vOf M₁ h₁ : L) ∈ M₂.submodule := by
            have heq : (a : F) • (vOf M₁ h₁ : L) =
                (vOf M₂ h₂ : L) - ((vOf M₂ h₂ : L) - (a : F) • (vOf M₁ h₁ : L)) := by abel
            rw [heq]; exact M₂.submodule.sub_mem (hvOf_mem M₂ h₂) (hW₀_le hM₂_mem hdiff_I)
          rw [← algebraMap_smul E' (a : F) (vOf M₁ h₁ : L)] at hv_scaled
          have ha_ne : algebraMap F E' (a : F) ≠ 0 := (map_ne_zero _).mpr a.ne_zero
          have hback := M₂.submodule.smul_mem (algebraMap F E' (a : F))⁻¹ hv_scaled
          rwa [inv_smul_smul₀ ha_ne] at hback
        have hle : M₁.submodule ≤ M₂.submodule := by
          rw [← hspan₁]
          exact sup_le (hW₀_le hM₂_mem) ((Submodule.span_singleton_le_iff_mem _ _).mpr hv₁_in_M₂)
        exact Subspace.submodule.injective
          (Submodule.eq_of_le_of_finrank_eq hle (hM₁_mem.2.trans hM₂_mem.2.symm))
      let ψ_proj : badℋ → ℙ F Qᵢ := fun M ↦ mk F (qOf M.1 M.2) (hqOf_ne M.1 M.2)
      have hψ_inj : Function.Injective ψ_proj := by
        intro ⟨M₁, h₁⟩ ⟨M₂, h₂⟩ heq
        obtain ⟨a, ha⟩ := (mk_eq_mk_iff F (qOf M₁ h₁) (qOf M₂ h₂)
          (hqOf_ne M₁ h₁) (hqOf_ne M₂ h₂)).mp heq
        exact Subtype.ext (hqOf_line_inj M₂ h₂ M₁ h₁ a ha).symm
      have hcard_le_proj : badℋ.card ≤ Fintype.card (ℙ F Qᵢ) := by
        rw [← Fintype.card_coe badℋ]; exact Fintype.card_le_of_injective ψ_proj hψ_inj
      have hQᵢ_dim : Module.finrank F Qᵢ ≤ k - 1 := by
        have hquot := Submodule.finrank_quotient_add_finrank (Iᵢ.comap Uᵢ.subtype)
        have heq : (Iᵢ.comap Uᵢ.subtype).map Uᵢ.subtype = Iᵢ :=
          Submodule.map_comap_eq_self (by rw [Submodule.range_subtype]; exact inf_le_right)
        have hcomap_dim : Module.finrank F (Iᵢ.comap Uᵢ.subtype) = Module.finrank F Iᵢ := by
          conv_rhs => rw [← heq]
          exact (Submodule.finrank_map_subtype_eq _ _).symm
        dsimp only [Qᵢ]; rw [hcomap_dim, hUᵢ_dim] at hquot; omega
      have hproj_card :
          (Nat.card F - 1) * Fintype.card (ℙ F Qᵢ) ≤ Nat.card F ^ (k - 1) - 1 := by
        rw [← Nat.card_eq_fintype_card (α := ℙ F Qᵢ), ← Set.ncard_univ (α := ℙ F Qᵢ),
          ncard_univ_eq_qSum (K := F) (V := Qᵢ),
          mul_sub_one_qSum _ _ (Nat.one_le_of_lt Finite.one_lt_card)]
        exact Nat.sub_le_sub_right
          (Nat.pow_le_pow_right (Nat.one_le_of_lt Finite.one_lt_card) hQᵢ_dim) 1
      exact le_trans (Nat.mul_le_mul_left _ hcard_le_proj) hproj_card
  let badAll := Finset.univ.biUnion fun i : Fin (k - 1) ↦
    ℋ.filter fun M ↦
      ∃ P ∈ cosetSubgeometryPointSet F L k (α i), P ∈ M ∧ P ∉ W₀.projectivization
  have hbadAll_card : badAll.card < ℋ.card := by
    have hmul : (Nat.card F - 1) * badAll.card ≤
        ∑ i : Fin (k - 1), (Nat.card F - 1) *
          (ℋ.filter fun M ↦ ∃ P ∈ cosetSubgeometryPointSet F L k (α i),
            P ∈ M ∧ P ∉ W₀.projectivization).card := by
      rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ Finset.card_biUnion_le
    have hsum_le : ∑ i : Fin (k - 1), (Nat.card F - 1) *
          (ℋ.filter fun M ↦ ∃ P ∈ cosetSubgeometryPointSet F L k (α i),
            P ∈ M ∧ P ∉ W₀.projectivization).card ≤
        (k - 1) * (Nat.card F ^ (k - 1) - 1) :=
      (Finset.sum_le_sum fun i _ ↦ hbad_bound i).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])
    have hq_sub : 1 ≤ Nat.card F - 1 := by have : 1 < Nat.card F := Finite.one_lt_card; omega
    have hbad_lt_pow : badAll.card ≤ Nat.card F ^ (k - 1) - 1 :=
      Nat.le_of_mul_le_mul_left
        (le_trans (le_trans hmul hsum_le) (Nat.mul_le_mul_right _ (by omega))) (by omega)
    rw [hℋ_card, qSum_succ, qSum_one, pow_one]
    have hpow_pos : 0 < Nat.card F ^ (k - 1) := pow_pos Finite.card_pos _
    omega
  obtain ⟨M₀, hM₀⟩ := Finset.sdiff_nonempty.mpr fun hsub ↦
    not_lt_of_ge (Finset.card_le_card hsub) hbadAll_card
  obtain ⟨hM₀_ℋ, hM₀_not_bad⟩ := Finset.mem_sdiff.mp hM₀
  have hM₀_mem := (Set.Finite.mem_toFinset _).mp hM₀_ℋ
  have hcodim : Module.finrank E' (L ⧸ M₀.submodule) = 1 := by
    have hq := Submodule.finrank_quotient_add_finrank M₀.submodule
    rw [hM₀_mem.2, hE'_dim] at hq; omega
  have hspan_eq := hstrong M₀.submodule hcodim
  have hspan_le_W₀ : Submodule.span E'
      {v : L | ∃ hv : v ≠ 0, mk E' v hv ∈ cosetSubgeometryUnion F L k α ∧
        v ∈ M₀.submodule} ≤ W₀ := by
    refine Submodule.span_le.mpr ?_; rintro v ⟨hv0, hvS, hvM₀⟩
    obtain ⟨i, hiS⟩ := (mem_cosetSubgeometryUnion_iff F L).mp hvS
    by_contra hvW₀; apply hM₀_not_bad
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_filter.mpr ⟨hM₀_ℋ, mk E' v hv0, hiS,
        (Subspace.mem_submodule_iff M₀ hv0).mp hvM₀, fun hmemW ↦ hvW₀ ?_⟩⟩
    exact (Submodule.mem_projectivization_iff_submodule_le W₀ (mk E' v hv0)).mp hmemW
      (by rw [submodule_mk]; exact Submodule.mem_span_singleton_self v)
  rw [hspan_eq] at hspan_le_W₀
  have hdim_le := Submodule.finrank_mono hspan_le_W₀
  rw [hM₀_mem.2, hW₀_dim] at hdim_le; omega

/-- When `Module.finrank F L = k * (k - 1)` and `k ≤ Nat.card F`, the union
`cosetSubgeometryUnion F L k α` is a projective strong `1`-blocking set in
`ℙ (subfieldLeft F L k) L` if and only if `α` is $R$-independent. -/
theorem isStrongBlockingSet_cosetSubgeometryUnion_iff_isSubfieldProductIndependent
    {k : ℕ} (hdeg : Module.finrank F L = k * (k - 1)) (hqk : k ≤ Nat.card F)
    {α : Fin (k - 1) → L} :
    IsStrongBlockingSet (cosetSubgeometryUnion F L k α) 1 ↔
      IsSubfieldProductIndependent F L k α :=
  ⟨isSubfieldProductIndependent_of_isStrongBlockingSet_cosetSubgeometryUnion hdeg hqk,
    isStrongBlockingSet_cosetSubgeometryUnion_of_isSubfieldProductIndependent hdeg⟩

/-- If `bSet F L k` is **not** a `(k - 2)`-blocking set of `ℙ L (Fin (k - 1) → L)` (hyperplane
blocking set of `PG(k - 2, q^{k(k-1)})`), then there exists an $R$-independent family
`α : Fin (k - 1) → L` whose coset subgeometries form a projective strong `1`-blocking set in
`ℙ (subfieldLeft F L k) L`. -/
theorem prop_not_blocking {k : ℕ}
    (hdeg : Module.finrank F L = k * (k - 1))
    (hnotblk : ¬ IsBlockingSet (k - 2) (bSet F L k)) :
    ∃ α : Fin (k - 1) → L,
      (∀ i, α i ≠ 0) ∧
      (∀ i, IsSubgeometry (subfieldLeft F L k) (cosetSubgeometrySubmodule F L k (α i))) ∧
      IsSubfieldProductIndependent F L k α ∧
      IsStrongBlockingSet (cosetSubgeometryUnion F L k α) 1 := by
  have hk2 : 2 ≤ k := two_le_of_finrank_eq_mul_sub_one hdeg
  by_cases hk3 : 3 ≤ k
  · rw [isBlockingSet_iff] at hnotblk; push Not at hnotblk
    obtain ⟨H, hHdim, hHmiss⟩ := hnotblk
    have hdual_dim : Module.finrank L H.dualAnnihilator.submodule = 1 := by
      have h1 := Subspace.finrank_submodule_add_finrank_dualAnnihilator H
      rw [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one, hHdim] at h1; omega
    have hne_bot : H.dualAnnihilator.submodule ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hdual_dim; omega
    obtain ⟨φ, hφH, hφ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    let α : Fin (k - 1) → L := fun i ↦ φ (Pi.single i 1)
    have hφ_eval : ∀ v : Fin (k - 1) → L, φ v = ∑ i : Fin (k - 1), v i * α i := fun v ↦ by
      have hv : v = ∑ i : Fin (k - 1), v i • Pi.single i (1 : L) := by
        ext j; simp [Pi.single_apply]
      conv_lhs => rw [hv, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
    have hind : IsSubfieldProductIndependent F L k α := by
      intro ρ hρR hsum
      by_contra hnot0; push Not at hnot0
      have hρ_ne : ρ ≠ 0 := fun h0 ↦ by obtain ⟨i, hi⟩ := hnot0; exact hi (congrFun h0 i)
      have hρ_in_H : ρ ∈ H.submodule := by
        have hle : H.submodule ≤ (Subspace.span {mk L φ hφ0}).dualCoannihilator.submodule := by
          rw [Subspace.submodule.map_rel_iff,
            ← Projectivization.Subspace.dualAnnihilator_le_dualAnnihilator_iff,
            Subspace.dualAnnihilator_dualCoannihilator]
          exact Subspace.span_le_subspace_iff.mpr (Set.singleton_subset_iff.mpr
            ((Subspace.mem_submodule_iff H.dualAnnihilator hφ0).mp hφH))
        have hφρ : φ ρ = 0 := by rw [hφ_eval]; exact hsum
        have hmem_coann : ρ ∈ (Subspace.span {mk L φ hφ0}).dualCoannihilator.submodule := by
          rw [Subspace.submodule_dualCoannihilator, Submodule.mem_dualCoannihilator]
          intro ψ hψ
          rw [Subspace.submodule_span_singleton, submodule_mk,
            Submodule.mem_span_singleton] at hψ
          obtain ⟨c, rfl⟩ := hψ; simp [hφρ]
        have hsub_eq :
            (Subspace.span {mk L φ hφ0}).dualCoannihilator.submodule = H.submodule := by
          refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
          have h1 := Subspace.finrank_submodule_add_finrank_dualCoannihilator
            (Subspace.span {mk L φ hφ0})
          rw [Subspace.submodule_span_singleton, submodule_mk,
            finrank_span_singleton hφ0, Module.finrank_pi_fintype, Module.finrank_self,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
          rw [hHdim]; omega
        rwa [← hsub_eq]
      exact hHmiss (mk L ρ hρ_ne) ((Subspace.mem_submodule_iff H hρ_ne).mp hρ_in_H)
        ⟨ρ, hρR, hρ_ne, rfl⟩
    have hα_ne : ∀ i : Fin (k - 1), α i ≠ 0 := ne_zero_of_isSubfieldProductIndependent hind
    exact ⟨α, hα_ne, fun i ↦ cosetSubgeometry_isSubgeometry hdeg (hα_ne i), hind,
      isStrongBlockingSet_cosetSubgeometryUnion_of_isSubfieldProductIndependent hdeg hind⟩
  · have hk_eq : k = 2 := by omega
    subst hk_eq
    let α : Fin (2 - 1) → L := fun _ ↦ 1
    have hα_ne : ∀ i : Fin (2 - 1), α i ≠ 0 := fun _ ↦ one_ne_zero
    have hind : IsSubfieldProductIndependent F L 2 α := by
      intro ρ _ hsum i
      rw [Finset.sum_eq_single i (fun j _ hji ↦ absurd (Fin.ext (by omega)) hji)
        (fun h ↦ absurd (Finset.mem_univ i) h)] at hsum
      simpa [α] using hsum
    exact ⟨α, hα_ne, fun i ↦ cosetSubgeometry_isSubgeometry hdeg (hα_ne i), hind,
      isStrongBlockingSet_cosetSubgeometryUnion_of_isSubfieldProductIndependent hdeg hind⟩

end RIndependenceAndNotBlocking

end Papers.arxiv_2511_15372
