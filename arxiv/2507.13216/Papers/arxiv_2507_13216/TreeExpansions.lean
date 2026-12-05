module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Fauvet, Frédéric Menous, David
   Sauzin, "Explicit linearization of multi-dimensional germs and vector fields through Ecalle's
   tree expansions", arXiv:2507.13216, https://arxiv.org/abs/2507.13216v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13216.Coseparativity
public import Papers.arxiv_2507_13216.AdmissibleCuts
import all Papers.arxiv_2507_13216.Defs
import all Papers.arxiv_2507_13216.TreeDefs

/-!
# Tree Expansions, Separativity, and Antiseparativity

This module defines Ecalle's tree expansions `∑_{F ∈ ℱ(𝒩)} A^F D_F(a)` as continuous formal
linear operators (`eqdeftreeexp`), establishes order non-decreasing and tangent-to-identity
properties, introduces separative and antiseparative armoulds (`IsSeparative`,
`IsAntiseparative`), and proves `prop:arex` realizing separative tree expansions as
composition automorphisms `C_θ` and antiseparative tree expansions as derivations `X_v`.

## Main declarations

- `finite_nForest_vecSum_weight_eq`: finiteness of `{ F : NForest ν | vecSum F.weight = k }`.
- `treeExpansion`, `treeExpansion_apply`, `treeExpansion_summable`, `continuous_treeExpansion`:
  formal convergence and continuity of `∑ A^F D_F(a)`.
- `isOrderNondecreasing_treeExpansion`, `isTangentToIdOp_treeExpansion`: order properties.
- `IsSeparative`, `IsAntiseparative`: separative and antiseparative armould predicates.
- `treeExpansionCoordAuto`, `treeExpansionCoordAuto_eq_tsum`: coordinate automorphism `θ`.
- `prop_arex_separative`, `prop_arex_antiseparative`: operator realizations (`prop:arex` (i)–(ii)).

## Source correspondence

Compiled source: `FMS_ArbolinMulti_2025_07_17.tex`.

- §3.4: `treeExpansion`,
  `IsSeparative`, `IsAntiseparative`, `treeExpansionCoordAuto`, `prop_arex_separative`,
  `prop_arex_antiseparative`.

## Formalization Notes

Depends on the continuity hypothesis added in the repaired `lem_somfam` (`FormalOperators.lean`)
because `lem:somfam` in `FMS_ArbolinMulti_2025_07_17.tex:1845` omitted explicit continuity of each
summand `D_j`.
-/

namespace Papers.arxiv_2507_13216

public section

open scoped MvPowerSeries.WithPiTopology

/-- Finiteness of `{ F : NForest ν | vecSum F.weight = k }` (`lem:somfam` hypothesis). -/
theorem finite_nForest_vecSum_weight_eq {ν : ℕ} (k : ℕ) :
    Set.Finite { F : NForest ν | vecSum F.weight = (k : ℤ) } := by
  refine (NForest.finite_nForest_absWeight_le k).subset fun F hF ↦ ?_
  rw [Set.mem_ofPred_eq] at hF ⊢
  rw [← F.natCast_absWeight] at hF
  omega

/-- Tree expansion `∑_{F ∈ ℱ(𝒩)} A^F D_F(a)` as a continuous formal linear operator
(`eqdeftreeexp`). -/
noncomputable def treeExpansion {ν : ℕ} (a : NonlinPart ν) (A : NForest ν → ℂ) : FormalOp ν :=
  somfamOp (fun F ↦ A F • NForest.coarmould a F) (fun F ↦ F.weight)
    (fun F ↦ isMultiHomogeneous_smul (A F) (coarmould_isMultiHomogeneous a F))
    (fun F ↦ (coarmould_continuous a F).const_smul (A F))
    (fun F ↦ F.vecSum_weight_nonneg)
    finite_nForest_vecSum_weight_eq

@[simp]
theorem treeExpansion_apply {ν : ℕ} (a : NonlinPart ν) (A : NForest ν → ℂ)
    (φ : FormalSeries ν) :
    treeExpansion a A φ = ∑' F : NForest ν, A F • NForest.coarmould a F φ := by
  rw [treeExpansion, somfamOp_apply]
  simp only [LinearMap.smul_apply]

theorem treeExpansion_summable {ν : ℕ} (a : NonlinPart ν) (A : NForest ν → ℂ)
    (φ : FormalSeries ν) :
    Summable fun F : NForest ν ↦ A F • NForest.coarmould a F φ :=
  (lem_somfam (fun F ↦ A F • NForest.coarmould a F) (fun F ↦ F.weight)
    (fun F ↦ isMultiHomogeneous_smul (A F) (coarmould_isMultiHomogeneous a F))
    (fun F ↦ (coarmould_continuous a F).const_smul (A F))
    (fun F ↦ F.vecSum_weight_nonneg) finite_nForest_vecSum_weight_eq φ).2.2

theorem continuous_treeExpansion {ν : ℕ} (a : NonlinPart ν) (A : NForest ν → ℂ) :
    Continuous (treeExpansion a A) :=
  continuous_somfamOp _ _ _ _ _ _

/-- Truncated finite sum for the `e`-coefficient of `treeExpansion a A φ`. -/
theorem coeff_treeExpansion_eq_sum {ν : ℕ} (a : NonlinPart ν) (A : NForest ν → ℂ)
    (φ : FormalSeries ν) (e : Fin ν →₀ ℕ) :
    MvPowerSeries.coeff e (treeExpansion a A φ) =
      ∑ F ∈ (NForest.finite_nForest_absWeight_le e.degree).toFinset,
        A F * MvPowerSeries.coeff e (NForest.coarmould a F φ) := by
  have hsum := treeExpansion_summable a A φ
  have hmap : HasSum
      (fun F : NForest ν ↦ A F * MvPowerSeries.coeff e (NForest.coarmould a F φ))
      (MvPowerSeries.coeff e (treeExpansion a A φ)) := by
    have h1 := hsum.hasSum.map (MvPowerSeries.coeff (R := ℂ) e).toAddMonoidHom
      (MvPowerSeries.WithPiTopology.continuous_coeff ℂ e)
    simpa [treeExpansion_apply, Function.comp_def, map_smul, smul_eq_mul] using h1
  rw [← hmap.tsum_eq]
  refine tsum_eq_sum fun F hF ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hF
  have hord : (e.degree : ℕ∞) < (NForest.coarmould a F φ).order := by
    have hge := coarmould_order_ge a F φ
    have hF' : (e.degree : ℕ∞) < (F.absWeight : ℕ∞) := Nat.cast_lt.mpr hF
    exact lt_of_lt_of_le (lt_of_lt_of_le hF' le_add_self) hge
  rw [MvPowerSeries.coeff_of_lt_order hord, mul_zero]

theorem isOrderNondecreasing_treeExpansion {ν : ℕ} (a : NonlinPart ν) (A : NForest ν → ℂ) :
    IsOrderNondecreasing (treeExpansion a A) := by
  rw [isOrderNondecreasing_def]
  intro φ
  by_cases hφ : φ = 0
  · subst hφ; simp
  · have hfin : φ.order.toNat = φ.order := MvPowerSeries.ne_zero_iff_order_finite.mp hφ
    rw [← hfin]
    refine MvPowerSeries.nat_le_order fun e he ↦ ?_
    rw [coeff_treeExpansion_eq_sum]
    refine Finset.sum_eq_zero fun F _ ↦ ?_
    have hord : (e.degree : ℕ∞) < (NForest.coarmould a F φ).order := by
      have h1 : (e.degree : ℕ∞) < φ.order := by rw [← hfin]; exact Nat.cast_lt.mpr he
      exact lt_of_lt_of_le (lt_of_lt_of_le h1 le_self_add) (coarmould_order_ge a F φ)
    rw [MvPowerSeries.coeff_of_lt_order hord, mul_zero]

theorem isTangentToIdOp_treeExpansion {ν : ℕ} (a : NonlinPart ν) {A : NForest ν → ℂ}
    (hA : A 1 = 1) : IsTangentToIdOp (treeExpansion a A) := by
  rw [isTangentToIdOp_def]
  intro φ
  by_cases hφ : φ = 0
  · subst hφ; simp
  · have hfin : φ.order.toNat = φ.order := MvPowerSeries.ne_zero_iff_order_finite.mp hφ
    have hcast : φ.order + 1 = ((φ.order.toNat + 1 : ℕ) : ℕ∞) := by
      rw [← hfin]; push_cast; rfl
    rw [hcast]
    refine MvPowerSeries.nat_le_order fun e he ↦ ?_
    rw [map_sub, coeff_treeExpansion_eq_sum]
    have h1mem : (1 : NForest ν) ∈ (NForest.finite_nForest_absWeight_le e.degree).toFinset := by
      simp [Set.Finite.mem_toFinset]
    rw [← Finset.add_sum_erase _ _ h1mem, hA, NForest.coarmould_one, LinearMap.id_apply,
      one_mul, add_sub_cancel_left]
    refine Finset.sum_eq_zero fun F hF ↦ ?_
    have hFne : F ≠ 1 := (Finset.mem_erase.mp hF).1
    have hFw : 1 ≤ F.absWeight := Nat.pos_of_ne_zero (NForest.absWeight_eq_zero_iff.not.mpr hFne)
    have hord : (e.degree : ℕ∞) < (NForest.coarmould a F φ).order := by
      have h1 : ((e.degree : ℕ∞) < ((φ.order.toNat + 1 : ℕ) : ℕ∞)) := Nat.cast_lt.mpr he
      have h2 : ((φ.order.toNat + 1 : ℕ) : ℕ∞) ≤ φ.order + (F.absWeight : ℕ∞) := by
        rw [← hfin]; exact_mod_cast (by omega : φ.order.toNat + 1 ≤ φ.order.toNat + F.absWeight)
      exact lt_of_lt_of_le (lt_of_lt_of_le h1 h2) (coarmould_order_ge a F φ)
    rw [MvPowerSeries.coeff_of_lt_order hord, mul_zero]

/-- Separative armould predicate: `A 1 = 1` and `A (F₁ * F₂) = A F₁ * A F₂` (`prop:arex` (i)). -/
def IsSeparative {ν : ℕ} (A : NForest ν → ℂ) : Prop :=
  A 1 = 1 ∧ ∀ F₁ F₂ : NForest ν, A (F₁ * F₂) = A F₁ * A F₂

/-- Antiseparative armould predicate: `A 1 = 0` and `A F = 0` for `deg(F) ≥ 2`
(`prop:arex` (ii)). -/
def IsAntiseparative {ν : ℕ} (A : NForest ν → ℂ) : Prop :=
  A 1 = 0 ∧ ∀ F : NForest ν, 2 ≤ F.deg → A F = 0

theorem isSeparative_def {ν : ℕ} (A : NForest ν → ℂ) :
    IsSeparative A ↔ (A 1 = 1 ∧ ∀ F₁ F₂ : NForest ν, A (F₁ * F₂) = A F₁ * A F₂) := Iff.rfl

theorem isAntiseparative_def {ν : ℕ} (A : NForest ν → ℂ) :
    IsAntiseparative A ↔ (A 1 = 0 ∧ ∀ F : NForest ν, 2 ≤ F.deg → A F = 0) := Iff.rfl

theorem IsSeparative.map_one {ν : ℕ} {A : NForest ν → ℂ} (hA : IsSeparative A) : A 1 = 1 :=
  hA.1

theorem IsSeparative.map_mul {ν : ℕ} {A : NForest ν → ℂ} (hA : IsSeparative A)
    (F₁ F₂ : NForest ν) : A (F₁ * F₂) = A F₁ * A F₂ :=
  hA.2 F₁ F₂

theorem IsAntiseparative.map_one {ν : ℕ} {A : NForest ν → ℂ} (hA : IsAntiseparative A) :
    A 1 = 0 :=
  hA.1

theorem IsAntiseparative.eq_zero_of_two_le_deg {ν : ℕ} {A : NForest ν → ℂ}
    (hA : IsAntiseparative A) {F : NForest ν} (hF : 2 ≤ F.deg) : A F = 0 :=
  hA.2 F hF

lemma treeExpansion_X_eq_sum_trees {ν : ℕ} (a : NonlinPart ν) {A : NForest ν → ℂ}
    (hA1 : A 1 = 1) (i : Fin ν) :
    treeExpansion a A (MvPowerSeries.X i) =
      MvPowerSeries.X i +
        ∑' T : NTree ν,
          A (NForest.singleton T) • NForest.coarmouldTree a T (MvPowerSeries.X i) := by
  have hinj : Function.Injective (NForest.singleton (ν := ν)) := fun T₁ T₂ h ↦ by
    have ht := congrArg NForest.trees h
    rw [NForest.trees_singleton, NForest.trees_singleton] at ht
    exact Multiset.singleton_inj.mp ht
  have hsumT : Summable fun T : NTree ν ↦
      A (NForest.singleton T) • NForest.coarmouldTree a T (MvPowerSeries.X i) := by
    have h1 := (treeExpansion_summable a A (MvPowerSeries.X i)).comp_injective hinj
    simpa [Function.comp_def, NForest.coarmould_singleton] using h1
  refine MvPowerSeries.ext fun e ↦ ?_
  rw [map_add, coeff_treeExpansion_eq_sum]
  have hmap : HasSum
      (fun T : NTree ν ↦
        A (NForest.singleton T) *
          MvPowerSeries.coeff e (NForest.coarmouldTree a T (MvPowerSeries.X i)))
      (MvPowerSeries.coeff e
        (∑' T : NTree ν,
          A (NForest.singleton T) • NForest.coarmouldTree a T (MvPowerSeries.X i))) := by
    simpa [Function.comp_def, map_smul, smul_eq_mul] using
      hsumT.hasSum.map (MvPowerSeries.coeff (R := ℂ) e).toAddMonoidHom
        (MvPowerSeries.WithPiTopology.continuous_coeff ℂ e)
  let SF : Finset (NForest ν) := (NForest.finite_nForest_absWeight_le (ν := ν) e.degree).toFinset
  let ST : Finset (NTree ν) := (SF.filter fun F ↦ F.deg = 1).preimage NForest.singleton hinj.injOn
  have hST_mem : ∀ T : NTree ν, T ∈ ST ↔ NForest.singleton T ∈ SF := fun T ↦ by
    simp only [ST, Finset.mem_preimage, Finset.mem_filter, NForest.deg_singleton, and_true]
  have htsum :
      MvPowerSeries.coeff e
          (∑' T : NTree ν,
            A (NForest.singleton T) • NForest.coarmouldTree a T (MvPowerSeries.X i)) =
        ∑ T ∈ ST,
          A (NForest.singleton T) *
            MvPowerSeries.coeff e (NForest.coarmouldTree a T (MvPowerSeries.X i)) := by
    rw [← hmap.tsum_eq]
    refine tsum_eq_sum fun T hT ↦ ?_
    have hnot : (NForest.singleton T).absWeight > e.degree := by
      by_contra hle
      push Not at hle
      exact hT ((hST_mem T).mpr ((Set.Finite.mem_toFinset _).mpr hle))
    have hord : (e.degree : ℕ∞) < (NForest.coarmouldTree a T (MvPowerSeries.X i)).order := by
      have hge := coarmould_order_ge a (NForest.singleton T) (MvPowerSeries.X i)
      rw [NForest.coarmould_singleton] at hge
      have hlt : (e.degree : ℕ∞) < ((NForest.singleton T).absWeight : ℕ∞) := Nat.cast_lt.mpr hnot
      exact lt_of_lt_of_le (lt_of_lt_of_le hlt le_add_self) hge
    rw [MvPowerSeries.coeff_of_lt_order hord, mul_zero]
  rw [htsum]
  have h1SF : (1 : NForest ν) ∈ SF := by simp [SF, Set.Finite.mem_toFinset]
  rw [← Finset.add_sum_erase SF _ h1SF, hA1, NForest.coarmould_one, LinearMap.id_apply, one_mul]
  congr 1
  have hsplit :
      ∑ F ∈ SF.erase 1, A F * MvPowerSeries.coeff e (NForest.coarmould a F (MvPowerSeries.X i)) =
        ∑ F ∈ SF.filter (fun F ↦ F.deg = 1),
          A F * MvPowerSeries.coeff e (NForest.coarmould a F (MvPowerSeries.X i)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (SF.erase 1) (fun F ↦ F.deg = 1)]
    have hzero :
        ∑ F ∈ (SF.erase 1).filter (fun F ↦ ¬ F.deg = 1),
          A F * MvPowerSeries.coeff e (NForest.coarmould a F (MvPowerSeries.X i)) = 0 := by
      refine Finset.sum_eq_zero fun F hF ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_erase] at hF
      have hdeg2 : 2 ≤ F.deg := by
        have hpos : 1 ≤ F.deg := by
          have hs : 1 ≤ F.size := Nat.pos_of_ne_zero (NForest.size_eq_zero_iff.not.mpr hF.1.1)
          by_contra h0
          push Not at h0
          have hd0 : F.deg = 0 := by omega
          have hnil : F.sortedTrees = [] := List.eq_nil_of_length_eq_zero
            ((length_sortedTrees_eq_deg F).trans hd0)
          apply hF.1.1
          ext1; rw [← F.multiset_sortedTrees, hnil]; rfl
        omega
      rw [coarmould_X_eq_zero_of_two_le_deg a hdeg2 i, map_zero, mul_zero]
    rw [hzero, add_zero]
    congr 1
    ext F
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, hSF⟩, hd⟩ ↦ ⟨hSF, hd⟩,
      fun ⟨hSF, hd⟩ ↦ ⟨⟨fun h1 ↦ by subst h1; simp at hd, hSF⟩, hd⟩⟩
  rw [hsplit]
  symm
  refine Finset.sum_bij (fun T _ ↦ NForest.singleton T) ?_ ?_ ?_ ?_
  · intro T hT
    exact Finset.mem_filter.mpr ⟨(hST_mem T).mp hT, NForest.deg_singleton T⟩
  · intro T₁ _ T₂ _ h; exact hinj h
  · intro F hF
    simp only [Finset.mem_filter] at hF
    have hlen : F.sortedTrees.length = 1 := (length_sortedTrees_eq_deg F).trans hF.2
    rcases hlist : F.sortedTrees with _ | ⟨T, _ | ⟨_, _⟩⟩
    · simp [hlist] at hlen
    · refine ⟨T, ?_, ?_⟩
      · have heq : NForest.singleton T = F := by
          ext1; rw [← F.multiset_sortedTrees, hlist, NForest.trees_singleton]; rfl
        exact (hST_mem T).mpr (heq.symm ▸ hF.1)
      · ext1; rw [← F.multiset_sortedTrees, hlist, NForest.trees_singleton]; rfl
    · simp [hlist] at hlen
  · intro T _; rw [NForest.coarmould_singleton]

/-- Coordinate automorphism `θ` associated with a separative armould `A` (`prop:arex` (i)). -/
noncomputable def treeExpansionCoordAuto {ν : ℕ} (a : NonlinPart ν) (A : NForest ν → ℂ)
    (hA : IsSeparative A) : MvPowerSeries.CoordAuto (Fin ν) ℂ :=
  let b : NonlinPart ν :=
    ⟨fun i ↦ treeExpansion a A (MvPowerSeries.X i) - MvPowerSeries.X i, fun i ↦ by
      have htan := (isTangentToIdOp_def _).mp (isTangentToIdOp_treeExpansion a hA.1)
        (MvPowerSeries.X i)
      have hx : (MvPowerSeries.X i : FormalSeries ν).order = 1 := by
        rw [MvPowerSeries.X_def]
        simpa using MvPowerSeries.order_monomial_of_ne_zero (σ := Fin ν) (R := ℂ)
          (d := Finsupp.single i 1) (a := (1 : ℂ)) one_ne_zero
      rwa [hx] at htan⟩
  b.toCoordAuto

@[simp]
theorem treeExpansionCoordAuto_apply {ν : ℕ} (a : NonlinPart ν) (A : NForest ν → ℂ)
    (hA : IsSeparative A) (i : Fin ν) :
    treeExpansionCoordAuto a A hA i = treeExpansion a A (MvPowerSeries.X i) := by
  simp [treeExpansionCoordAuto, NonlinPart.toCoordAuto_apply]

theorem treeExpansionCoordAuto_mem_ker {ν : ℕ} (a : NonlinPart ν) (A : NForest ν → ℂ)
    (hA : IsSeparative A) :
    treeExpansionCoordAuto a A hA ∈ MvPowerSeries.CoordAuto.jacobianHom.ker := by
  exact NonlinPart.toCoordAuto_mem_ker _

/-- Explicit tree-series formula for `treeExpansionCoordAuto a A hA i` (`eqdefthiz`). -/
theorem treeExpansionCoordAuto_eq_tsum {ν : ℕ} (a : NonlinPart ν) (A : NForest ν → ℂ)
    (hA : IsSeparative A) (i : Fin ν) :
    treeExpansionCoordAuto a A hA i =
      MvPowerSeries.X i +
        ∑' T : NTree ν,
          A (NForest.singleton T) • NForest.coarmouldTree a T (MvPowerSeries.X i) := by
  rw [treeExpansionCoordAuto_apply]
  exact treeExpansion_X_eq_sum_trees a hA.1 i

/-- A separative armould gives a composition operator `treeExpansion a A = C_θ` (`prop:arex` (i)).
-/
theorem prop_arex_separative {ν : ℕ} (a : NonlinPart ν) {A : NForest ν → ℂ}
    (hA : IsSeparative A) :
    treeExpansion a A =
      (compAlgHom (treeExpansionCoordAuto a A hA)
        (treeExpansionCoordAuto a A hA).constantCoeff_apply).toLinearMap := by
  have hmul : ∀ φ ψ : FormalSeries ν,
      treeExpansion a A (φ * ψ) = treeExpansion a A φ * treeExpansion a A ψ := by
    intro φ ψ
    refine MvPowerSeries.ext fun e ↦ ?_
    let S := (NForest.finite_nForest_absWeight_le (ν := ν) e.degree).toFinset
    rw [coeff_treeExpansion_eq_sum]
    simp_rw [coarmould_mul, map_sum, Finset.mul_sum]
    have hsplit : ∀ F ∈ S, ∀ p ∈ forestSplits F, p ∈ S ×ˢ S := by
      intro F hF p hp
      have hFw : F.absWeight ≤ e.degree := by simpa [S, Set.Finite.mem_toFinset] using hF
      have hpeq := mem_forestSplits_iff.mp hp
      have hadd : p.1.absWeight + p.2.absWeight = F.absWeight := by
        rw [← NForest.absWeight_mul, hpeq]
      simp only [Finset.mem_product, S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      omega
    have hcoeff_prod : ∀ p : NForest ν × NForest ν, p.1 * p.2 ∉ S →
        MvPowerSeries.coeff e
          ((A p.1 • NForest.coarmould a p.1 φ) * (A p.2 • NForest.coarmould a p.2 ψ)) = 0 := by
      intro p hp
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, NForest.absWeight_mul, not_le] at hp
      rw [smul_mul_smul_comm, map_smul, smul_eq_mul, MvPowerSeries.coeff_mul]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun x hx ↦ ?_)
      have hxadd := Finset.mem_antidiagonal.mp hx
      have hdeg : x.1.degree + x.2.degree = e.degree := by
        rw [← map_add, hxadd]
      by_cases h1 : x.1.degree < p.1.absWeight
      · have hord : (x.1.degree : ℕ∞) < (NForest.coarmould a p.1 φ).order :=
          lt_of_lt_of_le (Nat.cast_lt.mpr h1) (le_trans le_add_self (coarmould_order_ge a p.1 φ))
        rw [MvPowerSeries.coeff_of_lt_order hord, zero_mul]
      · have h2 : x.2.degree < p.2.absWeight := by omega
        have hord : (x.2.degree : ℕ∞) < (NForest.coarmould a p.2 ψ).order :=
          lt_of_lt_of_le (Nat.cast_lt.mpr h2) (le_trans le_add_self (coarmould_order_ge a p.2 ψ))
        rw [MvPowerSeries.coeff_of_lt_order hord, mul_zero]
    have hsum1 :
        ∑ F ∈ S, ∑ p ∈ forestSplits F,
            A F * MvPowerSeries.coeff e (NForest.coarmould a p.1 φ * NForest.coarmould a p.2 ψ) =
          ∑ p ∈ S ×ˢ S,
            MvPowerSeries.coeff e
              ((A p.1 • NForest.coarmould a p.1 φ) * (A p.2 • NForest.coarmould a p.2 ψ)) := by
      let termFn : NForest ν × NForest ν → ℂ := fun p ↦
        MvPowerSeries.coeff e
          ((A p.1 • NForest.coarmould a p.1 φ) * (A p.2 • NForest.coarmould a p.2 ψ))
      have hrewrite :
          ∑ F ∈ S, ∑ p ∈ forestSplits F,
              A F * MvPowerSeries.coeff e (NForest.coarmould a p.1 φ * NForest.coarmould a p.2 ψ) =
            ∑ F ∈ S, ∑ p ∈ (S ×ˢ S).filter (fun p ↦ p.1 * p.2 = F), termFn p := by
        refine Finset.sum_congr rfl fun F hF ↦ ?_
        refine Finset.sum_bij (fun p _ ↦ p) ?_ ?_ ?_ ?_
        · intro p hp
          exact Finset.mem_filter.mpr ⟨hsplit F hF p hp, mem_forestSplits_iff.mp hp⟩
        · intro p₁ _ p₂ _ h; exact h
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨_, heq⟩
          exact ⟨p, mem_forestSplits_iff.mpr heq, rfl⟩
        · intro p hp
          dsimp only [termFn]
          rw [← mem_forestSplits_iff.mp hp, hA.2, smul_mul_smul_comm, map_smul, smul_eq_mul]
      have hfib :
          ∑ F ∈ S, ∑ p ∈ (S ×ˢ S).filter (fun p ↦ p.1 * p.2 = F), termFn p =
            ∑ p ∈ (S ×ˢ S).filter (fun p ↦ p.1 * p.2 ∈ S), termFn p := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := (S ×ˢ S).filter (fun p ↦ p.1 * p.2 ∈ S))
          (t := S) (g := fun p ↦ p.1 * p.2) (fun _ hp ↦ (Finset.mem_filter.mp hp).2) termFn]
        refine Finset.sum_congr rfl fun F hF ↦ Finset.sum_congr (by
          ext p; simp only [Finset.mem_filter]; exact ⟨fun ⟨hS, h⟩ ↦ ⟨⟨hS, h ▸ hF⟩, h⟩,
            fun ⟨⟨hS, _⟩, h⟩ ↦ ⟨hS, h⟩⟩) fun _ _ ↦ rfl
      rw [hrewrite, hfib]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not (S ×ˢ S) (fun p ↦ p.1 * p.2 ∈ S) termFn]
      have h0 : ∑ p ∈ (S ×ˢ S).filter (fun p ↦ ¬ p.1 * p.2 ∈ S), termFn p = 0 :=
        Finset.sum_eq_zero fun p hp ↦ hcoeff_prod p (Finset.mem_filter.mp hp).2
      rw [h0, add_zero]
    rw [hsum1]
    have hcoeff_sum : ∀ f g : NForest ν → FormalSeries ν,
        (∀ F ∉ S, ∀ d : Fin ν →₀ ℕ, d.degree ≤ e.degree → MvPowerSeries.coeff d (f F) = 0) →
        (∀ F ∉ S, ∀ d : Fin ν →₀ ℕ, d.degree ≤ e.degree → MvPowerSeries.coeff d (g F) = 0) →
        ∑ p ∈ S ×ˢ S, MvPowerSeries.coeff e (f p.1 * g p.2) =
          MvPowerSeries.coeff e ((∑ F₁ ∈ S, f F₁) * (∑ F₂ ∈ S, g F₂)) := by
      intro f g _ _
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, map_sum]
      rw [Finset.sum_product]
    have hzero_coeff : ∀ (ξ : FormalSeries ν) (F : NForest ν), F ∉ S →
        ∀ d : Fin ν →₀ ℕ, d.degree ≤ e.degree →
          MvPowerSeries.coeff d (A F • NForest.coarmould a F ξ) = 0 := by
      intro ξ F hF d hd
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hF
      have hord : (d.degree : ℕ∞) < (NForest.coarmould a F ξ).order :=
        lt_of_lt_of_le (Nat.cast_lt.mpr (lt_of_le_of_lt hd hF))
          (le_trans le_add_self (coarmould_order_ge a F ξ))
      rw [map_smul, MvPowerSeries.coeff_of_lt_order hord, smul_zero]
    rw [hcoeff_sum (fun F ↦ A F • NForest.coarmould a F φ)
      (fun F ↦ A F • NForest.coarmould a F ψ) (hzero_coeff φ) (hzero_coeff ψ)]
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxadd := Finset.mem_antidiagonal.mp hx
    have hle1 : x.1.degree ≤ e.degree := by rw [← hxadd, map_add]; omega
    have hle2 : x.2.degree ≤ e.degree := by rw [← hxadd, map_add]; omega
    have hphi : MvPowerSeries.coeff x.1 (∑ F ∈ S, A F • NForest.coarmould a F φ) =
        MvPowerSeries.coeff x.1 (treeExpansion a A φ) := by
      rw [coeff_treeExpansion_eq_sum, map_sum]
      simp_rw [map_smul, smul_eq_mul]
      symm
      refine Finset.sum_subset (fun F hF ↦ ?_) fun F _ hFn ↦ ?_
      · simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hF ⊢; omega
      · have hnot : x.1.degree < F.absWeight := by
          by_contra hle; apply hFn; simp [Set.Finite.mem_toFinset]; omega
        have hord : (x.1.degree : ℕ∞) < (NForest.coarmould a F φ).order :=
          lt_of_lt_of_le (Nat.cast_lt.mpr hnot) (le_trans le_add_self (coarmould_order_ge a F φ))
        rw [MvPowerSeries.coeff_of_lt_order hord, mul_zero]
    have hpsi : MvPowerSeries.coeff x.2 (∑ F ∈ S, A F • NForest.coarmould a F ψ) =
        MvPowerSeries.coeff x.2 (treeExpansion a A ψ) := by
      rw [coeff_treeExpansion_eq_sum, map_sum]
      simp_rw [map_smul, smul_eq_mul]
      symm
      refine Finset.sum_subset (fun F hF ↦ ?_) fun F _ hFn ↦ ?_
      · simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hF ⊢; omega
      · have hnot : x.2.degree < F.absWeight := by
          by_contra hle; apply hFn; simp [Set.Finite.mem_toFinset]; omega
        have hord : (x.2.degree : ℕ∞) < (NForest.coarmould a F ψ).order :=
          lt_of_lt_of_le (Nat.cast_lt.mpr hnot) (le_trans le_add_self (coarmould_order_ge a F ψ))
        rw [MvPowerSeries.coeff_of_lt_order hord, mul_zero]
    rw [hphi, hpsi]
  have hone : treeExpansion a A 1 = 1 := by
    refine MvPowerSeries.ext fun e ↦ ?_
    rw [coeff_treeExpansion_eq_sum]
    have h1mem : (1 : NForest ν) ∈ (NForest.finite_nForest_absWeight_le e.degree).toFinset := by
      simp [Set.Finite.mem_toFinset]
    rw [← Finset.add_sum_erase _ _ h1mem, hA.1, NForest.coarmould_one, LinearMap.id_apply, one_mul]
    have h0 : ∑ F ∈ (NForest.finite_nForest_absWeight_le e.degree).toFinset.erase 1,
        A F * MvPowerSeries.coeff e (NForest.coarmould a F 1) = 0 :=
      Finset.sum_eq_zero fun F hF ↦ by
        rw [coarmould_one_eq_zero_of_ne_one a (Finset.mem_erase.mp hF).1, map_zero, mul_zero]
    rw [h0, add_zero]
  let Θ : FormalSeries ν →ₐ[ℂ] FormalSeries ν :=
    { toFun := treeExpansion a A
      map_one' := hone
      map_mul' := hmul
      map_zero' := (treeExpansion a A).map_zero
      map_add' := (treeExpansion a A).map_add
      commutes' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        change treeExpansion a A (c • (1 : FormalSeries ν)) = c • (1 : FormalSeries ν)
        rw [map_smul, hone] }
  have hΘ := algHom_eq_compAlgHom_of_isTangentToIdOp Θ (isTangentToIdOp_treeExpansion a hA.1)
  have heq : (fun i ↦ Θ (MvPowerSeries.X i)) =
      (treeExpansionCoordAuto a A hA : Fin ν → FormalSeries ν) :=
    funext fun i ↦ (treeExpansionCoordAuto_apply a A hA i).symm
  ext1 φ
  have h1 := AlgHom.congr_fun hΘ φ
  change treeExpansion a A φ = compAlgHom (fun i ↦ Θ (MvPowerSeries.X i)) _ φ at h1
  rw [AlgHom.toLinearMap_apply, h1, compAlgHom_apply, compAlgHom_apply]
  congr 1

/-- An antiseparative armould yields a derivation `treeExpansion a A = X_v` (`prop:arex` (ii)). -/
theorem prop_arex_antiseparative {ν : ℕ} (a : NonlinPart ν) {A : NForest ν → ℂ}
    (hA : IsAntiseparative A) :
    ∃ (v : Fin ν → FormalSeries ν),
      (∀ i : Fin ν, v i =
        ∑' T : NTree ν, A (NForest.singleton T) • NForest.coarmouldTree a T (MvPowerSeries.X i)) ∧
      (∀ i : Fin ν, MvPowerSeries.constantCoeff (v i) = 0) ∧
      treeExpansion a A = (derivOp v).toLinearMap := by
  have hleib : ∀ φ ψ : FormalSeries ν,
      treeExpansion a A (φ * ψ) = φ * treeExpansion a A ψ + ψ * treeExpansion a A φ := by
    intro φ ψ
    refine MvPowerSeries.ext fun e ↦ ?_
    let S := (NForest.finite_nForest_absWeight_le (ν := ν) e.degree).toFinset
    rw [coeff_treeExpansion_eq_sum]
    have hdeg1 : ∀ F ∈ S, A F * MvPowerSeries.coeff e (NForest.coarmould a F (φ * ψ)) =
        if F.deg = 1 then
          A F * MvPowerSeries.coeff e
            (φ * NForest.coarmould a F ψ + ψ * NForest.coarmould a F φ)
        else 0 := by
      intro F _
      by_cases hd1 : F.deg = 1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hd1)]
        have hlen : F.sortedTrees.length = 1 := (length_sortedTrees_eq_deg F).trans hd1
        rcases hlist : F.sortedTrees with _ | ⟨T, _ | ⟨_, _⟩⟩
        · simp [hlist] at hlen
        · have hF : F = NForest.singleton T := by
            ext1; rw [← F.multiset_sortedTrees, hlist, NForest.trees_singleton]; rfl
          have htree_leib :
              NForest.coarmouldTree a T (φ * ψ) =
                φ * NForest.coarmouldTree a T ψ + ψ * NForest.coarmouldTree a T φ := by
            rw [NForest.coarmouldTree_eq]
            simp only [LinearMap.sum_apply, LinearMap.comp_apply, Algebra.lsmul_apply,
              smul_eq_mul, Derivation.coeFn_coe]
            simp_rw [Derivation.leibniz, smul_eq_mul, mul_add]
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by ring
          rw [hF, NForest.coarmould_singleton, htree_leib]
        · simp [hlist] at hlen
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hd1)]
        by_cases hd0 : F.deg = 0
        · have hnil : F.sortedTrees = [] := List.eq_nil_of_length_eq_zero
            ((length_sortedTrees_eq_deg F).trans hd0)
          have hF1 : F = 1 := by ext1; rw [← F.multiset_sortedTrees, hnil]; rfl
          rw [hF1, hA.1, zero_mul]
        · rw [hA.2 F (by omega), zero_mul]
    rw [Finset.sum_congr rfl hdeg1]
    have hRHS : MvPowerSeries.coeff e
        (φ * treeExpansion a A ψ + ψ * treeExpansion a A φ) =
        ∑ F ∈ S, if F.deg = 1 then
          A F * MvPowerSeries.coeff e
            (φ * NForest.coarmould a F ψ + ψ * NForest.coarmould a F φ)
        else 0 := by
      have hterm : ∀ χ ξ : FormalSeries ν,
          MvPowerSeries.coeff e (χ * treeExpansion a A ξ) =
            ∑ F ∈ S, A F * MvPowerSeries.coeff e (χ * NForest.coarmould a F ξ) := fun χ ξ ↦ by
        rw [MvPowerSeries.coeff_mul]
        have hsum : ∀ x ∈ Finset.antidiagonal e,
            MvPowerSeries.coeff x.1 χ * MvPowerSeries.coeff x.2 (treeExpansion a A ξ) =
              ∑ F ∈ S, MvPowerSeries.coeff x.1 χ *
                (A F * MvPowerSeries.coeff x.2 (NForest.coarmould a F ξ)) := by
          intro x hx
          have hxadd := Finset.mem_antidiagonal.mp hx
          have hle2 : x.2.degree ≤ e.degree := by rw [← hxadd, map_add]; omega
          rw [coeff_treeExpansion_eq_sum, Finset.mul_sum]
          refine Finset.sum_subset (fun F hF ↦ ?_) fun F _ hFn ↦ ?_
          · simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hF ⊢; omega
          · have hnot : x.2.degree < F.absWeight := by
              by_contra hle; apply hFn; simp [Set.Finite.mem_toFinset]; omega
            have hord : (x.2.degree : ℕ∞) < (NForest.coarmould a F ξ).order :=
              lt_of_lt_of_le (Nat.cast_lt.mpr hnot)
                (le_trans le_add_self (coarmould_order_ge a F ξ))
            rw [MvPowerSeries.coeff_of_lt_order hord, mul_zero, mul_zero]
        rw [Finset.sum_congr rfl hsum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun F _ ↦ ?_
        simp_rw [mul_left_comm (MvPowerSeries.coeff _ χ) (A F)]
        rw [← Finset.mul_sum, ← MvPowerSeries.coeff_mul]
      rw [map_add, hterm φ ψ, hterm ψ φ, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun F _ ↦ ?_
      by_cases hd1 : F.deg = 1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hd1), map_add, mul_add]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hd1)]
        by_cases hd0 : F.deg = 0
        · have hnil : F.sortedTrees = [] := List.eq_nil_of_length_eq_zero
            ((length_sortedTrees_eq_deg F).trans hd0)
          have hF1 : F = 1 := by ext1; rw [← F.multiset_sortedTrees, hnil]; rfl
          rw [hF1, hA.1, zero_mul, zero_mul, add_zero]
        · rw [hA.2 F (by omega), zero_mul, zero_mul, add_zero]
    rw [hRHS]
  have hone : treeExpansion a A 1 = 0 := by
    refine MvPowerSeries.ext fun e ↦ ?_
    rw [coeff_treeExpansion_eq_sum, map_zero]
    refine Finset.sum_eq_zero fun F _ ↦ ?_
    by_cases hF1 : F = 1
    · rw [hF1, hA.1, zero_mul]
    · rw [coarmould_one_eq_zero_of_ne_one a hF1, map_zero, mul_zero]
  let D : Derivation ℂ (FormalSeries ν) (FormalSeries ν) :=
    { toLinearMap := treeExpansion a A
      map_one_eq_zero' := hone
      leibniz' := hleib }
  have hDord : IsOrderNondecreasing D.toLinearMap := isOrderNondecreasing_treeExpansion a A
  have hDeq : derivOp (fun i ↦ D (MvPowerSeries.X i)) = D := by
    have h1 := congrArg (fun x ↦ x.1) ((lemDeriv ν).apply_symm_apply ⟨D, hDord⟩)
    have h2 : ((lemDeriv ν).symm ⟨D, hDord⟩).1 = fun i ↦ D (MvPowerSeries.X i) :=
      funext fun i ↦ lemDeriv_symm_apply _ i
    rw [lemDeriv_apply, h2] at h1
    exact h1
  refine ⟨fun i ↦ treeExpansion a A (MvPowerSeries.X i), fun i ↦ ?_, ?_, ?_⟩
  · have hinj : Function.Injective (NForest.singleton (ν := ν)) := fun T₁ T₂ h ↦ by
      have ht := congrArg NForest.trees h
      rw [NForest.trees_singleton, NForest.trees_singleton] at ht
      exact Multiset.singleton_inj.mp ht
    have hsumT : Summable fun T : NTree ν ↦
        A (NForest.singleton T) • NForest.coarmouldTree a T (MvPowerSeries.X i) := by
      have h1 := (treeExpansion_summable a A (MvPowerSeries.X i)).comp_injective hinj
      simpa [Function.comp_def, NForest.coarmould_singleton] using h1
    refine MvPowerSeries.ext fun e ↦ ?_
    rw [coeff_treeExpansion_eq_sum]
    have hmap : HasSum
        (fun T : NTree ν ↦
          A (NForest.singleton T) *
            MvPowerSeries.coeff e (NForest.coarmouldTree a T (MvPowerSeries.X i)))
        (MvPowerSeries.coeff e
          (∑' T : NTree ν,
            A (NForest.singleton T) • NForest.coarmouldTree a T (MvPowerSeries.X i))) := by
      simpa [Function.comp_def, map_smul, smul_eq_mul] using
        hsumT.hasSum.map (MvPowerSeries.coeff (R := ℂ) e).toAddMonoidHom
          (MvPowerSeries.WithPiTopology.continuous_coeff ℂ e)
    let SF := (NForest.finite_nForest_absWeight_le (ν := ν) e.degree).toFinset
    let ST : Finset (NTree ν) := (SF.filter fun F ↦ F.deg = 1).preimage NForest.singleton hinj.injOn
    have hST_mem : ∀ T : NTree ν, T ∈ ST ↔ NForest.singleton T ∈ SF := fun T ↦ by
      simp only [ST, Finset.mem_preimage, Finset.mem_filter, NForest.deg_singleton, and_true]
    have htsum :
        MvPowerSeries.coeff e
            (∑' T : NTree ν,
              A (NForest.singleton T) • NForest.coarmouldTree a T (MvPowerSeries.X i)) =
          ∑ T ∈ ST,
            A (NForest.singleton T) *
              MvPowerSeries.coeff e (NForest.coarmouldTree a T (MvPowerSeries.X i)) := by
      rw [← hmap.tsum_eq]
      refine tsum_eq_sum fun T hT ↦ ?_
      have hnot : (NForest.singleton T).absWeight > e.degree := by
        by_contra hle
        push Not at hle
        exact hT ((hST_mem T).mpr ((Set.Finite.mem_toFinset _).mpr hle))
      have hord : (e.degree : ℕ∞) < (NForest.coarmouldTree a T (MvPowerSeries.X i)).order := by
        have hge := coarmould_order_ge a (NForest.singleton T) (MvPowerSeries.X i)
        rw [NForest.coarmould_singleton] at hge
        exact lt_of_lt_of_le (lt_of_lt_of_le (Nat.cast_lt.mpr hnot) le_add_self) hge
      rw [MvPowerSeries.coeff_of_lt_order hord, mul_zero]
    rw [htsum]
    have hzero :
        ∑ F ∈ SF, A F * MvPowerSeries.coeff e (NForest.coarmould a F (MvPowerSeries.X i)) =
          ∑ F ∈ SF.filter (fun F ↦ F.deg = 1),
            A F * MvPowerSeries.coeff e (NForest.coarmould a F (MvPowerSeries.X i)) := by
      rw [← Finset.sum_filter_add_sum_filter_not SF (fun F ↦ F.deg = 1)]
      have hz : ∑ F ∈ SF.filter (fun F ↦ ¬ F.deg = 1),
          A F * MvPowerSeries.coeff e (NForest.coarmould a F (MvPowerSeries.X i)) = 0 := by
        refine Finset.sum_eq_zero fun F hF ↦ ?_
        have hnd := (Finset.mem_filter.mp hF).2
        by_cases hd0 : F.deg = 0
        · have hnil : F.sortedTrees = [] := List.eq_nil_of_length_eq_zero
            ((length_sortedTrees_eq_deg F).trans hd0)
          have hF1 : F = 1 := by ext1; rw [← F.multiset_sortedTrees, hnil]; rfl
          rw [hF1, hA.1, zero_mul]
        · rw [coarmould_X_eq_zero_of_two_le_deg a (by omega) i, map_zero, mul_zero]
      rw [hz, add_zero]
    rw [hzero]
    symm
    refine Finset.sum_bij (fun T _ ↦ NForest.singleton T) ?_ ?_ ?_ ?_
    · intro T hT
      exact Finset.mem_filter.mpr ⟨(hST_mem T).mp hT, NForest.deg_singleton T⟩
    · intro T₁ _ T₂ _ h; exact hinj h
    · intro F hF
      simp only [Finset.mem_filter] at hF
      have hlen : F.sortedTrees.length = 1 := (length_sortedTrees_eq_deg F).trans hF.2
      rcases hlist : F.sortedTrees with _ | ⟨T, _ | ⟨_, _⟩⟩
      · simp [hlist] at hlen
      · refine ⟨T, ?_, ?_⟩
        · have heq : NForest.singleton T = F := by
            ext1; rw [← F.multiset_sortedTrees, hlist, NForest.trees_singleton]; rfl
          exact (hST_mem T).mpr (heq.symm ▸ hF.1)
        · ext1; rw [← F.multiset_sortedTrees, hlist, NForest.trees_singleton]; rfl
      · simp [hlist] at hlen
    · intro T _; rw [NForest.coarmould_singleton]
  · exact constantCoeff_deriv_X_eq_zero_of_isOrderNondecreasing hDord
  · exact (congrArg Derivation.toLinearMap hDeq).symm

end

end Papers.arxiv_2507_13216
