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

public import PaperLib.LinearAlgebra.Projectivization.Frame
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Papers.arxiv_2511_15372.Subgeometries

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Stabilizer Transitivity and Weight-1 Line Intersections of `B(k, q)` (`arXiv:2511.15372`)

This module formalizes the symmetry and weight-1 line-intersection results of Section 2
(`main.tex:294-338`) of Sam Adriaensen, Peter Sziklai, and Zsuzsa Weiner,
*"A note on short minimal codes from subgeometries"* (`arXiv:2511.15372`):

1. **Stabilizer transitivity on fixed-weight points of `B(k, q)` (`Lm:Stabiliser`)**: the setwise
   stabilizer of `bSet F L k` in `Matrix.ProjGenLinGroup (Fin (k - 1)) L` ($\mathrm{PGL}(k - 1, L)$)
   acts transitively on `{P ∈ bSet F L k | pointWeight P = w}`.
2. **Tangent and secant lines through weight-1 points (`Lm:Weight 1`)**: for
   `r = Nat.card (subfieldProductUnits F L k)`, every weight-1 point `P` in
   `ℙ L (Fin (k - 1) → L)` lies on `qSum (r + 1) (k - 2)` secant lines to `bSet F L k` (each
   meeting `bSet F L k` in `r + 2` points), while all remaining lines through `P` are tangent to
   `bSet F L k` at `P`.

## Main declarations

* `Papers.arxiv_2511_15372.lm_stabiliser`
* `Papers.arxiv_2511_15372.lm_stabiliser_linearEquiv`
* `Papers.arxiv_2511_15372.mem_bSet_of_pointWeight_eq_one`
* `Papers.arxiv_2511_15372.lm_weight_one_secant_card`
* `Papers.arxiv_2511_15372.lm_weight_one_secant_count`

## Source correspondence

* `main.tex` (`arXiv:2511.15372`):
  * Lemma `\label{Lm:Stabiliser}` (lines 298–313): `lm_stabiliser`, `lm_stabiliser_linearEquiv`.
  * Lemma `\label{Lm:Weight 1}` (lines 320–338): `mem_bSet_of_pointWeight_eq_one`,
    `lm_weight_one_secant_card`, `lm_weight_one_secant_count`.

## Formalization Notes

None.
-/

public section

open Projectivization
open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2511_15372

open scoped Pointwise

section Stabiliser

variable {F L : Type*} [Field F] [Finite F] [Field L] [Algebra F L]

/-- Monomial scaling-and-permutation automorphism of `Fin (k - 1) → L` with diagonal entries in
`R^*`. -/
private noncomputable def monomialLinearEquiv {k : ℕ} (σ : Equiv.Perm (Fin (k - 1)))
    (ρ : Fin (k - 1) → subfieldProductUnits F L k) :
    (Fin (k - 1) → L) ≃ₗ[L] (Fin (k - 1) → L) where
  toFun v i := ((ρ i).1 : L) * v (σ.symm i)
  invFun w i := (((ρ (σ i))⁻¹).1 : L) * w (σ i)
  left_inv v := by
    ext i
    simp
  right_inv w := by
    ext i
    simp
  map_add' u v := by ext i; simp [mul_add]
  map_smul' c v := by ext i; simp [mul_left_comm]

private lemma monomialLinearEquiv_preserves_bSet {k : ℕ} (σ : Equiv.Perm (Fin (k - 1)))
    (ρ : Fin (k - 1) → subfieldProductUnits F L k) :
    mapEquiv (monomialLinearEquiv (F := F) (L := L) σ ρ) '' bSet F L k = bSet F L k := by
  ext P
  simp only [Set.mem_image, mem_bSet_iff]
  constructor
  · rintro ⟨_, ⟨v, hvR, hv0, rfl⟩, rfl⟩
    refine ⟨monomialLinearEquiv (F := F) (L := L) σ ρ v, fun i ↦
      mul_mem_subfieldProduct F L (ρ i).2 (hvR (σ.symm i)),
      map_zero (monomialLinearEquiv (F := F) (L := L) σ ρ) ▸
        (monomialLinearEquiv (F := F) (L := L) σ ρ).injective.ne hv0,
      (mapEquiv_mk _ v hv0).symm⟩
  · rintro ⟨w, hwR, hw0, rfl⟩
    let v := (monomialLinearEquiv (F := F) (L := L) σ ρ).symm w
    have hvR : ∀ i, v i ∈ subfieldProduct F L k := fun i ↦
      mul_mem_subfieldProduct F L ((ρ (σ i))⁻¹).2 (hwR (σ i))
    have hv0 : v ≠ 0 := by
      intro h0
      apply hw0
      have h1 := congrArg (monomialLinearEquiv (F := F) (L := L) σ ρ) h0
      simpa [v] using h1
    refine ⟨mk L v hv0, ⟨v, hvR, hv0, rfl⟩, ?_⟩
    rw [mapEquiv_mk]
    congr 1
    exact (monomialLinearEquiv (F := F) (L := L) σ ρ).apply_symm_apply w

/-- **Lemma (`Lm:Stabiliser`, `LinearEquiv` form, `main.tex:298-313`)**: for any two points
`P, Q ∈ bSet F L k` of equal coordinate weight, there exists an `L`-linear automorphism `e` of
`Fin (k - 1) → L` preserving `bSet F L k` setwise under `mapEquiv e` and mapping `P` to `Q`. -/
theorem lm_stabiliser_linearEquiv {k : ℕ} {P Q : ℙ L (Fin (k - 1) → L)}
    (hP : P ∈ bSet F L k) (hQ : Q ∈ bSet F L k)
    (hw : pointWeight P = pointWeight Q) :
    ∃ e : (Fin (k - 1) → L) ≃ₗ[L] (Fin (k - 1) → L),
      mapEquiv e '' bSet F L k = bSet F L k ∧ mapEquiv e P = Q := by
  classical
  obtain ⟨v, hvR, hv0, rfl⟩ := hP
  obtain ⟨w, hwR, hw0, rfl⟩ := hQ
  rw [pointWeight_mk v hv0, pointWeight_mk w hw0] at hw
  let suppV : Finset (Fin (k - 1)) := Finset.univ.filter fun i ↦ v i ≠ 0
  let suppW : Finset (Fin (k - 1)) := Finset.univ.filter fun i ↦ w i ≠ 0
  have hcard_eq : suppV.card = suppW.card := hw
  let e_supp : suppV ≃ suppW := Finset.equivOfCardEq hcard_eq
  have hcard_compl : (Finset.univ \ suppV).card = (Finset.univ \ suppW).card := by
    simp [Finset.card_sdiff, hcard_eq]
  let e_compl : ↥(Finset.univ \ suppV) ≃ ↥(Finset.univ \ suppW) :=
    Finset.equivOfCardEq hcard_compl
  let σ : Equiv.Perm (Fin (k - 1)) :=
    { toFun := fun i ↦
        if hi : i ∈ suppV then (e_supp ⟨i, hi⟩).1
        else (e_compl ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).1
      invFun := fun j ↦
        if hj : j ∈ suppW then (e_supp.symm ⟨j, hj⟩).1
        else (e_compl.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).1
      left_inv := fun i ↦ by
        by_cases hi : i ∈ suppV
        · have hj : (e_supp ⟨i, hi⟩).1 ∈ suppW := (e_supp ⟨i, hi⟩).2
          simp [hi, hj]
        · have hj_sdiff := (e_compl ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).2
          have hj : (e_compl ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).1 ∉ suppW :=
            (Finset.mem_sdiff.mp hj_sdiff).2
          simp [hi, hj]
      right_inv := fun j ↦ by
        by_cases hj : j ∈ suppW
        · have hi : (e_supp.symm ⟨j, hj⟩).1 ∈ suppV := (e_supp.symm ⟨j, hj⟩).2
          simp [hi, hj]
        · have hi_sdiff := (e_compl.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).2
          have hi : (e_compl.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).1 ∉ suppV :=
            (Finset.mem_sdiff.mp hi_sdiff).2
          simp [hi, hj] }
  have hσ_supp : ∀ j : Fin (k - 1), v (σ.symm j) ≠ 0 ↔ w j ≠ 0 := by
    intro j
    have hmem : σ.symm j ∈ suppV ↔ j ∈ suppW := by
      by_cases hj : j ∈ suppW
      · have h1 : σ.symm j = (e_supp.symm ⟨j, hj⟩).1 := by simp [σ, hj]
        simp [h1, hj, (e_supp.symm ⟨j, hj⟩).2]
      · have h1 : σ.symm j =
            (e_compl.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).1 := by
          simp [σ, hj]
        have hns := (Finset.mem_sdiff.mp
          (e_compl.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).2).2
        simp [h1, hj, hns]
    simpa [suppV, suppW] using hmem
  let ρ : Fin (k - 1) → subfieldProductUnits F L k := fun j ↦
    if hvj : v (σ.symm j) ≠ 0 then
      have hwj : w j ≠ 0 := (hσ_supp j).mp hvj
      ⟨Units.mk0 (w j * (v (σ.symm j))⁻¹) (mul_ne_zero hwj (inv_ne_zero hvj)),
        mul_mem_subfieldProduct F L (hwR j) (inv_mem_subfieldProduct F L (hvR (σ.symm j)))⟩
    else 1
  refine ⟨monomialLinearEquiv (F := F) (L := L) σ ρ,
    monomialLinearEquiv_preserves_bSet (F := F) (L := L) σ ρ, ?_⟩
  rw [mapEquiv_mk]
  congr 1
  ext j
  change ((ρ j).1 : L) * v (σ.symm j) = w j
  by_cases hvj : v (σ.symm j) ≠ 0
  · simp [ρ, hvj]
  · have hvj0 : v (σ.symm j) = 0 := not_not.mp hvj
    have hwj : w j = 0 := not_not.mp ((hσ_supp j).not.mp hvj)
    simp [hvj0, hwj]

/-- **Lemma (`Lm:Stabiliser`, `main.tex:298-313`)**: the setwise stabilizer of `bSet F L k` in
`Matrix.ProjGenLinGroup (Fin (k - 1)) L` ($\mathrm{PGL}(k - 1, L)$) acts transitively on points of
`bSet F L k` of any fixed coordinate weight. -/
theorem lm_stabiliser {k : ℕ} {P Q : ℙ L (Fin (k - 1) → L)}
    (hP : P ∈ bSet F L k) (hQ : Q ∈ bSet F L k)
    (hw : pointWeight P = pointWeight Q) :
    ∃ g ∈ MulAction.stabilizer (Matrix.ProjGenLinGroup (Fin (k - 1)) L) (bSet F L k),
      g • P = Q := by
  obtain ⟨e, he_bSet, he_P⟩ := lm_stabiliser_linearEquiv hP hQ hw
  let m : Matrix.GeneralLinearGroup (Fin (k - 1)) L :=
    Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv e)
  let g : Matrix.ProjGenLinGroup (Fin (k - 1)) L := Matrix.ProjGenLinGroup.mk m
  have hg_act : ∀ X : ℙ L (Fin (k - 1) → L), g • X = mapEquiv e X := by
    intro X
    induction X using Projectivization.ind with
    | h v hv =>
      have hm_v : m • v = e v := by
        have hlin : Matrix.GeneralLinearGroup.toLin m =
            LinearMap.GeneralLinearGroup.ofLinearEquiv e :=
          Matrix.GeneralLinearGroup.toLin.apply_symm_apply _
        exact congrArg (fun f : LinearMap.GeneralLinearGroup L (Fin (k - 1) → L) ↦
          (f : (Fin (k - 1) → L) → (Fin (k - 1) → L)) v) hlin
      rw [PGL.mk_smul_mk, mapEquiv_mk]
      exact (mk_eq_mk_iff L (m • v) (e v) _ _).mpr ⟨1, by rw [one_smul, hm_v]⟩
  refine ⟨g, MulAction.mem_stabilizer_iff.mpr ?_, (hg_act P).trans he_P⟩
  ext X
  rw [Set.mem_smul_set]
  have himg : (fun Y ↦ g • Y) '' bSet F L k = bSet F L k := by
    simpa only [hg_act] using he_bSet
  exact Set.ext_iff.mp himg X

/-- Every point of weight `1` in `ℙ L (Fin (k - 1) → L)` lies in `bSet F L k`. -/
theorem mem_bSet_of_pointWeight_eq_one {k : ℕ} {P : ℙ L (Fin (k - 1) → L)}
    (hw : pointWeight P = 1) : P ∈ bSet F L k := by
  classical
  have hcard1 : (Finset.univ.filter fun i : Fin (k - 1) ↦ P.rep i ≠ 0).card = 1 := hw
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard1
  have hi₀_ne : P.rep i₀ ≠ 0 := by
    have hm : i₀ ∈ Finset.univ.filter fun i ↦ P.rep i ≠ 0 := hi₀ ▸ Finset.mem_singleton_self i₀
    exact (Finset.mem_filter.mp hm).2
  have hrep_eq : P.rep = P.rep i₀ • Pi.single i₀ (1 : L) := by
    ext j
    by_cases hji : j = i₀
    · subst hji; simp
    · have hj_not : j ∉ Finset.univ.filter fun i ↦ P.rep i ≠ 0 := by
        rw [hi₀, Finset.mem_singleton]; exact hji
      have hj0 : P.rep j = 0 := by
        simpa [Finset.mem_filter] using hj_not
      simp [hj0, Pi.single_eq_of_ne hji]
  have hsingle0 : (Pi.single i₀ (1 : L) : Fin (k - 1) → L) ≠ 0 := by
    intro h0
    have h1 : (1 : L) = 0 := by simpa using congrFun h0 i₀
    exact one_ne_zero h1
  refine ⟨Pi.single i₀ (1 : L), fun j ↦ by
    by_cases hji : j = i₀
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji], hsingle0, ?_⟩
  rw [← P.mk_rep]
  refine (mk_eq_mk_iff L (Pi.single i₀ (1 : L)) P.rep hsingle0 P.rep_ne_zero).mpr ?_
  refine ⟨(Units.mk0 (P.rep i₀) hi₀_ne)⁻¹, ?_⟩
  ext j
  have hj := congrFun hrep_eq j
  simp [Units.smul_def, hj, ← mul_assoc, inv_mul_cancel₀ hi₀_ne]

end Stabiliser

section WeightOne

variable {F L : Type*} [Field F] [Finite F] [Field L] [Finite L] [Algebra F L]

/-- **Lemma (`Lm:Weight 1`, secant intersection cardinality, `main.tex:320-338`)**: every secant
line `M` to `bSet F L k` passing through a point `P` of weight `1` intersects `bSet F L k` in
exactly `Nat.card (subfieldProductUnits F L k) + 2` points. -/
theorem lm_weight_one_secant_card {k : ℕ}
    {P : ℙ L (Fin (k - 1) → L)} (hw : pointWeight P = 1)
    {M : Projectivization.Subspace L (Fin (k - 1) → L)}
    (hPM : P ∈ M) (hsec : IsSecantLine M (bSet F L k)) :
    ((M : Set (ℙ L (Fin (k - 1) → L))) ∩ bSet F L k).ncard =
      Nat.card (subfieldProductUnits F L k) + 2 := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  have hk : 3 ≤ k := by
    have hle : Module.finrank L M.submodule ≤ Module.finrank L (Fin (k - 1) → L) :=
      Submodule.finrank_le M.submodule
    rw [hsec.1, Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle
    omega
  let i₀ : Fin (k - 1) := ⟨0, by omega⟩
  have he₀ : (Pi.single i₀ (1 : L) : Fin (k - 1) → L) ≠ 0 := by
    intro h0
    have h1 : (1 : L) = 0 := by simpa using congrFun h0 i₀
    exact one_ne_zero h1
  let P₀ : ℙ L (Fin (k - 1) → L) := mk L (Pi.single i₀ 1) he₀
  have hwP₀ : pointWeight P₀ = 1 := by
    rw [pointWeight_mk]
    have hfilt : (Finset.univ.filter fun j : Fin (k - 1) ↦
        (Pi.single i₀ (1 : L) : Fin (k - 1) → L) j ≠ 0) = {i₀} := by
      ext j; simp [Pi.single_apply, eq_comm]
    rw [hfilt, Finset.card_singleton]
  obtain ⟨e, he_bSet, he_P⟩ := lm_stabiliser_linearEquiv (F := F) (L := L)
    (mem_bSet_of_pointWeight_eq_one hw) (mem_bSet_of_pointWeight_eq_one hwP₀)
    (hw.trans hwP₀.symm)
  let M₀ : Projectivization.Subspace L (Fin (k - 1) → L) :=
    Projectivization.Subspace.map e.toLinearMap e.injective M
  have hM₀_img : (M₀ : Set (ℙ L (Fin (k - 1) → L))) ∩ bSet F L k =
      mapEquiv e '' ((M : Set (ℙ L (Fin (k - 1) → L))) ∩ bSet F L k) := by
    have hmap_eq : Projectivization.map e.toLinearMap e.injective = ⇑(mapEquiv e) := rfl
    rw [Projectivization.Subspace.coe_map, hmap_eq,
      Set.image_inter (mapEquiv e).injective, he_bSet]
  rw [← Set.ncard_image_of_injective ((M : Set _) ∩ bSet F L k) (mapEquiv e).injective,
    ← hM₀_img]
  have hP₀M₀ : P₀ ∈ M₀ := by
    rw [← he_P, Projectivization.Subspace.mem_map_iff]; exact ⟨P, hPM, rfl⟩
  have hM₀_dim : Module.finrank L M₀.submodule = 2 := by
    rw [Projectivization.Subspace.submodule_map, LinearEquiv.finrank_map_eq]; exact hsec.1
  have hsec₀ : IsSecantLine M₀ (bSet F L k) := by
    refine ⟨hM₀_dim, ?_⟩
    rw [hM₀_img, Set.ncard_image_of_injective _ (mapEquiv e).injective]
    exact hsec.2
  have hex_Q : ∃ Q ∈ (M₀ : Set (ℙ L (Fin (k - 1) → L))) ∩ bSet F L k, Q ≠ P₀ := by
    by_contra hall; push Not at hall
    have hsub : (M₀ : Set (ℙ L (Fin (k - 1) → L))) ∩ bSet F L k ⊆ {P₀} := fun x hx ↦
      Set.mem_singleton_iff.mpr (hall x hx)
    have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq (Set.ncard_singleton P₀)
    have hgt := hsec₀.2
    omega
  obtain ⟨Q, ⟨hQM₀, hQb⟩, hQP₀⟩ := hex_Q
  obtain ⟨ρ, hρR, hρ0, rfl⟩ := hQb
  have hM₀_eq : M₀ = joinLine P₀ (mk L ρ hρ0) :=
    eq_joinLine_of_mem_linePencil ⟨hP₀M₀, hM₀_dim⟩ hQM₀ hQP₀
  have hex_j : ∃ j : Fin (k - 1), j ≠ i₀ ∧ ρ j ≠ 0 := by
    by_contra hall; push Not at hall
    have hρ_single : ρ = ρ i₀ • Pi.single i₀ (1 : L) := by
      ext j; by_cases hji : j = i₀
      · subst hji; simp
      · simp [hall j hji, Pi.single_eq_of_ne hji]
    have hρi₀ : ρ i₀ ≠ 0 := fun h0 ↦ hρ0 (by rw [hρ_single, h0, zero_smul])
    apply hQP₀
    refine (mk_eq_mk_iff L ρ (Pi.single i₀ 1) hρ0 he₀).mpr ⟨Units.mk0 (ρ i₀) hρi₀, ?_⟩
    exact hρ_single.symm
  have hupd_ne : ∀ ρ' : L, Function.update ρ i₀ ρ' ≠ 0 := fun ρ' h0 ↦ by
    obtain ⟨j, hji, hjρ⟩ := hex_j
    have h1 := congrFun h0 j
    rw [Function.update_of_ne hji] at h1
    exact hjρ h1
  let _ : Fintype (subfieldProduct F L k) := Fintype.ofFinite _
  let _ : Fintype (subfieldProductUnits F L k) := Fintype.ofFinite _
  let φ : Option (subfieldProduct F L k) →
      ↥((M₀ : Set (ℙ L (Fin (k - 1) → L))) ∩ bSet F L k) := fun o ↦
    match o with
    | none => ⟨P₀, hP₀M₀, mem_bSet_of_pointWeight_eq_one hwP₀⟩
    | some ρ' =>
      ⟨mk L (Function.update ρ i₀ (ρ' : L)) (hupd_ne (ρ' : L)),
        ⟨by
          change mk L (Function.update ρ i₀ (ρ' : L)) (hupd_ne (ρ' : L)) ∈ M₀
          rw [hM₀_eq]
          refine (Projectivization.Subspace.mem_submodule_iff _ (hupd_ne (ρ' : L))).mp ?_
          rw [submodule_joinLine, submodule_mk, submodule_mk, Submodule.mem_sup]
          refine ⟨((ρ' : L) - ρ i₀) • Pi.single i₀ (1 : L),
            Submodule.mem_span_singleton.mpr ⟨(ρ' : L) - ρ i₀, rfl⟩,
            ρ, Submodule.mem_span_singleton.mpr ⟨1, one_smul L ρ⟩, ?_⟩
          ext j; by_cases hji : j = i₀
          · subst hji; simp [sub_add_cancel]
          · simp [Function.update_of_ne hji, Pi.single_eq_of_ne hji],
        ⟨Function.update ρ i₀ (ρ' : L), fun j ↦ by
          by_cases hji : j = i₀
          · subst hji; simp [ρ'.2]
          · simp [Function.update_of_ne hji, hρR j], hupd_ne _, rfl⟩⟩⟩
  have hφ_ne_P₀ : ∀ ρ' : subfieldProduct F L k,
      mk L (Function.update ρ i₀ (ρ' : L)) (hupd_ne (ρ' : L)) ≠ P₀ := fun ρ' hmk ↦ by
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff L _ _ (hupd_ne _) he₀).mp hmk
    obtain ⟨j, hji, hjρ⟩ := hex_j
    have h1 := congrFun hc j
    simp [Function.update_of_ne hji, Pi.single_eq_of_ne hji] at h1
    exact hjρ h1.symm
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun o₁ o₂ ho ↦ ?_, fun ⟨X, hXM₀, hXb⟩ ↦ ?_⟩
    · have hval : (φ o₁).1 = (φ o₂).1 := congrArg Subtype.val ho
      cases o₁ with
      | none =>
        cases o₂ with
        | none => rfl
        | some ρ₂ => exact absurd hval.symm (hφ_ne_P₀ ρ₂)
      | some ρ₁ =>
        cases o₂ with
        | none => exact absurd hval (hφ_ne_P₀ ρ₁)
        | some ρ₂ =>
          dsimp only [φ] at hval
          obtain ⟨c, hc⟩ := (mk_eq_mk_iff L _ _ (hupd_ne _) (hupd_ne _)).mp hval
          obtain ⟨j, hji, hjρ⟩ := hex_j
          have hj := congrFun hc j
          simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul,
            Function.update_of_ne hji] at hj
          have hc1 : (c : L) = 1 := mul_right_cancel₀ hjρ (hj.trans (one_mul _).symm)
          have hi := congrFun hc i₀
          simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, hc1, one_mul,
            Function.update_self] at hi
          exact congrArg some (Subtype.ext hi.symm)
    · by_cases hXP₀ : X = P₀
      · exact ⟨none, Subtype.ext hXP₀.symm⟩
      · have hX_mem : X.rep ∈ (joinLine P₀ (mk L ρ hρ0)).submodule := by
          have hmkM : mk L X.rep X.rep_ne_zero ∈ joinLine P₀ (mk L ρ hρ0) := by
            rw [X.mk_rep, ← hM₀_eq]; exact hXM₀
          exact (Projectivization.Subspace.mem_submodule_iff _ X.rep_ne_zero).mpr hmkM
        rw [submodule_joinLine, submodule_mk, submodule_mk, Submodule.mem_sup] at hX_mem
        obtain ⟨u, hu, w, hw, huw⟩ := hX_mem
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
        obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hw
        have hb0 : b ≠ 0 := by
          intro hb
          apply hXP₀
          rw [← X.mk_rep]
          have ha0 : a ≠ 0 := fun ha ↦ X.rep_ne_zero
            (by rw [← huw, ha, hb, zero_smul, zero_smul, add_zero])
          refine (mk_eq_mk_iff L X.rep (Pi.single i₀ 1) X.rep_ne_zero he₀).mpr
            ⟨Units.mk0 a ha0, ?_⟩
          simp [← huw, hb]
        have heq_vec : b⁻¹ • X.rep = Function.update ρ i₀ (ρ i₀ + b⁻¹ * a) := by
          ext j
          have hj := congrFun huw j
          by_cases hji : j = i₀
          · subst hji; simp [← hj, mul_add, inv_mul_cancel_left₀ hb0]; ring
          · simp [← hj, Function.update_of_ne hji, Pi.single_eq_of_ne hji,
              inv_mul_cancel_left₀ hb0]
        have hmk_eq : mk L (Function.update ρ i₀ (ρ i₀ + b⁻¹ * a)) (hupd_ne _) = X := by
          rw [← X.mk_rep]
          refine (mk_eq_mk_iff L _ X.rep (hupd_ne _) X.rep_ne_zero).mpr
            ⟨(Units.mk0 b hb0)⁻¹, ?_⟩
          rw [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0]
          exact heq_vec
        have hupd_mem : mk L (Function.update ρ i₀ (ρ i₀ + b⁻¹ * a))
            (hupd_ne (ρ i₀ + b⁻¹ * a)) ∈ bSet F L k := hmk_eq.symm ▸ hXb
        obtain ⟨c, hc0, hcR⟩ := (mk_mem_bSet_iff (F := F) (L := L) (hupd_ne _)).mp hupd_mem
        obtain ⟨j, hji, hjρ⟩ := hex_j
        have hcj_mem : c * ρ j ∈ subfieldProduct F L k := by
          simpa [Function.update_of_ne hji] using hcR j
        have hc_mem : c ∈ subfieldProduct F L k := by
          have h1 : c = (c * ρ j) * (ρ j)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hjρ, mul_one]
          rw [h1]
          exact mul_mem_subfieldProduct F L hcj_mem (inv_mem_subfieldProduct F L (hρR j))
        have hρ'_mem : ρ i₀ + b⁻¹ * a ∈ subfieldProduct F L k := by
          have hci₀ : c * (ρ i₀ + b⁻¹ * a) ∈ subfieldProduct F L k := by
            simpa using hcR i₀
          have h1 : ρ i₀ + b⁻¹ * a = c⁻¹ * (c * (ρ i₀ + b⁻¹ * a)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
          rw [h1]
          exact mul_mem_subfieldProduct F L (inv_mem_subfieldProduct F L hc_mem) hci₀
        exact ⟨some ⟨ρ i₀ + b⁻¹ * a, hρ'_mem⟩, Subtype.ext hmk_eq⟩
  have hcard_R : Nat.card (subfieldProduct F L k) =
      Nat.card (subfieldProductUnits F L k) + 1 := by
    let α_opt : Option (subfieldProductUnits F L k) ≃ subfieldProduct F L k :=
      { toFun := fun o ↦ match o with
          | none => ⟨0, zero_mem_subfieldProduct F L k⟩
          | some u => ⟨(u.1 : L), u.2⟩
        invFun := fun z ↦
          if hz : (z : L) = 0 then none else some ⟨Units.mk0 (z : L) hz, z.2⟩
        left_inv := fun o ↦ by cases o <;> simp
        right_inv := fun z ↦ by
          by_cases hz : (z : L) = 0
          · simp only [hz, ↓reduceDIte]; ext; exact hz.symm
          · simp [hz] }
    rw [Nat.card_congr α_opt.symm, Nat.card_eq_fintype_card, Fintype.card_option,
      ← Nat.card_eq_fintype_card]
  have hncard_eq : ((M₀ : Set (ℙ L (Fin (k - 1) → L))) ∩ bSet F L k).ncard =
      Nat.card (Option (subfieldProduct F L k)) := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective φ hφ_bij)]
  rw [hncard_eq, Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card,
    hcard_R, add_assoc]

/-- **Lemma (`Lm:Weight 1`, secant line count and tangent complement, `main.tex:320-338`)**:
for `r = Nat.card (subfieldProductUnits F L k)`, a point `P` of weight `1` lies on exactly
`qSum (r + 1) (k - 2)` secant lines to `bSet F L k`, and every other line through `P` is tangent
to `bSet F L k` at `P`. -/
theorem lm_weight_one_secant_count {k : ℕ}
    {P : ℙ L (Fin (k - 1) → L)} (hw : pointWeight P = 1) :
    {M ∈ linePencil P | IsSecantLine M (bSet F L k)}.ncard =
      qSum (Nat.card (subfieldProductUnits F L k) + 1) (k - 2) ∧
    ∀ M ∈ linePencil P, ¬ IsSecantLine M (bSet F L k) → IsTangentLineAt M (bSet F L k) P := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  have hPB : P ∈ bSet F L k := mem_bSet_of_pointWeight_eq_one hw
  have htang_or_sec : ∀ M ∈ linePencil P, ¬ IsSecantLine M (bSet F L k) →
      IsTangentLineAt M (bSet F L k) P := fun M hMP hnotsec ↦
    (isTangentLineAt_or_isSecantLine_of_mem hMP.2 hMP.1 hPB).resolve_right hnotsec
  refine ⟨?_, htang_or_sec⟩
  by_cases hk : 3 ≤ k
  · let r := Nat.card (subfieldProductUnits F L k)
    let Sset : Set (Projectivization.Subspace L (Fin (k - 1) → L)) :=
      {M ∈ linePencil P | IsSecantLine M (bSet F L k)}
    let S : Finset (Projectivization.Subspace L (Fin (k - 1) → L)) :=
      (Set.toFinite Sset).toFinset
    let f : Projectivization.Subspace L (Fin (k - 1) → L) → Finset (ℙ L (Fin (k - 1) → L)) :=
      fun M ↦ (Set.toFinite (((M : Set _) ∩ bSet F L k) \ {P})).toFinset
    have hdisj : (S : Set _).PairwiseDisjoint f := by
      intro M₁ hM₁ M₂ hM₂ hne
      change Disjoint (f M₁) (f M₂); rw [Finset.disjoint_left]; intro X hX₁ hX₂
      have h1 := (Set.Finite.mem_toFinset _).mp hX₁
      have h2 := (Set.Finite.mem_toFinset _).mp hX₂
      exact Set.disjoint_left.mp (linePencil_pairwiseDisjoint P
        ((Set.Finite.mem_toFinset _).mp hM₁).1 ((Set.Finite.mem_toFinset _).mp hM₂).1 hne)
        ⟨h1.1.1, h1.2⟩ ⟨h2.1.1, h2.2⟩
    have hbiUnion : S.biUnion f = (Set.toFinite (bSet F L k \ {P})).toFinset := by
      ext X
      simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_sdiff,
        Set.mem_singleton_iff, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_ofPred_eq, S, f, Sset]
      constructor
      · rintro ⟨_, _, ⟨_, hXb⟩, hXP⟩; exact ⟨hXb, hXP⟩
      · rintro ⟨hXb, hXP⟩
        have hjoin_mem : joinLine P X ∈ linePencil P := joinLine_mem_linePencil hXP
        have hjoin_sec : IsSecantLine (joinLine P X) (bSet F L k) := by
          refine ⟨hjoin_mem.2, ?_⟩
          have hsub : ({P, X} : Set _) ⊆ (joinLine P X : Set _) ∩ bSet F L k := by
            intro Y hY
            rcases Set.mem_insert_iff.mp hY with rfl | hYX
            · exact ⟨mem_joinLine_left _ _, hPB⟩
            · rw [Set.mem_singleton_iff.mp hYX]
              exact ⟨mem_joinLine_right _ _, hXb⟩
          have h2 : ({P, X} : Set _).ncard = 2 := Set.ncard_pair (Ne.symm hXP)
          have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
          omega
        exact ⟨joinLine P X, ⟨hjoin_mem, hjoin_sec⟩, ⟨mem_joinLine_right P X, hXb⟩, hXP⟩
    have hcard_each : ∀ M ∈ S, (f M).card = r + 1 := by
      intro M hM
      have hMS := (Set.Finite.mem_toFinset _).mp hM
      have hsubP : ({P} : Set (ℙ L (Fin (k - 1) → L))) ⊆ (M : Set _) ∩ bSet F L k :=
        Set.singleton_subset_iff.mpr ⟨hMS.1.1, hPB⟩
      have hdiff : (((M : Set _) ∩ bSet F L k) \ {P}).ncard =
          ((M : Set _) ∩ bSet F L k).ncard - 1 := by
        rw [Set.ncard_sdiff hsubP (Set.toFinite _), Set.ncard_singleton]
      rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _), hdiff,
        lm_weight_one_secant_card hw hMS.1.1 hMS.2]
      omega
    have hsum : (bSet F L k).ncard - 1 = S.card * (r + 1) := by
      have h1 : (bSet F L k \ {P}).ncard = S.card * (r + 1) := by
        rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _), ← hbiUnion, Finset.card_biUnion hdisj,
          Finset.sum_congr rfl hcard_each, Finset.sum_const, smul_eq_mul]
      have hsubP : ({P} : Set (ℙ L (Fin (k - 1) → L))) ⊆ bSet F L k :=
        Set.singleton_subset_iff.mpr hPB
      rw [Set.ncard_sdiff hsubP (Set.toFinite _), Set.ncard_singleton] at h1
      exact h1
    have hbSet_mul := mul_ncard_bSet_eq (F := F) (L := L) k
    have hr_pos : 0 < r := Finite.card_pos
    have hgeom1 : r * qSum (r + 1) (k - 1) = (r + 1) ^ (k - 1) - 1 := by
      simpa using mul_sub_one_qSum (r + 1) (k - 1) (by omega)
    have hk_sub : (k - 2) + 1 = k - 1 := by omega
    have hpow_eq : (r + 1) ^ (k - 1) - 1 - r = (r + 1) * (r * qSum (r + 1) (k - 2)) := by
      have h1 : (r + 1) ^ (k - 1) - 1 = (r + 1) * (r * qSum (r + 1) (k - 2)) + r := by
        rw [← hgeom1, ← hk_sub, qSum_succ_eq_mul_add_one]
        ring
      omega
    have hS_eq : S.card = qSum (r + 1) (k - 2) := by
      have h1 : r * ((bSet F L k).ncard - 1) = r * (S.card * (r + 1)) := congrArg (r * ·) hsum
      have hmul_sub : r * ((bSet F L k).ncard - 1) = r * (bSet F L k).ncard - r :=
        Nat.mul_sub_one r (bSet F L k).ncard
      rw [hmul_sub, hbSet_mul, hpow_eq] at h1
      have h2 : r * ((r + 1) * S.card) = r * ((r + 1) * qSum (r + 1) (k - 2)) := by
        calc r * ((r + 1) * S.card) = r * (S.card * (r + 1)) := by ring
          _ = (r + 1) * (r * qSum (r + 1) (k - 2)) := h1.symm
          _ = r * ((r + 1) * qSum (r + 1) (k - 2)) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < (r + 1))
        (Nat.eq_of_mul_eq_mul_left hr_pos h2)
    rw [Set.ncard_eq_toFinset_card Sset (Set.toFinite _)]
    exact hS_eq
  · have hemp : {M ∈ linePencil P | IsSecantLine M (bSet F L k)} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun M hM ↦ ?_
      have hle : Module.finrank L M.submodule ≤ Module.finrank L (Fin (k - 1) → L) :=
        Submodule.finrank_le M.submodule
      rw [hM.1.2, Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle
      omega
    rw [hemp, Set.ncard_empty, show k - 2 = 0 by omega, qSum_zero]

end WeightOne

end Papers.arxiv_2511_15372
