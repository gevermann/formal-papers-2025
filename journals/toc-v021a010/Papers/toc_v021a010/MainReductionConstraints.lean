module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Khot, Dor Minzer, Muli Safra, "On
   Independent Sets, 2-to-2 Games and Grassmann Graphs", toc-v021a010, DOI:
   https://doi.org/10.4086/toc.2025.v021a010. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v021a010.MainReductionAlgebra

import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sections 4.2 & 7: Edge Constraints, 1-to-1 / 2-to-2 Characterization, and Transitivity Lemmas

This module defines the canonical color bijection `Fin (2 ^ ℓ) ≃ {ψ : S →ₗ 𝔽₂ | respects H_U}`,
the ambient constraint relation `MainConstraintRel`, proves its exact `1`-to-`1` / `2`-to-`2`
characterization (`mainConstraintRel_isDToD`), and proves **Lemma 7.1**
(`lemma_7_1_transitivity_type`) and **Lemma 7.2** (`lemma_7_2_transitivity_comp`) of
Khot–Minzer–Safra (`toc-v021a010`).

## Main definitions

* `Papers.«toc-v021a010».blockComplement`, `Papers.«toc-v021a010».bitsToColor`,
  `Papers.«toc-v021a010».colorToLocalLin`, `Papers.«toc-v021a010».colorToAmbientLin`.
* `Papers.«toc-v021a010».MainConstraintRel`: ambient consistency constraint between `(U₁, S₁)` and
  `(U₂, S₂)`.

## Main results

* `Papers.«toc-v021a010».colorToAmbientLin_bijective`.
* `Papers.«toc-v021a010».mainConstraintRel_isDToD`: exact `1`-to-`1` and `2`-to-`2` property.
* `Papers.«toc-v021a010».lemma_7_1_transitivity_type` (**Lemma 7.1**) and
  `Papers.«toc-v021a010».lemma_7_2_transitivity_comp` (**Lemma 7.2**).
-/

public section

namespace Papers.toc_v021a010

open Finset Cslib.Logic.PL Cslib.Complexity Cslib.PCP Cslib.PCP.Encoded
open scoped BigOperators

/-! ### Canonical color encoding `Fin (2 ^ ℓ)` and edge constraints of `G_{2:2}` (§4.2) -/

/-- Canonical complement `L_rep S ≤ F2Vec (3 * k)` of `stdSideSpace k` inside `S : BlockVertex k ℓ`,
of dimension `ℓ`, chosen deterministically depending only on `(k, ℓ, S)`. -/
noncomputable def blockComplement {k ℓ : ℕ} (S : BlockVertex k ℓ) :
    Submodule (ZMod 2) (F2Vec (3 * k)) :=
  (Submodule.exists_isCompl (stdSideSpace k |>.comap S.1.subtype)).choose.map S.1.subtype

theorem blockComplement_spec {k ℓ : ℕ} (S : BlockVertex k ℓ) :
    Disjoint (blockComplement S) (stdSideSpace k) ∧
    blockComplement S ⊔ stdSideSpace k = S.1 ∧
    Module.finrank (ZMod 2) (blockComplement S) = ℓ := by
  set K := (Submodule.exists_isCompl (stdSideSpace k |>.comap S.1.subtype)).choose
  have hcompl : IsCompl (stdSideSpace k |>.comap S.1.subtype) K :=
    (Submodule.exists_isCompl _).choose_spec
  have hmap_H : (stdSideSpace k |>.comap S.1.subtype).map S.1.subtype = stdSideSpace k :=
    map_comap_subtype_eq_self S.2.1
  have hdisj : Disjoint (K.map S.1.subtype) (stdSideSpace k) := by
    have h0 : Disjoint (K.map S.1.subtype) ((stdSideSpace k |>.comap S.1.subtype).map S.1.subtype)
      := by
      rw [Submodule.disjoint_def]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
      have hxy : x = y := Submodule.injective_subtype S.1 heq.symm
      have hx0 : x = 0 := Submodule.disjoint_def.1 hcompl.disjoint.symm x hx (hxy ▸ hy)
      simp [hx0]
    rwa [hmap_H] at h0
  have hsup : K.map S.1.subtype ⊔ stdSideSpace k = S.1 := by
    have h0 : K.map S.1.subtype ⊔ (stdSideSpace k |>.comap S.1.subtype).map S.1.subtype = S.1 := by
      rw [← Submodule.map_sup, sup_comm, hcompl.sup_eq_top, Submodule.map_top,
        Submodule.range_subtype]
    rwa [hmap_H] at h0
  have hdim : Module.finrank (ZMod 2) (K.map S.1.subtype) = ℓ := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (K.map S.1.subtype) (stdSideSpace k)
    rw [hsup, disjoint_iff.1 hdisj, finrank_bot, add_zero, S.2.2, finrank_stdSideSpace] at h1
    omega
  exact ⟨hdisj, hsup, hdim⟩

/-- Canonical equivalence `(Fin ℓ → ZMod 2) ≃ Fin (2 ^ ℓ)`. -/
noncomputable def bitsToColor (ℓ : ℕ) : (Fin ℓ → ZMod 2) ≃ Fin (2 ^ ℓ) :=
  (Fintype.equivFin (Fin ℓ → ZMod 2)).trans (finCongr (by simp [Fintype.card_pi, ZMod.card]))

/-- Canonical bijection between `Fin (2 ^ ℓ)` and linear functionals on `S` respecting
`stdSideCondition k rhs`, determined uniquely by evaluation on the canonical basis of
`blockComplement S`. -/
noncomputable def colorToLocalLin {k ℓ : ℕ} (rhs : Fin k → Bool) (S : BlockVertex k ℓ)
    (c : Fin (2 ^ ℓ)) : S.1 →ₗ[ZMod 2] ZMod 2 :=
  let hspec := blockComplement_spec S
  let bL : Module.Basis (Fin ℓ) (ZMod 2) (blockComplement S) :=
    (Module.finBasis (ZMod 2) (blockComplement S)).reindex (finCongr hspec.2.2)
  let bH : Module.Basis (Fin k) (ZMod 2) (stdSideSpace k) :=
    Module.Basis.span (linearIndependent_stdSideVec k)
  let fL : blockComplement S →ₗ[ZMod 2] ZMod 2 :=
    bL.constr (ZMod 2) ((bitsToColor ℓ).symm c)
  let fH : stdSideSpace k →ₗ[ZMod 2] ZMod 2 :=
    bH.constr (ZMod 2) fun i => if rhs i then 1 else 0
  let eSum : (blockComplement S × stdSideSpace k) ≃ₗ[ZMod 2] S.1 :=
    LinearEquiv.ofBijective
      ({ toFun := fun (p : blockComplement S × stdSideSpace k) =>
          ⟨p.1.1 + p.2.1, hspec.2.1 ▸ Submodule.add_mem_sup p.1.2 p.2.2⟩
         map_add' := fun _ _ => Subtype.ext (add_add_add_comm _ _ _ _)
         map_smul' := fun _ _ => Subtype.ext (smul_add _ _ _).symm } :
        (blockComplement S × stdSideSpace k) →ₗ[ZMod 2] S.1)
      ⟨fun ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ h => by
        have heq : a₁ + b₁ = a₂ + b₂ := congrArg Subtype.val h
        have hsub : a₁ - a₂ = b₂ - b₁ := by
          have := congrArg (· - a₂ - b₁) heq
          simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
        have h0 : a₁ - a₂ = 0 := Submodule.disjoint_def.1 hspec.1 _
          ((blockComplement S).sub_mem ha₁ ha₂) (hsub ▸ (stdSideSpace k).sub_mem hb₂ hb₁)
        have ha : a₁ = a₂ := sub_eq_zero.1 h0
        exact Prod.ext (Subtype.ext ha)
          (Subtype.ext (by rw [ha] at heq; exact add_left_cancel heq)),
       fun ⟨z, hz⟩ => by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hspec.2.1.symm ▸ hz)
        exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩⟩
  (fL.coprod fH).comp eSum.symm.toLinearMap

/-- `colorToLocalLin` is a bijection between `Fin (2 ^ ℓ)` and linear functionals on `S` respecting
`stdSideCondition k rhs`! -/
theorem colorToLocalLin_bijective {k ℓ : ℕ} (rhs : Fin k → Bool) (S : BlockVertex k ℓ) :
    (∀ c : Fin (2 ^ ℓ), ∀ (i : Fin k) (hi : stdSideVec k i ∈ S.1),
      colorToLocalLin rhs S c ⟨stdSideVec k i, hi⟩ = if rhs i then 1 else 0) ∧
    (∀ ψ : S.1 →ₗ[ZMod 2] ZMod 2,
      (∀ (i : Fin k) (hi : stdSideVec k i ∈ S.1), ψ ⟨stdSideVec k i, hi⟩ = if rhs i then 1 else 0) →
      ∃! c : Fin (2 ^ ℓ), colorToLocalLin rhs S c = ψ) := by
  have hspec := blockComplement_spec S
  let bL : Module.Basis (Fin ℓ) (ZMod 2) (blockComplement S) :=
    (Module.finBasis (ZMod 2) (blockComplement S)).reindex (finCongr hspec.2.2)
  let bH : Module.Basis (Fin k) (ZMod 2) (stdSideSpace k) :=
    Module.Basis.span (linearIndependent_stdSideVec k)
  have hL_le : blockComplement S ≤ S.1 := hspec.2.1 ▸ le_sup_left
  have hH_le : stdSideSpace k ≤ S.1 := S.2.1
  have hvalL (c : Fin (2 ^ ℓ)) (j : Fin ℓ) :
      colorToLocalLin rhs S c ⟨(bL j).1, hL_le (bL j).2⟩ = (bitsToColor ℓ).symm c j := by
    simp only [colorToLocalLin, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    have hsymm : ∀ (e : (blockComplement S × stdSideSpace k) ≃ₗ[ZMod 2] S.1),
        e (bL j, 0) = ⟨(bL j).1, hL_le (bL j).2⟩ → e.symm ⟨(bL j).1, hL_le (bL j).2⟩ = (bL j, 0) :=
      fun e he => e.symm_apply_eq.2 he.symm
    rw [hsymm _ (Subtype.ext (add_zero _))]
    simp [bL, Finsupp.single_apply]
  have hvalH (c : Fin (2 ^ ℓ)) (i : Fin k) (hi : stdSideVec k i ∈ S.1) :
      colorToLocalLin rhs S c ⟨stdSideVec k i, hi⟩ = if rhs i then 1 else 0 := by
    simp only [colorToLocalLin, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    have hiH : stdSideVec k i ∈ stdSideSpace k := Submodule.subset_span ⟨i, rfl⟩
    have hbi : bH i = ⟨stdSideVec k i, hiH⟩ :=
      Module.Basis.span_apply (linearIndependent_stdSideVec k) i
    have hsymm : ∀ (e : (blockComplement S × stdSideSpace k) ≃ₗ[ZMod 2] S.1),
        e (0, bH i) = ⟨stdSideVec k i, hi⟩ → e.symm ⟨stdSideVec k i, hi⟩ = (0, bH i) :=
      fun e he => e.symm_apply_eq.2 he.symm
    rw [hsymm _ (Subtype.ext (by
      change (0 : F2Vec (3 * k)) + (bH i).1 = stdSideVec k i
      rw [zero_add, hbi]))]
    simp only [LinearMap.coprod_apply, map_zero, zero_add]
    exact Module.Basis.constr_basis bH (ZMod 2) _ i
  refine ⟨hvalH, fun ψ hψ => ?_⟩
  let c₀ : Fin (2 ^ ℓ) := bitsToColor ℓ fun j => ψ ⟨(bL j).1, hL_le (bL j).2⟩
  have hagree (c : Fin (2 ^ ℓ)) : colorToLocalLin rhs S c = ψ ↔
      ∀ j : Fin ℓ, (bitsToColor ℓ).symm c j = ψ ⟨(bL j).1, hL_le (bL j).2⟩ := by
    constructor
    · intro h j; rw [← hvalL c j, h]
    · intro h
      apply LinearMap.ext; intro ⟨z, hz⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hspec.2.1.symm ▸ hz)
      have hsp : (⟨a + b, hz⟩ : S.1) = ⟨a, hL_le ha⟩ + ⟨b, hH_le hb⟩ := Subtype.ext rfl
      rw [hsp, map_add, map_add]
      congr 1
      · have hL_eq : (colorToLocalLin rhs S c).comp (Submodule.inclusion hL_le) =
            ψ.comp (Submodule.inclusion hL_le) := bL.ext fun j => by
          change colorToLocalLin rhs S c ⟨(bL j).1, hL_le (bL j).2⟩ = ψ ⟨(bL j).1, hL_le (bL j).2⟩
          rw [hvalL c j, h j]
        exact congrArg (fun f : blockComplement S →ₗ[ZMod 2] ZMod 2 => f ⟨a, ha⟩) hL_eq
      · have hH_eq : (colorToLocalLin rhs S c).comp (Submodule.inclusion hH_le) =
            ψ.comp (Submodule.inclusion hH_le) := bH.ext fun i => by
          have hiH : stdSideVec k i ∈ stdSideSpace k := Submodule.subset_span ⟨i, rfl⟩
          have hbi : bH i = ⟨stdSideVec k i, hiH⟩ :=
            Module.Basis.span_apply (linearIndependent_stdSideVec k) i
          change colorToLocalLin rhs S c ⟨(bH i).1, hH_le (bH i).2⟩ = ψ ⟨(bH i).1, hH_le (bH i).2⟩
          simp only [hbi, hvalH c i (hH_le hiH), hψ i (hH_le hiH)]
        exact congrArg (fun f : stdSideSpace k →ₗ[ZMod 2] ZMod 2 => f ⟨b, hb⟩) hH_eq
  refine ⟨c₀, (hagree c₀).2 (fun j => by simp [c₀]), fun c hc => ?_⟩
  apply (bitsToColor ℓ).symm.injective
  funext j
  simpa [c₀] using (hagree c).1 hc j

/-- Transport a local color `c : Fin (2 ^ ℓ)` on `(U, S)` into a linear functional on the ambient
subspace `S.1.map (embedU h3 U) ≤ AmbientSpace F` respecting `U`. -/
@[expose] noncomputable def colorToAmbientLin {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {k ℓ : ℕ} {U : Fin k → Fin F.length} (hU : IsLegitimate F U)
    (S : BlockVertex k ℓ) (c : Fin (2 ^ ℓ)) :
    ↥(S.1.map (embedU h3 U)) →ₗ[ZMod 2] ZMod 2 :=
  let e : S.1 ≃ₗ[ZMod 2] ↥(S.1.map (embedU h3 U)) :=
    LinearEquiv.ofInjective (embedU h3 U |>.comp S.1.subtype)
      ((embedU_injective h3 hU).comp (Submodule.injective_subtype S.1)) |>.trans
      (LinearEquiv.ofEq _ _ (by
        ext y; simp [Submodule.mem_map, LinearMap.mem_range]))
  (colorToLocalLin (fun i => F[(U i).1].rel) S c).comp e.symm.toLinearMap

/-- Evaluation of `colorToAmbientLin` on an embedded local vector `embedU h3 U x`. -/
theorem colorToAmbientLin_embedU_apply {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup) {k ℓ : ℕ}
    {U : Fin k → Fin F.length} (hU : IsLegitimate F U) (S : BlockVertex k ℓ)
    (c : Fin (2 ^ ℓ)) (x : S.1) :
    colorToAmbientLin h3 hU S c ⟨embedU h3 U x.1, ⟨x.1, x.2, rfl⟩⟩ =
      colorToLocalLin (fun i => F[(U i).1].rel) S c x := by
  dsimp only [colorToAmbientLin, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  congr 1
  exact (LinearEquiv.symm_apply_eq _).2 rfl

theorem colorToAmbientLin_bijective {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {k ℓ : ℕ} {U : Fin k → Fin F.length} (hU : IsLegitimate F U) (S : BlockVertex k ℓ) :
    (∀ c : Fin (2 ^ ℓ), RespectsEqTuple h3 U (colorToAmbientLin h3 hU S c)) ∧
    (∀ ψ : ↥(S.1.map (embedU h3 U)) →ₗ[ZMod 2] ZMod 2,
      RespectsEqTuple h3 U ψ → ∃! c : Fin (2 ^ ℓ), colorToAmbientLin h3 hU S c = ψ) := by
  let e : S.1 ≃ₗ[ZMod 2] ↥(S.1.map (embedU h3 U)) :=
    LinearEquiv.ofInjective (embedU h3 U |>.comp S.1.subtype)
      ((embedU_injective h3 hU).comp (Submodule.injective_subtype S.1)) |>.trans
      (LinearEquiv.ofEq _ _ (by ext y; simp [Submodule.mem_map, LinearMap.mem_range]))
  have he_apply (x : S.1) : (e x).1 = embedU h3 U x.1 := rfl
  have hbij := colorToLocalLin_bijective (fun i => F[(U i).1].rel) S
  refine ⟨fun c i hi => ?_, fun ψ hψ => ?_⟩
  · have hiS : stdSideVec k i ∈ S.1 := S.2.1 (Submodule.subset_span ⟨i, rfl⟩)
    have hsymm : e.symm ⟨eqIndicator h3 (U i), hi⟩ = ⟨stdSideVec k i, hiS⟩ :=
      e.symm_apply_eq.2 (Subtype.ext (embedU_stdSideVec h3 hU i).symm)
    change colorToLocalLin (fun i => F[(U i).1].rel) S c (e.symm ⟨eqIndicator h3 (U i), hi⟩) = _
    rw [hsymm]
    exact hbij.1 c i hiS
  · obtain ⟨c, hc, huniq⟩ := hbij.2 (ψ.comp e.toLinearMap) (fun i hiS => by
      have hi : eqIndicator h3 (U i) ∈ S.1.map (embedU h3 U) :=
        ⟨stdSideVec k i, hiS, embedU_stdSideVec h3 hU i⟩
      have he_eq : e ⟨stdSideVec k i, hiS⟩ = ⟨eqIndicator h3 (U i), hi⟩ :=
        Subtype.ext (embedU_stdSideVec h3 hU i)
      change ψ (e ⟨stdSideVec k i, hiS⟩) = _
      rw [he_eq]; exact hψ i hi)
    refine ⟨c, ?_, fun c' hc' => huniq c' (by
      rw [← hc']; apply LinearMap.ext; intro x
      change colorToLocalLin _ S c' x = colorToLocalLin _ S c' (e.symm (e x))
      rw [LinearEquiv.symm_apply_apply])⟩
    apply LinearMap.ext; intro y
    change colorToLocalLin _ S c (e.symm y) = ψ y
    rw [hc, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]

/-- Two colors `(c₁, c₂)` on vertices `(U₁, S₁)` and `(U₂, S₂)` satisfy the constraint (Remark 4.1)
iff there is a common linear functional on `Z = S₁ + S₂ + H_{U₁} + H_{U₂}` respecting `U₁` and `U₂`
whose restrictions to `S₁` and `S₂` match `c₁` and `c₂`! -/
@[expose] def MainConstraintRel {F : CSP Bool ℕ} (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {k ℓ : ℕ} {U₁ U₂ : Fin k → Fin F.length}
    (hU₁ : IsLegitimate F U₁) (hU₂ : IsLegitimate F U₂)
    (S₁ S₂ : BlockVertex k ℓ) (c₁ c₂ : Fin (2 ^ ℓ)) : Prop :=
  let W₁ := S₁.1.map (embedU h3 U₁)
  let W₂ := S₂.1.map (embedU h3 U₂)
  let Z := W₁ ⊔ W₂
  ∃ β : Z →ₗ[ZMod 2] ZMod 2,
    (∀ (x : AmbientSpace F) (hx : x ∈ W₁),
      β ⟨x, Submodule.mem_sup_left hx⟩ = colorToAmbientLin h3 hU₁ S₁ c₁ ⟨x, hx⟩) ∧
    (∀ (x : AmbientSpace F) (hx : x ∈ W₂),
      β ⟨x, Submodule.mem_sup_right hx⟩ = colorToAmbientLin h3 hU₂ S₂ c₂ ⟨x, hx⟩)

/-- **Exact `1`-to-`1` and `2`-to-`2` characterization of `MainConstraintRel`** (Section 4.2,
using Lemmas 4.3 and 4.4!):
- When `dim(W₁ ⊔ H_{U₂}) = dim(W₁ ⊔ W₂)` (eq. (4.1)), `MainConstraintRel` is a `1`-to-`1` relation!
- When `dim(W₁ ⊔ H_{U₂}) + 1 =
  dim(W₁ ⊔ W₂)` (eq. (4.2)), `MainConstraintRel` is a `2`-to-`2` relation! -/
theorem mainConstraintRel_isDToD {F : CSP Bool ℕ} (hreg : IsRegularThreeLin 5 F)
    {k ℓ : ℕ} {U₁ U₂ : Fin k → Fin F.length}
    (hU₁ : IsLegitimate F U₁) (hU₂ : IsLegitimate F U₂)
    (S₁ S₂ : BlockVertex k ℓ) :
    let W₁ := S₁.1.map (embedU hreg.1 U₁)
    let W₂ := S₂.1.map (embedU hreg.1 U₂)
    let A₁ := W₁ ⊔ sideSpaceU hreg.1 U₂
    let Z := W₁ ⊔ W₂
    let rel : Fin (2 ^ ℓ) → Fin (2 ^ ℓ) → Bool :=
      fun c₁ c₂ =>
        @decide (MainConstraintRel hreg.1 hU₁ hU₂ S₁ S₂ c₁ c₂) (Classical.propDecidable _)
    (Module.finrank (ZMod 2) A₁ = Module.finrank (ZMod 2) Z → IsDToDRel 1 rel) ∧
    (Module.finrank (ZMod 2) A₁ + 1 = Module.finrank (ZMod 2) Z → IsDToDRel 2 rel) := by
  classical
  intro W₁ W₂ A₁ Z rel
  let A₂ := W₂ ⊔ sideSpaceU hreg.1 U₁
  have hH1_le : sideSpaceU hreg.1 U₁ ≤ W₁ := by
    rw [← map_stdSideSpace_eq_sideSpaceU hreg.1 hU₁]; exact Submodule.map_mono S₁.2.1
  have hH2_le : sideSpaceU hreg.1 U₂ ≤ W₂ := by
    rw [← map_stdSideSpace_eq_sideSpaceU hreg.1 hU₂]; exact Submodule.map_mono S₂.2.1
  have hA1_le_Z : A₁ ≤ Z := sup_le le_sup_left (hH2_le.trans le_sup_right)
  have hA2_le_Z : A₂ ≤ Z := sup_le le_sup_right (hH1_le.trans le_sup_left)
  have hA1_sup_A2 : A₁ ⊔ A₂ = Z := le_antisymm (sup_le hA1_le_Z hA2_le_Z)
    (sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right))
  have hdim_A12 : Module.finrank (ZMod 2) A₁ = Module.finrank (ZMod 2) A₂ := by
    rw [lemma_4_3_dim_sum hreg hU₁ hU₂ S₁, lemma_4_3_dim_sum hreg hU₂ hU₁ S₂, Finset.inter_comm]
  -- By Lemma 4.4, colors `c₁ : Fin (2^ℓ)` are in bijection with linear functionals on `A₁`
  -- respecting `U₁` and `U₂`, and similarly `c₂` with those on `A₂`!
  let ext₁ (c₁ : Fin (2 ^ ℓ)) : A₁ →ₗ[ZMod 2] ZMod 2 :=
    (lemma_4_4_unique_extension hreg hU₁ hU₂ S₁ (colorToAmbientLin hreg.1 hU₁ S₁ c₁)
      ((colorToAmbientLin_bijective hreg.1 hU₁ S₁).1 c₁)).choose
  let ext₂ (c₂ : Fin (2 ^ ℓ)) : A₂ →ₗ[ZMod 2] ZMod 2 :=
    (lemma_4_4_unique_extension hreg hU₂ hU₁ S₂ (colorToAmbientLin hreg.1 hU₂ S₂ c₂)
      ((colorToAmbientLin_bijective hreg.1 hU₂ S₂).1 c₂)).choose
  have hext₁_spec (c₁ : Fin (2 ^ ℓ)) :=
    (lemma_4_4_unique_extension hreg hU₁ hU₂ S₁ (colorToAmbientLin hreg.1 hU₁ S₁ c₁)
      ((colorToAmbientLin_bijective hreg.1 hU₁ S₁).1 c₁)).choose_spec
  have hext₂_spec (c₂ : Fin (2 ^ ℓ)) :=
    (lemma_4_4_unique_extension hreg hU₂ hU₁ S₂ (colorToAmbientLin hreg.1 hU₂ S₂ c₂)
      ((colorToAmbientLin_bijective hreg.1 hU₂ S₂).1 c₂)).choose_spec
  -- Key equivalence: `MainConstraintRel c₁ c₂ ↔ ext₁ c₁` and `ext₂ c₂` agree on `A₁ ⊓ A₂`!
  have hrel_iff (c₁ c₂ : Fin (2 ^ ℓ)) :
      MainConstraintRel hreg.1 hU₁ hU₂ S₁ S₂ c₁ c₂ ↔
        ∀ (x : AmbientSpace F) (hx1 : x ∈ A₁) (hx2 : x ∈ A₂),
          ext₁ c₁ ⟨x, hx1⟩ = ext₂ c₂ ⟨x, hx2⟩ := by
    constructor
    · rintro ⟨β, hβ1, hβ2⟩ x hx1 hx2
      have hres1 : β.comp (Submodule.inclusion hA1_le_Z) = ext₁ c₁ :=
        (hext₁_spec c₁).2 _ ⟨fun y hy => hβ1 y hy, fun i hi => by
          have hi2 : eqIndicator hreg.1 (U₂ i) ∈ W₂ := hH2_le (Submodule.subset_span ⟨i, rfl⟩)
          exact (hβ2 _ hi2).trans ((colorToAmbientLin_bijective hreg.1 hU₂ S₂).1 c₂ i hi2)⟩
      have hres2 : β.comp (Submodule.inclusion hA2_le_Z) = ext₂ c₂ :=
        (hext₂_spec c₂).2 _ ⟨fun y hy => hβ2 y hy, fun i hi => by
          have hi1 : eqIndicator hreg.1 (U₁ i) ∈ W₁ := hH1_le (Submodule.subset_span ⟨i, rfl⟩)
          exact (hβ1 _ hi1).trans ((colorToAmbientLin_bijective hreg.1 hU₁ S₁).1 c₁ i hi1)⟩
      rw [← hres1, ← hres2]; rfl
    · intro hagree
      -- Glue `ext₁ c₁` on `A₁` and `ext₂ c₂` on `A₂` to a linear functional on `A₁ ⊔ A₂ = Z`!
      -- Quotient `(A₁ × A₂)` by `{(x, -x) | x ∈ A₁ ⊓ A₂}` (or use `Submodule.liftQ` on the sum
      -- map)!
      let sumMap : (A₁ × A₂) →ₗ[ZMod 2] Z :=
        { toFun := fun p => ⟨p.1.1 + p.2.1, hA1_sup_A2 ▸ Submodule.add_mem_sup p.1.2 p.2.2⟩
          map_add' := fun _ _ => Subtype.ext (add_add_add_comm _ _ _ _)
          map_smul' := fun _ _ => Subtype.ext (smul_add _ _ _).symm }
      have hsurj : Function.Surjective sumMap := fun ⟨z, hz⟩ => by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hA1_sup_A2.symm ▸ hz)
        exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
      have hker : LinearMap.ker sumMap ≤ LinearMap.ker ((ext₁ c₁).coprod (ext₂ c₂)) := by
        intro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ hker_p
        have hab : a + b = 0 := congrArg Subtype.val hker_p
        have ha_eq : a = -b := eq_neg_of_add_eq_zero_left hab
        have ha2 : a ∈ A₂ := ha_eq ▸ A₂.neg_mem hb
        have hba : b = -a := eq_neg_of_add_eq_zero_right hab
        simp only [LinearMap.mem_ker, LinearMap.coprod_apply]
        have hneg : ext₂ c₂ ⟨b, hb⟩ = -ext₂ c₂ ⟨a, ha2⟩ := by
          have : (⟨b, hb⟩ : A₂) = -⟨a, ha2⟩ := Subtype.ext hba
          rw [this, map_neg]
        rw [hneg, ← hagree a ha ha2, add_neg_cancel]
      -- Construct `β : Z →ₗ[ZMod 2] ZMod 2` via `LinearMap.quotKerEquivOfSurjective`!
      let eQ := LinearMap.quotKerEquivOfSurjective sumMap hsurj
      let liftF : (A₁ × A₂) ⧸ LinearMap.ker sumMap →ₗ[ZMod 2] ZMod 2 :=
        Submodule.liftQ _ ((ext₁ c₁).coprod (ext₂ c₂)) hker
      let β : Z →ₗ[ZMod 2] ZMod 2 := liftF.comp eQ.symm.toLinearMap
      have hβ_sum (a : A₁) (b : A₂) : β (sumMap (a, b)) = ext₁ c₁ a + ext₂ c₂ b := by
        have : eQ.symm (sumMap (a, b)) = Submodule.Quotient.mk (a, b) :=
          eQ.symm_apply_eq.2 rfl
        change liftF (eQ.symm (sumMap (a, b))) = _
        rw [this]; rfl
      refine ⟨β, fun x hx => ?_, fun x hx => ?_⟩
      · have h1 := hβ_sum ⟨x, Submodule.mem_sup_left hx⟩ 0
        have hs : sumMap (⟨x, Submodule.mem_sup_left hx⟩, 0) = ⟨x, Submodule.mem_sup_left hx⟩ :=
          Subtype.ext (add_zero x)
        rw [hs, map_zero, add_zero] at h1
        exact h1.trans ((hext₁_spec c₁).1.1 x hx)
      · have h2 := hβ_sum 0 ⟨x, Submodule.mem_sup_left hx⟩
        have hs : sumMap (0, ⟨x, Submodule.mem_sup_left hx⟩) = ⟨x, Submodule.mem_sup_right hx⟩ :=
          Subtype.ext (zero_add x)
        rw [hs, map_zero, zero_add] at h2
        exact h2.trans ((hext₂_spec c₂).1.1 x hx)
  -- Helper: `ext₁` is a bijection onto `{f : A₁ →ₗ ZMod 2 // Respects U₁ ∧ Respects U₂}`!
  have hext₁_bij : Function.Injective ext₁ ∧
      ∀ f : A₁ →ₗ[ZMod 2] ZMod 2, RespectsEqTuple hreg.1 U₁ f → RespectsEqTuple hreg.1 U₂ f →
        ∃ c₁, ext₁ c₁ = f := by
    refine ⟨fun c₁ c₁' h => ?_, fun f hf1 hf2 => ?_⟩
    · have hres : colorToAmbientLin hreg.1 hU₁ S₁ c₁ = colorToAmbientLin hreg.1 hU₁ S₁ c₁' := by
        apply LinearMap.ext; intro ⟨x, hx⟩
        rw [← (hext₁_spec c₁).1.1 x hx, ← (hext₁_spec c₁').1.1 x hx]
        change ext₁ c₁ ⟨x, Submodule.mem_sup_left hx⟩ = ext₁ c₁' ⟨x, Submodule.mem_sup_left hx⟩
        rw [h]
      obtain ⟨c₀, _, huniq⟩ := (colorToAmbientLin_bijective hreg.1 hU₁ S₁).2 _
        ((colorToAmbientLin_bijective hreg.1 hU₁ S₁).1 c₁)
      exact (huniq c₁ rfl).trans (huniq c₁' hres.symm).symm
    · let ψ : W₁ →ₗ[ZMod 2] ZMod 2 := f.comp (Submodule.inclusion le_sup_left)
      obtain ⟨c₁, hc₁, _⟩ := (colorToAmbientLin_bijective hreg.1 hU₁ S₁).2 ψ (fun i hi => hf1 i _)
      refine ⟨c₁, ((hext₁_spec c₁).2 f ⟨fun x hx => ?_, hf2⟩).symm⟩
      rw [hc₁]; rfl
  have hext₂_bij : Function.Injective ext₂ ∧
      ∀ f : A₂ →ₗ[ZMod 2] ZMod 2, RespectsEqTuple hreg.1 U₂ f → RespectsEqTuple hreg.1 U₁ f →
        ∃ c₂, ext₂ c₂ = f := by
    refine ⟨fun c₂ c₂' h => ?_, fun f hf2 hf1 => ?_⟩
    · have hres : colorToAmbientLin hreg.1 hU₂ S₂ c₂ = colorToAmbientLin hreg.1 hU₂ S₂ c₂' := by
        apply LinearMap.ext; intro ⟨x, hx⟩
        rw [← (hext₂_spec c₂).1.1 x hx, ← (hext₂_spec c₂').1.1 x hx]
        change ext₂ c₂ ⟨x, Submodule.mem_sup_left hx⟩ = ext₂ c₂' ⟨x, Submodule.mem_sup_left hx⟩
        rw [h]
      obtain ⟨c₀, _, huniq⟩ := (colorToAmbientLin_bijective hreg.1 hU₂ S₂).2 _
        ((colorToAmbientLin_bijective hreg.1 hU₂ S₂).1 c₂)
      exact (huniq c₂ rfl).trans (huniq c₂' hres.symm).symm
    · let ψ : W₂ →ₗ[ZMod 2] ZMod 2 := f.comp (Submodule.inclusion le_sup_left)
      obtain ⟨c₂, hc₂, _⟩ := (colorToAmbientLin_bijective hreg.1 hU₂ S₂).2 ψ (fun i hi => hf2 i _)
      refine ⟨c₂, ((hext₂_spec c₂).2 f ⟨fun x hx => ?_, hf1⟩).symm⟩
      rw [hc₂]; rfl
  -- Now prove both parts (`1`-to-`1` and `2`-to-`2`) via the restriction map to `A₁ ⊓ A₂`!
  let I : Submodule (ZMod 2) (AmbientSpace F) := A₁ ⊓ A₂
  let R := {f : I →ₗ[ZMod 2] ZMod 2 // RespectsEqTuple hreg.1 U₁ f ∧ RespectsEqTuple hreg.1 U₂ f}
  have : Finite (I →ₗ[ZMod 2] ZMod 2) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ : Fintype (I →ₗ[ZMod 2] ZMod 2) := Fintype.ofFinite _
  let _ : Fintype R := Fintype.ofFinite _
  have hH_le_I : sideSpaceU hreg.1 U₁ ⊔ sideSpaceU hreg.1 U₂ ≤ I :=
    le_inf (sup_le (hH1_le.trans le_sup_left) le_sup_right)
      (sup_le le_sup_right (hH2_le.trans le_sup_left))
  let π₁ (c₁ : Fin (2 ^ ℓ)) : R :=
    ⟨(ext₁ c₁).comp (Submodule.inclusion inf_le_left),
      fun i hi => by
        have hiW : eqIndicator hreg.1 (U₁ i) ∈ W₁ := hH1_le (Submodule.subset_span ⟨i, rfl⟩)
        exact ((hext₁_spec c₁).1.1 _ hiW).trans
          ((colorToAmbientLin_bijective hreg.1 hU₁ S₁).1 c₁ i hiW),
      fun i hi => (hext₁_spec c₁).1.2 i ((inf_le_left : I ≤ A₁) hi)⟩
  let π₂ (c₂ : Fin (2 ^ ℓ)) : R :=
    ⟨(ext₂ c₂).comp (Submodule.inclusion inf_le_right),
      fun i hi => (hext₂_spec c₂).1.2 i ((inf_le_right : I ≤ A₂) hi),
      fun i hi => by
        have hiW : eqIndicator hreg.1 (U₂ i) ∈ W₂ := hH2_le (Submodule.subset_span ⟨i, rfl⟩)
        exact ((hext₂_spec c₂).1.1 _ hiW).trans
          ((colorToAmbientLin_bijective hreg.1 hU₂ S₂).1 c₂ i hiW)⟩
  have hrel_pi (c₁ c₂ : Fin (2 ^ ℓ)) : rel c₁ c₂ = true ↔ π₁ c₁ = π₂ c₂ := by
    rw [show rel c₁ c₂ = decide (MainConstraintRel hreg.1 hU₁ hU₂ S₁ S₂ c₁ c₂) from rfl,
      decide_eq_true_eq, hrel_iff]
    constructor
    · intro h
      apply Subtype.ext; apply LinearMap.ext; intro ⟨x, hx1, hx2⟩
      exact h x hx1 hx2
    · intro h x hx1 hx2
      exact congrArg (fun r : R => r.1 ⟨x, hx1, hx2⟩) h
  -- For any `f ∈ R`, the fiber `{c₁ | π₁ c₁ = f}` has exact cardinality `2 ^ (dim A₁ - dim I)`!
  have hfiber (d : ℕ) (hdimI : Module.finrank (ZMod 2) A₁ = Module.finrank (ZMod 2) I + d) :
      (∀ f : R, (Finset.univ.filter fun c₁ => π₁ c₁ = f).card = 2 ^ d) ∧
      (∀ f : R, (Finset.univ.filter fun c₂ => π₂ c₂ = f).card = 2 ^ d) := by
    -- Helper for any subspace `A` containing `I` with `dim A = dim I + d`:
    have hgen (A' : Submodule (ZMod 2) (AmbientSpace F)) (hIA : I ≤ A')
        (hdimA : Module.finrank (ZMod 2) A' = Module.finrank (ZMod 2) I + d)
        (extA : Fin (2 ^ ℓ) → A' →ₗ[ZMod 2] ZMod 2)
        (hextA_inj : Function.Injective extA)
        (hextA_resp : ∀ c, RespectsEqTuple hreg.1 U₁ (extA c) ∧ RespectsEqTuple hreg.1 U₂ (extA c))
        (hextA_surj : ∀ g : A' →ₗ[ZMod 2] ZMod 2,
          RespectsEqTuple hreg.1 U₁ g → RespectsEqTuple hreg.1 U₂ g → ∃ c, extA c = g)
        (πA : Fin (2 ^ ℓ) → R)
        (hπA : ∀ c, (πA c).1 = (extA c).comp (Submodule.inclusion hIA))
        (f : R) :
        (Finset.univ.filter fun c => πA c = f).card = 2 ^ d := by
      -- Pick a complement `C` of `I.comap A'.subtype` inside `A'`, of dimension `d`!
      set K := (Submodule.exists_isCompl (I.comap A'.subtype)).choose
      have hcompl : IsCompl (I.comap A'.subtype) K := (Submodule.exists_isCompl _).choose_spec
      have hKdim : Module.finrank (ZMod 2) K = d := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq (I.comap A'.subtype) K
        rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero,
          ← finrank_map_of_injective (Submodule.injective_subtype A'),
          map_comap_subtype_eq_self hIA] at h1
        omega
      let eSum : (I × K) ≃ₗ[ZMod 2] A' :=
        LinearEquiv.ofBijective
          ({ toFun := fun (p : I × K) => ⟨p.1.1 + p.2.1.1, A'.add_mem (hIA p.1.2) p.2.1.2⟩
             map_add' := fun _ _ => Subtype.ext (add_add_add_comm _ _ _ _)
             map_smul' := fun _ _ => Subtype.ext (smul_add _ _ _).symm } :
            (I × K) →ₗ[ZMod 2] A')
          ⟨fun ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ h => by
            have heq : a₁ + b₁.1 = a₂ + b₂.1 := congrArg Subtype.val h
            have hsub : (⟨a₁ - a₂, A'.sub_mem (hIA ha₁) (hIA ha₂)⟩ : A') = b₂ - b₁ :=
              Subtype.ext (by
                have := congrArg (· - a₂ - b₁.1) heq
                simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this)
            have h0 : (⟨a₁ - a₂, A'.sub_mem (hIA ha₁) (hIA ha₂)⟩ : A') = 0 :=
              Submodule.disjoint_def.1 hcompl.disjoint _ (I.sub_mem ha₁ ha₂)
                (hsub ▸ K.sub_mem hb₂ hb₁)
            have ha : a₁ = a₂ := sub_eq_zero.1 (congrArg Subtype.val h0)
            exact Prod.ext (Subtype.ext ha)
              (Subtype.ext (Subtype.ext (by rw [ha] at heq; exact add_left_cancel heq))),
           fun x => by
            obtain ⟨y, hy, z, hz, hsum⟩ :=
              Submodule.mem_sup.1 (hcompl.sup_eq_top ▸ Submodule.mem_top (x := x))
            exact ⟨(⟨y.1, hy⟩, ⟨z, hz⟩), Subtype.ext (congrArg Subtype.val hsum)⟩⟩
      -- Bijection between `{c | πA c = f}` and `K →ₗ[ZMod 2] ZMod 2` (which has cardinality `2 ^
      -- d`)!
      have : Finite (K →ₗ[ZMod 2] ZMod 2) :=
        Finite.of_injective DFunLike.coe DFunLike.coe_injective
      let _ : Fintype (K →ₗ[ZMod 2] ZMod 2) := Fintype.ofFinite _
      have hcardK : Fintype.card (K →ₗ[ZMod 2] ZMod 2) = 2 ^ d := by
        let bK : Module.Basis (Fin d) (ZMod 2) K :=
          (Module.finBasis (ZMod 2) K).reindex (finCongr hKdim)
        let eK : (K →ₗ[ZMod 2] ZMod 2) ≃ (Fin d → ZMod 2) :=
          { toFun := fun φ j => φ (bK j)
            invFun := fun v => bK.constr (ZMod 2) v
            left_inv := fun φ => bK.ext fun j => by simp
            right_inv := fun v => funext fun j => by simp }
        rw [Fintype.card_congr eK, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      rw [← hcardK]
      refine Finset.card_bij (fun c _ => (extA c).comp K.subtype)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro c₁ hc₁ c₂ hc₂ heq
        apply hextA_inj; apply LinearMap.ext; intro x
        obtain ⟨⟨a, b⟩, rfl⟩ := eSum.surjective x
        have hsp : eSum (a, b) = ⟨a.1, hIA a.2⟩ + b.1 := Subtype.ext rfl
        rw [hsp, map_add, map_add]
        have h1 : extA c₁ ⟨a.1, hIA a.2⟩ = extA c₂ ⟨a.1, hIA a.2⟩ := by
          have hc1' : (πA c₁).1 a = f.1 a :=
            congrArg (fun r : R => r.1 a) (Finset.mem_filter.1 hc₁).2
          have hc2' : (πA c₂).1 a = f.1 a :=
            congrArg (fun r : R => r.1 a) (Finset.mem_filter.1 hc₂).2
          rw [hπA c₁] at hc1'; rw [hπA c₂] at hc2'; exact hc1'.trans hc2'.symm
        have h2 : extA c₁ b.1 = extA c₂ b.1 := congrArg (fun g : K →ₗ[ZMod 2] ZMod 2 => g b) heq
        rw [h1, h2]
      · intro φ _
        let g : A' →ₗ[ZMod 2] ZMod 2 := (f.1.coprod φ).comp eSum.symm.toLinearMap
        have hgI (a : I) : g ⟨a.1, hIA a.2⟩ = f.1 a := by
          have he : eSum (a, 0) = ⟨a.1, hIA a.2⟩ := Subtype.ext (add_zero _)
          have hsymm : eSum.symm ⟨a.1, hIA a.2⟩ = (a, 0) := eSum.symm_apply_eq.2 he.symm
          change (f.1.coprod φ) (eSum.symm ⟨a.1, hIA a.2⟩) = f.1 a
          rw [hsymm]; simp
        have hgK (b : K) : g b.1 = φ b := by
          have he : eSum (0, b) = b.1 := Subtype.ext (zero_add _)
          have hsymm : eSum.symm b.1 = (0, b) := eSum.symm_apply_eq.2 he.symm
          change (f.1.coprod φ) (eSum.symm b.1) = φ b
          rw [hsymm]; simp
        have hg1 : RespectsEqTuple hreg.1 U₁ g := fun i hi => by
          have hiI : eqIndicator hreg.1 (U₁ i) ∈ I :=
            hH_le_I (Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩))
          exact (hgI ⟨_, hiI⟩).trans (f.2.1 i hiI)
        have hg2 : RespectsEqTuple hreg.1 U₂ g := fun i hi => by
          have hiI : eqIndicator hreg.1 (U₂ i) ∈ I :=
            hH_le_I (Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩))
          exact (hgI ⟨_, hiI⟩).trans (f.2.2 i hiI)
        obtain ⟨c, hc⟩ := hextA_surj g hg1 hg2
        refine ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, Subtype.ext (LinearMap.ext fun a => ?_)⟩,
          LinearMap.ext fun b => by change extA c b.1 = φ b; rw [hc, hgK b]⟩
        rw [hπA c]; change extA c ⟨a.1, hIA a.2⟩ = f.1 a; rw [hc, hgI a]
    refine ⟨hgen A₁ inf_le_left hdimI ext₁ hext₁_bij.1 (fun c => ⟨fun i hi => by
        have hiW : eqIndicator hreg.1 (U₁ i) ∈ W₁ := hH1_le (Submodule.subset_span ⟨i, rfl⟩)
        exact ((hext₁_spec c).1.1 _ hiW).trans
          ((colorToAmbientLin_bijective hreg.1 hU₁ S₁).1 c i hiW),
      (hext₁_spec c).1.2⟩) hext₁_bij.2 π₁ (fun _ => rfl),
      hgen A₂ inf_le_right (hdim_A12 ▸ hdimI) ext₂ hext₂_bij.1 (fun c => ⟨(hext₂_spec c).1.2,
        fun i hi => by
          have hiW : eqIndicator hreg.1 (U₂ i) ∈ W₂ := hH2_le (Submodule.subset_span ⟨i, rfl⟩)
          exact ((hext₂_spec c).1.1 _ hiW).trans
            ((colorToAmbientLin_bijective hreg.1 hU₂ S₂).1 c i hiW)⟩)
      (fun g h1 h2 => hext₂_bij.2 g h2 h1) π₂ (fun _ => rfl)⟩
  -- Deduce `IsDToDRel 1` and `IsDToDRel 2` using `Fintype.equivFin R`!
  have hmk_d (d : ℕ) (hd : 0 < d) (hpow : d = 2 ^ (d - 1))
      (hdimI : Module.finrank (ZMod 2) A₁ = Module.finrank (ZMod 2) I + (d - 1)) :
      IsDToDRel d rel := by
    let eR := Fintype.equivFin R
    obtain ⟨hf1, hf2⟩ := hfiber (d - 1) hdimI
    refine ⟨hd, Fintype.card R, fun c => eR (π₁ c), fun c => eR (π₂ c), ?_, ?_, ?_⟩
    · intro r
      have heq : (Finset.univ.filter fun c => eR (π₁ c) = r) =
          Finset.univ.filter fun c => π₁ c = eR.symm r := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.eq_symm_apply]
      rw [heq, hf1, ← hpow]
    · intro r
      have heq : (Finset.univ.filter fun c => eR (π₂ c) = r) =
          Finset.univ.filter fun c => π₂ c = eR.symm r := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.eq_symm_apply]
      rw [heq, hf2, ← hpow]
    · intro c₁ c₂; rw [hrel_pi, eR.injective.eq_iff]
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq A₁ A₂
  rw [hA1_sup_A2, ← hdim_A12] at hmod
  change Module.finrank (ZMod 2) Z + Module.finrank (ZMod 2) I = _ at hmod
  exact ⟨fun h1 => hmk_d 1 (by norm_num) (by norm_num) (by omega),
    fun h2 => hmk_d 2 (by norm_num) (by norm_num) (by omega)⟩

/-! ### Section 7: Lemmas 7.1 and 7.2 (Transitivity of `G_{2:2}`) -/

/-- **Lemma 7.1**: Transitivity of edge existence and edge type (`1`-to-`1` or `2`-to-`2`). -/
theorem lemma_7_1_transitivity_type {F : CSP Bool ℕ} (hreg : IsRegularThreeLin 5 F)
    {k ℓ : ℕ} {U₁ U₂ U₃ : Fin k → Fin F.length}
    (hU₁ : IsLegitimate F U₁) (hU₂ : IsLegitimate F U₂) (hU₃ : IsLegitimate F U₃)
    (S₁ S₂ S₃ : BlockVertex k ℓ)
    (h12 : Module.finrank (ZMod 2) ↥(S₁.1.map (embedU hreg.1 U₁) ⊔ sideSpaceU hreg.1 U₂) =
      Module.finrank (ZMod 2) ↥(S₁.1.map (embedU hreg.1 U₁) ⊔ S₂.1.map (embedU hreg.1 U₂))) :
    let W₁ := S₁.1.map (embedU hreg.1 U₁)
    let W₂ := S₂.1.map (embedU hreg.1 U₂)
    let W₃ := S₃.1.map (embedU hreg.1 U₃)
    (Module.finrank (ZMod 2) ↥(W₂ ⊔ sideSpaceU hreg.1 U₃) =
        Module.finrank (ZMod 2) ↥(W₂ ⊔ W₃) →
      Module.finrank (ZMod 2) ↥(W₁ ⊔ sideSpaceU hreg.1 U₃) =
        Module.finrank (ZMod 2) ↥(W₁ ⊔ W₃)) ∧
    (Module.finrank (ZMod 2) ↥(W₂ ⊔ sideSpaceU hreg.1 U₃) + 1 =
        Module.finrank (ZMod 2) ↥(W₂ ⊔ W₃) →
      Module.finrank (ZMod 2) ↥(W₁ ⊔ sideSpaceU hreg.1 U₃) + 1 =
        Module.finrank (ZMod 2) ↥(W₁ ⊔ W₃)) := by
  intro W₁ W₂ W₃
  have hH1 : sideSpaceU hreg.1 U₁ ≤ W₁ := by
    rw [← map_stdSideSpace_eq_sideSpaceU hreg.1 hU₁]; exact Submodule.map_mono S₁.2.1
  have hH2 : sideSpaceU hreg.1 U₂ ≤ W₂ := by
    rw [← map_stdSideSpace_eq_sideSpaceU hreg.1 hU₂]; exact Submodule.map_mono S₂.2.1
  have hH3 : sideSpaceU hreg.1 U₃ ≤ W₃ := by
    rw [← map_stdSideSpace_eq_sideSpaceU hreg.1 hU₃]; exact Submodule.map_mono S₃.2.1
  have hW1c : W₁ ≤ coordSpaceU hreg.1 U₁ := by rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
  have hW2c : W₂ ≤ coordSpaceU hreg.1 U₂ := by rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
  have hW3c : W₃ ≤ coordSpaceU hreg.1 U₃ := by rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
  -- Equation (7.1): `W₁ ⊔ H_{U₂} = W₂ ⊔ H_{U₁}` (both equal `W₁ ⊔ W₂`!).
  have h71 : W₁ ⊔ sideSpaceU hreg.1 U₂ = W₂ ⊔ sideSpaceU hreg.1 U₁ := by
    have hdim_eq : Module.finrank (ZMod 2) ↥(W₁ ⊔ sideSpaceU hreg.1 U₂) =
        Module.finrank (ZMod 2) ↥(W₂ ⊔ sideSpaceU hreg.1 U₁) := by
      rw [lemma_4_3_dim_sum hreg hU₁ hU₂ S₁, lemma_4_3_dim_sum hreg hU₂ hU₁ S₂, Finset.inter_comm]
    have h1 : W₁ ⊔ sideSpaceU hreg.1 U₂ = W₁ ⊔ W₂ :=
      Submodule.eq_of_le_of_finrank_eq (sup_le le_sup_left (hH2.trans le_sup_right)) h12
    have h2 : W₂ ⊔ sideSpaceU hreg.1 U₁ = W₁ ⊔ W₂ :=
      Submodule.eq_of_le_of_finrank_eq (sup_le le_sup_right (hH1.trans le_sup_left))
        (hdim_eq.symm.trans h12)
    exact h1.trans h2.symm
  -- Helper: adding `H_{U₁}` to any `T` with `H_{U₂} ⊔ H_{U₃} ≤ T ≤ 𝔽₂^{U₂} ⊔ 𝔽₂^{U₃}` increases
  -- `finrank` by `dim B'`, and adding `H_{U₂}` to any `T` with `H_{U₁} ⊔ H_{U₃} ≤ T ≤ 𝔽₂^{U₁} ⊔
  -- 𝔽₂^{U₃}`
  -- increases `finrank` by `dim B`!
  have hadd_H1 (T : Submodule (ZMod 2) (AmbientSpace F))
      (hlo : sideSpaceU hreg.1 U₂ ⊔ sideSpaceU hreg.1 U₃ ≤ T)
      (hhi : T ≤ coordSpaceU hreg.1 U₂ ⊔ coordSpaceU hreg.1 U₃) :
      Module.finrank (ZMod 2) ↥(T ⊔ sideSpaceU hreg.1 U₁) =
        Module.finrank (ZMod 2) T +
          (Finset.univ.filter fun i => (∀ a : Fin k, U₂ a ≠ U₁ i) ∧
            (∀ b : Fin k, U₃ b ≠ U₁ i)).card := by
    let B : Submodule (ZMod 2) (AmbientSpace F) :=
      Submodule.span (ZMod 2) (((Finset.univ.filter fun i => (∀ a : Fin k, U₂ a ≠ U₁ i) ∧
        (∀ b : Fin k, U₃ b ≠ U₁ i) : Finset (Fin k)) : Set (Fin k)).image
          fun i => eqIndicator hreg.1 (U₁ i))
    obtain ⟨hsup, hA, hdisj, hdimB, _⟩ := privateVar_decomp hreg hU₂ hU₃ hU₁
    have hdisj' : Disjoint T B := (hdisj.mono_right hhi).symm
    have hrew : T ⊔ sideSpaceU hreg.1 U₁ = T ⊔ B := by
      rw [hsup, ← sup_assoc, sup_eq_left.2 (hA.trans hlo)]
    rw [hrew]
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq T B
    rw [disjoint_iff.1 hdisj', finrank_bot, add_zero, hdimB] at hmod
    exact hmod
  have hadd_H2 (T : Submodule (ZMod 2) (AmbientSpace F))
      (hlo : sideSpaceU hreg.1 U₁ ⊔ sideSpaceU hreg.1 U₃ ≤ T)
      (hhi : T ≤ coordSpaceU hreg.1 U₁ ⊔ coordSpaceU hreg.1 U₃) :
      Module.finrank (ZMod 2) ↥(T ⊔ sideSpaceU hreg.1 U₂) =
        Module.finrank (ZMod 2) T +
          (Finset.univ.filter fun i => (∀ a : Fin k, U₁ a ≠ U₂ i) ∧
            (∀ b : Fin k, U₃ b ≠ U₂ i)).card := by
    let B : Submodule (ZMod 2) (AmbientSpace F) :=
      Submodule.span (ZMod 2) (((Finset.univ.filter fun i => (∀ a : Fin k, U₁ a ≠ U₂ i) ∧
        (∀ b : Fin k, U₃ b ≠ U₂ i) : Finset (Fin k)) : Set (Fin k)).image
          fun i => eqIndicator hreg.1 (U₂ i))
    obtain ⟨hsup, hA, hdisj, hdimB, _⟩ := privateVar_decomp hreg hU₁ hU₃ hU₂
    have hdisj' : Disjoint T B := (hdisj.mono_right hhi).symm
    have hrew : T ⊔ sideSpaceU hreg.1 U₂ = T ⊔ B := by
      rw [hsup, ← sup_assoc, sup_eq_left.2 (hA.trans hlo)]
    rw [hrew]
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq T B
    rw [disjoint_iff.1 hdisj', finrank_bot, add_zero, hdimB] at hmod
    exact hmod
  -- Identity: `(W₁ ⊔ H_{U₃}) ⊔ H_{U₂} = (W₂ ⊔ H_{U₃}) ⊔ H_{U₁}` and `(W₁ ⊔ W₃) ⊔ H_{U₂} = (W₂ ⊔ W₃)
  -- ⊔ H_{U₁}`!
  have hsub1 : (W₁ ⊔ sideSpaceU hreg.1 U₃) ⊔ sideSpaceU hreg.1 U₂ =
      (W₂ ⊔ sideSpaceU hreg.1 U₃) ⊔ sideSpaceU hreg.1 U₁ := by
    calc (W₁ ⊔ sideSpaceU hreg.1 U₃) ⊔ sideSpaceU hreg.1 U₂
        = (W₁ ⊔ sideSpaceU hreg.1 U₂) ⊔ sideSpaceU hreg.1 U₃ := by ac_rfl
      _ = (W₂ ⊔ sideSpaceU hreg.1 U₁) ⊔ sideSpaceU hreg.1 U₃ := by rw [h71]
      _ = (W₂ ⊔ sideSpaceU hreg.1 U₃) ⊔ sideSpaceU hreg.1 U₁ := by ac_rfl
  have hsub2 : (W₁ ⊔ W₃) ⊔ sideSpaceU hreg.1 U₂ = (W₂ ⊔ W₃) ⊔ sideSpaceU hreg.1 U₁ := by
    calc (W₁ ⊔ W₃) ⊔ sideSpaceU hreg.1 U₂
        = (W₁ ⊔ sideSpaceU hreg.1 U₂) ⊔ W₃ := by ac_rfl
      _ = (W₂ ⊔ sideSpaceU hreg.1 U₁) ⊔ W₃ := by rw [h71]
      _ = (W₂ ⊔ W₃) ⊔ sideSpaceU hreg.1 U₁ := by ac_rfl
  have hd1 := hadd_H2 (W₁ ⊔ sideSpaceU hreg.1 U₃) (sup_le (hH1.trans le_sup_left) le_sup_right)
    (sup_le (hW1c.trans le_sup_left) ((hH3.trans hW3c).trans le_sup_right))
  have hd2 := hadd_H2 (W₁ ⊔ W₃) (sup_le (hH1.trans le_sup_left) (hH3.trans le_sup_right))
    (sup_le (hW1c.trans le_sup_left) (hW3c.trans le_sup_right))
  have hd3 := hadd_H1 (W₂ ⊔ sideSpaceU hreg.1 U₃) (sup_le (hH2.trans le_sup_left) le_sup_right)
    (sup_le (hW2c.trans le_sup_left) ((hH3.trans hW3c).trans le_sup_right))
  have hd4 := hadd_H1 (W₂ ⊔ W₃) (sup_le (hH2.trans le_sup_left) (hH3.trans le_sup_right))
    (sup_le (hW2c.trans le_sup_left) (hW3c.trans le_sup_right))
  rw [hsub1] at hd1; rw [hsub2] at hd2
  constructor <;> intro h <;> omega

/-- **Lemma 7.2**: Relational composition along a `1`-to-`1` edge `(s₁, s₂)` and `(s₂, s₃)`. -/
theorem lemma_7_2_transitivity_comp {F : CSP Bool ℕ} (hreg : IsRegularThreeLin 5 F)
    {k ℓ : ℕ} {U₁ U₂ U₃ : Fin k → Fin F.length}
    (hU₁ : IsLegitimate F U₁) (hU₂ : IsLegitimate F U₂) (hU₃ : IsLegitimate F U₃)
    (S₁ S₂ S₃ : BlockVertex k ℓ)
    (h12_type : Module.finrank (ZMod 2) ↥(S₁.1.map (embedU hreg.1 U₁) ⊔ sideSpaceU hreg.1 U₂) =
      Module.finrank (ZMod 2) ↥(S₁.1.map (embedU hreg.1 U₁) ⊔ S₂.1.map (embedU hreg.1 U₂)))
    {c₁ c₂ c₃ : Fin (2 ^ ℓ)}
    (hc12 : MainConstraintRel hreg.1 hU₁ hU₂ S₁ S₂ c₁ c₂)
    (hc23 : MainConstraintRel hreg.1 hU₂ hU₃ S₂ S₃ c₂ c₃) :
    MainConstraintRel hreg.1 hU₁ hU₃ S₁ S₃ c₁ c₃ := by
  classical
  set W₁ := S₁.1.map (embedU hreg.1 U₁)
  set W₂ := S₂.1.map (embedU hreg.1 U₂)
  set W₃ := S₃.1.map (embedU hreg.1 U₃)
  have hH1 : sideSpaceU hreg.1 U₁ ≤ W₁ := by
    rw [← map_stdSideSpace_eq_sideSpaceU hreg.1 hU₁]; exact Submodule.map_mono S₁.2.1
  have hH2 : sideSpaceU hreg.1 U₂ ≤ W₂ := by
    rw [← map_stdSideSpace_eq_sideSpaceU hreg.1 hU₂]; exact Submodule.map_mono S₂.2.1
  have hH3 : sideSpaceU hreg.1 U₃ ≤ W₃ := by
    rw [← map_stdSideSpace_eq_sideSpaceU hreg.1 hU₃]; exact Submodule.map_mono S₃.2.1
  have hW1c : W₁ ≤ coordSpaceU hreg.1 U₁ := by rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
  have hW2c : W₂ ≤ coordSpaceU hreg.1 U₂ := by rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
  have hW3c : W₃ ≤ coordSpaceU hreg.1 U₃ := by rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
  obtain ⟨β, hβ2, hβ3⟩ := hc23
  -- Extend `β` on `W₂ ⊔ W₃` to `Z = (W₂ ⊔ W₃) ⊔ H_{U₁}` respecting `U₁` via
  -- `existsUnique_extension_side`!
  obtain ⟨γ, ⟨hγW, hγ1⟩, _⟩ := existsUnique_extension_side hreg hU₂ hU₃ hU₁
    (sup_le (hH2.trans le_sup_left) (hH3.trans le_sup_right))
    (sup_le (hW2c.trans le_sup_left) (hW3c.trans le_sup_right))
    β
    (fun i hi => by
      have hi2 : eqIndicator hreg.1 (U₂ i) ∈ W₂ := hH2 (Submodule.subset_span ⟨i, rfl⟩)
      exact (hβ2 _ hi2).trans ((colorToAmbientLin_bijective hreg.1 hU₂ S₂).1 c₂ i hi2))
    (fun i hi => by
      have hi3 : eqIndicator hreg.1 (U₃ i) ∈ W₃ := hH3 (Submodule.subset_span ⟨i, rfl⟩)
      exact (hβ3 _ hi3).trans ((colorToAmbientLin_bijective hreg.1 hU₃ S₃).1 c₃ i hi3))
  -- Since `(s₁, s₂)` is 1-to-1, `W₁ ≤ W₁ ⊔ H_{U₂} = W₂ ⊔ H_{U₁} ≤ (W₂ ⊔ W₃) ⊔ H_{U₁} = Z`!
  have h71 : W₁ ⊔ sideSpaceU hreg.1 U₂ = W₂ ⊔ sideSpaceU hreg.1 U₁ := by
    have hdim_eq : Module.finrank (ZMod 2) ↥(W₁ ⊔ sideSpaceU hreg.1 U₂) =
        Module.finrank (ZMod 2) ↥(W₂ ⊔ sideSpaceU hreg.1 U₁) := by
      rw [lemma_4_3_dim_sum hreg hU₁ hU₂ S₁, lemma_4_3_dim_sum hreg hU₂ hU₁ S₂, Finset.inter_comm]
    have h1 : W₁ ⊔ sideSpaceU hreg.1 U₂ = W₁ ⊔ W₂ :=
      Submodule.eq_of_le_of_finrank_eq (sup_le le_sup_left (hH2.trans le_sup_right)) h12_type
    have h2 : W₂ ⊔ sideSpaceU hreg.1 U₁ = W₁ ⊔ W₂ :=
      Submodule.eq_of_le_of_finrank_eq (sup_le le_sup_right (hH1.trans le_sup_left))
        (hdim_eq.symm.trans h12_type)
    exact h1.trans h2.symm
  have hW1_le_Z : W₁ ≤ (W₂ ⊔ W₃) ⊔ sideSpaceU hreg.1 U₁ :=
    le_sup_left.trans (h71.trans_le (sup_le (le_sup_left.trans le_sup_left) le_sup_right))
  have hW3_le_Z : W₃ ≤ (W₂ ⊔ W₃) ⊔ sideSpaceU hreg.1 U₁ :=
    le_sup_right.trans le_sup_left
  -- `γ|_{W₁}` respects `U₁`, so `γ|_{W₁} = colorToAmbientLin c₁'` for some `c₁'`, and `(c₁', c₂)`
  -- satisfies the 1-to-1 constraint `(s₁, s₂)`, forcing `c₁' = c₁`!
  obtain ⟨c₁', hc₁', _⟩ := (colorToAmbientLin_bijective hreg.1 hU₁ S₁).2
    (γ.comp (Submodule.inclusion hW1_le_Z)) (fun i hi => hγ1 i (hW1_le_Z hi))
  have hrel' : MainConstraintRel hreg.1 hU₁ hU₂ S₁ S₂ c₁' c₂ := by
    have h12_le : W₁ ⊔ W₂ ≤ (W₂ ⊔ W₃) ⊔ sideSpaceU hreg.1 U₁ :=
      sup_le hW1_le_Z (le_sup_left.trans le_sup_left)
    refine ⟨γ.comp (Submodule.inclusion h12_le), fun x hx => ?_, fun x hx => ?_⟩
    · rw [hc₁']; rfl
    · exact (hγW x (Submodule.mem_sup_left hx)).trans (hβ2 x hx)
  have hc1_eq : c₁' = c₁ := by
    have h1to1 := (mainConstraintRel_isDToD hreg hU₁ hU₂ S₁ S₂).1 h12_type
    obtain ⟨e, he⟩ := isDToDRel_one_iff.1 h1to1
    have h1 : e c₁' = c₂ := (he c₁' c₂).1 (decide_eq_true hrel')
    have h2 : e c₁ = c₂ := (he c₁ c₂).1 (decide_eq_true hc12)
    exact e.injective (h1.trans h2.symm)
  subst hc1_eq
  refine ⟨γ.comp (Submodule.inclusion (sup_le hW1_le_Z hW3_le_Z)), fun x hx => ?_, fun x hx => ?_⟩
  · rw [hc₁']; rfl
  · exact (hγW x (Submodule.mem_sup_right hx)).trans (hβ3 x hx)


end Papers.toc_v021a010
