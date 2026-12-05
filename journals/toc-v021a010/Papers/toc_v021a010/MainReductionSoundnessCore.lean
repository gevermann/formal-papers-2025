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

public import Papers.toc_v021a010.CoveringProperty
public import Papers.toc_v021a010.GrassmannSideCondition
public import Papers.toc_v021a010.MainReductionConstruction

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.toc_v021a010.GrassmannSubspaceExample

/-!
# Section 5 (Part 1): Small-Prover Ambient Table (Claim 5.2) and Blinovsky List-Decoding

This module formalizes Claim 5.2 and the ambient list-decoding infrastructure for Section 5
(Soundness of the main reduction) of Khot–Minzer–Safra (`toc-v021a010`):

1. Given Prover 2's question `y : Fin k → OuterSmallQ F q` in `G_{β, q}^{⊗ k}`, we define the
   revealed ambient variable subspace `smallVarSpace h3 y ≤ AmbientSpace F`, the revealed
   side-condition space `smallSideSpace h3 y`, and the ambient advice vectors `smallAmbAdv h3 y`.
2. We show that for every legitimate `k`-tuple `U` compatible with `y`,
   `smallVarSpace h3 y ⊓ sideSpaceU h3 U = smallSideSpace h3 y`, and `embedU h3 U` maps
   `maskSubspace (maskOfCompat h3 y U)` isomorphically onto `smallVarSpace h3 y`.
3. **Claim 5.2** (`smallProverTable_wellDefined`): For any `(j, δ)`-coloring `(X, A)` of
   `mainReductionGraph k ℓ F`, any two legitimate `U₁, U₂` compatible with `y`, and any
   `ℓ`-subspace `L ≤ smallVarSpace h3 y` disjoint from `smallSideSpace h3 y`, the vertices
   `(U₁, L ⊔ H_{U₁})` and `(U₂, L ⊔ H_{U₂})` are joined by a `1`-to-`1` edge matching restrictions
   to `L`, so Prover 2's table `smallProverF` is well-defined and independent of `U`.
4. Transport of Theorem 2.6 (`card_zoomAgreement_ge_le`) to `smallVarSpace h3 y`
   (`card_smallZoomAgreement_ge_le`).

## Main definitions

* `Papers.«toc-v021a010».smallVarSet`, `Papers.«toc-v021a010».smallVarSpace`,
  `Papers.«toc-v021a010».smallSideSpace`, `Papers.«toc-v021a010».smallAmbAdv`,
  `Papers.«toc-v021a010».CompatibleSmallU`.
* `Papers.«toc-v021a010».smallProverS`, `Papers.«toc-v021a010».smallProverF`,
  `Papers.«toc-v021a010».smallZoomAgreement`.

## Main results

* `Papers.«toc-v021a010».smallVarSpace_inf_sideSpaceU_eq`.
* `Papers.«toc-v021a010».smallProverTable_wellDefined` (**Claim 5.2**).
* `Papers.«toc-v021a010».card_smallZoomAgreement_ge_le`.
-/

public section

namespace Papers.toc_v021a010

open Finset Cslib.Logic.PL Cslib.Complexity Cslib.PCP Cslib.PCP.Encoded
open scoped BigOperators

/-! ### Revealed ambient subspaces and advice vectors from Prover 2's question `y` -/

/-- The finite set of variables revealed by Prover 2's `k`-tuple question `y`. -/
@[expose] def smallVarSet {F : CSP Bool ℕ} (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {k q : ℕ} (y : Fin k → OuterSmallQ F q) : Finset (ThreeLinVar F) :=
  (Finset.univ : Finset (Fin k)).biUnion fun i =>
    match y i with
    | Sum.inl (e, _) => (Finset.univ : Finset (Fin 3)).image (eqVar h3 e)
    | Sum.inr (v, _) => {v}

/-- Ambient vector subspace `𝔽₂^{V_y} ≤ AmbientSpace F` of vectors supported on `smallVarSet`. -/
@[expose] def smallVarSpace {F : CSP Bool ℕ} (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {k q : ℕ} (y : Fin k → OuterSmallQ F q) : Submodule (ZMod 2) (AmbientSpace F) where
  carrier := {x | ∀ v : ThreeLinVar F, v ∉ smallVarSet h3 y → x v = 0}
  add_mem' hx hy v hv := by simp [hx v hv, hy v hv]
  zero_mem' _ _ := rfl
  smul_mem' _ _ hx v hv := by simp [hx v hv]

/-- Ambient side-condition subspace revealed by Prover 2's full-equation (`Sum.inl`) coordinates. -/
def smallSideSpace {F : CSP Bool ℕ} (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {k q : ℕ} (y : Fin k → OuterSmallQ F q) : Submodule (ZMod 2) (AmbientSpace F) :=
  Submodule.span (ZMod 2) {x : AmbientSpace F | ∃ (i : Fin k) (e : Fin F.length) (a : _),
    y i = Sum.inl (e, a) ∧ x = eqIndicator h3 e}

/-- Ambient advice vector `t : Fin q` reconstructed solely from Prover 2's question `y`. -/
@[expose] def smallAmbAdv {F : CSP Bool ℕ} (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {k q : ℕ} (y : Fin k → OuterSmallQ F q) (t : Fin q) : AmbientSpace F :=
  fun v => ∑ i : Fin k,
    match y i with
    | Sum.inl (e, a) => ∑ r : Fin 3, if eqVar h3 e r = v then a t r else 0
    | Sum.inr (w, a) => if w = v then a t else 0

/-- Coordinate formula for `smallAmbAdv`. -/
theorem smallAmbAdv_apply {F : CSP Bool ℕ} (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {k q : ℕ} (y : Fin k → OuterSmallQ F q) (t : Fin q) (v : ThreeLinVar F) :
    smallAmbAdv h3 y t v = ∑ i : Fin k,
      match y i with
      | Sum.inl (e, a) => ∑ r : Fin 3, if eqVar h3 e r = v then a t r else 0
      | Sum.inr (w, a) => if w = v then a t else 0 := rfl

theorem smallAmbAdv_mem_smallVarSpace {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {k q : ℕ} (y : Fin k → OuterSmallQ F q) (t : Fin q) :
    smallAmbAdv h3 y t ∈ smallVarSpace h3 y := by
  intro v hv
  simp only [smallAmbAdv]
  apply Finset.sum_eq_zero; intro i _
  cases hy : y i with
  | inl ea =>
    apply Finset.sum_eq_zero; intro r _
    rw [ite_eq_right]; intro heq
    apply hv; refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ?_⟩
    rw [hy]; exact Finset.mem_image.2 ⟨r, Finset.mem_univ _, heq⟩
  | inr wa =>
    dsimp only
    rw [ite_eq_right]; intro heq
    apply hv; refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ?_⟩
    rw [hy]; exact Finset.mem_singleton.2 heq.symm

/-- Ambient advice subspace `Q_y = Span{smallAmbAdv y t}` inside `smallVarSpace h3 y`. -/
@[expose] def smallAmbQ {F : CSP Bool ℕ} (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {k q : ℕ} (y : Fin k → OuterSmallQ F q) : Submodule (ZMod 2) (smallVarSpace h3 y) :=
  Submodule.span (ZMod 2)
    (Set.range fun t : Fin q => (⟨smallAmbAdv h3 y t, smallAmbAdv_mem_smallVarSpace h3 y t⟩ :
      smallVarSpace h3 y))

/-- Span formula for `smallAmbQ`. -/
theorem smallAmbQ_eq_span {F : CSP Bool ℕ} (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {k q : ℕ} (y : Fin k → OuterSmallQ F q) :
    smallAmbQ h3 y = Submodule.span (ZMod 2)
      (Set.range fun t : Fin q => (⟨smallAmbAdv h3 y t, smallAmbAdv_mem_smallVarSpace h3 y t⟩ :
        smallVarSpace h3 y)) := rfl

/-- Compatibility of a legitimate `k`-tuple `U` with Prover 2's question `y` (each full-equation
coordinate matches `U i`,
  and each single-variable coordinate is one of the 3 variables of `U i`). -/
@[expose] def CompatibleSmallU {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {k q : ℕ} (y : Fin k → OuterSmallQ F q) (U : Fin k → Fin F.length) : Prop :=
  IsLegitimate F U ∧
    ∀ i : Fin k, match y i with
      | Sum.inl (e, _) => U i = e
      | Sum.inr (v, _) => ∃ r : Fin 3, eqVar h3 (U i) r = v

/-- The variable-selection mask `Fin k → Option (Fin 3)` determined by `(y, U)` when `U` is
compatible with `y`. -/
noncomputable def maskOfCompat {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {k q : ℕ} {y : Fin k → OuterSmallQ F q} {U : Fin k → Fin F.length}
    (hC : CompatibleSmallU h3 y U) : Fin k → Option (Fin 3) :=
  fun i => match hy : y i with
    | Sum.inl _ => none
    | Sum.inr _ => some ((by have h := hC.2 i; rw [hy] at h; exact h : ∃ r, _).choose)

/-- When `y i = Sum.inl ea`, `maskOfCompat` evaluates to `none`. -/
theorem maskOfCompat_eq_none {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {k q : ℕ} {y : Fin k → OuterSmallQ F q} {U : Fin k → Fin F.length}
    (hC : CompatibleSmallU h3 y U) {i : Fin k} {ea : _} (hy : y i = Sum.inl ea) :
    maskOfCompat h3 hC i = none := by
  unfold maskOfCompat; split <;> simp_all

/-- When `y i = Sum.inr wa`, `maskOfCompat` evaluates to `some r₀` with
`eqVar h3 (U i) r₀ = wa.1`. -/
theorem maskOfCompat_eq_some {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {k q : ℕ} {y : Fin k → OuterSmallQ F q} {U : Fin k → Fin F.length}
    (hC : CompatibleSmallU h3 y U) {i : Fin k} {wa : _} (hy : y i = Sum.inr wa) :
    ∃ r₀ : Fin 3, maskOfCompat h3 hC i = some r₀ ∧ eqVar h3 (U i) r₀ = wa.1 := by
  unfold maskOfCompat
  split
  · rename_i heq; rw [hy] at heq; cases heq
  · rename_i wa' heq
    have hspec := (by have h := hC.2 i; rw [heq] at h; exact h : ∃ r, _).choose_spec
    have hwa : wa' = wa := Sum.inr.inj (heq.symm.trans hy)
    exact ⟨_, rfl, by simpa [hwa] using hspec⟩

/-- Key structural identity: for ANY legitimate `U` compatible with `y`,
`smallVarSpace h3 y ⊓ sideSpaceU h3 U = smallSideSpace h3 y` (independent of `U`!). -/
theorem smallVarSpace_inf_sideSpaceU_eq {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {k q : ℕ} {y : Fin k → OuterSmallQ F q} {U : Fin k → Fin F.length}
    (hC : CompatibleSmallU h3 y U) :
    smallVarSpace h3 y ⊓ sideSpaceU h3 U = smallSideSpace h3 y := by
  apply le_antisymm
  · intro x hx
    rcases Submodule.mem_inf.1 hx with ⟨hxV, hxH⟩
    rw [sideSpaceU_eq_span, Submodule.mem_span_range_iff_exists_fun] at hxH
    obtain ⟨c, rfl⟩ := hxH
    -- Show `c i = 0` for every coordinate `i` where `y i = Sum.inr (v, a)`.
    have hc_zero : ∀ i : Fin k, (∃ w a, y i = Sum.inr (w, a)) → c i = 0 := by
      intro i ⟨w, a, hyi⟩
      have hexr : ∃ r : Fin 3, eqVar h3 (U i) r = w := by
        have h := hC.2 i; rw [hyi] at h; exact h
      obtain ⟨r₀, hr₀⟩ := hexr
      -- Pick another position `r₁ ≠ r₀` in `Fin 3` (`(r₀.1 + 1) % 3`).
      let r₁ : Fin 3 := ⟨(r₀.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩
      have hr_ne : r₁ ≠ r₀ := by
        intro h; have := congrArg Fin.val h; dsimp only [r₁] at this; omega
      set v₁ : ThreeLinVar F := eqVar h3 (U i) r₁
      have hv₁_ne_w : v₁ ≠ w := by
        intro h; exact hr_ne (eqVar_injective h3 (U i) (h.trans hr₀.symm))
      have hv₁_notin : v₁ ∉ smallVarSet h3 y := by
        intro hm
        obtain ⟨j, _, hjm⟩ := Finset.mem_biUnion.1 hm
        cases hyj : y j with
        | inl ea =>
          rw [hyj] at hjm
          obtain ⟨r, _, hr⟩ := Finset.mem_image.1 hjm
          have hUj : U j = ea.1 := by have h := hC.2 j; rw [hyj] at h; exact h
          rw [← hUj] at hr
          have heq : (j, r) = (i, r₁) := eqVar_tuple_injective h3 hC.1 hr
          have hji : j = i := congrArg Prod.fst heq
          subst hji; rw [hyi] at hyj; cases hyj
        | inr wa =>
          rw [hyj] at hjm
          have hvw : v₁ = wa.1 := Finset.mem_singleton.1 hjm
          have hex2 : ∃ r : Fin 3, eqVar h3 (U j) r = wa.1 := by
            have h := hC.2 j; rw [hyj] at h; exact h
          obtain ⟨r, hr⟩ := hex2
          have heq : (j, r) = (i, r₁) := eqVar_tuple_injective h3 hC.1 (hr.trans hvw.symm)
          have hji : j = i := congrArg Prod.fst heq
          subst hji
          rw [hyi] at hyj
          have hwa : w = wa.1 := congrArg Prod.fst (Sum.inr.inj hyj)
          exact hv₁_ne_w (hvw.trans hwa.symm)
      have h0 : (∑ j : Fin k, c j • eqIndicator h3 (U j)) v₁ = 0 := hxV v₁ hv₁_notin
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eqIndicator_apply] at h0
      rw [Finset.sum_eq_single i] at h0
      · have hv₁_mem : v₁.1 ∈ F[(U i).1].scope := List.getElem_mem _
        simpa [hv₁_mem] using h0
      · intro j _ hji
        have hnot : v₁.1 ∉ F[(U j).1].scope :=
          hC.1.2.1 i j hji.symm v₁.1 (List.getElem_mem _)
        simp [hnot]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    -- Hence `∑ i, c i • eqIndicator (U i)` is a sum solely over `Sum.inl` coordinates!
    refine Submodule.sum_mem _ fun i _ => ?_
    cases hyi : y i with
    | inl ea =>
      have hUi : U i = ea.1 := by have h := hC.2 i; rw [hyi] at h; exact h
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨i, ea.1, ea.2, hyi, by rw [hUi]⟩
    | inr wa =>
      rw [hc_zero i ⟨wa.1, wa.2, hyi⟩, zero_smul]
      exact Submodule.zero_mem _
  · refine le_inf ?_ ?_
    · rw [smallSideSpace, Submodule.span_le]
      rintro _ ⟨i, e, a, hyi, rfl⟩ v hv
      simp only [eqIndicator_apply]
      rw [ite_eq_right]; intro hmem
      apply hv
      refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ?_⟩
      rw [hyi]
      have hlen : F[e.1].scope.length = 3 := (h3 _ (List.getElem_mem _)).1
      obtain ⟨idx, hidx, hvx⟩ := List.mem_iff_getElem.1 hmem
      exact Finset.mem_image.2 ⟨⟨idx, hlen ▸ hidx⟩, Finset.mem_univ _, Subtype.ext hvx⟩
    · rw [smallSideSpace, Submodule.span_le]
      rintro _ ⟨i, e, a, hyi, rfl⟩
      have hUi : U i = e := by have h := hC.2 i; rw [hyi] at h; exact h
      exact Submodule.subset_span ⟨i, by dsimp only; rw [hUi]⟩

/-- For any legitimate `U` compatible with `y`, `embedU h3 U` maps `maskSubspace (maskOfCompat hC)`
isomorphically onto `smallVarSpace h3 y`. -/
theorem map_maskSubspace_eq_smallVarSpace {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {k q : ℕ} {y : Fin k → OuterSmallQ F q} {U : Fin k → Fin F.length}
    (hC : CompatibleSmallU h3 y U) :
    (maskSubspace (maskOfCompat h3 hC)).map (embedU h3 U) = smallVarSpace h3 y := by
  ext z
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩ v hv
    simp only [embedU_apply]
    apply Finset.sum_eq_zero; intro ⟨i, r⟩ _
    by_cases heq : eqVar h3 (U i) r = v
    · rw [ite_eq_left heq]
      apply hx
      simp only [maskKeeps_eq, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
      cases hyi : y i with
      | inl ea =>
        exfalso; apply hv
        refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ?_⟩
        have hUi : U i = ea.1 := by have h := hC.2 i; rw [hyi] at h; exact h
        rw [hyi]; exact Finset.mem_image.2 ⟨r, Finset.mem_univ _, hUi ▸ heq⟩
      | inr wa =>
        obtain ⟨r₀, hmk, hr₀⟩ := maskOfCompat_eq_some h3 hC hyi
        rw [hmk, decide_eq_false_iff_not]
        intro hr_eq
        apply hv
        refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ?_⟩
        rw [hyi, Finset.mem_singleton, ← heq, hr_eq, hr₀]
    · rw [ite_eq_right heq]
  · intro hz
    let x : F2Vec (3 * k) := fun idx =>
      let p := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 3 k) idx)
      z (eqVar h3 (U p.1) p.2)
    refine ⟨x, ?_, ?_⟩
    · intro idx hfalse
      set p := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 3 k) idx)
      apply hz (eqVar h3 (U p.1) p.2)
      intro hm
      obtain ⟨j, _, hjm⟩ := Finset.mem_biUnion.1 hm
      cases hyj : y j with
      | inl ea =>
        rw [hyj] at hjm
        obtain ⟨r, _, hr⟩ := Finset.mem_image.1 hjm
        have hUj : U j = ea.1 := by have h := hC.2 j; rw [hyj] at h; exact h
        have heq : (j, r) = p := eqVar_tuple_injective h3 hC.1 (by simpa [hUj] using hr)
        have hji : j = p.1 := congrArg Prod.fst heq
        subst hji
        have hmk := maskOfCompat_eq_none h3 hC hyj
        change (match maskOfCompat h3 hC p.1 with
          | none => true | some r' => decide (p.2 = r')) = false at hfalse
        rw [hmk] at hfalse; cases hfalse
      | inr wa =>
        rw [hyj] at hjm
        have hvw : eqVar h3 (U p.1) p.2 = wa.1 := Finset.mem_singleton.1 hjm
        have hex : ∃ r, eqVar h3 (U j) r = wa.1 := by have h := hC.2 j; rw [hyj] at h; exact h
        obtain ⟨r, hr⟩ := hex
        have heq : (j, r) = p := eqVar_tuple_injective h3 hC.1 (hr.trans hvw.symm)
        have hji : j = p.1 := congrArg Prod.fst heq
        subst hji
        obtain ⟨r₀, hmk, hr₀⟩ := maskOfCompat_eq_some h3 hC hyj
        have hpr : p.2 = r₀ := eqVar_injective h3 (U p.1) (hvw.trans hr₀.symm)
        change (match maskOfCompat h3 hC p.1 with
          | none => true | some r' => decide (p.2 = r')) = false at hfalse
        simp only [hmk, hpr, decide_true] at hfalse
        cases hfalse
    · funext v
      by_cases hv : v ∈ smallVarSet h3 y
      · obtain ⟨i, _, him⟩ := Finset.mem_biUnion.1 hv
        cases hyi : y i with
        | inl ea =>
          rw [hyi] at him
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 him
          have hUi : U i = ea.1 := by have h := hC.2 i; rw [hyi] at h; exact h
          rw [← hUi, embedU_apply_eqVar h3 hC.1]
          simp only [x, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
        | inr wa =>
          rw [hyi] at him
          have rfl_v : v = wa.1 := Finset.mem_singleton.1 him
          have hex : ∃ r, eqVar h3 (U i) r = wa.1 := by have h := hC.2 i; rw [hyi] at h; exact h
          obtain ⟨r, hr⟩ := hex
          rw [rfl_v, ← hr, embedU_apply_eqVar h3 hC.1]
          simp only [x, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
      · rw [hz v hv]
        simp only [embedU_apply]
        apply Finset.sum_eq_zero; intro ⟨i, r⟩ _
        by_cases heq : eqVar h3 (U i) r = v
        · rw [ite_eq_left heq,
            show x _ = z (eqVar h3 (U i) r) by
              simp only [x, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply],
            heq, hz v hv]
        · rw [ite_eq_right heq]

/-- Linear isomorphism `maskSubspace (maskOfCompat hC) ≃ₗ[ZMod 2] smallVarSpace h3 y` induced by
`embedU h3 U`. -/
noncomputable def embedUCompatEquiv {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {k q : ℕ} {y : Fin k → OuterSmallQ F q} {U : Fin k → Fin F.length}
    (hC : CompatibleSmallU h3 y U) :
    maskSubspace (maskOfCompat h3 hC) ≃ₗ[ZMod 2] smallVarSpace h3 y :=
  (LinearEquiv.ofInjective (embedU h3 U |>.comp (maskSubspace (maskOfCompat h3 hC)).subtype)
    ((embedU_injective h3 hC.1).comp (Submodule.injective_subtype _))).trans
    (LinearEquiv.ofEq _ _ (by
      rw [← map_maskSubspace_eq_smallVarSpace h3 hC]
      ext z; simp [Submodule.mem_map, LinearMap.mem_range]))

theorem embedUCompatEquiv_apply {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {k q : ℕ} {y : Fin k → OuterSmallQ F q} {U : Fin k → Fin F.length}
    (hC : CompatibleSmallU h3 y U) (x : maskSubspace (maskOfCompat h3 hC)) :
    (embedUCompatEquiv h3 hC x).1 = embedU h3 U x.1 := by
  simp [embedUCompatEquiv]

/-- `smallVarSpace h3 y` has dimension at least `k` whenever some legitimate `U` is compatible
with `y`. -/
theorem le_finrank_smallVarSpace {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {k q : ℕ} {y : Fin k → OuterSmallQ F q} {U : Fin k → Fin F.length}
    (hC : CompatibleSmallU h3 y U) :
    k ≤ Module.finrank (ZMod 2) (smallVarSpace h3 y) := by
  rw [← (embedUCompatEquiv h3 hC).finrank_eq]
  exact le_finrank_maskSubspace (maskOfCompat h3 hC)

/-! ### Encoding `(U, S)` back to a vertex index in `mainReductionGraph k ℓ F` -/

/-- Canonical vertex index in `mainReductionGraph k ℓ F` corresponding to a legitimate `k`-tuple
`U` and block vertex `S`. -/
noncomputable def encodeMainVertex {F : CSP Bool ℕ} {k ℓ : ℕ}
    {U : Fin k → Fin F.length} (hU : IsLegitimate F U) (S : BlockVertex k ℓ) :
    Fin (mainReductionGraph k ℓ F).vertices :=
  let leg := legitimateTuples k F
  let blocks := blockVerticesList k ℓ
  have hUmem : (fun i => (U i).1) ∈ leg :=
    mem_legitimateTuples_iff.2 ⟨fun i => (U i).2, hU⟩
  have hSmem : S ∈ blocks := mem_blockVerticesList k ℓ S
  let iU := leg.idxOf (fun i => (U i).1)
  let iS := blocks.idxOf S
  have hiU : iU < leg.length := List.idxOf_lt_length_iff.2 hUmem
  have hiS : iS < blocks.length := List.idxOf_lt_length_iff.2 hSmem
  ⟨iU * blocks.length + iS, by
    change iU * blocks.length + iS < leg.length * blocks.length
    calc iU * blocks.length + iS < iU * blocks.length + blocks.length := Nat.add_lt_add_left hiS _
      _ = (iU + 1) * blocks.length := by ring
      _ ≤ leg.length * blocks.length := Nat.mul_le_mul_right _ hiU⟩

theorem decodeMainVertex_encodeMainVertex {F : CSP Bool ℕ} {k ℓ : ℕ}
    {U : Fin k → Fin F.length} (hU : IsLegitimate F U) (S : BlockVertex k ℓ) :
    decodeMainVertex (encodeMainVertex hU S) = (⟨U, hU⟩, S) := by
  set leg := legitimateTuples k F
  set blocks := blockVerticesList k ℓ
  set B := blocks.length
  have hUmem : (fun i => (U i).1) ∈ leg :=
    mem_legitimateTuples_iff.2 ⟨fun i => (U i).2, hU⟩
  have hSmem : S ∈ blocks := mem_blockVerticesList k ℓ S
  have hiU : leg.idxOf (fun i => (U i).1) < leg.length := List.idxOf_lt_length_iff.2 hUmem
  have hiS : blocks.idxOf S < B := List.idxOf_lt_length_iff.2 hSmem
  have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hiS
  have hdiv : (encodeMainVertex hU S).1 / B = leg.idxOf (fun i => (U i).1) := by
    change (leg.idxOf (fun i => (U i).1) * B + blocks.idxOf S) / B = _
    rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt hiS, add_zero]
  have hmod : (encodeMainVertex hU S).1 % B = blocks.idxOf S := by
    change (leg.idxOf (fun i => (U i).1) * B + blocks.idxOf S) % B = _
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hiS]
  apply Prod.ext
  · apply Subtype.ext; funext i; apply Fin.ext
    have hu : (encodeMainVertex hU S).1 / B < leg.length := by rw [hdiv]; exact hiU
    rw [decodeMainVertex_fst_val _ i hu]
    have hg : ∀ (idx : ℕ) (h : idx < leg.length), idx = leg.idxOf (fun i => (U i).1) →
        (leg[idx]'h) i = (U i).1 := by
      rintro _ h rfl; exact congrFun (List.getElem_idxOf hiU) i
    exact hg _ _ hdiv
  · have hs : (encodeMainVertex hU S).1 % B < B := by rw [hmod]; exact hiS
    rw [decodeMainVertex_snd _ hs]
    have hg : ∀ (idx : ℕ) (h : idx < blocks.length), idx = blocks.idxOf S →
        blocks[idx]'h = S := by
      rintro _ h rfl; exact List.getElem_idxOf hiS
    exact hg _ _ hmod

/-- Given `L : GrassmannVertex (ZMod 2) (smallVarSpace h3 y) ℓ` disjoint from `smallSideSpace h3 y`
and legitimate `U` compatible with `y`, construct the canonical `BlockVertex k ℓ` corresponding to
`L ⊔ sideSpaceU h3 U`. -/
noncomputable def blockVertexOfSmallL {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {k ℓ q : ℕ} {y : Fin k → OuterSmallQ F q} {U : Fin k → Fin F.length}
    (hC : CompatibleSmallU h3 y U)
    (L : GrassmannVertex (ZMod 2) (smallVarSpace h3 y) ℓ)
    (hdisj : Disjoint (L.1.map (smallVarSpace h3 y).subtype) (smallSideSpace h3 y)) :
    BlockVertex k ℓ :=
  let Lloc : Submodule (ZMod 2) (F2Vec (3 * k)) :=
    (L.1.map (embedUCompatEquiv h3 hC).symm.toLinearMap).map
      (maskSubspace (maskOfCompat h3 hC)).subtype
  have hLloc_dim : Module.finrank (ZMod 2) Lloc = ℓ := by
    rw [finrank_map_of_injective (Submodule.injective_subtype _),
      finrank_map_of_injective (embedUCompatEquiv h3 hC).symm.injective, L.2]
  have hLloc_map : Lloc.map (embedU h3 U) = L.1.map (smallVarSpace h3 y).subtype := by
    ext z; simp only [Lloc, Submodule.mem_map]
    constructor
    · rintro ⟨w, ⟨x, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
      refine ⟨u, hu, ?_⟩
      change u.1 = embedU h3 U ((embedUCompatEquiv h3 hC).symm u).1
      rw [← embedUCompatEquiv_apply h3 hC, LinearEquiv.apply_symm_apply]
    · rintro ⟨u, hu, rfl⟩
      refine ⟨((embedUCompatEquiv h3 hC).symm u).1,
        ⟨(embedUCompatEquiv h3 hC).symm u, ⟨u, hu, rfl⟩, rfl⟩, ?_⟩
      change embedU h3 U ((embedUCompatEquiv h3 hC).symm u).1 = u.1
      rw [← embedUCompatEquiv_apply h3 hC, LinearEquiv.apply_symm_apply]
  have hdisj_amb : Disjoint (L.1.map (smallVarSpace h3 y).subtype) (sideSpaceU h3 U) := by
    rw [Submodule.disjoint_def]
    intro x hxL hxH
    have hxV : x ∈ smallVarSpace h3 y := by
      obtain ⟨u, _, rfl⟩ := hxL; exact u.2
    have hxS : x ∈ smallSideSpace h3 y := by
      rw [← smallVarSpace_inf_sideSpaceU_eq h3 hC]; exact ⟨hxV, hxH⟩
    exact Submodule.disjoint_def.1 hdisj x hxL hxS
  have hdisj_loc : Disjoint Lloc (stdSideSpace k) := by
    rw [Submodule.disjoint_def]
    intro x hxL hxH
    have hmapL : embedU h3 U x ∈ L.1.map (smallVarSpace h3 y).subtype :=
      hLloc_map ▸ ⟨x, hxL, rfl⟩
    have hmapH : embedU h3 U x ∈ sideSpaceU h3 U :=
      map_stdSideSpace_eq_sideSpaceU h3 hC.1 ▸ ⟨x, hxH, rfl⟩
    have h0 : embedU h3 U x = 0 := Submodule.disjoint_def.1 hdisj_amb _ hmapL hmapH
    exact embedU_injective h3 hC.1 (h0.trans (map_zero _).symm)
  ⟨Lloc ⊔ stdSideSpace k, le_sup_right, by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq Lloc (stdSideSpace k)
    rw [disjoint_iff.1 hdisj_loc, finrank_bot, add_zero, hLloc_dim, finrank_stdSideSpace] at hmod
    exact hmod⟩

theorem map_blockVertexOfSmallL {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {k ℓ q : ℕ} {y : Fin k → OuterSmallQ F q} {U : Fin k → Fin F.length}
    (hC : CompatibleSmallU h3 y U)
    (L : GrassmannVertex (ZMod 2) (smallVarSpace h3 y) ℓ)
    (hdisj : Disjoint (L.1.map (smallVarSpace h3 y).subtype) (smallSideSpace h3 y)) :
    (blockVertexOfSmallL h3 hC L hdisj).1.map (embedU h3 U) =
      L.1.map (smallVarSpace h3 y).subtype ⊔ sideSpaceU h3 U := by
  dsimp only [blockVertexOfSmallL]
  rw [Submodule.map_sup, map_stdSideSpace_eq_sideSpaceU h3 hC.1]
  congr 1
  ext z; simp only [Submodule.mem_map]
  constructor
  · rintro ⟨w, ⟨x, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
    refine ⟨u, hu, ?_⟩
    change u.1 = embedU h3 U ((embedUCompatEquiv h3 hC).symm u).1
    rw [← embedUCompatEquiv_apply h3 hC, LinearEquiv.apply_symm_apply]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨((embedUCompatEquiv h3 hC).symm u).1,
      ⟨(embedUCompatEquiv h3 hC).symm u, ⟨u, hu, rfl⟩, rfl⟩, ?_⟩
    change embedU h3 U ((embedUCompatEquiv h3 hC).symm u).1 = u.1
    rw [← embedUCompatEquiv_apply h3 hC, LinearEquiv.apply_symm_apply]

/-! ### Claim 5.2: Prover 2's table `F_V[L]` is well-defined across compatible `U` -/

/-- Restrict a color `c : Fin (2 ^ ℓ)` on `(U, blockVertexOfSmallL hC L hdisj)` to a linear
functional on `L.1` (inside `smallVarSpace h3 y`). -/
noncomputable def restrictColorToSmallL {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {k ℓ q : ℕ} {y : Fin k → OuterSmallQ F q} {U : Fin k → Fin F.length}
    (hC : CompatibleSmallU h3 y U)
    (L : GrassmannVertex (ZMod 2) (smallVarSpace h3 y) ℓ)
    (hdisj : Disjoint (L.1.map (smallVarSpace h3 y).subtype) (smallSideSpace h3 y))
    (c : Fin (2 ^ ℓ)) : L.1 →ₗ[ZMod 2] ZMod 2 :=
  let S := blockVertexOfSmallL h3 hC L hdisj
  have hle : L.1.map (smallVarSpace h3 y).subtype ≤ S.1.map (embedU h3 U) := by
    rw [map_blockVertexOfSmallL h3 hC L hdisj]; exact le_sup_left
  let incl : L.1 →ₗ[ZMod 2] ↥(S.1.map (embedU h3 U)) :=
    { toFun := fun u => ⟨u.1.1, hle ⟨u.1, u.2, rfl⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  (colorToAmbientLin h3 hC.1 S c).comp incl

/-- Pointwise evaluation of `restrictColorToSmallL`. -/
theorem restrictColorToSmallL_apply {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {k ℓ q : ℕ} {y : Fin k → OuterSmallQ F q} {U : Fin k → Fin F.length}
    (hC : CompatibleSmallU h3 y U)
    (L : GrassmannVertex (ZMod 2) (smallVarSpace h3 y) ℓ)
    (hdisj : Disjoint (L.1.map (smallVarSpace h3 y).subtype) (smallSideSpace h3 y))
    (c : Fin (2 ^ ℓ)) (u : L.1)
    (hu : u.1.1 ∈ (blockVertexOfSmallL h3 hC L hdisj).1.map (embedU h3 U)) :
    restrictColorToSmallL h3 hC L hdisj c u =
      colorToAmbientLin h3 hC.1 (blockVertexOfSmallL h3 hC L hdisj) c ⟨u.1.1, hu⟩ := by
  rfl

/-- **Claim 5.2**: Given a `(j, δ)`-coloring `(X, A)` of `mainReductionGraph k ℓ F`, for any two
legitimate `U₁, U₂` compatible with `y` and any `L : GrassmannVertex (ZMod 2) (smallVarSpace y) ℓ`
disjoint from `smallSideSpace y`, if both `(U₁, S₁)` and `(U₂, S₂)` lie in `X`, then their
restricted color tables on `L.1` are **identically equal**! -/
theorem smallProverTable_wellDefined {F : CSP Bool ℕ} (hreg : IsRegularThreeLin 5 F)
    {k ℓ q j : ℕ}
    {X : Finset (Fin (mainReductionGraph k ℓ F).vertices)}
    {A : Fin (mainReductionGraph k ℓ F).vertices → Finset (Fin (2 ^ ℓ))}
    (hcol : (∀ u ∈ X, (A u).card = j) ∧
      ∀ e ∈ (mainReductionGraph k ℓ F).edges,
        ∀ (hu : e.src < (mainReductionGraph k ℓ F).vertices)
          (hv : e.dst < (mainReductionGraph k ℓ F).vertices),
          (⟨e.src, hu⟩ : Fin _) ∈ X → (⟨e.dst, hv⟩ : Fin _) ∈ X →
          (IsDToDRel 2 e.constraint →
            ∃ a ∈ A ⟨e.src, hu⟩, ∃ b ∈ A ⟨e.dst, hv⟩, e.constraint a b = true) ∧
          (IsDToDRel 1 e.constraint →
            ∀ a b, e.constraint a b = true → (a ∈ A ⟨e.src, hu⟩ ↔ b ∈ A ⟨e.dst, hv⟩)))
    {y : Fin k → OuterSmallQ F q}
    {U₁ U₂ : Fin k → Fin F.length}
    (hC₁ : CompatibleSmallU hreg.1 y U₁) (hC₂ : CompatibleSmallU hreg.1 y U₂)
    (L : GrassmannVertex (ZMod 2) (smallVarSpace hreg.1 y) ℓ)
    (hdisj : Disjoint (L.1.map (smallVarSpace hreg.1 y).subtype) (smallSideSpace hreg.1 y))
    (hv₁ : encodeMainVertex hC₁.1 (blockVertexOfSmallL hreg.1 hC₁ L hdisj) ∈ X)
    (hv₂ : encodeMainVertex hC₂.1 (blockVertexOfSmallL hreg.1 hC₂ L hdisj) ∈ X)
    [DecidableEq (L.1 →ₗ[ZMod 2] ZMod 2)] :
    (A (encodeMainVertex hC₁.1 (blockVertexOfSmallL hreg.1 hC₁ L hdisj))).image
        (restrictColorToSmallL hreg.1 hC₁ L hdisj) =
      (A (encodeMainVertex hC₂.1 (blockVertexOfSmallL hreg.1 hC₂ L hdisj))).image
        (restrictColorToSmallL hreg.1 hC₂ L hdisj) := by
  classical
  set S₁ := blockVertexOfSmallL hreg.1 hC₁ L hdisj
  set S₂ := blockVertexOfSmallL hreg.1 hC₂ L hdisj
  set v₁ := encodeMainVertex hC₁.1 S₁
  set v₂ := encodeMainVertex hC₂.1 S₂
  set Lamb := L.1.map (smallVarSpace hreg.1 y).subtype
  have hW₁ : S₁.1.map (embedU hreg.1 U₁) = Lamb ⊔ sideSpaceU hreg.1 U₁ :=
    map_blockVertexOfSmallL hreg.1 hC₁ L hdisj
  have hW₂ : S₂.1.map (embedU hreg.1 U₂) = Lamb ⊔ sideSpaceU hreg.1 U₂ :=
    map_blockVertexOfSmallL hreg.1 hC₂ L hdisj
  -- Show `W₁ ⊔ H_{U₂} = W₁ ⊔ W₂`, giving a `1`-to-`1` edge `(v₁, v₂)` in `mainReductionGraph`!
  have hsup_eq : S₁.1.map (embedU hreg.1 U₁) ⊔ sideSpaceU hreg.1 U₂ =
      S₁.1.map (embedU hreg.1 U₁) ⊔ S₂.1.map (embedU hreg.1 U₂) := by
    rw [hW₁, hW₂]
    calc (Lamb ⊔ sideSpaceU hreg.1 U₁) ⊔ sideSpaceU hreg.1 U₂
        = (Lamb ⊔ Lamb) ⊔ (sideSpaceU hreg.1 U₁ ⊔ sideSpaceU hreg.1 U₂) := by
          rw [sup_idem]; ac_rfl
      _ = (Lamb ⊔ sideSpaceU hreg.1 U₁) ⊔ (Lamb ⊔ sideSpaceU hreg.1 U₂) := by ac_rfl
  have hdim_eq : Module.finrank (ZMod 2) ↥(S₁.1.map (embedU hreg.1 U₁) ⊔ sideSpaceU hreg.1 U₂) =
      Module.finrank (ZMod 2) ↥(S₁.1.map (embedU hreg.1 U₁) ⊔ S₂.1.map (embedU hreg.1 U₂)) := by
    rw [hsup_eq]
  have hd₁ : decodeMainVertex v₁ = (⟨U₁, hC₁.1⟩, S₁) := decodeMainVertex_encodeMainVertex hC₁.1 S₁
  have hd₂ : decodeMainVertex v₂ = (⟨U₂, hC₂.1⟩, S₂) := decodeMainVertex_encodeMainVertex hC₂.1 S₂
  let e : Edge (Fin (2 ^ ℓ) → Fin (2 ^ ℓ) → Bool) :=
    ⟨v₁.1, v₂.1, fun c₁ c₂ =>
      decide (MainConstraintRel hreg.1 hC₁.1 hC₂.1 S₁ S₂ c₁ c₂)⟩
  have he_mem : e ∈ (mainReductionGraph k ℓ F).edges := by
    rw [mem_mainReductionGraph_edges_iff hreg]
    refine ⟨v₁.2, v₂.2, ?_, ?_⟩
    · dsimp only [e]; rw [Fin.eta, Fin.eta, hd₁, hd₂]; exact Or.inl hdim_eq
    · dsimp only [e]; rw [Fin.eta, Fin.eta, hd₁, hd₂]
  have h1to1 : IsDToDRel 1 e.constraint :=
    (mainConstraintRel_isDToD hreg hC₁.1 hC₂.1 S₁ S₂).1 hdim_eq
  obtain ⟨bij, hbij⟩ := isDToDRel_one_iff.1 h1to1
  -- If `MainConstraintRel c₁ c₂`, then `restrictColorToSmallL c₁ = restrictColorToSmallL c₂`!
  have hres_eq (c₁ c₂ : Fin (2 ^ ℓ)) (hrel : e.constraint c₁ c₂ = true) :
      restrictColorToSmallL hreg.1 hC₁ L hdisj c₁ =
        restrictColorToSmallL hreg.1 hC₂ L hdisj c₂ := by
    simp only [e, decide_eq_true_eq] at hrel
    obtain ⟨β, hβ₁, hβ₂⟩ := hrel
    apply LinearMap.ext; intro u
    have hu1 : u.1.1 ∈ S₁.1.map (embedU hreg.1 U₁) := by
      rw [hW₁]; exact Submodule.mem_sup_left ⟨u.1, u.2, rfl⟩
    have hu2 : u.1.1 ∈ S₂.1.map (embedU hreg.1 U₂) := by
      rw [hW₂]; exact Submodule.mem_sup_left ⟨u.1, u.2, rfl⟩
    have h1 := hβ₁ u.1.1 hu1
    have h2 := hβ₂ u.1.1 hu2
    exact h1.symm.trans h2
  have h1iff := (hcol.2 e he_mem v₁.2 v₂.2 (by simpa using hv₁) (by simpa using hv₂)).2 h1to1
  ext f
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨c₁, hc₁, rfl⟩
    have hc₂ : bij c₁ ∈ A v₂ := by
      have := (h1iff c₁ (bij c₁) ((hbij c₁ _).2 rfl)).1 (by simpa using hc₁)
      simpa using this
    exact ⟨bij c₁, hc₂, (hres_eq c₁ (bij c₁) ((hbij c₁ _).2 rfl)).symm⟩
  · rintro ⟨c₂, hc₂, rfl⟩
    have hc₁ : bij.symm c₂ ∈ A v₁ := by
      have := (h1iff (bij.symm c₂) c₂ ((hbij _ _).2 (by simp))).2 (by simpa using hc₂)
      simpa using this
    exact ⟨bij.symm c₂, hc₁, hres_eq (bij.symm c₂) c₂ ((hbij _ _).2 (by simp))⟩

/-! ### Prover 2's well-defined table `(smallProverS, smallProverF)` and Blinovsky bound -/

/-- Set of `ℓ`-subspaces `L ≤ smallVarSpace h3 y` where Prover 2's table is defined:
`L` is disjoint from `smallSideSpace h3 y` and `∃` compatible legitimate `U` with `(U, S_U) ∈ X`. -/
noncomputable def smallProverS {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup) {k ℓ q : ℕ}
    (X : Finset (Fin (mainReductionGraph k ℓ F).vertices))
    (y : Fin k → OuterSmallQ F q) :
    Finset (GrassmannVertex (ZMod 2) (smallVarSpace h3 y) ℓ) :=
  @Finset.filter (GrassmannVertex (ZMod 2) (smallVarSpace h3 y) ℓ)
    (fun L =>
      ∃ (hdisj : Disjoint (L.1.map (smallVarSpace h3 y).subtype) (smallSideSpace h3 y))
        (U : Fin k → Fin F.length) (hC : CompatibleSmallU h3 y U),
        encodeMainVertex hC.1 (blockVertexOfSmallL h3 hC L hdisj) ∈ X)
    (fun _ => Classical.propDecidable _) (@Finset.univ _ (Fintype.ofFinite _))

/-- Prover 2's list assignment `F_V[L]` on `smallProverS` (independent of the chosen `U` by
Claim 5.2!). -/
noncomputable def smallProverF {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup) {k ℓ q : ℕ}
    (X : Finset (Fin (mainReductionGraph k ℓ F).vertices))
    (A : Fin (mainReductionGraph k ℓ F).vertices → Finset (Fin (2 ^ ℓ)))
    (y : Fin k → OuterSmallQ F q)
    (L : GrassmannVertex (ZMod 2) (smallVarSpace h3 y) ℓ) :
    Finset (L.1 →ₗ[ZMod 2] ZMod 2) :=
  @dite _ _ (Classical.propDecidable _)
    (fun h : ∃ (hdisj : Disjoint (L.1.map (smallVarSpace h3 y).subtype) (smallSideSpace h3 y))
        (U : Fin k → Fin F.length) (hC : CompatibleSmallU h3 y U),
        encodeMainVertex hC.1 (blockVertexOfSmallL h3 hC L hdisj) ∈ X =>
      let hdisj := h.choose
      let hC := h.choose_spec.choose_spec.choose
      @Finset.image _ _ (fun _ _ => Classical.propDecidable _)
        (restrictColorToSmallL h3 hC L hdisj)
        (A (encodeMainVertex hC.1 (blockVertexOfSmallL h3 hC L hdisj))))
    (fun _ => ∅)

theorem smallProverF_card_le {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup) {k ℓ q j : ℕ}
    {X : Finset (Fin (mainReductionGraph k ℓ F).vertices)}
    {A : Fin (mainReductionGraph k ℓ F).vertices → Finset (Fin (2 ^ ℓ))}
    (hAcard : ∀ u ∈ X, (A u).card = j) (y : Fin k → OuterSmallQ F q)
    (L : GrassmannVertex (ZMod 2) (smallVarSpace h3 y) ℓ) :
    (smallProverF h3 X A y L).card ≤ j := by
  classical
  dsimp only [smallProverF]
  split_ifs with h
  · have hsame :
        @Finset.image _ _ (fun _ _ => Classical.propDecidable _)
          (restrictColorToSmallL h3 h.choose_spec.choose_spec.choose L h.choose)
          (A (encodeMainVertex h.choose_spec.choose_spec.choose.1
            (blockVertexOfSmallL h3 h.choose_spec.choose_spec.choose L h.choose))) =
        (A (encodeMainVertex h.choose_spec.choose_spec.choose.1
          (blockVertexOfSmallL h3 h.choose_spec.choose_spec.choose L h.choose))).image
          (restrictColorToSmallL h3 h.choose_spec.choose_spec.choose L h.choose) := by
      ext φ; simp only [Finset.mem_image]
    rw [hsame]
    exact Finset.card_image_le.trans (le_of_eq (hAcard _ h.choose_spec.choose_spec.choose_spec))
  · simp

/-- Exact agreement of `smallProverF` with any compatible legitimate `U` whose vertex is in `X`. -/
theorem smallProverF_eq_of_compat {F : CSP Bool ℕ} (hreg : IsRegularThreeLin 5 F)
    {k ℓ q j : ℕ}
    {X : Finset (Fin (mainReductionGraph k ℓ F).vertices)}
    {A : Fin (mainReductionGraph k ℓ F).vertices → Finset (Fin (2 ^ ℓ))}
    (hcol : (∀ u ∈ X, (A u).card = j) ∧
      ∀ e ∈ (mainReductionGraph k ℓ F).edges,
        ∀ (hu : e.src < (mainReductionGraph k ℓ F).vertices)
          (hv : e.dst < (mainReductionGraph k ℓ F).vertices),
          (⟨e.src, hu⟩ : Fin _) ∈ X → (⟨e.dst, hv⟩ : Fin _) ∈ X →
          (IsDToDRel 2 e.constraint →
            ∃ a ∈ A ⟨e.src, hu⟩, ∃ b ∈ A ⟨e.dst, hv⟩, e.constraint a b = true) ∧
          (IsDToDRel 1 e.constraint →
            ∀ a b, e.constraint a b = true → (a ∈ A ⟨e.src, hu⟩ ↔ b ∈ A ⟨e.dst, hv⟩)))
    {y : Fin k → OuterSmallQ F q} {U : Fin k → Fin F.length}
    (hC : CompatibleSmallU hreg.1 y U)
    (L : GrassmannVertex (ZMod 2) (smallVarSpace hreg.1 y) ℓ)
    (hdisj : Disjoint (L.1.map (smallVarSpace hreg.1 y).subtype) (smallSideSpace hreg.1 y))
    (hv : encodeMainVertex hC.1 (blockVertexOfSmallL hreg.1 hC L hdisj) ∈ X)
    [DecidableEq (L.1 →ₗ[ZMod 2] ZMod 2)] :
    L ∈ smallProverS hreg.1 X y ∧
      smallProverF hreg.1 X A y L =
        (A (encodeMainVertex hC.1 (blockVertexOfSmallL hreg.1 hC L hdisj))).image
          (restrictColorToSmallL hreg.1 hC L hdisj) := by
  have hex : ∃ (hd : Disjoint (L.1.map (smallVarSpace hreg.1 y).subtype) (smallSideSpace hreg.1 y))
      (U' : Fin k → Fin F.length) (hC' : CompatibleSmallU hreg.1 y U'),
      encodeMainVertex hC'.1 (blockVertexOfSmallL hreg.1 hC' L hd) ∈ X :=
    ⟨hdisj, U, hC, hv⟩
  refine ⟨by simp only [smallProverS, Finset.mem_filter, Finset.mem_univ, true_and]; exact hex, ?_⟩
  simp only [smallProverF, hex, ↓reduceDIte]
  have hsame :
      @Finset.image _ _ (fun _ _ => Classical.propDecidable _)
        (restrictColorToSmallL hreg.1 hex.choose_spec.choose_spec.choose L hex.choose)
        (A (encodeMainVertex hex.choose_spec.choose_spec.choose.1
          (blockVertexOfSmallL hreg.1 hex.choose_spec.choose_spec.choose L hex.choose))) =
      (A (encodeMainVertex hex.choose_spec.choose_spec.choose.1
        (blockVertexOfSmallL hreg.1 hex.choose_spec.choose_spec.choose L hex.choose))).image
        (restrictColorToSmallL hreg.1 hex.choose_spec.choose_spec.choose L hex.choose) := by
    ext φ; simp only [Finset.mem_image]
  rw [hsame]
  exact smallProverTable_wellDefined hreg hcol
    hex.choose_spec.choose_spec.choose hC L hex.choose
    hex.choose_spec.choose_spec.choose_spec hv

/-- Zoomed agreement of a linear functional `h : smallVarSpace h3 y →ₗ[ZMod 2] ZMod 2` with
Prover 2's table `(smallProverS, smallProverF)` inside `Zoom_{smallAmbQ y}`. -/
@[expose] noncomputable def smallZoomAgreement {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup) {k ℓ q : ℕ}
    (X : Finset (Fin (mainReductionGraph k ℓ F).vertices))
    (A : Fin (mainReductionGraph k ℓ F).vertices → Finset (Fin (2 ^ ℓ)))
    (y : Fin k → OuterSmallQ F q)
    (h : smallVarSpace h3 y →ₗ[ZMod 2] ZMod 2) : ℝ :=
  (({L : GrassmannVertex (ZMod 2) (smallVarSpace h3 y) ℓ |
      smallAmbQ h3 y ≤ L.1 ∧ L ∈ smallProverS h3 X y ∧
        h.domRestrict L.1 ∈ smallProverF h3 X A y L}).ncard : ℝ) /
    (({L : GrassmannVertex (ZMod 2) (smallVarSpace h3 y) ℓ |
      smallAmbQ h3 y ≤ L.1}).ncard : ℝ)

/-- Finset-cardinality formula for `smallZoomAgreement`. -/
theorem smallZoomAgreement_eq_card_div {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup) {k ℓ q : ℕ}
    (X : Finset (Fin (mainReductionGraph k ℓ F).vertices))
    (A : Fin (mainReductionGraph k ℓ F).vertices → Finset (Fin (2 ^ ℓ)))
    (y : Fin k → OuterSmallQ F q)
    (h : smallVarSpace h3 y →ₗ[ZMod 2] ZMod 2)
    [Fintype (GrassmannVertex (ZMod 2) (smallVarSpace h3 y) ℓ)]
    [DecidablePred fun L : GrassmannVertex (ZMod 2) (smallVarSpace h3 y) ℓ =>
      smallAmbQ h3 y ≤ L.1 ∧ L ∈ smallProverS h3 X y ∧
        h.domRestrict L.1 ∈ smallProverF h3 X A y L]
    [DecidablePred fun L : GrassmannVertex (ZMod 2) (smallVarSpace h3 y) ℓ =>
      smallAmbQ h3 y ≤ L.1] :
    smallZoomAgreement h3 X A y h =
      ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (smallVarSpace h3 y) ℓ =>
          smallAmbQ h3 y ≤ L.1 ∧ L ∈ smallProverS h3 X y ∧
            h.domRestrict L.1 ∈ smallProverF h3 X A y L).card : ℝ) /
        ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (smallVarSpace h3 y) ℓ =>
          smallAmbQ h3 y ≤ L.1).card : ℝ) := by
  simp only [smallZoomAgreement, ← Set.ncard_coe_finset, Finset.coe_filter,
    Finset.mem_univ, true_and]

/-- **Blinovsky list-decoding bound on `smallVarSpace h3 y`** (transported from Theorem 2.6
`card_zoomAgreement_ge_le`): if `dim(smallAmbQ y) = q ≤ ℓ ≤ dim(smallVarSpace y)` and
`j * 2 ^ (q - ℓ) < C₀ ^ 2`, then at most `j * C₀ / (C₀ ^ 2 - j * 2 ^ (q - ℓ))` linear functionals
on `smallVarSpace h3 y` achieve `smallZoomAgreement ≥ C₀`. -/
theorem card_smallZoomAgreement_ge_le {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup) {k ℓ q j : ℕ} (hj : 1 ≤ j)
    {X : Finset (Fin (mainReductionGraph k ℓ F).vertices)}
    {A : Fin (mainReductionGraph k ℓ F).vertices → Finset (Fin (2 ^ ℓ))}
    (hAcard : ∀ u ∈ X, (A u).card = j)
    (y : Fin k → OuterSmallQ F q)
    [Fintype (smallVarSpace h3 y →ₗ[ZMod 2] ZMod 2)]
    (hq : Module.finrank (ZMod 2) (smallAmbQ h3 y) = q)
    (hqℓ : q ≤ ℓ) (hℓd : ℓ ≤ Module.finrank (ZMod 2) (smallVarSpace h3 y))
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hden : (j : ℝ) * (2 : ℝ) ^ ((q : ℤ) - (ℓ : ℤ)) < C₀ ^ 2)
    [DecidablePred fun h : smallVarSpace h3 y →ₗ[ZMod 2] ZMod 2 =>
      C₀ ≤ smallZoomAgreement h3 X A y h] :
    ((Finset.univ.filter fun h : smallVarSpace h3 y →ₗ[ZMod 2] ZMod 2 =>
        C₀ ≤ smallZoomAgreement h3 X A y h).card : ℝ) ≤
      (j : ℝ) * C₀ / (C₀ ^ 2 - (j : ℝ) * (2 : ℝ) ^ ((q : ℤ) - (ℓ : ℤ))) := by
  classical
  let V := smallVarSpace h3 y
  let d := Module.finrank (ZMod 2) V
  have : Finite (F2Vec d →ₗ[ZMod 2] ZMod 2) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ : Fintype (F2Vec d →ₗ[ZMod 2] ZMod 2) := Fintype.ofFinite _
  let e : V ≃ₗ[ZMod 2] F2Vec d := (Module.finBasis (ZMod 2) V).equivFun
  let mapL : GrassmannVertex (ZMod 2) V ℓ ≃ GrassmannVertex (ZMod 2) (F2Vec d) ℓ :=
    { toFun := fun L => ⟨L.1.map e.toLinearMap, by
        rw [finrank_map_of_injective e.injective, L.2]⟩
      invFun := fun M => ⟨M.1.map e.symm.toLinearMap, by
        rw [finrank_map_of_injective e.symm.injective, M.2]⟩
      left_inv := fun L => Subtype.ext (by ext x; simp)
      right_inv := fun M => Subtype.ext (by ext x; simp) }
  let Q' : Submodule (ZMod 2) (F2Vec d) := (smallAmbQ h3 y).map e.toLinearMap
  have hQ' : Module.finrank (ZMod 2) Q' = q := by
    rw [finrank_map_of_injective e.injective, hq]
  let S' : Finset (GrassmannVertex (ZMod 2) (F2Vec d) ℓ) := (smallProverS h3 X y).image mapL
  let eM (M : GrassmannVertex (ZMod 2) (F2Vec d) ℓ) : (mapL.symm M).1 ≃ₗ[ZMod 2] M.1 :=
    (LinearEquiv.ofInjective (e.toLinearMap.comp (mapL.symm M).1.subtype)
      (e.injective.comp (Submodule.injective_subtype _))).trans
      (LinearEquiv.ofEq _ _ (by
        ext z
        simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
          mapL, Equiv.coe_fn_symm_mk]
        constructor
        · rintro ⟨⟨x, ⟨y', hy', hxy'⟩⟩, rfl⟩
          change e x ∈ M.1
          simpa [← hxy'] using hy'
        · intro hz
          exact ⟨⟨e.symm z, ⟨z, hz, rfl⟩⟩, e.apply_symm_apply z⟩))
  have heM_apply (M : GrassmannVertex (ZMod 2) (F2Vec d) ℓ) (x : (mapL.symm M).1) :
      (eM M x).1 = e x.1 := by
    simp [eM]
  let F' (M : GrassmannVertex (ZMod 2) (F2Vec d) ℓ) : Finset (M.1 →ₗ[ZMod 2] ZMod 2) :=
    (smallProverF h3 X A y (mapL.symm M)).image fun φ => φ.comp (eM M).symm.toLinearMap
  have hF' : ∀ M ∈ S', (F' M).card ≤ j := fun M _ =>
    Finset.card_image_le.trans (smallProverF_card_le h3 hAcard y (mapL.symm M))
  -- Equivalence on global functionals `h ↦ h ∘ e⁻¹` preserves `zoomAgreement`!
  let mapH : (V →ₗ[ZMod 2] ZMod 2) ≃ (F2Vec d →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun h => h.comp e.symm.toLinearMap
      invFun := fun g => g.comp e.toLinearMap
      left_inv := fun h => LinearMap.ext fun x => by simp
      right_inv := fun g => LinearMap.ext fun x => by simp }
  have hagree_eq (h : V →ₗ[ZMod 2] ZMod 2) :
      smallZoomAgreement h3 X A y h = zoomAgreement Q' S' F' (mapH h) := by
    rw [smallZoomAgreement_eq_card_div, zoomAgreement_eq_card_div]
    have hle_iff (L : GrassmannVertex (ZMod 2) V ℓ) :
        smallAmbQ h3 y ≤ L.1 ↔ Q' ≤ (mapL L).1 := by
      constructor
      · exact Submodule.map_mono
      · intro hsub x hx
        have := hsub (Submodule.mem_map_of_mem hx)
        obtain ⟨x', hx', heq⟩ := this
        rwa [← e.injective heq]
    have hmemS_iff (L : GrassmannVertex (ZMod 2) V ℓ) :
        L ∈ smallProverS h3 X y ↔ mapL L ∈ S' := by
      simp [S', mapL.injective.eq_iff]
    have hmemF_iff (M : GrassmannVertex (ZMod 2) (F2Vec d) ℓ) :
        h.domRestrict (mapL.symm M).1 ∈ smallProverF h3 X A y (mapL.symm M) ↔
          (mapH h).domRestrict M.1 ∈ F' M := by
      simp only [F', Finset.mem_image]
      constructor
      · intro hf
        refine ⟨h.domRestrict (mapL.symm M).1, hf, ?_⟩
        apply LinearMap.ext; intro z
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.domRestrict_apply, mapH,
          Equiv.coe_fn_mk]
        congr 1
        have h1 := heM_apply M ((eM M).symm z)
        rw [LinearEquiv.apply_symm_apply] at h1
        exact e.injective (by rw [← h1, e.apply_symm_apply])
      · rintro ⟨φ, hφ, heq⟩
        have hφ_eq : φ = h.domRestrict (mapL.symm M).1 := by
          apply LinearMap.ext; intro x
          have hx := congrArg (fun ψ : M.1 →ₗ[ZMod 2] ZMod 2 => ψ (eM M x)) heq
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
            LinearMap.domRestrict_apply, mapH, Equiv.coe_fn_mk] at hx
          rw [hx, heM_apply, e.symm_apply_apply]; rfl
        rwa [← hφ_eq]
    have hmemF_eq : ∀ {L₁ L₂ : GrassmannVertex (ZMod 2) V ℓ}, L₁ = L₂ →
        (h.domRestrict L₁.1 ∈ smallProverF h3 X A y L₁ ↔
          h.domRestrict L₂.1 ∈ smallProverF h3 X A y L₂) := by
      rintro _ _ rfl; rfl
    have hmemF_iff_L (L : GrassmannVertex (ZMod 2) V ℓ) :
        h.domRestrict L.1 ∈ smallProverF h3 X A y L ↔
          (mapH h).domRestrict (mapL L).1 ∈ F' (mapL L) :=
      (hmemF_eq (mapL.symm_apply_apply L).symm).trans (hmemF_iff (mapL L))
    have hnum : (Finset.univ.filter fun L : GrassmannVertex (ZMod 2) V ℓ =>
          smallAmbQ h3 y ≤ L.1 ∧ L ∈ smallProverS h3 X y ∧
            h.domRestrict L.1 ∈ smallProverF h3 X A y L).card =
        (Finset.univ.filter fun M : GrassmannVertex (ZMod 2) (F2Vec d) ℓ =>
          Q' ≤ M.1 ∧ M ∈ S' ∧ (mapH h).domRestrict M.1 ∈ F' M).card := by
      refine Finset.card_bij (fun L _ => mapL L) ?_ (fun _ _ _ _ h => mapL.injective h) ?_
      · intro L hL
        obtain ⟨h1, h2, h3'⟩ := (Finset.mem_filter.1 hL).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hle_iff L).1 h1, (hmemS_iff L).1 h2,
          (hmemF_iff_L L).1 h3'⟩
      · intro M hM
        obtain ⟨h1, h2, h3'⟩ := (Finset.mem_filter.1 hM).2
        refine ⟨mapL.symm M, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_⟩,
          mapL.apply_symm_apply M⟩
        · exact (hle_iff _).2 (by simpa using h1)
        · exact (hmemS_iff _).2 (by simpa using h2)
        · exact (hmemF_iff M).2 h3'
    have hden_card : (Finset.univ.filter fun L : GrassmannVertex (ZMod 2) V ℓ =>
          smallAmbQ h3 y ≤ L.1).card =
        (Finset.univ.filter fun M : GrassmannVertex (ZMod 2) (F2Vec d) ℓ => Q' ≤ M.1).card := by
      refine Finset.card_bij (fun L _ => mapL L) ?_ (fun _ _ _ _ h => mapL.injective h) ?_
      · intro L hL
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hle_iff L).1 (Finset.mem_filter.1 hL).2⟩
      · intro M hM
        refine ⟨mapL.symm M, Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (hle_iff _).2 (by simpa using (Finset.mem_filter.1 hM).2)⟩, mapL.apply_symm_apply M⟩
    rw [hnum, hden_card]
  have hcard_eq : (Finset.univ.filter fun h : V →ₗ[ZMod 2] ZMod 2 =>
        C₀ ≤ smallZoomAgreement h3 X A y h).card =
      (Finset.univ.filter fun g : F2Vec d →ₗ[ZMod 2] ZMod 2 =>
        C₀ ≤ zoomAgreement Q' S' F' g).card := by
    refine Finset.card_bij (fun h _ => mapH h) ?_ (fun _ _ _ _ h => mapH.injective h) ?_
    · intro h hh
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        hagree_eq h ▸ (Finset.mem_filter.1 hh).2⟩
    · intro g hg
      refine ⟨mapH.symm g, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, mapH.apply_symm_apply g⟩
      rw [hagree_eq, mapH.apply_symm_apply]
      exact (Finset.mem_filter.1 hg).2
  rw [hcard_eq]
  exact card_zoomAgreement_ge_le hj hQ' hqℓ hℓd S' F' hF' hC₀ hden

end Papers.toc_v021a010
