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

public import Papers.toc_v021a010.MainReductionConstraints

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sections 4.2, 4.3 & 7: Executable `G_{2:2}`, Polynomial Time, Transitivity, and Completeness

This module defines the executable Transitive 2-to-2 Game `mainReductionGraph k ℓ F` (§4.2) via
finite intersection patterns `TuplePattern k`, proves:
* exact agreement of `patternEdgeTable` with ambient linear algebra (`patternEdgeTable_eq_ambient`),
* polynomial-time computability (`computableInPolyTime_mainReductionGraph`),
* full Section 7 transitivity (`isTransitiveTwoToTwo_mainReductionGraph`), and
* Section 4.3 completeness (`mainReductionGraph_completeness`).

## Main definitions

* `Papers.«toc-v021a010».TuplePattern`, `Papers.«toc-v021a010».tuplePattern`,
  `Papers.«toc-v021a010».patternEdgeTable`: finite intersection pattern determining edges.
* `Papers.«toc-v021a010».blockVerticesList`, `Papers.«toc-v021a010».legitimateTuples`,
  `Papers.«toc-v021a010».mainReductionGraph`: the executable Transitive 2-to-2 Game `G_{2:2}`.

## Main results

* `Papers.«toc-v021a010».patternEdgeTable_eq_ambient`: pattern table equals ambient constraint.
* `Papers.«toc-v021a010».computableInPolyTime_mainReductionGraph`: polynomial-time construction.
* `Papers.«toc-v021a010».isTransitiveTwoToTwo_mainReductionGraph`: `G_{2:2}` is a Transitive 2-to-2
  Game (Section 7).
* `Papers.«toc-v021a010».mainReductionGraph_completeness`: Section 4.3 completeness.
-/

public section

namespace Papers.toc_v021a010

open Finset Cslib.Logic.PL Cslib.Complexity Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM
open scoped BigOperators

/-! ### Finite intersection patterns and pattern edge table -/

private theorem list_getD_eq_getElem {α : Type*} (l : List α) (i : ℕ) (d : α)
    (hi : i < l.length) : l.getD i d = l[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

/-- Finite intersection pattern of two `k`-tuples of equations `U, U'`:
equation matches, variable matches, and right-hand sides. Depends ONLY on the constant `k`! -/
structure TuplePattern (k : ℕ) where
  /-- Whether equation `i` of the first tuple equals equation `j` of the second tuple. -/
  eqMatch : Fin k → Fin k → Bool
  /-- Whether variable `p` of the first tuple equals variable `q` of the second tuple. -/
  varMatch : Fin k × Fin 3 → Fin k × Fin 3 → Bool
  /-- Right-hand side parity bits of the first tuple. -/
  rhs₁ : Fin k → Bool
  /-- Right-hand side parity bits of the second tuple. -/
  rhs₂ : Fin k → Bool
  deriving DecidableEq

private instance instFiniteTuplePattern (k : ℕ) : Finite (TuplePattern k) :=
  Finite.of_injective
    (fun p : TuplePattern k => (p.eqMatch, p.varMatch, p.rhs₁, p.rhs₂))
    (fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl)

/-- Extract the `TuplePattern k` of two `k`-tuples `U₁, U₂` in a `CSP Bool ℕ`. -/
def tuplePattern (F : CSP Bool ℕ) {k : ℕ} (U₁ U₂ : Fin k → ℕ) : TuplePattern k where
  eqMatch i j := U₁ i == U₂ j
  varMatch p q :=
    (F.getD (U₁ p.1) ⟨false, []⟩).scope.getD p.2.1 0 ==
      (F.getD (U₂ q.1) ⟨false, []⟩).scope.getD q.2.1 0
  rhs₁ i := (F.getD (U₁ i) ⟨false, []⟩).rel
  rhs₂ j := (F.getD (U₂ j) ⟨false, []⟩).rel

/-- Canonical local-pattern ambient model on `(Fin k × Fin 3) ⊕ (Fin k × Fin 3)` identifying
matched variable pairs via `pat.varMatch`, used to compute the exact edge type and constraint table
solely from `(pat, S₁, S₂)`! -/
noncomputable def patternEdgeTable {k ℓ : ℕ}
    (p : TuplePattern k × BlockVertex k ℓ × BlockVertex k ℓ) :
    Option (Fin (2 ^ ℓ) → Fin (2 ^ ℓ) → Bool) := by
  classical
  let pat := p.1
  let S₁ := p.2.1
  let S₂ := p.2.2
  let canonIdx : (Fin k × Fin 3) ⊕ (Fin k × Fin 3) → (Fin k × Fin 3) ⊕ (Fin k × Fin 3) :=
    fun x => match x with
      | Sum.inl a => Sum.inl a
      | Sum.inr b =>
        match (Finset.univ.filter fun a : Fin k × Fin 3 => pat.varMatch a b = true).toList with
        | a :: _ => Sum.inl a
        | [] => Sum.inr b
  let Q := (Fin k × Fin 3) ⊕ (Fin k × Fin 3)
  let emb₁ : F2Vec (3 * k) →ₗ[ZMod 2] (Q → ZMod 2) :=
    { toFun := fun x q => match q with
        | Sum.inl a => x (Fin.cast (Nat.mul_comm k 3) (finProdFinEquiv a))
        | Sum.inr _ => 0
      map_add' := fun _ _ => by funext q; cases q <;> rfl
      map_smul' := fun _ _ => by funext q; cases q <;> rfl }
  let emb₂ : F2Vec (3 * k) →ₗ[ZMod 2] (Q → ZMod 2) :=
    { toFun := fun x q => ∑ b : Fin k × Fin 3,
        if canonIdx (Sum.inr b) = q then
          x (Fin.cast (Nat.mul_comm k 3) (finProdFinEquiv b))
        else 0
      map_add' := fun _ _ => by
        funext q; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
      map_smul' := fun _ _ => by
        funext q; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp }
  let W₁ := S₁.1.map emb₁
  let W₂ := S₂.1.map emb₂
  let H₂ := (stdSideSpace k).map emb₂
  let dA := Module.finrank (ZMod 2) ↥(W₁ ⊔ H₂)
  let dZ := Module.finrank (ZMod 2) ↥(W₁ ⊔ W₂)
  exact if dA = dZ ∨ dA + 1 = dZ then
    some fun c₁ c₂ => decide (∃ β : (Q → ZMod 2) →ₗ[ZMod 2] ZMod 2,
      (∀ x : S₁.1, β (emb₁ x.1) = colorToLocalLin pat.rhs₁ S₁ c₁ x) ∧
      (∀ x : S₂.1, β (emb₂ x.1) = colorToLocalLin pat.rhs₂ S₂ c₂ x))
  else none

private theorem colorToAmbientLin_embedU {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup) {k ℓ : ℕ}
    {U : Fin k → Fin F.length} (hU : IsLegitimate F U) (S : BlockVertex k ℓ)
    (c : Fin (2 ^ ℓ)) (x : S.1) :
    colorToAmbientLin h3 hU S c ⟨embedU h3 U x.1, ⟨x.1, x.2, rfl⟩⟩ =
      colorToLocalLin (fun i => F[(U i).1].rel) S c x :=
  colorToAmbientLin_embedU_apply h3 hU S c x

/-- Exact agreement between `patternEdgeTable` and the ambient linear algebra of `(U₁, U₂)` for any
legitimate `U₁, U₂` of `F`! -/
theorem patternEdgeTable_eq_ambient {F : CSP Bool ℕ} (hreg : IsRegularThreeLin 5 F)
    {k ℓ : ℕ} {U₁ U₂ : Fin k → Fin F.length}
    (hU₁ : IsLegitimate F U₁) (hU₂ : IsLegitimate F U₂) (S₁ S₂ : BlockVertex k ℓ) :
    let W₁ := S₁.1.map (embedU hreg.1 U₁)
    let W₂ := S₂.1.map (embedU hreg.1 U₂)
    let dA := Module.finrank (ZMod 2) ↥(W₁ ⊔ sideSpaceU hreg.1 U₂)
    let dZ := Module.finrank (ZMod 2) ↥(W₁ ⊔ W₂)
    patternEdgeTable (tuplePattern F (fun i => (U₁ i).1) (fun i => (U₂ i).1), S₁, S₂) =
      if dA = dZ ∨ dA + 1 = dZ then
        some fun c₁ c₂ =>
          @decide (MainConstraintRel hreg.1 hU₁ hU₂ S₁ S₂ c₁ c₂) (Classical.propDecidable _)
      else none := by
  classical
  intro W₁ W₂ dA dZ
  set pat := tuplePattern F (fun i => (U₁ i).1) (fun i => (U₂ i).1)
  have hvarMatch_iff (a b : Fin k × Fin 3) :
      pat.varMatch a b = true ↔ eqVar hreg.1 (U₁ a.1) a.2 = eqVar hreg.1 (U₂ b.1) b.2 := by
    have hl1 : F[(U₁ a.1).1].scope.length = 3 := (hreg.1 _ (List.getElem_mem _)).1
    have hl2 : F[(U₂ b.1).1].scope.length = 3 := (hreg.1 _ (List.getElem_mem _)).1
    have ha2 : a.2.1 < F[(U₁ a.1).1].scope.length := by omega
    have hb2 : b.2.1 < F[(U₂ b.1).1].scope.length := by omega
    simp only [pat, tuplePattern, beq_iff_eq, list_getD_eq_getElem _ _ _ (U₁ a.1).2,
      list_getD_eq_getElem _ _ _ (U₂ b.1).2, list_getD_eq_getElem _ _ _ ha2,
      list_getD_eq_getElem _ _ _ hb2, Subtype.ext_iff, eqVar_val]
  have hrhs1 (i : Fin k) : pat.rhs₁ i = F[(U₁ i).1].rel := by
    simp [pat, tuplePattern]
  have hrhs2 (j : Fin k) : pat.rhs₂ j = F[(U₂ j).1].rel := by
    simp [pat, tuplePattern]
  let Q := (Fin k × Fin 3) ⊕ (Fin k × Fin 3)
  let canonIdx : Q → Q := fun x => match x with
    | Sum.inl a => Sum.inl a
    | Sum.inr b =>
      match (Finset.univ.filter fun a : Fin k × Fin 3 => pat.varMatch a b = true).toList with
      | a :: _ => Sum.inl a
      | [] => Sum.inr b
  let varOfQ : Q → ThreeLinVar F := fun q => match q with
    | Sum.inl a => eqVar hreg.1 (U₁ a.1) a.2
    | Sum.inr b => eqVar hreg.1 (U₂ b.1) b.2
  have hcanon_var (b : Fin k × Fin 3) :
      varOfQ (canonIdx (Sum.inr b)) = eqVar hreg.1 (U₂ b.1) b.2 := by
    dsimp only [canonIdx]
    cases h : (Finset.univ.filter fun a : Fin k × Fin 3 => pat.varMatch a b = true).toList with
    | nil => rfl
    | cons a t =>
      have ha : a ∈ (Finset.univ.filter fun a : Fin k × Fin 3 => pat.varMatch a b =
        true).toList := by
        rw [h]; simp
      exact (hvarMatch_iff a b).1 (Finset.mem_filter.1 (Finset.mem_toList.1 ha)).2
  have hcanon_inj : Set.InjOn varOfQ (Set.range canonIdx) := by
    rintro q₁ ⟨x₁, rfl⟩ q₂ ⟨x₂, rfl⟩ h
    have hcases (x : Q) : (∃ a, canonIdx x = Sum.inl a) ∨
        (∃ b, canonIdx x = Sum.inr b ∧
          ∀ a : Fin k × Fin 3, eqVar hreg.1 (U₁ a.1) a.2 ≠ eqVar hreg.1 (U₂ b.1) b.2) := by
      cases x with
      | inl a => exact Or.inl ⟨a, rfl⟩
      | inr b =>
        dsimp only [canonIdx]
        cases h : (Finset.univ.filter fun a : Fin k × Fin 3 => pat.varMatch a b = true).toList with
        | cons a _ => exact Or.inl ⟨a, rfl⟩
        | nil =>
          right; refine ⟨b, rfl, fun a heq => ?_⟩
          have hm : a ∈ (Finset.univ.filter fun a : Fin k × Fin 3 =>
              pat.varMatch a b = true).toList :=
            Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, (hvarMatch_iff a b).2 heq⟩)
          rw [h] at hm; cases hm
    rcases hcases x₁ with ⟨a₁, h1⟩ | ⟨b₁, h1, hno1⟩ <;>
      rcases hcases x₂ with ⟨a₂, h2⟩ | ⟨b₂, h2, hno2⟩
    · rw [h1, h2] at h ⊢; exact congrArg Sum.inl (eqVar_tuple_injective hreg.1 hU₁ h)
    · rw [h1, h2] at h; exact absurd h (hno2 a₁)
    · rw [h1, h2] at h; exact absurd h.symm (hno1 a₂)
    · rw [h1, h2] at h ⊢; exact congrArg Sum.inr (eqVar_tuple_injective hreg.1 hU₂ h)
  let Rset : Finset Q := Finset.univ.image canonIdx
  let push : (Q → ZMod 2) →ₗ[ZMod 2] AmbientSpace F :=
    { toFun := fun f v => ∑ q ∈ Rset, if varOfQ q = v then f q else 0
      map_add' := fun _ _ => by
        funext v; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
      map_smul' := fun _ _ => by
        funext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp }
  let emb₁ : F2Vec (3 * k) →ₗ[ZMod 2] (Q → ZMod 2) :=
    { toFun := fun x q => match q with
        | Sum.inl a => x (Fin.cast (Nat.mul_comm k 3) (finProdFinEquiv a))
        | Sum.inr _ => 0
      map_add' := fun _ _ => by funext q; cases q <;> rfl
      map_smul' := fun _ _ => by funext q; cases q <;> rfl }
  let emb₂ : F2Vec (3 * k) →ₗ[ZMod 2] (Q → ZMod 2) :=
    { toFun := fun x q => ∑ b : Fin k × Fin 3,
        if canonIdx (Sum.inr b) = q then
          x (Fin.cast (Nat.mul_comm k 3) (finProdFinEquiv b))
        else 0
      map_add' := fun _ _ => by
        funext q; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
      map_smul' := fun _ _ => by
        funext q; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp }
  have hpush_emb1 (x : F2Vec (3 * k)) : push (emb₁ x) = embedU hreg.1 U₁ x := by
    funext v; simp only [push, emb₁, LinearMap.coe_mk, AddHom.coe_mk, embedU_apply]
    let S_inl := (Finset.univ : Finset (Fin k × Fin 3)).image (Sum.inl : Fin k × Fin 3 → Q)
    have hsub : S_inl ⊆ Rset := by
      intro q hq; obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hq
      exact Finset.mem_image.2 ⟨Sum.inl a, Finset.mem_univ _, rfl⟩
    rw [← Finset.sum_subset hsub (fun q _ hnot => by
      cases q with
      | inl a => exact absurd (Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩) hnot
      | inr b => simp)]
    rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
  have hpush_emb2 (x : F2Vec (3 * k)) : push (emb₂ x) = embedU hreg.1 U₂ x := by
    funext v; simp only [push, emb₂, LinearMap.coe_mk, AddHom.coe_mk, embedU_apply]
    have hpt (q : Q) : (if varOfQ q = v then ∑ b : Fin k × Fin 3,
        if canonIdx (Sum.inr b) = q then
          x (Fin.cast (Nat.mul_comm k 3) (finProdFinEquiv b))
        else 0
        else 0) =
        ∑ b : Fin k × Fin 3, if varOfQ q = v ∧ canonIdx (Sum.inr b) = q then
          x (Fin.cast (Nat.mul_comm k 3) (finProdFinEquiv b)) else 0 := by
      split_ifs with h <;> simp [h]
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single (canonIdx (Sum.inr b))]
    · simp [hcanon_var b]
    · intro q _ hne; simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_image.2 ⟨Sum.inr b, Finset.mem_univ _, rfl⟩) hm
  let Rsub : Submodule (ZMod 2) (Q → ZMod 2) :=
    { carrier := {f | ∀ q ∉ Rset, f q = 0}
      add_mem' := fun ha hb q hq => by simp [ha q hq, hb q hq]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun _ _ ha q hq => by simp [ha q hq] }
  have hpush_inj : Set.InjOn push Rsub := by
    intro f hf g hg hfg
    funext q
    by_cases hq : q ∈ Rset
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hq
      have hv := congrFun hfg (varOfQ (canonIdx x))
      simp only [push, LinearMap.coe_mk, AddHom.coe_mk] at hv
      have h1 (u : Q → ZMod 2) :
          ∑ q' ∈ Rset, (if varOfQ q' = varOfQ (canonIdx x) then u q' else 0) = u (canonIdx x) := by
        rw [Finset.sum_eq_single (canonIdx x)]
        · simp
        · intro q' hq' hne
          rw [ite_eq_right]; intro h
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 hq'
          exact hne (hcanon_inj ⟨y, rfl⟩ ⟨x, rfl⟩ h)
        · intro hm; exact absurd hq hm
      rw [h1 f, h1 g] at hv; exact hv
    · rw [hf q hq, hg q hq]
  have hemb1_le : LinearMap.range emb₁ ≤ Rsub := by
    rintro _ ⟨x, rfl⟩ q hq
    cases q with
    | inl a => exact absurd (Finset.mem_image.2 ⟨Sum.inl a, Finset.mem_univ _, rfl⟩) hq
    | inr _ => rfl
  have hemb2_le : LinearMap.range emb₂ ≤ Rsub := by
    rintro _ ⟨x, rfl⟩ q hq
    simp only [emb₂, LinearMap.coe_mk, AddHom.coe_mk]
    apply Finset.sum_eq_zero; intro b _
    rw [ite_eq_right]; intro h; exact hq (h ▸ Finset.mem_image.2 ⟨Sum.inr b, Finset.mem_univ _,
      rfl⟩)
  have hmap_W1 : (S₁.1.map emb₁).map push = W₁ := by
    rw [← Submodule.map_comp]; congr 1; exact LinearMap.ext hpush_emb1
  have hmap_W2 : (S₂.1.map emb₂).map push = W₂ := by
    rw [← Submodule.map_comp]; congr 1; exact LinearMap.ext hpush_emb2
  have hmap_H2 : ((stdSideSpace k).map emb₂).map push = sideSpaceU hreg.1 U₂ := by
    rw [← Submodule.map_comp, ← map_stdSideSpace_eq_sideSpaceU hreg.1 hU₂]
    congr 1; exact LinearMap.ext hpush_emb2
  have hfinrank_eq (T : Submodule (ZMod 2) (Q → ZMod 2)) (hT : T ≤ Rsub) :
      Module.finrank (ZMod 2) (T.map push) = Module.finrank (ZMod 2) T := by
    have hinj : Function.Injective (push.comp T.subtype) := fun x y h =>
      Subtype.ext (hpush_inj (hT x.2) (hT y.2) h)
    have hrange : LinearMap.range (push.comp T.subtype) = T.map push := by
      ext y; simp [Submodule.mem_map, LinearMap.mem_range]
    rw [← hrange, LinearMap.finrank_range_of_inj hinj]
  have hmap1_le : S₁.1.map emb₁ ≤ Rsub := fun _ ⟨x, _, hx⟩ => hx ▸ hemb1_le ⟨x, rfl⟩
  have hmap2_le : S₂.1.map emb₂ ≤ Rsub := fun _ ⟨x, _, hx⟩ => hx ▸ hemb2_le ⟨x, rfl⟩
  have hmapH2_le : (stdSideSpace k).map emb₂ ≤ Rsub := fun _ ⟨x, _, hx⟩ => hx ▸ hemb2_le ⟨x, rfl⟩
  have hdA_eq : Module.finrank (ZMod 2) ↥(S₁.1.map emb₁ ⊔ (stdSideSpace k).map emb₂) = dA := by
    rw [← hfinrank_eq _ (sup_le hmap1_le hmapH2_le), Submodule.map_sup, hmap_W1, hmap_H2]
  have hdZ_eq : Module.finrank (ZMod 2) ↥(S₁.1.map emb₁ ⊔ S₂.1.map emb₂) = dZ := by
    rw [← hfinrank_eq _ (sup_le hmap1_le hmap2_le), Submodule.map_sup, hmap_W1, hmap_W2]
  change (if Module.finrank (ZMod 2) ↥(S₁.1.map emb₁ ⊔ (stdSideSpace k).map emb₂) =
        Module.finrank (ZMod 2) ↥(S₁.1.map emb₁ ⊔ S₂.1.map emb₂) ∨
      Module.finrank (ZMod 2) ↥(S₁.1.map emb₁ ⊔ (stdSideSpace k).map emb₂) + 1 =
        Module.finrank (ZMod 2) ↥(S₁.1.map emb₁ ⊔ S₂.1.map emb₂) then
    some fun c₁ c₂ => decide (∃ β : (Q → ZMod 2) →ₗ[ZMod 2] ZMod 2,
      (∀ x : S₁.1, β (emb₁ x.1) = colorToLocalLin pat.rhs₁ S₁ c₁ x) ∧
      (∀ x : S₂.1, β (emb₂ x.1) = colorToLocalLin pat.rhs₂ S₂ c₂ x)) else none) = _
  rw [hdA_eq, hdZ_eq]
  split_ifs with hguard
  · congr 1; funext c₁ c₂; congr 1; rw [propext_iff]
    constructor
    · rintro ⟨β, hβ1, hβ2⟩
      let T := S₁.1.map emb₁ ⊔ S₂.1.map emb₂
      have hT_le : T ≤ Rsub := sup_le hmap1_le hmap2_le
      let eT : T ≃ₗ[ZMod 2] ↥(W₁ ⊔ W₂) :=
        LinearEquiv.ofInjective (push.comp T.subtype)
          (fun x y h => Subtype.ext (hpush_inj (hT_le x.2) (hT_le y.2) h)) |>.trans
          (LinearEquiv.ofEq _ _ (by
            rw [← hmap_W1, ← hmap_W2, ← Submodule.map_sup]
            ext y; constructor
            · rintro ⟨⟨a, ha⟩, rfl⟩; exact ⟨a, ha, rfl⟩
            · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩))
      refine ⟨(β.comp T.subtype).comp eT.symm.toLinearMap, fun y hy => ?_, fun y hy => ?_⟩
      · obtain ⟨x, hx, rfl⟩ := hy
        have hsymm : eT.symm ⟨embedU hreg.1 U₁ x, Submodule.mem_sup_left ⟨x, hx, rfl⟩⟩ =
            ⟨emb₁ x, Submodule.mem_sup_left ⟨x, hx, rfl⟩⟩ :=
          eT.symm_apply_eq.2 (Subtype.ext (hpush_emb1 x).symm)
        change β (eT.symm ⟨embedU hreg.1 U₁ x, _⟩).1 = _
        rw [hsymm, hβ1 ⟨x, hx⟩, show pat.rhs₁ = fun i => F[(U₁ i).1].rel from funext hrhs1,
          colorToAmbientLin_embedU hreg.1 hU₁ S₁ c₁ ⟨x, hx⟩]
      · obtain ⟨x, hx, rfl⟩ := hy
        have hsymm : eT.symm ⟨embedU hreg.1 U₂ x, Submodule.mem_sup_right ⟨x, hx, rfl⟩⟩ =
            ⟨emb₂ x, Submodule.mem_sup_right ⟨x, hx, rfl⟩⟩ :=
          eT.symm_apply_eq.2 (Subtype.ext (hpush_emb2 x).symm)
        change β (eT.symm ⟨embedU hreg.1 U₂ x, _⟩).1 = _
        rw [hsymm, hβ2 ⟨x, hx⟩, show pat.rhs₂ = fun i => F[(U₂ i).1].rel from funext hrhs2,
          colorToAmbientLin_embedU hreg.1 hU₂ S₂ c₂ ⟨x, hx⟩]
    · rintro ⟨β, hβ1, hβ2⟩
      obtain ⟨K, hK⟩ := Submodule.exists_isCompl (W₁ ⊔ W₂)
      let eAll : (↥(W₁ ⊔ W₂) × K) ≃ₗ[ZMod 2] AmbientSpace F :=
        LinearEquiv.ofBijective
          ({ toFun := fun (p : ↥(W₁ ⊔ W₂) × K) => p.1.1 + p.2.1
             map_add' := fun _ _ => add_add_add_comm _ _ _ _
             map_smul' := fun _ _ => (smul_add _ _ _).symm } :
            (↥(W₁ ⊔ W₂) × K) →ₗ[ZMod 2] AmbientSpace F)
          ⟨fun ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ h => by
            simp only [LinearMap.coe_mk, AddHom.coe_mk] at h
            have hsub : a₁ - a₂ = b₂ - b₁ := by
              have := congrArg (· - a₂ - b₁) h
              simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
            have h0 : a₁ - a₂ = 0 := Submodule.disjoint_def.1 hK.disjoint _
              ((W₁ ⊔ W₂).sub_mem ha₁ ha₂) (hsub ▸ K.sub_mem hb₂ hb₁)
            have ha : a₁ = a₂ := sub_eq_zero.1 h0
            exact Prod.ext (Subtype.ext ha)
              (Subtype.ext (by rw [ha] at h; exact add_left_cancel h)),
           fun z => by
            obtain ⟨a, ha, b, hb, rfl⟩ :=
              Submodule.mem_sup.1 (hK.sup_eq_top ▸ Submodule.mem_top (x := z))
            exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩⟩
      let β_all : AmbientSpace F →ₗ[ZMod 2] ZMod 2 :=
        (β.coprod (0 : K →ₗ[ZMod 2] ZMod 2)).comp eAll.symm.toLinearMap
      have hβ_all (z : AmbientSpace F) (hz : z ∈ W₁ ⊔ W₂) : β_all z = β ⟨z, hz⟩ := by
        have hsymm : eAll.symm z = (⟨z, hz⟩, 0) := eAll.symm_apply_eq.2 (add_zero z).symm
        change (β.coprod 0) (eAll.symm z) = β ⟨z, hz⟩
        rw [hsymm]; simp
      refine ⟨β_all.comp push, fun x => ?_, fun x => ?_⟩
      · change β_all (push (emb₁ x.1)) = _
        rw [hpush_emb1, hβ_all _ (Submodule.mem_sup_left ⟨x.1, x.2, rfl⟩), hβ1 _ ⟨x.1, x.2, rfl⟩,
          colorToAmbientLin_embedU hreg.1 hU₁ S₁ c₁ x,
          show pat.rhs₁ = fun i => F[(U₁ i).1].rel from funext hrhs1]
      · change β_all (push (emb₂ x.1)) = _
        rw [hpush_emb2, hβ_all _ (Submodule.mem_sup_right ⟨x.1, x.2, rfl⟩), hβ2 _ ⟨x.1, x.2, rfl⟩,
          colorToAmbientLin_embedU hreg.1 hU₂ S₂ c₂ x,
          show pat.rhs₂ = fun i => F[(U₂ i).1].rel from funext hrhs2]
  · rfl

/-! ### Executable construction of `G_{2:2}` and polynomial-time computability -/

/-- Complete duplicate-free enumeration of the fixed finite type `BlockVertex k ℓ`. -/
noncomputable def blockVerticesList (k ℓ : ℕ) : List (BlockVertex k ℓ) :=
  (@Finset.univ (BlockVertex k ℓ) (Fintype.ofFinite _)).toList

theorem blockVerticesList_length (k ℓ : ℕ) [Fintype (BlockVertex k ℓ)] :
    (blockVerticesList k ℓ).length = Fintype.card (BlockVertex k ℓ) := by
  unfold blockVerticesList
  rw [Finset.length_toList, @Finset.card_univ _ (Fintype.ofFinite _)]
  exact @Fintype.card_congr _ _ (Fintype.ofFinite _) _ (Equiv.refl _)

theorem blockVerticesList_nodup (k ℓ : ℕ) : (blockVerticesList k ℓ).Nodup := Finset.nodup_toList _

theorem mem_blockVerticesList (k ℓ : ℕ) (S : BlockVertex k ℓ) : S ∈ blockVerticesList k ℓ :=
  Finset.mem_toList.2 (@Finset.mem_univ _ (Fintype.ofFinite _) S)

/-- Nonemptiness of `BlockVertex k ℓ` whenever `ℓ ≤ 2 * k`. -/
theorem blockVerticesList_length_pos {k ℓ : ℕ} (hℓ : ℓ ≤ 2 * k) :
    0 < (blockVerticesList k ℓ).length := by
  classical
  rw [blockVerticesList_length, Fintype.card_pos_iff]
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl (stdSideSpace k)
  have hKdim : Module.finrank (ZMod 2) K = 2 * k := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (stdSideSpace k) K
    rw [hK.sup_eq_top, hK.inf_eq_bot, finrank_top, finrank_bot, add_zero, finrank_stdSideSpace,
      Module.finrank_fin_fun] at h1
    omega
  let bK : Module.Basis (Fin (2 * k)) (ZMod 2) K :=
    (Module.finBasis (ZMod 2) K).reindex (finCongr hKdim)
  let L : Submodule (ZMod 2) K :=
    Submodule.span (ZMod 2) (Set.range fun i : Fin ℓ => bK ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩)
  have hL_dim : Module.finrank (ZMod 2) L = ℓ := by
    have hli : LinearIndependent (ZMod 2) (fun i : Fin ℓ => bK ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩) :=
      bK.linearIndependent.comp (fun i : Fin ℓ => ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩)
        (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  let L' : Submodule (ZMod 2) (F2Vec (3 * k)) := L.map K.subtype
  have hdisj : Disjoint (stdSideSpace k) L' :=
    hK.disjoint.mono_right (fun _ ⟨x, _, hx⟩ => hx ▸ x.2)
  have hdimL' : Module.finrank (ZMod 2) L' = ℓ := by
    rw [finrank_map_of_injective (Submodule.injective_subtype K), hL_dim]
  refine ⟨⟨stdSideSpace k ⊔ L', le_sup_left, ?_⟩⟩
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (stdSideSpace k) L'
  rw [disjoint_iff.1 hdisj, finrank_bot, add_zero, finrank_stdSideSpace, hdimL'] at hmod
  omega

/-- Executable check whether a `k`-tuple `U : Fin k → ℕ` (entries `< F.length`) is legitimate. -/
def isLegitimateCheck (F : CSP Bool ℕ) {k : ℕ} (U : Fin k → ℕ) : Bool :=
  (List.finRange k).all fun a =>
    (List.finRange k).all fun b =>
      if a == b then true
      else
        !(U a == U b) &&
        (F.getD (U a) ⟨false, []⟩).scope.all
          (fun x => !((F.getD (U b) ⟨false, []⟩).scope.any fun y => y == x)) &&
        F.all (fun e =>
          !(((F.getD (U a) ⟨false, []⟩).scope.any fun x => e.scope.any fun z => z == x) &&
            ((F.getD (U b) ⟨false, []⟩).scope.any fun y => e.scope.any fun z => z == y)))

theorem isLegitimateCheck_iff {F : CSP Bool ℕ} {k : ℕ} (U : Fin k → Fin F.length) :
    isLegitimateCheck F (fun i => (U i).1) = true ↔ IsLegitimate F U := by
  simp only [isLegitimateCheck, List.all_eq_true, List.mem_finRange, forall_true_left,
    list_getD_eq_getElem _ _ _ (U _).2, beq_iff_eq]
  constructor
  · intro h
    refine ⟨fun a b hab => ?_, fun a b hne x hxa hxb => ?_,
      fun a b hne e he x hxa y hyb ⟨hxe, hye⟩ => ?_⟩
    · by_contra hne
      have h1 := h a b
      simp only [hne, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h1
      exact h1.1.1 (congrArg Fin.val hab)
    · have h1 := h a b
      simp only [hne, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h1
      have h2 := h1.1.2 x hxa
      have h3 : (F[(U b).1].scope.any fun y => y == x) = true :=
        List.any_eq_true.2 ⟨x, hxb, beq_iff_eq.2 rfl⟩
      rw [h3] at h2; cases h2
    · have h1 := h a b
      simp only [hne, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at h1
      have h2 := h1.2 e he
      have ha : (F[(U a).1].scope.any fun x => e.scope.any fun z => z == x) = true :=
        List.any_eq_true.2 ⟨x, hxa, List.any_eq_true.2 ⟨x, hxe, beq_iff_eq.2 rfl⟩⟩
      have hb : (F[(U b).1].scope.any fun y => e.scope.any fun z => z == y) = true :=
        List.any_eq_true.2 ⟨y, hyb, List.any_eq_true.2 ⟨y, hye, beq_iff_eq.2 rfl⟩⟩
      rw [ha, hb] at h2; cases h2
  · intro ⟨hinj, hdisj, hno⟩ a b
    by_cases hab : a = b
    · simp [hab]
    · simp only [hab, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
        beq_eq_false_iff_ne]
      refine ⟨⟨fun heq => hab (hinj (Fin.ext heq)), ?_⟩, fun e he => ?_⟩
      · intro x hxa
        apply Bool.eq_false_iff.2; intro htrue
        obtain ⟨y, hyb, hyx⟩ := List.any_eq_true.1 htrue
        rw [beq_iff_eq.1 hyx] at hyb
        exact hdisj a b hab x hxa hyb
      · apply Bool.eq_false_iff.2; intro htrue
        obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 htrue
        obtain ⟨x, hxa, hx⟩ := List.any_eq_true.1 ha
        obtain ⟨z₁, hz₁, hzx⟩ := List.any_eq_true.1 hx
        obtain ⟨y, hyb, hy⟩ := List.any_eq_true.1 hb
        obtain ⟨z₂, hz₂, hzy⟩ := List.any_eq_true.1 hy
        rw [beq_iff_eq.1 hzx] at hz₁
        rw [beq_iff_eq.1 hzy] at hz₂
        exact hno a b hab e he x hxa y hyb ⟨hz₁, hz₂⟩

/-- Enumerate all `k`-tuples `Fin k → ℕ` with entries `< m`. -/
def allTuples (k m : ℕ) : List (Fin k → ℕ) :=
  match k with
  | 0 => [fun i => Fin.elim0 i]
  | k' + 1 =>
    (List.range m).flatMap fun head =>
      (allTuples k' m).map fun tail => Fin.cons head tail

theorem allTuples_nodup (k m : ℕ) : (allTuples k m).Nodup := by
  induction k with
  | zero => simp [allTuples]
  | succ k' ih =>
    simp only [allTuples]
    rw [List.nodup_flatMap]
    refine ⟨fun head _ => ih.map fun t₁ t₂ h => by
      funext i; have := congrFun h i.succ; simpa using this,
      List.nodup_range.imp fun {h₁ h₂} hne f hf1 hf2 => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 hf1
        obtain ⟨_, _, heq⟩ := List.mem_map.1 hf2
        have := congrFun heq 0; simpa using hne this.symm⟩

theorem mem_allTuples {k m : ℕ} {U : Fin k → ℕ} :
    U ∈ allTuples k m ↔ ∀ i : Fin k, U i < m := by
  induction k with
  | zero =>
    simp only [allTuples, List.mem_singleton]
    exact ⟨fun _ i => Fin.elim0 i, fun _ => funext fun i => Fin.elim0 i⟩
  | succ k' ih =>
    simp only [allTuples, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨hd, hhd, tl, htl, rfl⟩ i
      refine Fin.cases hhd (fun j => ih.1 htl j) i
    · intro h
      refine ⟨U 0, h 0, fun j => U j.succ, ih.2 fun j => h j.succ, ?_⟩
      funext i; exact Fin.cases rfl (fun _ => rfl) i

/-- List of all legitimate `k`-tuples of equation indices of `F`. -/
def legitimateTuples (k : ℕ) (F : CSP Bool ℕ) : List (Fin k → ℕ) :=
  (allTuples k F.length).filter (isLegitimateCheck F)

theorem legitimateTuples_nodup (k : ℕ) (F : CSP Bool ℕ) : (legitimateTuples k F).Nodup :=
  (allTuples_nodup k F.length).filter _

theorem mem_legitimateTuples_iff {k : ℕ} {F : CSP Bool ℕ} {U : Fin k → ℕ} :
    U ∈ legitimateTuples k F ↔
      ∃ hlt : ∀ i : Fin k, U i < F.length, IsLegitimate F (fun i => ⟨U i, hlt i⟩) := by
  simp only [legitimateTuples, List.mem_filter, mem_allTuples]
  constructor
  · rintro ⟨hlt, hchk⟩
    exact ⟨hlt, (isLegitimateCheck_iff (fun i => ⟨U i, hlt i⟩)).1 hchk⟩
  · rintro ⟨hlt, hleg⟩
    exact ⟨hlt, (isLegitimateCheck_iff (fun i => ⟨U i, hlt i⟩)).2 hleg⟩

/-- **Section 4.2 Main Reduction Graph `G_{2:2}`** with vertex count
`|legitimateTuples k F| * |BlockVertex k ℓ|` and directed edges emitted from `patternEdgeTable`. -/
@[expose] noncomputable def mainReductionGraph (k ℓ : ℕ) (F : CSP Bool ℕ) :
    Cslib.PCP.Encoded.Graph (Fin (2 ^ ℓ) → Fin (2 ^ ℓ) → Bool) :=
  { vertices := (legitimateTuples k F).length * (blockVerticesList k ℓ).length
    edges :=
      (legitimateTuples k F).zipIdx.flatMap fun p₁ =>
        (legitimateTuples k F).zipIdx.flatMap fun p₂ =>
          (blockVerticesList k ℓ).zipIdx.flatMap fun b₁ =>
            (blockVerticesList k ℓ).zipIdx.flatMap fun b₂ =>
              match patternEdgeTable (tuplePattern F p₁.1 p₂.1, b₁.1, b₂.1) with
              | some tbl =>
                  [⟨p₁.2 * (blockVerticesList k ℓ).length + b₁.2,
                    p₂.2 * (blockVerticesList k ℓ).length + b₂.2, tbl⟩]
              | none => [] }

/-! #### Polynomial-time computability of `mainReductionGraph` -/

private theorem eq_of_map_finRange {α : Type*} {n : ℕ} {f g : Fin n → α}
    (h : (List.finRange n).map f = (List.finRange n).map g) (i : Fin n) : f i = g i := by
  have hi1 : i.1 < ((List.finRange n).map f).length := by simp
  have hi2 : i.1 < ((List.finRange n).map g).length := by simp
  have hget := congrArg (fun l : List α => l[i.1]?) h
  simp only [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
    Option.some.injEq, List.getElem_map, List.getElem_finRange] at hget
  simpa using hget

private def encTuple (k : ℕ) : (Fin k → ℕ) ↪ List Bool :=
  ⟨fun U => encList encUnary ((List.finRange k).map U),
   fun _ _ h => funext (eq_of_map_finRange ((encList encUnary).injective h))⟩

private theorem polytime_tuple_eval {k : ℕ} (i : Fin k) :
    ComputableInPolyTime (fun U : Fin k → ℕ => U i) (encTuple k) encUnary := by
  have hlist : ComputableInPolyTime (fun U : Fin k → ℕ => (List.finRange k).map U)
      (encTuple k) (encList encUnary) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hget := ComputableInPolyTime.listGetDWithInput hlist (ComputableInPolyTime.const i.1) 0
  have hfun : (fun U : Fin k → ℕ => ((List.finRange k).map U).getD i.1 0) = fun U => U i := by
    funext U
    have hi : i.1 < ((List.finRange k).map U).length := by simp
    rw [list_getD_eq_getElem _ _ _ hi, List.getElem_map, List.getElem_finRange]
    simp
  rwa [hfun] at hget

private theorem polytime_tuple_mk {γ : Type} {encIn : γ ↪ List Bool} {k : ℕ}
    {f : γ → Fin k → ℕ}
    (hf : ∀ i : Fin k, ComputableInPolyTime (fun x => f x i) encIn encUnary) :
    ComputableInPolyTime f encIn (encTuple k) :=
  (ComputableInPolyTime.mapConst (List.finRange k) fun i _ => hf i).of_enc_eq fun _ => rfl

private def encTuplePattern (k : ℕ) : TuplePattern k ↪ List Bool :=
  let toData (pat : TuplePattern k) :
      List (List Bool) × List (List (List (List Bool))) × List Bool × List Bool :=
    ((List.finRange k).map (fun i => (List.finRange k).map fun j => pat.eqMatch i j),
     (List.finRange k).map (fun i₁ => (List.finRange 3).map fun r₁ =>
       (List.finRange k).map fun i₂ => (List.finRange 3).map fun r₂ =>
         pat.varMatch (i₁, r₁) (i₂, r₂)),
     (List.finRange k).map pat.rhs₁,
     (List.finRange k).map pat.rhs₂)
  let encData := encPair (encList (encList encBool))
    (encPair (encList (encList (encList (encList encBool))))
      (encPair (encList encBool) (encList encBool)))
  ⟨fun pat => encData (toData pat), fun p₁ p₂ h => by
    have hd := encData.injective h
    cases p₁; cases p₂
    have h1 := congrArg Prod.fst hd
    have h2 := congrArg (fun x => x.2.1) hd
    have h3 := congrArg (fun x => x.2.2.1) hd
    have h4 := congrArg (fun x => x.2.2.2) hd
    congr 1
    · funext i j; exact eq_of_map_finRange (eq_of_map_finRange h1 i) j
    · funext ⟨i₁, r₁⟩ ⟨i₂, r₂⟩
      exact eq_of_map_finRange
        (eq_of_map_finRange (eq_of_map_finRange (eq_of_map_finRange h2 i₁) r₁) i₂) r₂
    · funext i; exact eq_of_map_finRange h3 i
    · funext j; exact eq_of_map_finRange h4 j⟩

private theorem polytime_tuplePattern (k : ℕ) :
    ComputableInPolyTime
      (fun q : CSP Bool ℕ × (Fin k → ℕ) × (Fin k → ℕ) => tuplePattern q.1 q.2.1 q.2.2)
      (encPair (encCSP encBool encNat) (encPair (encTuple k) (encTuple k)))
      (encTuplePattern k) := by
  let encIn := encPair (encCSP encBool encNat) (encPair (encTuple k) (encTuple k))
  have hF : ComputableInPolyTime (fun q : CSP Bool ℕ × (Fin k → ℕ) × (Fin k → ℕ) => q.1)
      encIn (encCSP encBool encNat) := ComputableInPolyTime.fst _ _
  have hU1 (i : Fin k) : ComputableInPolyTime
      (fun q : CSP Bool ℕ × (Fin k → ℕ) × (Fin k → ℕ) => q.2.1 i) encIn encUnary :=
    (polytime_tuple_eval i).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hU2 (j : Fin k) : ComputableInPolyTime
      (fun q : CSP Bool ℕ × (Fin k → ℕ) × (Fin k → ℕ) => q.2.2 j) encIn encUnary :=
    (polytime_tuple_eval j).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hgetEq1 (i : Fin k) : ComputableInPolyTime
      (fun q : CSP Bool ℕ × (Fin k → ℕ) × (Fin k → ℕ) => q.1.getD (q.2.1 i) ⟨false, []⟩)
      encIn (encConstraint encBool encNat) :=
    ComputableInPolyTime.listGetDWithInput hF (hU1 i) ⟨false, []⟩
  have hgetEq2 (j : Fin k) : ComputableInPolyTime
      (fun q : CSP Bool ℕ × (Fin k → ℕ) × (Fin k → ℕ) => q.1.getD (q.2.2 j) ⟨false, []⟩)
      encIn (encConstraint encBool encNat) :=
    ComputableInPolyTime.listGetDWithInput hF (hU2 j) ⟨false, []⟩
  have hgetVar1 (i : Fin k) (r : Fin 3) : ComputableInPolyTime
      (fun q : CSP Bool ℕ × (Fin k → ℕ) × (Fin k → ℕ) =>
        (q.1.getD (q.2.1 i) ⟨false, []⟩).scope.getD r.1 0) encIn encNat :=
    ComputableInPolyTime.listGetDWithInput
      (encConstraint_scope_polyTime (hgetEq1 i)) (ComputableInPolyTime.const r.1) 0
  have hgetVar2 (j : Fin k) (r : Fin 3) : ComputableInPolyTime
      (fun q : CSP Bool ℕ × (Fin k → ℕ) × (Fin k → ℕ) =>
        (q.1.getD (q.2.2 j) ⟨false, []⟩).scope.getD r.1 0) encIn encNat :=
    ComputableInPolyTime.listGetDWithInput
      (encConstraint_scope_polyTime (hgetEq2 j)) (ComputableInPolyTime.const r.1) 0
  have heqM := ComputableInPolyTime.mapConst (List.finRange k) fun i _ =>
    ComputableInPolyTime.mapConst (List.finRange k) fun j _ =>
      ComputableInPolyTime.beq (hU1 i) (hU2 j)
  have hvarM := ComputableInPolyTime.mapConst (List.finRange k) fun i₁ _ =>
    ComputableInPolyTime.mapConst (List.finRange 3) fun r₁ _ =>
      ComputableInPolyTime.mapConst (List.finRange k) fun i₂ _ =>
        ComputableInPolyTime.mapConst (List.finRange 3) fun r₂ _ =>
          ComputableInPolyTime.beq (hgetVar1 i₁ r₁) (hgetVar2 i₂ r₂)
  have hrhs1 := ComputableInPolyTime.mapConst (List.finRange k) fun i _ =>
    encConstraint_rel_polyTime (hgetEq1 i)
  have hrhs2 := ComputableInPolyTime.mapConst (List.finRange k) fun j _ =>
    encConstraint_rel_polyTime (hgetEq2 j)
  exact (heqM.prod (hvarM.prod (hrhs1.prod hrhs2))).of_enc_eq fun _ => rfl

private theorem polytime_allTuples (k : ℕ) :
    ComputableInPolyTime (allTuples k) encUnary (encList (encTuple k)) := by
  induction k with
  | zero =>
    have heq : allTuples 0 = fun _ => [fun i => Fin.elim0 i] := rfl
    rw [heq]; exact ComputableInPolyTime.const _
  | succ k' ih =>
    have hcons : ComputableInPolyTime (fun p : ℕ × (Fin k' → ℕ) => Fin.cons p.1 p.2)
        (encPair encUnary (encTuple k')) (encTuple (k' + 1)) := by
      apply polytime_tuple_mk
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ComputableInPolyTime.fst encUnary (encTuple k')
      · exact (polytime_tuple_eval j).comp (ComputableInPolyTime.snd encUnary (encTuple k'))
    change ComputableInPolyTime (fun m => (List.range m).flatMap fun head =>
      (allTuples k' m).map fun tail => Fin.cons head tail) encUnary (encList (encTuple (k' + 1)))
    refine ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.range ?_
    have hsub := ih.comp (ComputableInPolyTime.fst encUnary encUnary)
    refine ComputableInPolyTime.mapWithInput hsub ?_
    have hhd : ComputableInPolyTime (fun q : (ℕ × ℕ) × (Fin k' → ℕ) => q.1.2)
        (encPair (encPair encUnary encUnary) (encTuple k')) encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    exact hcons.comp (hhd.prod (ComputableInPolyTime.snd _ _))

private theorem polytime_isLegitimateCheck (k : ℕ) :
    ComputableInPolyTime
      (fun p : CSP Bool ℕ × (Fin k → ℕ) => isLegitimateCheck p.1 p.2)
      (encPair (encCSP encBool encNat) (encTuple k)) encBool := by
  unfold isLegitimateCheck
  refine ComputableInPolyTime.allConst (List.finRange k) fun a _ =>
    ComputableInPolyTime.allConst (List.finRange k) fun b _ => ?_
  by_cases hab : (a == b) = true
  · simp only [hab, ↓reduceIte]; exact ComputableInPolyTime.const true
  · simp only [hab, Bool.false_eq_true, ↓reduceIte]
    let encP := encPair (encCSP encBool encNat) (encTuple k)
    have hF : ComputableInPolyTime (fun p : CSP Bool ℕ × (Fin k → ℕ) => p.1)
        encP (encCSP encBool encNat) := ComputableInPolyTime.fst _ _
    have hUa : ComputableInPolyTime (fun p : CSP Bool ℕ × (Fin k → ℕ) => p.2 a) encP encUnary :=
      (polytime_tuple_eval a).comp (ComputableInPolyTime.snd _ _)
    have hUb : ComputableInPolyTime (fun p : CSP Bool ℕ × (Fin k → ℕ) => p.2 b) encP encUnary :=
      (polytime_tuple_eval b).comp (ComputableInPolyTime.snd _ _)
    have hscA : ComputableInPolyTime
        (fun p : CSP Bool ℕ × (Fin k → ℕ) => (p.1.getD (p.2 a) ⟨false, []⟩).scope)
        encP (encList encNat) :=
      encConstraint_scope_polyTime (ComputableInPolyTime.listGetDWithInput hF hUa ⟨false, []⟩)
    have hscB : ComputableInPolyTime
        (fun p : CSP Bool ℕ × (Fin k → ℕ) => (p.1.getD (p.2 b) ⟨false, []⟩).scope)
        encP (encList encNat) :=
      encConstraint_scope_polyTime (ComputableInPolyTime.listGetDWithInput hF hUb ⟨false, []⟩)
    have h1 : ComputableInPolyTime (fun p : CSP Bool ℕ × (Fin k → ℕ) => !(p.2 a == p.2 b))
        encP encBool :=
      ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.beq hUa hUb)
    have h2 : ComputableInPolyTime
        (fun p : CSP Bool ℕ × (Fin k → ℕ) =>
          (p.1.getD (p.2 a) ⟨false, []⟩).scope.all fun x =>
            !((p.1.getD (p.2 b) ⟨false, []⟩).scope.any fun y => y == x))
        encP encBool := by
      refine ComputableInPolyTime.allWithInput hscA ?_
      refine ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.anyWithInput (hscB.comp (ComputableInPolyTime.fst _ _)) ?_)
      exact ComputableInPolyTime.beq (ComputableInPolyTime.snd _ _)
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have h3 : ComputableInPolyTime
        (fun p : CSP Bool ℕ × (Fin k → ℕ) =>
          p.1.all fun e =>
            !(((p.1.getD (p.2 a) ⟨false, []⟩).scope.any fun x => e.scope.any fun z => z == x) &&
              ((p.1.getD (p.2 b) ⟨false, []⟩).scope.any fun y => e.scope.any fun z => z == y)))
        encP encBool := by
      refine ComputableInPolyTime.allWithInput hF ?_
      let encPE := encPair encP (encConstraint encBool encNat)
      have heSc : ComputableInPolyTime
          (fun q : (CSP Bool ℕ × (Fin k → ℕ)) × Constraint Bool ℕ => q.2.scope)
          encPE (encList encNat) :=
        encConstraint_scope_polyTime (ComputableInPolyTime.snd _ _)
      have hshare (c : Fin k)
          (hsc : ComputableInPolyTime
            (fun p : CSP Bool ℕ × (Fin k → ℕ) => (p.1.getD (p.2 c) ⟨false, []⟩).scope)
            encP (encList encNat)) :
          ComputableInPolyTime
            (fun q : (CSP Bool ℕ × (Fin k → ℕ)) × Constraint Bool ℕ =>
              (q.1.1.getD (q.1.2 c) ⟨false, []⟩).scope.any fun x =>
                q.2.scope.any fun z => z == x) encPE encBool :=
        ComputableInPolyTime.anyWithInput (hsc.comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.anyWithInput (heSc.comp (ComputableInPolyTime.fst _ _))
            (ComputableInPolyTime.beq (ComputableInPolyTime.snd _ _)
              ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))))
      exact ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.bool_and.comp ((hshare a hscA).prod (hshare b hscB)))
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (h1.prod h2)).prod h3)

private theorem polytime_matchOptionEdge {α Tag β : Type} [Finite Tag]
    {encIn : α ↪ List Bool} {encTag : Tag ↪ List Bool} {encβ : β ↪ List Bool}
    {tag : α → Tag} {i₁ i₂ : α → ℕ} (B b₁Idx b₂Idx : ℕ) (tab : Tag → Option β)
    (htag : ComputableInPolyTime tag encIn encTag)
    (hi₁ : ComputableInPolyTime i₁ encIn encUnary)
    (hi₂ : ComputableInPolyTime i₂ encIn encUnary) :
    ComputableInPolyTime
      (fun r => match tab (tag r) with
        | some tbl => [⟨i₁ r * B + b₁Idx, i₂ r * B + b₂Idx, tbl⟩]
        | none => ([] : List (Edge β)))
      encIn (encList (Edge.encoding encβ)) := by
  refine ComputableInPolyTime.finite_cases
    (branch := fun pat r => match tab pat with
      | some tbl => [(⟨i₁ r * B + b₁Idx, i₂ r * B + b₂Idx, tbl⟩ : Edge β)]
      | none => ([] : List (Edge β)))
    htag fun pat => ?_
  cases tab pat with
  | none => exact ComputableInPolyTime.const []
  | some tbl =>
    have hsrc : ComputableInPolyTime (fun r => i₁ r * B + b₁Idx) encIn encUnary :=
      ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_mul.comp (hi₁.prod (ComputableInPolyTime.const B))).prod
          (ComputableInPolyTime.const b₁Idx))
    have hdst : ComputableInPolyTime (fun r => i₂ r * B + b₂Idx) encIn encUnary :=
      ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_mul.comp (hi₂.prod (ComputableInPolyTime.const B))).prod
          (ComputableInPolyTime.const b₂Idx))
    have hcon : ComputableInPolyTime (fun _ : α => tbl) encIn encβ :=
      ComputableInPolyTime.const tbl
    have hedge : ComputableInPolyTime
        (fun r => (⟨i₁ r * B + b₁Idx, i₂ r * B + b₂Idx, tbl⟩ : Edge β))
        encIn (Edge.encoding encβ) :=
      Edge.isPolyTime_mk hsrc hdst hcon
    have hnil : ComputableInPolyTime (fun _ : α => ([] : List (Edge β)))
        encIn (encList (Edge.encoding encβ)) :=
      ComputableInPolyTime.const []
    exact ComputableInPolyTime.cons' hedge hnil

private theorem polytime_legitimateTuples (k : ℕ) :
    ComputableInPolyTime (legitimateTuples k)
      (encCSP encBool encNat) (encList (encTuple k)) := by
  unfold legitimateTuples
  exact ComputableInPolyTime.filterWithInput
    ((polytime_allTuples k).comp (ComputableInPolyTime.length_list (encConstraint encBool encNat)))
    (polytime_isLegitimateCheck k)

private theorem polytime_quadFlatMap {FType PType Tag ι β : Type} [Finite Tag]
    {encF : FType ↪ List Bool} {encP : PType ↪ List Bool}
    {encTag : Tag ↪ List Bool} {encβ : β ↪ List Bool}
    {list : FType → List (PType × ℕ)} {tag : FType → PType → PType → Tag}
    (hlist : ComputableInPolyTime list encF (encList (encPair encP encUnary)))
    (htag0 : ComputableInPolyTime (fun q : FType × PType × PType => tag q.1 q.2.1 q.2.2)
      (encPair encF (encPair encP encP)) encTag)
    (B : ℕ) (blocks : List (ι × ℕ)) (tab : Tag × ι × ι → Option β) :
    ComputableInPolyTime
      (fun F : FType =>
        (list F).flatMap fun p₁ =>
          (list F).flatMap fun p₂ =>
            blocks.flatMap fun b₁ =>
              blocks.flatMap fun b₂ =>
                match tab (tag F p₁.1 p₂.1, b₁.1, b₂.1) with
                | some tbl => [(⟨p₁.2 * B + b₁.2, p₂.2 * B + b₂.2, tbl⟩ : Edge β)]
                | none => [])
      encF (encList (Edge.encoding encβ)) := by
  let encPU := encPair encP encUnary
  let encFP := encPair encF encPU
  let encCtx := encPair encFP encPU
  let R := (FType × (PType × ℕ)) × (PType × ℕ)
  have hF : ComputableInPolyTime (fun r : R => r.1.1) encCtx encF :=
    (ComputableInPolyTime.fst encF encPU).comp (ComputableInPolyTime.fst encFP encPU)
  have hU1 : ComputableInPolyTime (fun r : R => r.1.2.1) encCtx encP :=
    (ComputableInPolyTime.fst encP encUnary).comp
      ((ComputableInPolyTime.snd encF encPU).comp (ComputableInPolyTime.fst encFP encPU))
  have hU2 : ComputableInPolyTime (fun r : R => r.2.1) encCtx encP :=
    (ComputableInPolyTime.fst encP encUnary).comp (ComputableInPolyTime.snd encFP encPU)
  have htag : ComputableInPolyTime (fun r : R => tag r.1.1 r.1.2.1 r.2.1) encCtx encTag :=
    htag0.comp (hF.prod (hU1.prod hU2))
  have hi1 : ComputableInPolyTime (fun r : R => r.1.2.2) encCtx encUnary :=
    (ComputableInPolyTime.snd encP encUnary).comp
      ((ComputableInPolyTime.snd encF encPU).comp (ComputableInPolyTime.fst encFP encPU))
  have hi2 : ComputableInPolyTime (fun r : R => r.2.2) encCtx encUnary :=
    (ComputableInPolyTime.snd encP encUnary).comp (ComputableInPolyTime.snd encFP encPU)
  exact ComputableInPolyTime.flatMapWithInput hlist
    (ComputableInPolyTime.flatMapWithInput (hlist.comp (ComputableInPolyTime.fst encF encPU))
      (ComputableInPolyTime.flatMapConst blocks fun b₁ _ =>
        ComputableInPolyTime.flatMapConst blocks fun b₂ _ =>
          polytime_matchOptionEdge B b₁.2 b₂.2 (fun pat => tab (pat, b₁.1, b₂.1)) htag hi1 hi2))

/-- **Polynomial-time computability of `mainReductionGraph k ℓ`** for fixed constants `(k, ℓ)`. -/
theorem computableInPolyTime_mainReductionGraph (k ℓ : ℕ) :
    ComputableInPolyTime (mainReductionGraph k ℓ)
      (encCSP encBool encNat) (Cslib.PCP.Encoded.Graph.encoding encConstraintTable) := by
  have hverts : ComputableInPolyTime (fun F : CSP Bool ℕ => (mainReductionGraph k ℓ F).vertices)
      (encCSP encBool encNat) encUnary :=
    ComputableInPolyTime.unary_mul.comp
      (((ComputableInPolyTime.length_list (encTuple k)).comp (polytime_legitimateTuples k)).prod
        (ComputableInPolyTime.const (blockVerticesList k ℓ).length))
  have hlegZip : ComputableInPolyTime (fun F : CSP Bool ℕ => (legitimateTuples k F).zipIdx)
      (encCSP encBool encNat) (encList (encPair (encTuple k) encUnary)) :=
    (ComputableInPolyTime.zipIdx (encTuple k)).comp (polytime_legitimateTuples k)
  have hedges : ComputableInPolyTime (fun F : CSP Bool ℕ => (mainReductionGraph k ℓ F).edges)
      (encCSP encBool encNat) (encList (Edge.encoding encConstraintTable)) := by
    convert polytime_quadFlatMap (encβ := encConstraintTable)
      (tag := fun F U₁ U₂ => tuplePattern F U₁ U₂)
      hlegZip (polytime_tuplePattern k) (blockVerticesList k ℓ).length
      (blockVerticesList k ℓ).zipIdx patternEdgeTable using 1
    funext F; unfold mainReductionGraph; dsimp only
    congr 1; funext p₁; congr 1; funext p₂; congr 1; funext b₁; congr 1; funext b₂
    cases patternEdgeTable (tuplePattern F p₁.1 p₂.1, b₁.1, b₂.1) <;> rfl
  exact Cslib.PCP.Encoded.Graph.isPolyTime_mk hverts hedges

/-! ### Decoding vertices and edges of `mainReductionGraph` -/

/-- Helper characterizing membership in `l.zipIdx`. -/
theorem mem_zipIdx_iff_getElem {α : Type*} {l : List α} {x : α} {i : ℕ} :
    (x, i) ∈ l.zipIdx ↔ ∃ hi : i < l.length, l[i]'hi = x := by
  rw [List.mem_zipIdx_iff_getElem?]
  constructor
  · intro h
    have hi : i < l.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h; cases h
    exact ⟨hi, Option.some.inj (by rwa [List.getElem?_eq_getElem hi] at h)⟩
  · rintro ⟨hi, rfl⟩; simp [List.getElem?_eq_getElem hi]

/-- Decode a vertex index `v < (mainReductionGraph k ℓ F).vertices` into its legitimate `k`-tuple
`Fin k → Fin F.length` and block subspace `BlockVertex k ℓ`. -/
@[expose] noncomputable def decodeMainVertex {k ℓ : ℕ} {F : CSP Bool ℕ}
    (v : Fin (mainReductionGraph k ℓ F).vertices) :
    {U : Fin k → Fin F.length // IsLegitimate F U} × BlockVertex k ℓ :=
  let leg := legitimateTuples k F
  let blocks := blockVerticesList k ℓ
  let B := blocks.length
  have hB : 0 < B := by
    by_contra h0; have hB0 : B = 0 := by omega
    have hv : v.1 < leg.length * B := v.2
    rw [hB0, mul_zero] at hv; omega
  have hu : v.1 / B < leg.length := (Nat.div_lt_iff_lt_mul hB).2 v.2
  have hs : v.1 % B < B := Nat.mod_lt v.1 hB
  let Uraw := leg[v.1 / B]'hu
  have hmem : Uraw ∈ leg := List.getElem_mem hu
  have hspec := mem_legitimateTuples_iff.1 hmem
  (⟨fun i => ⟨Uraw i, hspec.choose i⟩, hspec.choose_spec⟩, blocks[v.1 % B]'hs)

/-- Vertex count of `mainReductionGraph k ℓ F`. -/
theorem mainReductionGraph_vertices (k ℓ : ℕ) (F : CSP Bool ℕ) :
    (mainReductionGraph k ℓ F).vertices =
      (legitimateTuples k F).length * (blockVerticesList k ℓ).length := rfl

/-- First component of `decodeMainVertex`. -/
theorem decodeMainVertex_fst_val {k ℓ : ℕ} {F : CSP Bool ℕ}
    (v : Fin (mainReductionGraph k ℓ F).vertices) (i : Fin k)
    (hu : v.1 / (blockVerticesList k ℓ).length < (legitimateTuples k F).length) :
    ((decodeMainVertex v).1.1 i).1 =
      ((legitimateTuples k F)[v.1 / (blockVerticesList k ℓ).length]'hu) i := rfl

/-- Second component of `decodeMainVertex`. -/
theorem decodeMainVertex_snd {k ℓ : ℕ} {F : CSP Bool ℕ}
    (v : Fin (mainReductionGraph k ℓ F).vertices)
    (hs : v.1 % (blockVerticesList k ℓ).length < (blockVerticesList k ℓ).length) :
    (decodeMainVertex v).2 = (blockVerticesList k ℓ)[v.1 % (blockVerticesList k ℓ).length]'hs := rfl

/-- Exact characterization of edges in `mainReductionGraph k ℓ F` in terms of decoded vertices and
ambient linear algebra! -/
theorem mem_mainReductionGraph_edges_iff {F : CSP Bool ℕ} (hreg : IsRegularThreeLin 5 F)
    {k ℓ : ℕ} {e : Edge (Fin (2 ^ ℓ) → Fin (2 ^ ℓ) → Bool)} :
    e ∈ (mainReductionGraph k ℓ F).edges ↔
      ∃ (hu : e.src < (mainReductionGraph k ℓ F).vertices)
        (hv : e.dst < (mainReductionGraph k ℓ F).vertices),
        let d₁ := decodeMainVertex ⟨e.src, hu⟩
        let d₂ := decodeMainVertex ⟨e.dst, hv⟩
        let W₁ := d₁.2.1.map (embedU hreg.1 d₁.1.1)
        let W₂ := d₂.2.1.map (embedU hreg.1 d₂.1.1)
        let dA := Module.finrank (ZMod 2) ↥(W₁ ⊔ sideSpaceU hreg.1 d₂.1.1)
        let dZ := Module.finrank (ZMod 2) ↥(W₁ ⊔ W₂)
        (dA = dZ ∨ dA + 1 = dZ) ∧
        e.constraint = fun c₁ c₂ =>
          @decide (MainConstraintRel hreg.1 d₁.1.2 d₂.1.2 d₁.2 d₂.2 c₁ c₂)
            (Classical.propDecidable _) := by
  classical
  set leg := legitimateTuples k F
  set blocks := blockVerticesList k ℓ
  set B := blocks.length
  constructor
  · intro he
    simp only [mainReductionGraph, List.mem_flatMap] at he
    obtain ⟨p₁, hp₁, p₂, hp₂, b₁, hb₁, b₂, hb₂, hmatch⟩ := he
    obtain ⟨hi₁, hget₁⟩ := mem_zipIdx_iff_getElem.1 hp₁
    obtain ⟨hi₂, hget₂⟩ := mem_zipIdx_iff_getElem.1 hp₂
    obtain ⟨hj₁, hgetb₁⟩ := mem_zipIdx_iff_getElem.1 hb₁
    obtain ⟨hj₂, hgetb₂⟩ := mem_zipIdx_iff_getElem.1 hb₂
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hj₁
    cases htab : patternEdgeTable (tuplePattern F p₁.1 p₂.1, b₁.1, b₂.1) with
    | none => rw [htab] at hmatch; simp at hmatch
    | some tbl =>
      rw [htab] at hmatch
      simp only [List.mem_singleton] at hmatch
      subst hmatch
      have hu : p₁.2 * B + b₁.2 < leg.length * B := by
        calc p₁.2 * B + b₁.2 < p₁.2 * B + B := Nat.add_lt_add_left hj₁ _
          _ = (p₁.2 + 1) * B := by ring
          _ ≤ leg.length * B := Nat.mul_le_mul_right B hi₁
      have hv : p₂.2 * B + b₂.2 < leg.length * B := by
        calc p₂.2 * B + b₂.2 < p₂.2 * B + B := Nat.add_lt_add_left hj₂ _
          _ = (p₂.2 + 1) * B := by ring
          _ ≤ leg.length * B := Nat.mul_le_mul_right B hi₂
      refine ⟨hu, hv, ?_⟩
      have hdiv1 : (p₁.2 * B + b₁.2) / B = p₁.2 := by
        rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt hj₁, add_zero]
      have hmod1 : (p₁.2 * B + b₁.2) % B = b₁.2 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj₁]
      have hdiv2 : (p₂.2 * B + b₂.2) / B = p₂.2 := by
        rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt hj₂, add_zero]
      have hmod2 : (p₂.2 * B + b₂.2) % B = b₂.2 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj₂]
      set d₁ := decodeMainVertex ⟨p₁.2 * B + b₁.2, hu⟩
      set d₂ := decodeMainVertex ⟨p₂.2 * B + b₂.2, hv⟩
      have hd1_U : (fun i => (d₁.1.1 i).1) = p₁.1 := by
        change leg[(p₁.2 * B + b₁.2) / B]'((Nat.div_lt_iff_lt_mul hB).2 hu) = p₁.1
        rw [← hget₁]; congr 1
      have hd2_U : (fun i => (d₂.1.1 i).1) = p₂.1 := by
        change leg[(p₂.2 * B + b₂.2) / B]'((Nat.div_lt_iff_lt_mul hB).2 hv) = p₂.1
        rw [← hget₂]; congr 1
      have hd1_S : d₁.2 = b₁.1 := by
        change blocks[(p₁.2 * B + b₁.2) % B]'(Nat.mod_lt _ hB) = b₁.1
        rw [← hgetb₁]; congr 1
      have hd2_S : d₂.2 = b₂.1 := by
        change blocks[(p₂.2 * B + b₂.2) % B]'(Nat.mod_lt _ hB) = b₂.1
        rw [← hgetb₂]; congr 1
      have hamb := patternEdgeTable_eq_ambient hreg d₁.1.2 d₂.1.2 d₁.2 d₂.2
      dsimp only at hamb
      have hlhs : patternEdgeTable
          (tuplePattern F (fun i => (d₁.1.1 i).1) (fun i => (d₂.1.1 i).1), d₁.2, d₂.2) =
          some tbl := by rw [hd1_U, hd2_U, hd1_S, hd2_S, htab]
      rw [hlhs] at hamb
      split_ifs at hamb with hcond
      exact ⟨hcond, Option.some.inj hamb⟩
  · rintro ⟨hu, hv, hcond, hcon⟩
    have hB : 0 < B := by
      by_contra h0; have hB0 : B = 0 := by omega
      have hu' : e.src < leg.length * B := hu
      rw [hB0, mul_zero] at hu'; omega
    have hi₁ : e.src / B < leg.length := (Nat.div_lt_iff_lt_mul hB).2 hu
    have hj₁ : e.src % B < B := Nat.mod_lt e.src hB
    have hi₂ : e.dst / B < leg.length := (Nat.div_lt_iff_lt_mul hB).2 hv
    have hj₂ : e.dst % B < B := Nat.mod_lt e.dst hB
    set d₁ := decodeMainVertex ⟨e.src, hu⟩
    set d₂ := decodeMainVertex ⟨e.dst, hv⟩
    have hp₁ : (leg[e.src / B]'hi₁, e.src / B) ∈ leg.zipIdx := mem_zipIdx_iff_getElem.2 ⟨hi₁, rfl⟩
    have hp₂ : (leg[e.dst / B]'hi₂, e.dst / B) ∈ leg.zipIdx := mem_zipIdx_iff_getElem.2 ⟨hi₂, rfl⟩
    have hb₁ : (blocks[e.src % B]'hj₁, e.src % B) ∈ blocks.zipIdx :=
      mem_zipIdx_iff_getElem.2 ⟨hj₁, rfl⟩
    have hb₂ : (blocks[e.dst % B]'hj₂, e.dst % B) ∈ blocks.zipIdx :=
      mem_zipIdx_iff_getElem.2 ⟨hj₂, rfl⟩
    have hamb := patternEdgeTable_eq_ambient hreg d₁.1.2 d₂.1.2 d₁.2 d₂.2
    simp only [hcond, ↓reduceIte] at hamb
    have hlhs : patternEdgeTable (tuplePattern F (leg[e.src / B]'hi₁) (leg[e.dst / B]'hi₂),
        blocks[e.src % B]'hj₁, blocks[e.dst % B]'hj₂) =
        some (fun c₁ c₂ => decide (MainConstraintRel hreg.1 d₁.1.2 d₂.1.2 d₁.2 d₂.2 c₁ c₂)) := hamb
    simp only [mainReductionGraph, List.mem_flatMap]
    refine ⟨_, hp₁, _, hp₂, _, hb₁, _, hb₂, ?_⟩
    rw [hlhs]; simp only [List.mem_singleton]
    have hsrc_eq : e.src / B * B + e.src % B = e.src := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    have hdst_eq : e.dst / B * B + e.dst % B = e.dst := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    cases e; simp only at hsrc_eq hdst_eq hcon ⊢; rw [hsrc_eq, hdst_eq, hcon]

/-! ### Section 7: `mainReductionGraph k ℓ F` is a Transitive 2-to-2 Game -/

/-- **Section 7**: For every `5`-regular linear `3`-Lin instance `F`, `mainReductionGraph k ℓ F`
satisfies all axioms of `IsTransitiveTwoToTwo` (Definition 1.4). -/
theorem isTransitiveTwoToTwo_mainReductionGraph {F : CSP Bool ℕ} (hreg : IsRegularThreeLin 5 F)
    (k ℓ : ℕ) :
    IsTransitiveTwoToTwo (mainReductionGraph k ℓ F) where
  wellFormed := by
    intro e he
    obtain ⟨hu, hv, _, _⟩ := (mem_mainReductionGraph_edges_iff hreg).1 he
    exact ⟨hu, hv⟩
  unique_constraint := by
    intro e₁ he₁ e₂ he₂ hsrc hdst
    obtain ⟨hu₁, hv₁, _, hcon₁⟩ := (mem_mainReductionGraph_edges_iff hreg).1 he₁
    obtain ⟨hu₂, hv₂, _, hcon₂⟩ := (mem_mainReductionGraph_edges_iff hreg).1 he₂
    have hfin1 : (⟨e₁.src, hu₁⟩ : Fin (mainReductionGraph k ℓ F).vertices) = ⟨e₂.src, hu₂⟩ :=
      Fin.ext hsrc
    have hfin2 : (⟨e₁.dst, hv₁⟩ : Fin (mainReductionGraph k ℓ F).vertices) = ⟨e₂.dst, hv₂⟩ :=
      Fin.ext hdst
    rw [hcon₁, hcon₂, hfin1, hfin2]
  one_or_two := by
    intro e he
    obtain ⟨hu, hv, hcond, hcon⟩ := (mem_mainReductionGraph_edges_iff hreg).1 he
    rw [hcon]
    have hd := mainConstraintRel_isDToD hreg (decodeMainVertex ⟨e.src, hu⟩).1.2
      (decodeMainVertex ⟨e.dst, hv⟩).1.2 (decodeMainVertex ⟨e.src, hu⟩).2
      (decodeMainVertex ⟨e.dst, hv⟩).2
    rcases hcond with h1 | h2
    · exact Or.inl (hd.1 h1)
    · exact Or.inr (hd.2 h2)
  symm_edges := by
    classical
    intro e he
    obtain ⟨hu, hv, hcond, hcon⟩ := (mem_mainReductionGraph_edges_iff hreg).1 he
    set d₁ := decodeMainVertex ⟨e.src, hu⟩; set d₂ := decodeMainVertex ⟨e.dst, hv⟩
    set W₁ := d₁.2.1.map (embedU hreg.1 d₁.1.1); set W₂ := d₂.2.1.map (embedU hreg.1 d₂.1.1)
    have hdimA : Module.finrank (ZMod 2) ↥(W₁ ⊔ sideSpaceU hreg.1 d₂.1.1) =
        Module.finrank (ZMod 2) ↥(W₂ ⊔ sideSpaceU hreg.1 d₁.1.1) := by
      rw [lemma_4_3_dim_sum hreg d₁.1.2 d₂.1.2 d₁.2, lemma_4_3_dim_sum hreg d₂.1.2 d₁.1.2 d₂.2,
        Finset.inter_comm]
    have hdimZ : Module.finrank (ZMod 2) ↥(W₁ ⊔ W₂) = Module.finrank (ZMod 2) ↥(W₂ ⊔ W₁) := by
      rw [sup_comm]
    have hcond' : Module.finrank (ZMod 2) ↥(W₂ ⊔ sideSpaceU hreg.1 d₁.1.1) =
        Module.finrank (ZMod 2) ↥(W₂ ⊔ W₁) ∨
        Module.finrank (ZMod 2) ↥(W₂ ⊔ sideSpaceU hreg.1 d₁.1.1) + 1 =
        Module.finrank (ZMod 2) ↥(W₂ ⊔ W₁) := by rw [← hdimA, ← hdimZ]; exact hcond
    let e' : Edge (Fin (2 ^ ℓ) → Fin (2 ^ ℓ) → Bool) :=
      ⟨e.dst, e.src, fun c₂ c₁ =>
        @decide (MainConstraintRel hreg.1 d₂.1.2 d₁.1.2 d₂.2 d₁.2 c₂ c₁)
          (Classical.propDecidable _)⟩
    refine ⟨e', (mem_mainReductionGraph_edges_iff hreg).2 ⟨hv, hu, hcond', rfl⟩, rfl, rfl, ?_⟩
    intro a b; rw [hcon]; simp only [e', decide_eq_decide]
    constructor <;> rintro ⟨β, h1, h2⟩ <;>
      exact ⟨β.comp (LinearEquiv.ofEq _ _ (sup_comm _ _)).toLinearMap,
        fun x hx => h2 x hx, fun x hx => h1 x hx⟩
  trans_edges := by
    classical
    intro e₁ he₁ e₂ he₂ hmid h1to1
    obtain ⟨hu₁, hv₁, hcond₁, hcon₁⟩ := (mem_mainReductionGraph_edges_iff hreg).1 he₁
    obtain ⟨hu₂, hv₂, hcond₂, hcon₂⟩ := (mem_mainReductionGraph_edges_iff hreg).1 he₂
    have hv1u2 : (⟨e₁.dst, hv₁⟩ : Fin (mainReductionGraph k ℓ F).vertices) = ⟨e₂.src, hu₂⟩ :=
      Fin.ext hmid
    set d₁ := decodeMainVertex ⟨e₁.src, hu₁⟩; set d₂ := decodeMainVertex ⟨e₁.dst, hv₁⟩
    set d₃ := decodeMainVertex ⟨e₂.dst, hv₂⟩
    have hd2_eq : decodeMainVertex ⟨e₂.src, hu₂⟩ = d₂ := by rw [← hv1u2]
    set W₁ := d₁.2.1.map (embedU hreg.1 d₁.1.1); set W₂ := d₂.2.1.map (embedU hreg.1 d₂.1.1)
    set W₃ := d₃.2.1.map (embedU hreg.1 d₃.1.1)
    have h12_eq : Module.finrank (ZMod 2) ↥(W₁ ⊔ sideSpaceU hreg.1 d₂.1.1) =
        Module.finrank (ZMod 2) ↥(W₁ ⊔ W₂) := by
      rcases hcond₁ with h1 | h2
      · exact h1
      · exfalso
        have h2rel := (mainConstraintRel_isDToD hreg d₁.1.2 d₂.1.2 d₁.2 d₂.2).2 h2
        rw [← hcon₁] at h2rel
        have : Nonempty (Fin (2 ^ ℓ)) := ⟨⟨0, Nat.pow_pos (by omega)⟩⟩
        exact not_isDToDRel_one_and_two h1to1 h2rel
    have h71 := lemma_7_1_transitivity_type hreg d₁.1.2 d₂.1.2 d₃.1.2 d₁.2 d₂.2 d₃.2 h12_eq
    have hcond₂' : Module.finrank (ZMod 2) ↥(W₂ ⊔ sideSpaceU hreg.1 d₃.1.1) =
        Module.finrank (ZMod 2) ↥(W₂ ⊔ W₃) ∨
        Module.finrank (ZMod 2) ↥(W₂ ⊔ sideSpaceU hreg.1 d₃.1.1) + 1 =
        Module.finrank (ZMod 2) ↥(W₂ ⊔ W₃) :=
      Eq.mp (congrArg (fun x : {U : Fin k → Fin F.length // IsLegitimate F U} × BlockVertex k ℓ =>
        Module.finrank (ZMod 2) ↥(x.2.1.map (embedU hreg.1 x.1.1) ⊔ sideSpaceU hreg.1 d₃.1.1) =
          Module.finrank (ZMod 2) ↥(x.2.1.map (embedU hreg.1 x.1.1) ⊔ W₃) ∨
        Module.finrank (ZMod 2) ↥(x.2.1.map (embedU hreg.1 x.1.1) ⊔ sideSpaceU hreg.1 d₃.1.1) + 1 =
          Module.finrank (ZMod 2) ↥(x.2.1.map (embedU hreg.1 x.1.1) ⊔ W₃)) hd2_eq) hcond₂
    have hcond₃ : Module.finrank (ZMod 2) ↥(W₁ ⊔ sideSpaceU hreg.1 d₃.1.1) =
        Module.finrank (ZMod 2) ↥(W₁ ⊔ W₃) ∨
        Module.finrank (ZMod 2) ↥(W₁ ⊔ sideSpaceU hreg.1 d₃.1.1) + 1 =
        Module.finrank (ZMod 2) ↥(W₁ ⊔ W₃) :=
      hcond₂'.elim (fun h1 => Or.inl (h71.1 h1)) (fun h2 => Or.inr (h71.2 h2))
    let e₃ : Edge (Fin (2 ^ ℓ) → Fin (2 ^ ℓ) → Bool) :=
      ⟨e₁.src, e₂.dst, fun c₁ c₃ =>
        @decide (MainConstraintRel hreg.1 d₁.1.2 d₃.1.2 d₁.2 d₃.2 c₁ c₃)
          (Classical.propDecidable _)⟩
    have he₃ : e₃ ∈ (mainReductionGraph k ℓ F).edges :=
      (mem_mainReductionGraph_edges_iff hreg).2 ⟨hu₁, hv₂, hcond₃, rfl⟩
    have hcon₂' : e₂.constraint = fun c₂ c₃ =>
        @decide (MainConstraintRel hreg.1 d₂.1.2 d₃.1.2 d₂.2 d₃.2 c₂ c₃)
          (Classical.propDecidable _) :=
      Eq.mp (congrArg (fun x : {U : Fin k → Fin F.length // IsLegitimate F U} × BlockVertex k ℓ =>
        e₂.constraint = fun c₂ c₃ =>
          @decide (MainConstraintRel hreg.1 x.1.2 d₃.1.2 x.2 d₃.2 c₂ c₃)
            (Classical.propDecidable _)) hd2_eq) hcon₂
    have hd23 := mainConstraintRel_isDToD hreg d₂.1.2 d₃.1.2 d₂.2 d₃.2
    have hd13 := mainConstraintRel_isDToD hreg d₁.1.2 d₃.1.2 d₁.2 d₃.2
    have : Nonempty (Fin (2 ^ ℓ)) := ⟨⟨0, Nat.pow_pos (by omega)⟩⟩
    refine ⟨e₃, he₃, rfl, rfl, ?_, ?_, ?_⟩
    · rw [hcon₂']
      rcases hcond₂' with h1 | h2
      · exact ⟨fun _ => hd23.1 h1, fun _ => hd13.1 (h71.1 h1)⟩
      · exact ⟨fun h => absurd h (fun h' => not_isDToDRel_one_and_two h' (hd13.2 (h71.2 h2))),
          fun h => absurd h (fun h' => not_isDToDRel_one_and_two h' (hd23.2 h2))⟩
    · rw [hcon₂']
      rcases hcond₂' with h1 | h2
      · exact ⟨fun h => absurd (hd13.1 (h71.1 h1)) (fun h' => not_isDToDRel_one_and_two h' h),
          fun h => absurd (hd23.1 h1) (fun h' => not_isDToDRel_one_and_two h' h)⟩
      · exact ⟨fun _ => hd23.2 h2, fun _ => hd13.2 (h71.2 h2)⟩
    · intro a b c hab hbc
      rw [hcon₁, decide_eq_true_eq] at hab
      rw [hcon₂', decide_eq_true_eq] at hbc
      exact decide_eq_true (lemma_7_2_transitivity_comp hreg d₁.1.2 d₂.1.2 d₃.1.2
        d₁.2 d₂.2 d₃.2 h12_eq hab hbc)

/-! ### Section 4.3: Completeness of `mainReductionGraph` -/

/-- Parity evaluation of an `F`-equation matches the `ZMod 2` sum over its `Nodup` scope. -/
private theorem paritySem_eval_eq_zmod_sum {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup) (σ : ℕ → Bool) (e : Fin F.length) :
    Constraint.eval CSP.paritySem σ F[e.1] = true ↔
      ∑ v : ThreeLinVar F, eqIndicator h3 e v * (if σ v.1 then (1 : ZMod 2) else 0) =
        if F[e.1].rel then 1 else 0 := by
  classical
  have hmem_var (x : ℕ) (hx : x ∈ F[e.1].scope) : x ∈ F.vars.toFinset :=
    List.mem_toFinset.2 (List.mem_flatMap.2 ⟨F[e.1], List.getElem_mem e.2, hx⟩)
  have hsum : ∑ v : ThreeLinVar F, eqIndicator h3 e v * (if σ v.1 then (1 : ZMod 2) else 0) =
      ∑ x ∈ F[e.1].scope.toFinset, if σ x then (1 : ZMod 2) else 0 := by
    have hfilt : (Finset.univ.filter fun v : ThreeLinVar F => v.1 ∈ F[e.1].scope) =
        F[e.1].scope.toFinset.attach.image fun x =>
          (⟨x.1, hmem_var x.1 (List.mem_toFinset.1 x.2)⟩ : ThreeLinVar F) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · intro hv; exact ⟨v.1, List.mem_toFinset.2 hv, Subtype.ext rfl⟩
      · rintro ⟨x, hx, hxv⟩; rw [← congrArg Subtype.val hxv]; exact List.mem_toFinset.1 hx
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun v : ThreeLinVar F => v.1 ∈ F[e.1].scope)]
    have hzero : ∑ v ∈ Finset.univ.filter (fun v : ThreeLinVar F => v.1 ∉ F[e.1].scope),
        eqIndicator h3 e v * (if σ v.1 then (1 : ZMod 2) else 0) = 0 :=
      Finset.sum_eq_zero fun v hv => by simp [eqIndicator_apply, (Finset.mem_filter.1 hv).2]
    rw [hzero, add_zero, hfilt,
      Finset.sum_image
        (f := fun v : ThreeLinVar F => eqIndicator h3 e v * (if σ v.1 then (1 : ZMod 2) else 0))
        (g := fun x : {x // x ∈ F[e.1].scope.toFinset} =>
          (⟨x.1, hmem_var x.1 (List.mem_toFinset.1 x.2)⟩ : ThreeLinVar F))
        (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : ThreeLinVar F → ℕ) h))]
    calc ∑ x ∈ F[e.1].scope.toFinset.attach,
          eqIndicator h3 e ⟨x.1, hmem_var x.1 (List.mem_toFinset.1 x.2)⟩ *
            (if σ x.1 then (1 : ZMod 2) else 0)
        = ∑ x ∈ F[e.1].scope.toFinset.attach, if σ x.1 then (1 : ZMod 2) else 0 :=
          Finset.sum_congr rfl fun x _ => by simp [eqIndicator_apply, List.mem_toFinset.1 x.2]
      _ = ∑ x ∈ F[e.1].scope.toFinset, if σ x then (1 : ZMod 2) else 0 :=
          Finset.sum_attach F[e.1].scope.toFinset (fun x => if σ x then (1 : ZMod 2) else 0)
  rw [hsum]
  have hnod : F[e.1].scope.Nodup := (h3 F[e.1] (List.getElem_mem e.2)).2
  have hxor_sum : ∀ (l : List ℕ), l.Nodup →
      (∑ x ∈ l.toFinset, if σ x then (1 : ZMod 2) else 0) =
        if (l.map σ).foldl xor false then 1 else 0 := by
    intro l; induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      rw [List.toFinset_cons, Finset.sum_insert (by simp only [List.mem_toFinset]; exact hnd.1),
        ih hnd.2, List.map_cons, List.foldl_cons]
      have hfold : ∀ (bs : List Bool) (init : Bool),
          bs.foldl xor init = xor init (bs.foldl xor false) := by
        intro bs; induction bs with
        | nil => intro init; cases init <;> rfl
        | cons b ts ihb =>
          intro init
          rw [List.foldl_cons, ihb (xor init b), List.foldl_cons, ihb (xor false b)]
          cases init <;> cases b <;> cases ts.foldl xor false <;> rfl
      rw [hfold (t.map σ) (xor false (σ a))]
      cases σ a <;> cases (t.map σ).foldl xor false <;> decide
  rw [hxor_sum _ hnod]
  simp only [Constraint.eval, CSP.paritySem, beq_iff_eq]
  cases ((F[e.1].scope.map σ).foldl xor false) <;> cases F[e.1].rel <;> decide

/-- **Section 4.3 (Completeness)**: If `F` is a nonempty `5`-regular `3`-Lin instance with
`450 * k^2 ≤ F.length`, `ℓ ≤ 2 * k`, `2 * k * ε ≤ δ`, and `F.unsatVal CSP.paritySem ≤ ε`, then
`mainReductionGraph k ℓ F` has positive vertex count and admits a `(1, 1 - δ)`-coloring! -/
theorem mainReductionGraph_completeness {F : CSP Bool ℕ} (hF : F ≠ [])
    (hreg : IsRegularThreeLin 5 F) {k ℓ : ℕ} (hℓ : ℓ ≤ 2 * k)
    (hFlen : 450 * k ^ 2 ≤ F.length) {ε δ : ℝ} (hε : 0 ≤ ε) (h2kε : 2 * (k : ℝ) * ε ≤ δ)
    (hunsat : F.unsatVal CSP.paritySem ≤ ε) :
    0 < (mainReductionGraph k ℓ F).vertices ∧
      HasJDColoring (mainReductionGraph k ℓ F) 1 (1 - δ) := by
  classical
  set leg := legitimateTuples k F
  set blocks := blockVerticesList k ℓ
  set B := blocks.length
  have hB : 0 < B := blockVerticesList_length_pos hℓ
  have hFpos : 0 < F.length := List.length_pos_of_ne_nil hF
  -- Step 1: Lower bound `leg.length ≥ F.length^k / 2` (using `card_nonLegitimate_le`)!
  have hleg_card : leg.length =
      (Finset.univ.filter fun U : Fin k → Fin F.length => IsLegitimate F U).card := by
    rw [← List.toFinset_card_of_nodup (legitimateTuples_nodup k F)]
    refine Finset.card_bij (fun U hU => fun i =>
        ⟨U i, (mem_legitimateTuples_iff.1 (List.mem_toFinset.1 hU)).choose i⟩) ?_ ?_ ?_
    · intro U hU
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (mem_legitimateTuples_iff.1 (List.mem_toFinset.1 hU)).choose_spec⟩
    · intro U₁ _ U₂ _ h
      funext i; exact congrArg Fin.val (congrFun h i)
    · intro U hU
      refine ⟨fun i => (U i).1, List.mem_toFinset.2 (mem_legitimateTuples_iff.2
        ⟨fun i => (U i).2, (Finset.mem_filter.1 hU).2⟩), funext fun i => Fin.ext rfl⟩
  have hnonleg : (Finset.univ.filter fun U : Fin k → Fin F.length => ¬ IsLegitimate F U).card ≤
      225 * k ^ 2 * F.length ^ (k - 1) := by
    convert card_nonLegitimate_le hF hreg k
  have htot : (Finset.univ.filter fun U : Fin k → Fin F.length => IsLegitimate F U).card +
      (Finset.univ.filter fun U : Fin k → Fin F.length => ¬ IsLegitimate F U).card =
      F.length ^ k := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hleg_ge_half : F.length ^ k ≤ 2 * leg.length := by
    rw [hleg_card]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, Nat.le_zero] at hnonleg
      simp only [pow_zero] at htot ⊢
      omega
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hpow : F.length ^ k = F.length * F.length ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
      have hbad2 : 2 * (225 * k ^ 2 * F.length ^ (k - 1)) ≤ F.length ^ k := by
        rw [hpow]
        calc 2 * (225 * k ^ 2 * F.length ^ (k - 1)) = (450 * k ^ 2) * F.length ^ (k - 1) := by ring
          _ ≤ F.length * F.length ^ (k - 1) := Nat.mul_le_mul_right _ hFlen
      omega
  have hleg_pos : 0 < leg.length := by
    have hpow_pos : 0 < F.length ^ k := Nat.pow_pos hFpos
    omega
  have hV_pos : 0 < (mainReductionGraph k ℓ F).vertices := Nat.mul_pos hleg_pos hB
  -- Step 2: Obtain optimal assignment `σ` with `countUnsat ≤ ε * F.length`.
  obtain ⟨σ, hσ⟩ := CSP.exists_countUnsat_div_eq_unsatVal CSP.paritySem F
  set uCnt := F.countP (fun c => !Constraint.eval CSP.paritySem σ c)
  have huCnt_le : (uCnt : ℝ) ≤ ε * F.length := by
    have h1 : (uCnt : ℝ) / F.length ≤ ε := hσ.trans_le hunsat
    exact (div_le_iff₀ (Nat.cast_pos.2 hFpos)).1 h1
  -- Linear functional `φ_σ : AmbientSpace F →ₗ[ZMod 2] ZMod 2` induced by `σ`!
  let φ : AmbientSpace F →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => ∑ v : ThreeLinVar F, x v * (if σ v.1 then 1 else 0)
      map_add' := fun x y => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  -- Define `X` = all vertices `(U, S)` whose `k` equations are ALL satisfied by `σ`!
  let satTuple (U : Fin k → Fin F.length) : Prop :=
    ∀ i : Fin k, Constraint.eval CSP.paritySem σ F[(U i).1] = true
  let X : Finset (Fin (mainReductionGraph k ℓ F).vertices) :=
    Finset.univ.filter fun v => satTuple (decodeMainVertex v).1.1
  -- Color each `v ∈ X` with the unique singleton `{c}` whose `colorToAmbientLin` matches `φ`!
  let A (v : Fin (mainReductionGraph k ℓ F).vertices) : Finset (Fin (2 ^ ℓ)) :=
    if h : satTuple (decodeMainVertex v).1.1 then
      let d := decodeMainVertex v
      let W := d.2.1.map (embedU hreg.1 d.1.1)
      have hresp : RespectsEqTuple hreg.1 d.1.1 (φ.comp W.subtype) := fun i hi =>
        (paritySem_eval_eq_zmod_sum hreg.1 σ (d.1.1 i)).1 (h i)
      {((colorToAmbientLin_bijective hreg.1 d.1.2 d.2).2 (φ.comp W.subtype) hresp).choose}
    else ∅
  -- Step 3: Density bound `|X| ≥ (1 - δ) * |V|`!
  have hbad_tups :
      (Finset.univ.filter fun U : Fin k → Fin F.length => ¬ satTuple U).card ≤
        k * uCnt * F.length ^ (k - 1) := by
    let badIdx (i : Fin k) : Finset (Fin k → Fin F.length) :=
      Finset.univ.filter fun U => Constraint.eval CSP.paritySem σ F[(U i).1] = false
    have hcov : (Finset.univ.filter fun U : Fin k → Fin F.length => ¬ satTuple U) ⊆
        (Finset.univ : Finset (Fin k)).biUnion badIdx := by
      intro U hU
      have hnot := (Finset.mem_filter.1 hU).2
      simp only [satTuple, not_forall, Bool.not_eq_true] at hnot
      obtain ⟨i, hi⟩ := hnot
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    have hbad_eq_cnt : (Finset.univ.filter fun e : Fin F.length =>
        Constraint.eval CSP.paritySem σ F[e.1] = false).card = uCnt := by
      have hgen : ∀ l : CSP Bool ℕ,
          (Finset.univ.filter fun e : Fin l.length =>
            Constraint.eval CSP.paritySem σ l[e.1] = false).card =
          l.countP (fun c => !Constraint.eval CSP.paritySem σ c) := by
        intro l; induction l with
        | nil => simp
        | cons c t ih =>
          rw [List.countP_cons, Finset.card_filter]
          change (∑ e : Fin (t.length + 1),
            if Constraint.eval CSP.paritySem σ (c :: t)[e.1] = false then 1 else 0) = _
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
            ← Finset.card_filter, ih]
          by_cases hc : Constraint.eval CSP.paritySem σ c = true <;> simp [hc, Nat.add_comm]
      exact hgen F
    have hbadIdx_card (i : Fin k) : (badIdx i).card ≤ uCnt * F.length ^ (k - 1) := by
      let S_bad := Finset.univ.filter fun e : Fin F.length =>
        Constraint.eval CSP.paritySem σ F[e.1] = false
      let eSplit : (Fin k → Fin F.length) ≃
          Fin F.length × ({j : Fin k // j ≠ i} → Fin F.length) :=
        { toFun := fun U => (U i, fun j => U j.1)
          invFun := fun p j => if h : j = i then p.1 else p.2 ⟨j, h⟩
          left_inv := fun U => by
            funext j; dsimp only
            split_ifs with h
            · rw [h]
            · rfl
          right_inv := fun ⟨e, r⟩ => Prod.ext (by simp) (by funext ⟨j, hj⟩; simp [hj]) }
      have hle : (badIdx i).card ≤ (S_bad ×ˢ (Finset.univ : Finset ({j : Fin k // j ≠ i} →
        Fin F.length))).card := by
        refine Finset.card_le_card_of_injOn eSplit ?_ (eSplit.injective.injOn)
        intro U hU
        exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (Finset.mem_filter.1 hU).2⟩,
          Finset.mem_univ _⟩
      refine hle.trans ?_
      rw [Finset.card_product, hbad_eq_cnt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    calc _ ≤ ((Finset.univ : Finset (Fin k)).biUnion badIdx).card := Finset.card_le_card hcov
      _ ≤ ∑ i : Fin k, (badIdx i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin k, uCnt * F.length ^ (k - 1) := Finset.sum_le_sum fun i _ => hbadIdx_card i
      _ = k * uCnt * F.length ^ (k - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
  -- Count complement `V \ X`: each bad legitimate tuple contributes `B` vertices!
  have hcompl_card : (Finset.univ \ X).card ≤
      (Finset.univ.filter fun U : Fin k → Fin F.length => ¬ satTuple U).card * B := by
    let badU := Finset.univ.filter fun U : Fin k → Fin F.length => ¬ satTuple U
    have hcard_prod : (badU ×ˢ (Finset.univ : Finset (Fin B))).card = badU.card * B := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rw [← hcard_prod]
    refine Finset.card_le_card_of_injOn
      (fun v : Fin (mainReductionGraph k ℓ F).vertices =>
        ((decodeMainVertex v).1.1, (⟨v.1 % B, Nat.mod_lt v.1 hB⟩ : Fin B))) ?_ ?_
    · intro v hv
      have hnot : ¬ satTuple (decodeMainVertex v).1.1 := by
        have := (Finset.mem_sdiff.1 hv).2
        simpa [X] using this
      exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hnot⟩, Finset.mem_univ _⟩
    · intro v₁ _ v₂ _ h
      have hU : (decodeMainVertex v₁).1.1 = (decodeMainVertex v₂).1.1 := congrArg Prod.fst h
      have hmod : v₁.1 % B = v₂.1 % B := congrArg (fun p => p.2.1) h
      have hi1 : v₁.1 / B < leg.length := (Nat.div_lt_iff_lt_mul hB).2 v₁.2
      have hi2 : v₂.1 / B < leg.length := (Nat.div_lt_iff_lt_mul hB).2 v₂.2
      have hraw : leg[v₁.1 / B]'hi1 = leg[v₂.1 / B]'hi2 := by
        funext i; exact congrArg Fin.val (congrFun hU i)
      have hdiv : v₁.1 / B = v₂.1 / B :=
        (List.Nodup.getElem_inj_iff (legitimateTuples_nodup k F)).1 hraw
      apply Fin.ext
      have h1 := Nat.div_add_mod v₁.1 B
      have h2 := Nat.div_add_mod v₂.1 B
      rw [← h1, ← h2, hdiv, hmod]
  have hX_density : (1 - δ) * ((mainReductionGraph k ℓ F).vertices : ℝ) ≤ (X.card : ℝ) := by
    have hadd : X.card + (Finset.univ \ X).card = (mainReductionGraph k ℓ F).vertices := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ X), Finset.card_univ,
        Fintype.card_fin]
    have hbad_real : ((Finset.univ \ X).card : ℝ) ≤
      δ * ((mainReductionGraph k ℓ F).vertices : ℝ) := by
      have h1 : ((Finset.univ \ X).card : ℝ) ≤
          ((k * uCnt * F.length ^ (k - 1) : ℕ) : ℝ) * (B : ℝ) := by
        exact_mod_cast hcompl_card.trans (Nat.mul_le_mul_right B hbad_tups)
      have h2 : ((k * uCnt * F.length ^ (k - 1) : ℕ) : ℝ) ≤ (k : ℝ) * ε * (F.length : ℝ) ^ k := by
        by_cases hk0 : k = 0
        · subst hk0; simp
        · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
          have hpow : (F.length : ℝ) ^ k = (F.length : ℝ) * (F.length : ℝ) ^ (k - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
          push_cast
          rw [hpow]
          have hpow_nn : (0 : ℝ) ≤ (F.length : ℝ) ^ (k - 1) := by positivity
          calc (k : ℝ) * (uCnt : ℝ) * (F.length : ℝ) ^ (k - 1)
              ≤ (k : ℝ) * (ε * F.length) * (F.length : ℝ) ^ (k - 1) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left huCnt_le (Nat.cast_nonneg k)) hpow_nn
            _ = (k : ℝ) * ε * ((F.length : ℝ) * (F.length : ℝ) ^ (k - 1)) := by ring
      have h3 : (F.length : ℝ) ^ k ≤ 2 * (leg.length : ℝ) := by exact_mod_cast hleg_ge_half
      have h4 : (k : ℝ) * ε * (F.length : ℝ) ^ k ≤ δ * (leg.length : ℝ) := by
        calc (k : ℝ) * ε * (F.length : ℝ) ^ k
            ≤ (k : ℝ) * ε * (2 * (leg.length : ℝ)) :=
              mul_le_mul_of_nonneg_left h3 (mul_nonneg (Nat.cast_nonneg k) hε)
          _ = (2 * (k : ℝ) * ε) * (leg.length : ℝ) := by ring
          _ ≤ δ * (leg.length : ℝ) :=
              mul_le_mul_of_nonneg_right h2kε (Nat.cast_nonneg _)
      calc ((Finset.univ \ X).card : ℝ)
          ≤ ((k * uCnt * F.length ^ (k - 1) : ℕ) : ℝ) * (B : ℝ) := h1
        _ ≤ (δ * (leg.length : ℝ)) * (B : ℝ) :=
            mul_le_mul_of_nonneg_right (h2.trans h4) (Nat.cast_nonneg _)
        _ = δ * ((mainReductionGraph k ℓ F).vertices : ℝ) := by
            simp only [mainReductionGraph, Nat.cast_mul]; ring
    have hadd_r : (X.card : ℝ) + ((Finset.univ \ X).card : ℝ) =
        ((mainReductionGraph k ℓ F).vertices : ℝ) := by exact_mod_cast hadd
    linarith
  -- Step 4: Verify `HasJDColoring` constraints using `φ`!
  refine ⟨hV_pos, X, A, hX_density, ?_, ?_⟩
  · intro u hu
    have hsat : satTuple (decodeMainVertex u).1.1 := (Finset.mem_filter.1 hu).2
    simp [A, hsat]
  · intro e he hu hv huX hvX
    have hsat₁ : satTuple (decodeMainVertex ⟨e.src, hu⟩).1.1 := (Finset.mem_filter.1 huX).2
    have hsat₂ : satTuple (decodeMainVertex ⟨e.dst, hv⟩).1.1 := (Finset.mem_filter.1 hvX).2
    obtain ⟨hu', hv', _, hcon⟩ := (mem_mainReductionGraph_edges_iff hreg).1 he
    set d₁ := decodeMainVertex ⟨e.src, hu⟩
    set d₂ := decodeMainVertex ⟨e.dst, hv⟩
    have hresp (v : Fin (mainReductionGraph k ℓ F).vertices)
        (hsat : satTuple (decodeMainVertex v).1.1) :
        RespectsEqTuple hreg.1 (decodeMainVertex v).1.1
          (φ.comp ((decodeMainVertex v).2.1.map (embedU hreg.1 (decodeMainVertex v).1.1)).subtype)
        := fun i _ => (paritySem_eval_eq_zmod_sum hreg.1 σ ((decodeMainVertex v).1.1 i)).1 (hsat i)
    set c₁ := ((colorToAmbientLin_bijective hreg.1 d₁.1.2 d₁.2).2 _ (hresp _ hsat₁)).choose
    set c₂ := ((colorToAmbientLin_bijective hreg.1 d₂.1.2 d₂.2).2 _ (hresp _ hsat₂)).choose
    have hc₁_eq :=
      ((colorToAmbientLin_bijective hreg.1 d₁.1.2 d₁.2).2 _ (hresp _ hsat₁)).choose_spec.1
    have hc₂_eq :=
      ((colorToAmbientLin_bijective hreg.1 d₂.1.2 d₂.2).2 _ (hresp _ hsat₂)).choose_spec.1
    have hA1 : A ⟨e.src, hu⟩ = {c₁} := by simp [A, hsat₁, c₁, d₁]
    have hA2 : A ⟨e.dst, hv⟩ = {c₂} := by simp [A, hsat₂, c₂, d₂]
    have hrel_c : e.constraint c₁ c₂ = true := by
      rw [hcon, decide_eq_true_eq]
      exact ⟨φ.comp
        (d₁.2.1.map (embedU hreg.1 d₁.1.1) ⊔ d₂.2.1.map (embedU hreg.1 d₂.1.1)).subtype,
        fun _ _ => by rw [hc₁_eq]; rfl, fun _ _ => by rw [hc₂_eq]; rfl⟩
    refine ⟨fun _ => ⟨c₁, by simp [hA1], c₂, by simp [hA2], hrel_c⟩, fun h1to1 a b hab => ?_⟩
    obtain ⟨bij, hbij⟩ := isDToDRel_one_iff.1 h1to1
    simp only [hA1, hA2, Finset.mem_singleton]
    exact ⟨fun ha => ((hbij a b).1 hab).symm.trans (ha ▸ (hbij c₁ c₂).1 hrel_c),
      fun hb => bij.injective (((hbij a b).1 hab).trans (hb ▸ ((hbij c₁ c₂).1 hrel_c).symm))⟩

end Papers.toc_v021a010
