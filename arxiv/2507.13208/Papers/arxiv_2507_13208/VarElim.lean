module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Besik Dundua, Temur Kutsia, "Higher-Order
   Pattern Unification Modulo Similarity Relations", arXiv:2507.13208 (v1),
   https://arxiv.org/abs/2507.13208. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13208.PatternUnif
public import PaperLib.Logic.ProofTheory.Rewriting

import Mathlib.Tactic

/-!
# Variable Elimination Subalgorithm for Higher-Order Pattern Unification

This module formalizes the variable elimination subalgorithm $\mathsf{VarElim}$ (`VE1`, `VE2`)
from Section 3 (`\label{sect:sim:unif}`, lines 436–464) of Dundua and Kutsia
(`arXiv:2507.13208v1`), including fresh variable generation (`HasFreshVars`), single-step
reduction (`VarElimStep`), termination via the Dershowitz–Manna multiset ordering
(`varElimStep_terminating`), the unique left-hand-side free-variable invariant (`VarElimInv`),
and the well-typedness, pattern-preservation, and free-variable cardinality bound
(`varelimsu_spec`).

## Main declarations

- `HasFreshVars`, `HasFreshVars.freshVar`, `HasFreshVars.freshVarList`: infinite supply of fresh
  variables of every simple type.
- `ve1SubEqs`, `ve1Term`, `posInBoundVars`, `projFlexTerm`, `ve2Subst`: syntactic constructions
  for variable elimination rules `VE1` and `VE2`.
- `VarElimStep`, `varElimStep_measure_lt`, `varElimStep_terminating`, `varelimsu`,
  `varelimsu_spec`: variable elimination transition system, termination proof, and specification.

## Source correspondence

Corresponds to `TR-DK-Fuzzy-hopu.tex` (`arXiv:2507.13208v1`):

- Section 3 (`\label{sect:sim:unif}`, lines 436–464, 505–507): `VarElimStep`,
  `varElimStep_terminating`, `varelimsu`, `varelimsu_spec`.

## Formalization Notes

None in this module.
-/

universe u v w

@[expose] public section

namespace Papers.arxiv_2507_13208

open SimpleType Term

/-! ### Variable Elimination Subalgorithm (`VE1`, `VE2`, `varelimsu`) -/

section VariableElimination

variable {B : Type u} {F : Type v} {V : Type w}

/-- Existence of infinitely many fresh variables of every simple type in `sig`
(Section 3, lines 399, 444, 454). -/
def HasFreshVars (sig : Signature B F V) : Prop :=
  ∀ τ : SimpleType B, Infinite { X : V // sig.varType X = τ }

/-- Obtain a single fresh variable of type `τ` outside `avoid`. -/
noncomputable def HasFreshVars.freshVar {sig : Signature B F V} (hfresh : HasFreshVars sig)
    (τ : SimpleType B) (avoid : Finset V) :
    { H : V // H ∉ avoid ∧ sig.varType H = τ } := by
  classical
  have _inst : Infinite { X : V // sig.varType X = τ } := hfresh τ
  let S : Finset { X : V // sig.varType X = τ } :=
    avoid.preimage Subtype.val Set.injOn_subtype_val
  let x := Classical.choose (Infinite.exists_notMem_finset S)
  have hx : x ∉ S := Classical.choose_spec (Infinite.exists_notMem_finset S)
  refine ⟨x.1, ?_, x.2⟩
  intro hmem
  exact hx (Finset.mem_preimage.mpr hmem)

/-- Obtain a list of pairwise distinct fresh variables matching `τs` outside `avoid`. -/
noncomputable def HasFreshVars.freshVarList {sig : Signature B F V} (hfresh : HasFreshVars sig) :
    (τs : List (SimpleType B)) → (avoid : Finset V) →
      { Hs : List V // Hs.length = τs.length ∧ Hs.Nodup ∧ (∀ H ∈ Hs, H ∉ avoid) ∧
        ∀ (k : ℕ) (hk : k < Hs.length), sig.varType Hs[k] = τs[k]? }
  | [], _ => ⟨[], rfl, List.nodup_nil, by simp, fun _ hk ↦ by simp at hk⟩
  | τ :: τs, avoid => by
    classical
    let h0 := hfresh.freshVar τ avoid
    let rest := hfresh.freshVarList τs (insert h0.1 avoid)
    refine ⟨h0.1 :: rest.1, by simp [rest.2.1], ?_, ?_, ?_⟩
    · rw [List.nodup_cons]
      exact ⟨fun hmem ↦ (rest.2.2.2.1 h0.1 hmem) (Finset.mem_insert_self _ _), rest.2.2.1⟩
    · intro H hH
      rcases List.mem_cons.mp hH with rfl | hmem
      · exact h0.2.1
      · exact fun ha ↦ rest.2.2.2.1 H hmem (Finset.mem_insert_of_mem ha)
    · intro k hk
      cases k with
      | zero => simp [h0.2.2]
      | succ k =>
        simp only [List.getElem_cons_succ, List.getElem?_cons_succ]
        exact rest.2.2.2.2 k (Nat.succ_lt_succ_iff.mp hk)

/-- Rigid head atom condition in `VE1` (line 443): `a` is a constant or a bound variable in `xs`. -/
def HeadAtom.inContext (xs : List ℕ) : HeadAtom F V → Prop
  | .const _ => True
  | .bvar i => i ∈ xs
  | .fvar _ => False

/-- Common bound variables `{x₁, ..., xₙ} ∩ {y₁, ..., yₘ}` for `VE2` (line 453). -/
def commonBoundVars [DecidableEq ℕ] (xs ys : List ℕ) : List ℕ :=
  xs.filter (fun x ↦ x ∈ ys)

@[simp]
lemma commonBoundVars_mem_iff {xs ys : List ℕ} {z : ℕ} :
    z ∈ commonBoundVars xs ys ↔ z ∈ xs ∧ z ∈ ys := by
  simp [commonBoundVars]

lemma commonBoundVars_nodup {xs ys : List ℕ} (hxs : xs.Nodup) :
    (commonBoundVars xs ys).Nodup :=
  hxs.filter _

/-- Right-hand-side size multiset of a pattern unification problem. -/
def PatternUnifProb.rhsSizeMultiset {sig : Signature B F V} (P : PatternUnifProb sig) :
    Multiset ℕ :=
  Multiset.ofList (P.map fun eq ↦ eq.rhs.toTerm.size)

/-- Helper for Dershowitz–Manna reduction when replacing one element `z` by a multiset `Y` of
strictly smaller elements. -/
lemma isDershowitzMannaLT_replace_one (X Y : Multiset ℕ) (z : ℕ) (hY : ∀ y ∈ Y, y < z) :
    Multiset.IsDershowitzMannaLT (X + Y) (X + {z}) :=
  ⟨X, Y, {z}, by simp, rfl, rfl, by simpa using hY⟩

/-- Helper for Dershowitz–Manna reduction when deleting `z` and pointwise-decreasing remaining
list elements. -/
lemma isDershowitzMannaLT_cons_of_forall₂_le (z : ℕ) :
    ∀ {l₁ l₂ : List ℕ}, List.Forall₂ (· ≤ ·) l₁ l₂ →
      Multiset.IsDershowitzMannaLT (Multiset.ofList l₁) (z ::ₘ Multiset.ofList l₂)
  | [], [], .nil => ⟨0, 0, {z}, by simp, by simp, by simp, by simp⟩
  | x :: l₁, y :: l₂, .cons hxy hl => by
    obtain ⟨X, Y, Z, hZ, hM, hN, hYZ⟩ := isDershowitzMannaLT_cons_of_forall₂_le z hl
    rcases Nat.eq_or_lt_of_le hxy with rfl | hlt
    · refine ⟨x ::ₘ X, Y, Z, hZ, ?_, ?_, hYZ⟩
      · simp [← Multiset.cons_coe, hM]
      · rw [← Multiset.cons_coe, Multiset.cons_swap z x, hN, Multiset.cons_add]
    · refine ⟨X, x ::ₘ Y, y ::ₘ Z, by simp, ?_, ?_, ?_⟩
      · simp [← Multiset.cons_coe, hM]
      · rw [← Multiset.cons_coe, Multiset.cons_swap z y, hN]
        simp
      · intro w hw
        rcases Multiset.mem_cons.mp hw with rfl | hw
        · exact ⟨y, Multiset.mem_cons_self _ _, hlt⟩
        · obtain ⟨u, hu, hwu⟩ := hYZ w hw
          exact ⟨u, Multiset.mem_cons_of_mem hu, hwu⟩

/-- Lift a rigid head atom `a` (`a.inContext xs`) inside `τs.length` $\lambda$-abstractions. -/
def HeadAtom.liftInLams (xs : List ℕ) (τs : List (SimpleType B)) : HeadAtom F V → HeadAtom F V
  | .const c => .const c
  | .bvar i => .bvar (τs.length - 1 - xs.idxOf i)
  | .fvar X => .fvar X

lemma headAtom_liftInLams_isRigid {xs : List ℕ} {τs : List (SimpleType B)}
    {a : HeadAtom F V} (hr : IsRigid a) : IsRigid (a.liftInLams xs τs) := by
  cases a with
  | const _ | bvar _ => trivial
  | fvar _ => exact False.elim hr

lemma headAtom_liftInLams_hasType {sig : Signature B F V} {Γ : List (SimpleType B)}
    {τs : List (SimpleType B)} {xs : List ℕ} (hlen : xs.length = τs.length)
    (hxs : ∀ (k : ℕ) (hk : k < xs.length), Γ[xs[k]]? = some (τs[k]'(hlen ▸ hk)))
    {a : HeadAtom F V} {τ : SimpleType B} (ha : a.hasType sig Γ τ) (hin : a.inContext xs) :
    (a.liftInLams xs τs).hasType sig τs.reverse τ := by
  cases a with
  | const c => exact ha
  | fvar _ => exact False.elim hin
  | bvar i =>
    rw [HeadAtom.hasType_bvar] at ha
    simp only [HeadAtom.liftInLams, HeadAtom.hasType_bvar]
    have hidx_lt : xs.idxOf i < xs.length := List.idxOf_lt_length_iff.mpr hin
    have hidx_τ : xs.idxOf i < τs.length := hlen ▸ hidx_lt
    have hΓ := hxs (xs.idxOf i) hidx_lt
    rw [List.getElem_idxOf hidx_lt, ha, Option.some.injEq] at hΓ
    have hidx_eq : τs.length - 1 - (τs.length - 1 - xs.idxOf i) = xs.idxOf i := by omega
    rw [List.getElem?_reverse (by omega), hidx_eq, List.getElem?_eq_getElem hidx_τ,
      Option.some.injEq]
    exact hΓ.symm

/-- Sub-equations `{ η(H_k(x₁,...,xₙ)) ≃^? s_k | k < m }` generated by `VE1` (lines 440, 445). -/
def ve1SubEqs {sig : Signature B F V} (eq : PatternUnifEq sig) (xs : List ℕ)
    (hxs_nodup : xs.Nodup) {τs : List (SimpleType B)} (hlen_xs : xs.length = τs.length)
    (hxs : ∀ (k : ℕ) (hk : k < xs.length), eq.ctx[xs[k]]? = some (τs[k]'(hlen_xs ▸ hk)))
    (ss : List (NipkowTerm B F V)) (σs : List (SimpleType B))
    (hlen_ss : ss.length = σs.length)
    (hss : ∀ (k : ℕ) (hk : k < ss.length), ss[k].WellTyped sig eq.ctx (σs[k]'(hlen_ss ▸ hk)))
    (hss_pat : ∀ u ∈ ss, IsNipkowPattern u)
    (Hs : List V) (hHs_len : Hs.length = σs.length)
    (hHs_ty : ∀ (k : ℕ) (hk : k < Hs.length), sig.varType Hs[k] = (σs.map (mkArrow τs))[k]?) :
    PatternUnifProb sig :=
  List.ofFn fun k : Fin ss.length ↦
    { ctx := eq.ctx
      lhs := NipkowTerm.etaExpandFlex (Hs[k.1]'(by omega)) xs (σs[k.1]'(by omega))
      rhs := ss[k.1]
      ty := σs[k.1]'(by omega)
      lhs_wt := by
        have htyk := hHs_ty k.1 (by omega)
        rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_map, Option.some.injEq] at htyk
        exact NipkowTerm.WellTyped.etaExpandFlex htyk hlen_xs hxs
      rhs_wt := hss k.1 k.2
      lhs_pat := IsNipkowPattern.etaExpandFlex _ hxs_nodup _
      rhs_pat := hss_pat ss[k.1] (List.getElem_mem k.2) }

/-- Binding term `λ x₁...xₙ. a(η(H₁(x₁,...,xₙ)), ..., η(Hₘ(x₁,...,xₙ)))` in `VE1`
(lines 444–445). -/
def ve1Term (xs : List ℕ) (τs : List (SimpleType B)) (a : HeadAtom F V)
    (σs : List (SimpleType B)) (Hs : List V) (hHs_len : Hs.length = σs.length) :
    NipkowTerm B F V :=
  NipkowTerm.lams τs
    (.rigid (a.liftInLams xs τs)
      (List.ofFn fun k : Fin σs.length ↦
        NipkowTerm.etaExpandFlex (Hs[k.1]'(by omega)) (List.range τs.length).reverse σs[k.1]))

lemma ve1Term_isNipkowPattern {xs : List ℕ} {τs : List (SimpleType B)}
    {a : HeadAtom F V} (hr : IsRigid a) (σs : List (SimpleType B)) (Hs : List V)
    (hHs_len : Hs.length = σs.length) :
    IsNipkowPattern (ve1Term xs τs a σs Hs hHs_len) := by
  simp only [ve1Term, NipkowTerm.isNipkowPattern_lams, isNipkowPattern_rigid]
  refine ⟨headAtom_liftInLams_isRigid hr, fun u hu ↦ ?_⟩
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hu
  exact IsNipkowPattern.etaExpandFlex _ (List.nodup_reverse.mpr List.nodup_range) _

lemma ve1Term_wellTyped {sig : Signature B F V} {Γ : List (SimpleType B)}
    {xs : List ℕ} {τs : List (SimpleType B)} {δ : B} (hlen_xs : xs.length = τs.length)
    (hxs : ∀ (k : ℕ) (hk : k < xs.length), Γ[xs[k]]? = some (τs[k]'(hlen_xs ▸ hk)))
    {a : HeadAtom F V} {σs : List (SimpleType B)} (hr : IsRigid a)
    (ha : a.hasType sig Γ (mkArrow σs (.base δ))) (hin : a.inContext xs)
    (Hs : List V) (hHs_len : Hs.length = σs.length)
    (hHs_ty : ∀ (k : ℕ) (hk : k < Hs.length), sig.varType Hs[k] = (σs.map (mkArrow τs))[k]?) :
    NipkowTerm.WellTyped sig [] (ve1Term xs τs a σs Hs hHs_len) (mkArrow τs (.base δ)) := by
  simp only [ve1Term]
  apply NipkowTerm.WellTyped.lams
  rw [List.append_nil]
  refine NipkowTerm.WellTyped.rigid (headAtom_liftInLams_isRigid hr)
    (headAtom_liftInLams_hasType hlen_xs hxs ha hin) (by simp) fun k hk ↦ ?_
  simp only [List.getElem_ofFn]
  have hk_σ : k < σs.length := by simpa using hk
  have htyk := hHs_ty k (by omega)
  rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_map, Option.some.injEq] at htyk
  refine NipkowTerm.WellTyped.etaExpandFlex htyk (by simp) fun j hj ↦ ?_
  have hj_lt : j < τs.length := by simpa using hj
  rw [List.getElem_reverse]
  simp only [List.getElem_range, List.length_range]
  have hj_eq : τs.length - 1 - (τs.length - 1 - j) = j := by omega
  rw [List.getElem?_reverse (by omega), hj_eq, List.getElem?_eq_getElem hj_lt]

lemma ve1Term_fv_subset [DecidableEq V] {xs : List ℕ} {τs : List (SimpleType B)}
    {a : HeadAtom F V} (hr : IsRigid a) (σs : List (SimpleType B)) (Hs : List V)
    (hHs_len : Hs.length = σs.length) :
    (ve1Term xs τs a σs Hs hHs_len).toTerm.fv ⊆ Hs.toFinset := by
  intro Y hY
  simp only [ve1Term, NipkowTerm.toTerm_lams, Term.fv_lams, nipkowTerm_toTerm_fv_rigid,
    headAtom_fv_eq_empty_of_isRigid (headAtom_liftInLams_isRigid hr), Finset.empty_union] at hY
  have hmem : ∀ as : List (NipkowTerm B F V),
      (∀ u ∈ as, u.toTerm.fv ⊆ Hs.toFinset) →
      Y ∈ as.foldr (fun u acc ↦ u.toTerm.fv ∪ acc) ∅ → Y ∈ Hs.toFinset := by
    intro as has hYm
    induction as with
    | nil => simp at hYm
    | cons u as iha =>
      simp only [List.foldr_cons, Finset.mem_union] at hYm
      rcases hYm with hYm | hYm
      · exact has u List.mem_cons_self hYm
      · exact iha (fun v hv ↦ has v (List.mem_cons_of_mem _ hv)) hYm
  refine hmem _ (fun u hu ↦ ?_) hY
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hu
  simp only [NipkowTerm.etaExpandFlex_def, NipkowTerm.toTerm_lams, Term.fv_lams,
    nipkowTerm_toTerm_fv_flex, Finset.singleton_subset_iff, List.mem_toFinset]
  exact List.getElem_mem (by omega)

/-- De Bruijn positions in `xs` corresponding to common bound variables `zs`. -/
def posInBoundVars (xs zs : List ℕ) : List ℕ :=
  zs.map (fun z ↦ xs.length - 1 - xs.idxOf z)

lemma posInBoundVars_nodup {xs zs : List ℕ} (hzs : zs.Nodup)
    (hsub : ∀ z ∈ zs, z ∈ xs) : (posInBoundVars xs zs).Nodup := by
  rw [posInBoundVars, List.nodup_map_iff_inj_on hzs]
  intro z₁ hz₁ z₂ hz₂ heq
  have hi₁ : xs.idxOf z₁ < xs.length := List.idxOf_lt_length_iff.mpr (hsub z₁ hz₁)
  have hi₂ : xs.idxOf z₂ < xs.length := List.idxOf_lt_length_iff.mpr (hsub z₂ hz₂)
  have hidx : xs.idxOf z₁ = xs.idxOf z₂ := by omega
  calc
    z₁ = xs[xs.idxOf z₁] := (List.getElem_idxOf hi₁).symm
    _ = xs[xs.idxOf z₂] := by simp [hidx]
    _ = z₂ := List.getElem_idxOf hi₂

/-- Single-side projection term `λ x₁...xₙ. H(z₁,...,z_k)` used in `SV` and `VE2`
(lines 399, 454). -/
def projFlexTerm (F : Type v) (xs : List ℕ) (τs : List (SimpleType B)) (H : V) (zs : List ℕ) :
    NipkowTerm B F V :=
  NipkowTerm.lams τs (.flex H (posInBoundVars xs zs))

@[simp]
lemma projFlexTerm_toTerm_fv [DecidableEq V] (xs : List ℕ) (τs : List (SimpleType B))
    (H : V) (zs : List ℕ) :
    (projFlexTerm F xs τs H zs).toTerm.fv = {H} := by
  simp only [projFlexTerm, NipkowTerm.toTerm_lams, Term.fv_lams, nipkowTerm_toTerm_fv_flex]

lemma projFlexTerm_isNipkowPattern (xs : List ℕ) (τs : List (SimpleType B))
    (H : V) {zs : List ℕ} (hzs : zs.Nodup) (hsub : ∀ z ∈ zs, z ∈ xs) :
    IsNipkowPattern (projFlexTerm F xs τs H zs) := by
  simp only [projFlexTerm, NipkowTerm.isNipkowPattern_lams, isNipkowPattern_flex]
  exact posInBoundVars_nodup hzs hsub

lemma projFlexTerm_wellTyped {sig : Signature B F V} {Γ : List (SimpleType B)}
    {xs : List ℕ} {τs ζs : List (SimpleType B)} {δ : B} {H : V} {zs : List ℕ}
    (hH : sig.varType H = mkArrow ζs (.base δ))
    (hlen_xs : xs.length = τs.length)
    (hxs : ∀ (k : ℕ) (hk : k < xs.length), Γ[xs[k]]? = some (τs[k]'(hlen_xs ▸ hk)))
    (hlen_zs : zs.length = ζs.length)
    (hsub : ∀ z ∈ zs, z ∈ xs)
    (hzs : ∀ (k : ℕ) (hk : k < zs.length), Γ[zs[k]]? = some (ζs[k]'(hlen_zs ▸ hk))) :
    NipkowTerm.WellTyped sig [] (projFlexTerm F xs τs H zs) (mkArrow τs (.base δ)) := by
  simp only [projFlexTerm]
  apply NipkowTerm.WellTyped.lams
  rw [List.append_nil]
  refine NipkowTerm.WellTyped.flex hH (by simp [posInBoundVars, hlen_zs]) fun k hk ↦ ?_
  have hk_zs : k < zs.length := by simpa [posInBoundVars] using hk
  have hk_ζ : k < ζs.length := hlen_zs ▸ hk_zs
  simp only [posInBoundVars, List.getElem_map]
  have hmem : zs[k] ∈ xs := hsub zs[k] (List.getElem_mem hk_zs)
  have hidx_lt : xs.idxOf zs[k] < xs.length := List.idxOf_lt_length_iff.mpr hmem
  have hidx_τ : xs.idxOf zs[k] < τs.length := hlen_xs ▸ hidx_lt
  have hΓ₁ := hxs (xs.idxOf zs[k]) hidx_lt
  rw [List.getElem_idxOf hidx_lt] at hΓ₁
  have hΓ₂ := hzs k hk_zs
  rw [hΓ₁, Option.some.injEq] at hΓ₂
  have hidx_eq : τs.length - 1 - (xs.length - 1 - xs.idxOf zs[k]) = xs.idxOf zs[k] := by omega
  rw [List.getElem?_reverse (by omega), hidx_eq, List.getElem?_eq_getElem hidx_τ,
    Option.some.injEq]
  exact hΓ₂

/-- Simultaneous substitution `{F₀ ↦ tF, G₀ ↦ tG}` used in `VE2` (line 454). -/
def ve2Subst [DecidableEq V] (F₀ G₀ : V) (tF tG : NipkowTerm B F V) : PatternSubst B F V :=
  fun X ↦ if X = F₀ then some tF else if X = G₀ then some tG else none

lemma stripLams_projFlexTerm_size_le (m : ℕ) (xs : List ℕ) (τs : List (SimpleType B))
    (H : V) (zs : List ℕ) :
    (NipkowTerm.stripLams m (projFlexTerm F xs τs H zs)).toTerm.size ≤
      (τs.length - m) + (1 + zs.length) := by
  induction m generalizing τs with
  | zero =>
    simp only [NipkowTerm.stripLams_zero, projFlexTerm]
    induction τs with
    | nil =>
      simp only [NipkowTerm.lams_nil, nipkowTerm_toTerm_size_flex, posInBoundVars,
        List.length_map, List.length_nil]
      omega
    | cons _ τs ih =>
      simp only [NipkowTerm.lams_cons, nipkowTerm_toTerm_size_lam, List.length_cons]
      omega
  | succ m ih =>
    cases τs with
    | nil =>
      simp only [projFlexTerm, NipkowTerm.lams_nil, NipkowTerm.stripLams_succ_flex,
        nipkowTerm_toTerm_size_flex, posInBoundVars, List.length_map, List.length_nil]
      omega
    | cons _ τs =>
      simp only [projFlexTerm, NipkowTerm.lams_cons, NipkowTerm.stripLams_succ_lam,
        List.length_cons, Nat.succ_sub_succ_eq_sub] at ih ⊢
      exact ih τs

lemma wellTyped_lams_length_le {sig : Signature B F V} :
    ∀ {Γ : List (SimpleType B)} {τs : List (SimpleType B)} {body : NipkowTerm B F V}
      {τ : SimpleType B},
      NipkowTerm.WellTyped sig Γ (NipkowTerm.lams τs body) τ → τs.length ≤ τ.argTypes.length
  | _, [], _, _, _ => Nat.zero_le _
  | _, _ :: τs, _, _, .lam hbody => by
    simp only [List.length_cons, SimpleType.argTypes_arrow]
    exact Nat.succ_le_succ (wellTyped_lams_length_le hbody)

lemma subst_projFlexTerm_size_le {sig : Signature B F V} {ϑ : PatternSubst B F V}
    (hwt : IsWellTypedPatternSubst sig ϑ)
    (hϑ : ∀ X u, ϑ X = some u →
      ∃ xs τs H zs, u = projFlexTerm F xs τs H zs ∧ zs.length ≤ τs.length)
    {Γ : List (SimpleType B)} {t : NipkowTerm B F V} {τ : SimpleType B}
    (ht : NipkowTerm.WellTyped sig Γ t τ) : (t.subst ϑ).toTerm.size ≤ t.toTerm.size := by
  induction ht with
  | lam _ ih =>
    simp only [NipkowTerm.subst_lam, nipkowTerm_toTerm_size_lam]
    exact Nat.add_le_add_left ih 1
  | @rigid _ _ _ _ args _ _ _ _ hargs_ih =>
    simp only [NipkowTerm.subst_rigid, nipkowTerm_toTerm_size_rigid]
    refine Nat.add_le_add_left ?_ 1
    have hsum : ∀ (n : ℕ) (hn : n ≤ args.length),
        ((args.take n).map (fun (u : NipkowTerm B F V) ↦ (u.subst ϑ).toTerm.size)).sum ≤
          ((args.take n).map (fun (u : NipkowTerm B F V) ↦ u.toTerm.size)).sum := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ihn =>
        have hn' : n < args.length := Nat.lt_of_succ_le hn
        rw [List.take_add_one, List.getElem?_eq_getElem hn', Option.toList_some,
          List.map_append, List.sum_append, List.map_append, List.sum_append]
        simpa using Nat.add_le_add (ihn hn'.le) (hargs_ih n hn')
    simpa [Function.comp_def] using hsum args.length le_rfl
  | @flex _ X τs₀ δ us hX _ _ =>
    simp only [NipkowTerm.subst_flex]
    cases h : ϑ X with
    | none => exact le_rfl
    | some u =>
      obtain ⟨xs, τs, H, zs, rfl, hzs⟩ := hϑ X u h
      have hlen_le : τs.length ≤ us.length := by
        have h1 := wellTyped_lams_length_le (hX ▸ hwt X _ h)
        simp only [argTypes_mkArrow, SimpleType.argTypes_base, List.append_nil] at h1
        omega
      have hstrip := stripLams_projFlexTerm_size_le (F := F) us.length xs τs H zs
      simp only [NipkowTerm.toTerm_size_instBVar, nipkowTerm_toTerm_size_flex]
      omega

@[simp]
lemma NipkowTerm.subst_lams (ϑ : PatternSubst B F V) (Δ : List (SimpleType B))
    (body : NipkowTerm B F V) :
    (NipkowTerm.lams Δ body).subst ϑ = NipkowTerm.lams Δ (body.subst ϑ) := by
  induction Δ with
  | nil => rfl
  | cons _ Δ ih => simp [NipkowTerm.lams_cons, ih]

lemma nipkowTerm_toTerm_fv_lams_flex [DecidableEq V] (Δ : List (SimpleType B))
    (H : V) (xs : List ℕ) :
    (NipkowTerm.lams Δ (.flex (B := B) (F := F) H xs)).toTerm.fv = {H} := by
  simp only [NipkowTerm.toTerm_lams, Term.fv_lams, nipkowTerm_toTerm_fv_flex]

lemma mkArrow_inj_of_length_eq {τs₁ τs₂ : List (SimpleType B)} {δ₁ δ₂ : B}
    (hlen : τs₁.length = τs₂.length) (h : mkArrow τs₁ (.base δ₁) = mkArrow τs₂ (.base δ₂)) :
    τs₁ = τs₂ := by
  induction τs₁ generalizing τs₂ with
  | nil => cases τs₂ <;> simp at hlen ⊢
  | cons a τs₁ ih =>
    cases τs₂ with
    | nil => simp at hlen
    | cons b τs₂ =>
      simp only [mkArrow_cons, SimpleType.arrow.injEq] at h
      exact congrArg₂ List.cons h.1 (ih (Nat.succ.inj hlen) h.2)

lemma headAtom_hasType_unique {sig : Signature B F V} {Γ : List (SimpleType B)}
    {h : HeadAtom F V} {τ₁ τ₂ : SimpleType B}
    (h₁ : h.hasType sig Γ τ₁) (h₂ : h.hasType sig Γ τ₂) : τ₁ = τ₂ := by
  cases h with
  | bvar i => rw [HeadAtom.hasType_bvar] at h₁ h₂; rw [h₁, Option.some.injEq] at h₂; exact h₂
  | const c => rw [HeadAtom.hasType_const] at h₁ h₂; exact h₁.symm.trans h₂
  | fvar X => rw [HeadAtom.hasType_fvar] at h₁ h₂; exact h₁.symm.trans h₂

lemma IsWellTypedPatternSubst.comp {sig : Signature B F V} {φ ϑ : PatternSubst B F V}
    (hφ : IsWellTypedPatternSubst sig φ) (hϑ : IsWellTypedPatternSubst sig ϑ) :
    IsWellTypedPatternSubst sig (compPatternSubst φ ϑ) := by
  intro X t ht; rw [compPatternSubst_apply] at ht
  cases h1 : φ X with
  | none => rw [h1] at ht; exact hϑ X t ht
  | some u => rw [h1] at ht; cases ht; exact (hφ X u h1).subst hϑ

lemma IsPatternPatternSubst.comp {sig : Signature B F V} {φ ϑ : PatternSubst B F V}
    (hwt_φ : IsWellTypedPatternSubst sig φ) (hpat_φ : IsPatternPatternSubst φ)
    (hwt_ϑ : IsWellTypedPatternSubst sig ϑ) (hpat_ϑ : IsPatternPatternSubst ϑ) :
    IsPatternPatternSubst (compPatternSubst φ ϑ) := by
  intro X t ht; rw [compPatternSubst_apply] at ht
  cases h1 : φ X with
  | none => rw [h1] at ht; exact hpat_ϑ X t ht
  | some u => rw [h1] at ht; cases ht; exact (hpat_φ X u h1).subst hwt_ϑ hpat_ϑ (hwt_φ X u h1)

lemma PatternSubst.fvOn_mono [DecidableEq V] {W₁ W₂ : Finset V} (hsub : W₁ ⊆ W₂)
    (ϑ : PatternSubst B F V) : PatternSubst.fvOn W₁ ϑ ⊆ PatternSubst.fvOn W₂ ϑ := by
  intro Y hY; obtain ⟨X, hX, hYX⟩ := Finset.mem_biUnion.mp hY
  exact Finset.mem_biUnion.mpr ⟨X, hsub hX, hYX⟩

lemma PatternSubst.fvOn_comp_subset [DecidableEq V] {φ : PatternSubst B F V}
    (hpat : IsPatternPatternSubst φ) (ϑ : PatternSubst B F V) (W : Finset V) :
    PatternSubst.fvOn W (compPatternSubst φ ϑ) ⊆
      PatternSubst.fvOn (PatternSubst.fvOn W φ) ϑ := by
  intro Y hY; obtain ⟨X, hX, hYX⟩ := Finset.mem_biUnion.mp hY
  rw [compPatternSubst_apply] at hYX
  cases h1 : φ X with
  | none =>
    rw [h1] at hYX
    exact Finset.mem_biUnion.mpr ⟨X, Finset.mem_biUnion.mpr ⟨X, hX, by simp [h1]⟩, hYX⟩
  | some u =>
    rw [h1] at hYX
    obtain ⟨Z, hZ, hYZ⟩ := Finset.mem_biUnion.mp
      (NipkowTerm.toTerm_fv_subst_subset ϑ (hpat X u h1) hYX)
    exact Finset.mem_biUnion.mpr ⟨Z, Finset.mem_biUnion.mpr ⟨X, hX, by simpa [h1]⟩, hYZ⟩

lemma PatternSubst.fvOn_singlePatternSubst_subset [DecidableEq V] (W : Finset V) (F₁ : V)
    {t : NipkowTerm B F V} {R : Finset V} (ht : t.toTerm.fv ⊆ R) :
    PatternSubst.fvOn W (singlePatternSubst F₁ t) ⊆ (W \ {F₁}) ∪ R := by
  intro Y hY; obtain ⟨X, hX, hYX⟩ := Finset.mem_biUnion.mp hY
  simp only [singlePatternSubst_apply] at hYX
  by_cases hXF : X = F₁
  · subst hXF; simp only [↓reduceIte] at hYX; exact Finset.mem_union_right _ (ht hYX)
  · simp only [hXF, ↓reduceIte, Finset.mem_singleton] at hYX; subst hYX
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hX, by simp [hXF]⟩)

lemma PatternSubst.fvOn_ve2_subset [DecidableEq V] (W : Finset V) (F₁ G₁ H : V)
    {ϑ : PatternSubst B F V}
    (hsupp : ∀ X, X ≠ F₁ → X ≠ G₁ → ϑ X = none)
    (hF : ∃ tF, ϑ F₁ = some tF) (hG : ∃ tG, ϑ G₁ = some tG)
    (hfv : ∀ X u, ϑ X = some u → u.toTerm.fv = {H}) :
    PatternSubst.fvOn W ϑ ⊆ (W \ {F₁, G₁}) ∪ {H} := by
  intro Y hY; obtain ⟨X, hX, hYX⟩ := Finset.mem_biUnion.mp hY
  by_cases hXF : X = F₁
  · subst hXF; obtain ⟨tF, htF⟩ := hF; rw [htF] at hYX; dsimp only at hYX; rw [hfv _ _ htF] at hYX
    exact Finset.mem_union_right _ hYX
  · by_cases hXG : X = G₁
    · subst hXG; obtain ⟨tG, htG⟩ := hG; rw [htG] at hYX; dsimp only at hYX
      rw [hfv _ _ htG] at hYX; exact Finset.mem_union_right _ hYX
    · rw [hsupp X hXF hXG, Finset.mem_singleton] at hYX; subst hYX
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hX, by simp [hXF, hXG]⟩)

/-- Single-step variable elimination relation (`abs`, `VE1`, and `VE2`, lines 438–455),
tracking the set `avoid` of previously seen or introduced free variables. -/
inductive VarElimStep [DecidableEq V] (sig : Signature B F V) :
    (PatternUnifProb sig × PatternSubst B F V × Finset V) →
    (PatternUnifProb sig × PatternSubst B F V × Finset V) → Prop
  | abs {eq : PatternUnifEq sig} {Q : PatternUnifProb sig} {φ : PatternSubst B F V}
      {avoid : Finset V} {τ τ' : SimpleType B} {lhs' rhs' : NipkowTerm B F V}
      (hlhs : eq.lhs = .lam τ lhs') (hrhs : eq.rhs = .lam τ rhs') (hty : eq.ty = .arrow τ τ')
      (hlhs_wt : lhs'.WellTyped sig (τ :: eq.ctx) τ')
      (hrhs_wt : rhs'.WellTyped sig (τ :: eq.ctx) τ')
      (hlhs_pat : IsNipkowPattern lhs') (hrhs_pat : IsNipkowPattern rhs') :
      VarElimStep sig (eq :: Q, φ, avoid)
        (PatternUnifEq.mk (τ :: eq.ctx) lhs' rhs' τ'
          hlhs_wt hrhs_wt hlhs_pat hrhs_pat :: Q, φ, avoid)
  | ve1 {eq : PatternUnifEq sig} {Q : PatternUnifProb sig} {φ : PatternSubst B F V}
      {avoid : Finset V} {F₀ : V} {xs : List ℕ} {τs : List (SimpleType B)} {δ : B}
      {a : HeadAtom F V} {ss : List (NipkowTerm B F V)} {σs : List (SimpleType B)}
      {Hs : List V}
      (hlhs : eq.lhs = .flex F₀ xs) (hrhs : eq.rhs = .rigid a ss) (hty : eq.ty = .base δ)
      (hF : sig.varType F₀ = mkArrow τs (.base δ))
      (hlen_xs : xs.length = τs.length)
      (hxs : ∀ (k : ℕ) (hk : k < xs.length), eq.ctx[xs[k]]? = some (τs[k]'(hlen_xs ▸ hk)))
      (hr : IsRigid a) (ha : a.hasType sig eq.ctx (mkArrow σs (.base δ)))
      (hin : a.inContext xs) (hlen_ss : ss.length = σs.length)
      (hss : ∀ (k : ℕ) (hk : k < ss.length), ss[k].WellTyped sig eq.ctx (σs[k]'(hlen_ss ▸ hk)))
      (hHs_len : Hs.length = σs.length) (hHs_nodup : Hs.Nodup)
      (hHs_fresh : ∀ H ∈ Hs, H ∉ avoid ∪ PatternUnifProb.fv (eq :: Q))
      (hHs_ty : ∀ (k : ℕ) (hk : k < Hs.length), sig.varType Hs[k] = (σs.map (mkArrow τs))[k]?)
      (hxs_nodup : xs.Nodup) (hss_pat : ∀ u ∈ ss, IsNipkowPattern u) :
      VarElimStep sig (eq :: Q, φ, avoid)
        (ve1SubEqs eq xs hxs_nodup hlen_xs hxs ss σs hlen_ss hss hss_pat Hs hHs_len hHs_ty ++ Q,
          compPatternSubst φ (singlePatternSubst F₀ (ve1Term xs τs a σs Hs hHs_len)),
          avoid ∪ PatternUnifProb.fv (eq :: Q) ∪ Hs.toFinset)
  | ve2 {eq : PatternUnifEq sig} {Q : PatternUnifProb sig} {φ : PatternSubst B F V}
      {avoid : Finset V} {F₀ G₀ : V} {xs ys : List ℕ}
      {τs σs : List (SimpleType B)} {δ : B} {H : V}
      (hlhs : eq.lhs = .flex F₀ xs) (hrhs : eq.rhs = .flex G₀ ys) (hty : eq.ty = .base δ)
      (hF_ne_G : F₀ ≠ G₀)
      (hF : sig.varType F₀ = mkArrow τs (.base δ)) (hlen_xs : xs.length = τs.length)
      (hG : sig.varType G₀ = mkArrow σs (.base δ)) (hlen_ys : ys.length = σs.length)
      (hH_fresh : H ∉ avoid ∪ PatternUnifProb.fv (eq :: Q))
      (hwt : IsWellTypedPatternSubst sig
        (ve2Subst F₀ G₀
          (projFlexTerm F xs τs H (commonBoundVars xs ys))
          (projFlexTerm F ys σs H (commonBoundVars xs ys))))
      (hpat : IsPatternPatternSubst
        (ve2Subst F₀ G₀
          (projFlexTerm F xs τs H (commonBoundVars xs ys))
          (projFlexTerm F ys σs H (commonBoundVars xs ys)))) :
      VarElimStep sig (eq :: Q, φ, avoid)
        (Q.subst hwt hpat,
          compPatternSubst φ
            (ve2Subst F₀ G₀
              (projFlexTerm F xs τs H (commonBoundVars xs ys))
              (projFlexTerm F ys σs H (commonBoundVars xs ys))),
          insert H (avoid ∪ PatternUnifProb.fv (eq :: Q)))

private lemma nipkowTerm_toTerm_size_lt_rigid_of_mem {args : List (NipkowTerm B F V)}
    {a : NipkowTerm B F V} (ha : a ∈ args) :
    a.toTerm.size < 1 + (args.map (Term.size ∘ NipkowTerm.toTerm)).sum := by
  have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := Term.size ∘ NipkowTerm.toTerm) ha)
  dsimp [Function.comp] at hle
  omega

private lemma commonBoundVars_length_le :
    ∀ (xs ys : List ℕ), (commonBoundVars xs ys).length ≤ xs.length
  | [], _ => by simp [commonBoundVars]
  | x :: xs, ys => by
    simp only [commonBoundVars, List.filter_cons, List.length_cons]
    split_ifs
    · exact Nat.succ_le_succ (commonBoundVars_length_le xs ys)
    · exact Nat.le_succ_of_le (commonBoundVars_length_le xs ys)

private lemma commonBoundVars_length_le_right {xs ys : List ℕ} (hxs : xs.Nodup) :
    (commonBoundVars xs ys).length ≤ ys.length :=
  List.Subperm.length_le (List.subperm_of_subset (List.Nodup.filter _ hxs) fun _ hz ↦
    of_decide_eq_true (List.mem_filter.mp hz).2)

/-- Every `VarElimStep` strictly decreases `rhsSizeMultiset` in the Dershowitz–Manna ordering
(Theorem 2, lines 505–506). -/
theorem varElimStep_measure_lt [DecidableEq V] {sig : Signature B F V}
    {s₁ s₂ : PatternUnifProb sig × PatternSubst B F V × Finset V} (h : VarElimStep sig s₁ s₂) :
    Multiset.IsDershowitzMannaLT s₂.1.rhsSizeMultiset s₁.1.rhsSizeMultiset := by
  have hcons : ∀ (e : PatternUnifEq sig) (R : PatternUnifProb sig),
      PatternUnifProb.rhsSizeMultiset (e :: R) = R.rhsSizeMultiset + {e.rhs.toTerm.size} := by
    intro e R; simp [PatternUnifProb.rhsSizeMultiset, add_comm]
  cases h with
  | abs _ hrhs _ _ _ _ _ =>
    rw [hcons, hcons]
    refine isDershowitzMannaLT_replace_one _ _ _ fun y hy ↦ ?_
    rw [Multiset.mem_singleton] at hy; subst hy
    dsimp only; rw [hrhs, nipkowTerm_toTerm_size_lam]; omega
  | ve1 _ hrhs _ _ _ _ hr _ _ _ _ _ _ _ _ _ _ =>
    have happ : ∀ P₁ P₂ : PatternUnifProb sig,
        (P₁ ++ P₂).rhsSizeMultiset = P₂.rhsSizeMultiset + P₁.rhsSizeMultiset := fun P₁ P₂ ↦ by
      simp [PatternUnifProb.rhsSizeMultiset, add_comm]
    rw [happ, hcons]
    refine isDershowitzMannaLT_replace_one _ _ _ fun y hy ↦ ?_
    simp only [PatternUnifProb.rhsSizeMultiset, Multiset.mem_coe, List.mem_map] at hy
    obtain ⟨eq', heq', rfl⟩ := hy
    simp only [ve1SubEqs, List.mem_ofFn] at heq'; obtain ⟨k, rfl⟩ := heq'
    rw [hrhs, nipkowTerm_toTerm_size_rigid]
    exact nipkowTerm_toTerm_size_lt_rigid_of_mem (List.getElem_mem k.2)
  | @ve2 eq Q _ _ F₀ G₀ xs ys τs σs _ H hlhs _ _ _ _ hlen_xs _ hlen_ys _ hwt hpat =>
    have hxs_nodup : xs.Nodup := by
      have hp := eq.lhs_pat; rw [hlhs, isNipkowPattern_flex] at hp; exact hp
    have hle : ∀ eq' : PatternUnifEq sig,
        (eq'.subst hwt hpat).rhs.toTerm.size ≤ eq'.rhs.toTerm.size := by
      intro eq'
      refine subst_projFlexTerm_size_le hwt (fun X u hu ↦ ?_) eq'.rhs_wt
      simp only [ve2Subst] at hu
      split_ifs at hu with hXF hXG
      · cases hu
        exact ⟨xs, τs, H, commonBoundVars xs ys, rfl,
          hlen_xs ▸ commonBoundVars_length_le xs ys⟩
      · cases hu
        exact ⟨ys, σs, H, commonBoundVars xs ys, rfl,
          hlen_ys ▸ commonBoundVars_length_le_right hxs_nodup⟩
    have hfa : List.Forall₂ (· ≤ ·)
        ((PatternUnifProb.subst hwt hpat Q).map fun eq' ↦ eq'.rhs.toTerm.size)
        (Q.map fun eq' ↦ eq'.rhs.toTerm.size) := by
      rw [List.forall₂_iff_get]
      refine ⟨by simp [PatternUnifProb.subst_def], fun k hk₁ hk₂ ↦ ?_⟩
      simp only [PatternUnifProb.subst_def, List.get_eq_getElem, List.getElem_map]
      exact hle (Q[k]'(by simpa [PatternUnifProb.subst_def] using hk₁))
    simpa [PatternUnifProb.rhsSizeMultiset] using
      isDershowitzMannaLT_cons_of_forall₂_le eq.rhs.toTerm.size hfa

/-- Termination of `VarElimStep` via `Multiset.wellFounded_isDershowitzMannaLT`
(Theorem 2, lines 505–507). -/
theorem varElimStep_terminating [DecidableEq V] (sig : Signature B F V) :
    Relation.IsTerminating (VarElimStep sig) :=
  Subrelation.wf (fun h ↦ varElimStep_measure_lt h)
    (InvImage.wf
      (fun s : PatternUnifProb sig × PatternSubst B F V × Finset V ↦ s.1.rhsSizeMultiset)
      Multiset.wellFounded_isDershowitzMannaLT)

/-- Deterministic single-step variable elimination function (lines 436–455). -/
noncomputable def varelimStepDet [DecidableEq V] (sig : Signature B F V)
    (s : PatternUnifProb sig × PatternSubst B F V × Finset V) :
    Option { s' // VarElimStep sig s s' } := by
  classical
  exact if h : ∃ s', VarElimStep sig s s' then
    some ⟨Classical.choose h, Classical.choose_spec h⟩
  else none

@[simp]
lemma varelimStepDet_eq_none_iff [DecidableEq V] (sig : Signature B F V)
    (s : PatternUnifProb sig × PatternSubst B F V × Finset V) :
    varelimStepDet sig s = none ↔ ¬ ∃ s', VarElimStep sig s s' := by
  classical
  dsimp only [varelimStepDet]
  split_ifs with h <;> simp [h]

/-- Variable elimination subalgorithm `varelimsu` iterating `VE1` and `VE2` to normal form via
well-founded recursion on `rhsSizeMultiset` (Section 3, lines 436–464). -/
noncomputable def varelimsu [DecidableEq V] (sig : Signature B F V) :
    PatternUnifProb sig → PatternSubst B F V → Finset V →
      PatternUnifProb sig × PatternSubst B F V × Finset V :=
  WellFounded.fix (InvImage.wf PatternUnifProb.rhsSizeMultiset
    Multiset.wellFounded_isDershowitzMannaLT) fun Q rec φ avoid ↦
    match varelimStepDet sig (Q, φ, avoid) with
    | none => (Q, φ, avoid)
    | some ⟨s', hstep⟩ => rec s'.1 (varElimStep_measure_lt hstep) s'.2.1 s'.2.2

/-- Union of left-hand-side free variables across `Q`. -/
def PatternUnifProb.lhsVars [DecidableEq V] {sig : Signature B F V} (Q : PatternUnifProb sig) :
    Finset V :=
  Q.foldr (fun eq acc ↦ eq.lhs.toTerm.fv ∪ acc) ∅

/-- Union of right-hand-side free variables across `Q`. -/
def PatternUnifProb.rhsVars [DecidableEq V] {sig : Signature B F V} (Q : PatternUnifProb sig) :
    Finset V :=
  Q.foldr (fun eq acc ↦ eq.rhs.toTerm.fv ∪ acc) ∅

private lemma mem_foldr_union_iff {α β : Type*} [DecidableEq β] (f : α → Finset β)
    (l : List α) (y : β) : y ∈ l.foldr (fun a acc ↦ f a ∪ acc) ∅ ↔ ∃ a ∈ l, y ∈ f a := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

lemma PatternUnifProb.fv_eq_lhsVars_union_rhsVars [DecidableEq V] {sig : Signature B F V}
    (Q : PatternUnifProb sig) : PatternUnifProb.fv Q = Q.lhsVars ∪ Q.rhsVars := by
  induction Q with
  | nil => rfl
  | cons eq Q ih =>
    simp only [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, PatternUnifProb.lhsVars,
      PatternUnifProb.rhsVars, List.foldr_cons] at ih ⊢
    rw [ih]; ac_rfl

lemma PatternUnifProb.lhsVars_append [DecidableEq V] {sig : Signature B F V}
    (P Q : PatternUnifProb sig) : (P ++ Q).lhsVars = P.lhsVars ∪ Q.lhsVars := by
  induction P with
  | nil => simp [PatternUnifProb.lhsVars]
  | cons _ _ ih =>
    simp only [PatternUnifProb.lhsVars, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih, Finset.union_assoc]

lemma PatternUnifProb.rhsVars_append [DecidableEq V] {sig : Signature B F V}
    (P Q : PatternUnifProb sig) : (P ++ Q).rhsVars = P.rhsVars ∪ Q.rhsVars := by
  induction P with
  | nil => simp [PatternUnifProb.rhsVars]
  | cons _ _ ih =>
    simp only [PatternUnifProb.rhsVars, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih, Finset.union_assoc]

lemma PatternUnifProb.fv_subst_subset [DecidableEq V] {sig : Signature B F V}
    {ϑ : PatternSubst B F V} (hwt : IsWellTypedPatternSubst sig ϑ)
    (hpat : IsPatternPatternSubst ϑ) (P : PatternUnifProb sig) :
    PatternUnifProb.fv (P.subst hwt hpat) ⊆ PatternSubst.fvOn (PatternUnifProb.fv P) ϑ := by
  induction P with
  | nil => simp [PatternUnifProb.subst_def, PatternUnifProb.fv_nil, PatternSubst.fvOn_def]
  | cons eq P ih =>
    intro Y hY
    simp only [PatternUnifProb.subst_def, List.map_cons, PatternUnifProb.fv_cons,
      PatternUnifEq.fv_apply, PatternUnifEq.subst_lhs, PatternUnifEq.subst_rhs,
      Finset.mem_union] at hY
    simp only [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, PatternSubst.fvOn_def,
      Finset.mem_biUnion, Finset.mem_union]
    rcases hY with (hY | hY) | hY
    · obtain ⟨X, hX, hYX⟩ := Finset.mem_biUnion.mp
        (NipkowTerm.toTerm_fv_subst_subset ϑ eq.lhs_pat hY)
      exact ⟨X, Or.inl (Or.inl hX), hYX⟩
    · obtain ⟨X, hX, hYX⟩ := Finset.mem_biUnion.mp
        (NipkowTerm.toTerm_fv_subst_subset ϑ eq.rhs_pat hY)
      exact ⟨X, Or.inl (Or.inr hX), hYX⟩
    · obtain ⟨X, hX, hYX⟩ := Finset.mem_biUnion.mp (ih hY)
      exact ⟨X, Or.inr hX, hYX⟩

lemma PatternUnifProb.rhsVars_subst_subset [DecidableEq V] {sig : Signature B F V}
    {ϑ : PatternSubst B F V} (hwt : IsWellTypedPatternSubst sig ϑ)
    (hpat : IsPatternPatternSubst ϑ) (P : PatternUnifProb sig) :
    (P.subst hwt hpat).rhsVars ⊆ PatternSubst.fvOn P.rhsVars ϑ := by
  induction P with
  | nil => simp [PatternUnifProb.subst_def, PatternUnifProb.rhsVars, PatternSubst.fvOn_def]
  | cons eq P ih =>
    intro Y hY
    simp only [PatternUnifProb.subst_def, List.map_cons, PatternUnifProb.rhsVars,
      PatternUnifEq.subst_rhs, List.foldr_cons, Finset.mem_union] at hY
    simp only [PatternUnifProb.rhsVars, PatternSubst.fvOn_def, List.foldr_cons,
      Finset.mem_biUnion, Finset.mem_union]
    rcases hY with hY | hY
    · obtain ⟨X, hX, hYX⟩ := Finset.mem_biUnion.mp
        (NipkowTerm.toTerm_fv_subst_subset ϑ eq.rhs_pat hY)
      exact ⟨X, Or.inl hX, hYX⟩
    · obtain ⟨X, hX, hYX⟩ := Finset.mem_biUnion.mp (ih hY)
      exact ⟨X, Or.inr hX, hYX⟩

lemma PatternUnifProb.lhsVars_card_le [DecidableEq V] {sig : Signature B F V} :
    ∀ {Q : PatternUnifProb sig},
      (∀ eq ∈ Q, ∃ Δ F₀ xs, eq.lhs = NipkowTerm.lams Δ (.flex F₀ xs)) →
      Q.lhsVars.card ≤ Q.length
  | [], _ => by simp [PatternUnifProb.lhsVars]
  | eq :: Q, hflex => by
    obtain ⟨Δ, F₀, xs, hlhs⟩ := hflex eq List.mem_cons_self
    have ih := PatternUnifProb.lhsVars_card_le fun e he ↦ hflex e (List.mem_cons_of_mem _ he)
    simp only [PatternUnifProb.lhsVars, hlhs, nipkowTerm_toTerm_fv_lams_flex,
      List.foldr_cons, List.length_cons]
    change ({F₀} ∪ PatternUnifProb.lhsVars Q).card ≤ Q.length + 1
    exact (Finset.card_union_le _ _).trans (by simp only [Finset.card_singleton]; omega)

/-- Invariant preserved by `varelimsu` (lines 457–463, 524), including fresh-variable isolation
relative to `avoid₀`. -/
def VarElimInv [DecidableEq V] (sig : Signature B F V) (V₀ avoid₀ : Finset V) (k : ℕ)
    (Q : PatternUnifProb sig) (φ : PatternSubst B F V) (avoid : Finset V) : Prop :=
  IsWellTypedPatternSubst sig φ ∧ IsPatternPatternSubst φ ∧
  (∀ eq ∈ Q, ∃ Δ F₀ xs, eq.lhs = NipkowTerm.lams Δ (.flex F₀ xs)) ∧
  Q.lhsVars.card = Q.length ∧ Disjoint Q.lhsVars Q.rhsVars ∧
  avoid₀ ⊆ avoid ∧ V₀ ⊆ avoid₀ ∧
  PatternUnifProb.fv Q ⊆ avoid ∧
  PatternUnifProb.fv Q ⊆ V₀ ∪ (avoid \ avoid₀) ∧
  (∀ X, X ∉ avoid → φ X = none) ∧
  (∀ X u, φ X = some u → u.toTerm.fv ⊆ V₀ ∪ (avoid \ avoid₀)) ∧
  ∃ S : Finset V, PatternSubst.fvOn V₀ φ ⊆ Q.lhsVars ∪ Q.rhsVars ∪ S ∧
    (Q.lhsVars ∪ Q.rhsVars ∪ S).card ≤ Q.length + k

private lemma NipkowTerm.mem_fv_subst_of_none [DecidableEq V] {ϑ : PatternSubst B F V} {Y : V}
    (hY : ϑ Y = none) :
    ∀ {t : NipkowTerm B F V}, Y ∈ t.toTerm.fv → Y ∈ (t.subst ϑ).toTerm.fv
  | .lam _ body, h => by
    simp only [NipkowTerm.subst_lam, nipkowTerm_toTerm_fv_lam] at h ⊢
    exact NipkowTerm.mem_fv_subst_of_none hY h
  | .rigid hr args, h => by
    simp only [NipkowTerm.subst_rigid, nipkowTerm_toTerm_fv_rigid, Finset.mem_union] at h ⊢
    rcases h with h | h
    · exact Or.inl h
    · right
      rw [mem_foldr_union_iff] at h ⊢
      obtain ⟨a, ha, hm⟩ := h
      have hlt : a.toTerm.size < 1 + (List.map (Term.size ∘ NipkowTerm.toTerm) args).sum :=
        nipkowTerm_toTerm_size_lt_rigid_of_mem ha
      exact ⟨a.subst ϑ, List.mem_map_of_mem ha, NipkowTerm.mem_fv_subst_of_none hY hm⟩
  | .flex X xs, h => by
    simp only [nipkowTerm_toTerm_fv_flex, Finset.mem_singleton] at h; subst h
    simp only [NipkowTerm.subst_flex, hY, nipkowTerm_toTerm_fv_flex, Finset.mem_singleton]
termination_by t => t.toTerm.size

private lemma PatternUnifProb.mem_rhsVars_subst_of_none [DecidableEq V] {sig : Signature B F V}
    {ϑ : PatternSubst B F V} (hwt : IsWellTypedPatternSubst sig ϑ)
    (hpat : IsPatternPatternSubst ϑ) {Y : V} (hY : ϑ Y = none) :
    ∀ {P : PatternUnifProb sig}, Y ∈ P.rhsVars → Y ∈ (P.subst hwt hpat).rhsVars
  | [], h => by simp [PatternUnifProb.rhsVars] at h
  | eq :: P, h => by
    simp only [PatternUnifProb.subst, List.map_cons, PatternUnifProb.rhsVars,
      PatternUnifEq.subst, List.foldr_cons, Finset.mem_union] at h ⊢
    rcases h with h | h
    · exact Or.inl (NipkowTerm.mem_fv_subst_of_none hY h)
    · exact Or.inr (PatternUnifProb.mem_rhsVars_subst_of_none hwt hpat hY h)

private lemma varElimInv_step_ve1 [DecidableEq V] {sig : Signature B F V}
    {V₀ avoid₀ : Finset V} {k : ℕ} {eq₁ : PatternUnifEq sig} {Q₀ : PatternUnifProb sig}
    {φ : PatternSubst B F V} {avoid : Finset V}
    {F₁ : V} {xs₁ : List ℕ} {τs : List (SimpleType B)} {δ : B}
    {a : HeadAtom F V} {ss : List (NipkowTerm B F V)} {σs : List (SimpleType B)} {Hs : List V}
    (hinv : VarElimInv sig V₀ avoid₀ k (eq₁ :: Q₀) φ avoid)
    (hlhs₁ : eq₁.lhs = .flex F₁ xs₁) (hrhs₁ : eq₁.rhs = .rigid a ss)
    (hF : sig.varType F₁ = mkArrow τs (.base δ)) (hlen_xs : xs₁.length = τs.length)
    (hxs : ∀ (k : ℕ) (hk : k < xs₁.length), eq₁.ctx[xs₁[k]]? = some (τs[k]'(hlen_xs ▸ hk)))
    (hr : IsRigid a) (ha : a.hasType sig eq₁.ctx (mkArrow σs (.base δ)))
    (hin : a.inContext xs₁) (hlen_ss : ss.length = σs.length)
    (hss : ∀ (k : ℕ) (hk : k < ss.length), ss[k].WellTyped sig eq₁.ctx (σs[k]'(hlen_ss ▸ hk)))
    (hHs_len : Hs.length = σs.length) (hHs_nodup : Hs.Nodup)
    (hHs_fresh : ∀ H ∈ Hs, H ∉ avoid ∪ PatternUnifProb.fv (eq₁ :: Q₀))
    (hHs_ty : ∀ (k : ℕ) (hk : k < Hs.length), sig.varType Hs[k] = (σs.map (mkArrow τs))[k]?)
    (hxs_nodup : xs₁.Nodup) (hss_pat : ∀ u ∈ ss, IsNipkowPattern u) :
    VarElimInv sig V₀ avoid₀ k
      (ve1SubEqs eq₁ xs₁ hxs_nodup hlen_xs hxs ss σs hlen_ss hss hss_pat Hs hHs_len hHs_ty ++ Q₀)
      (compPatternSubst φ (singlePatternSubst F₁ (ve1Term xs₁ τs a σs Hs hHs_len)))
      (avoid ∪ PatternUnifProb.fv (eq₁ :: Q₀) ∪ Hs.toFinset) := by
  obtain ⟨hwt, hpat, hflexs, hcard, hdisj, havoid₀, hV₀, hQfv_av, hQfv_new, hφ_none, hφ_fv,
    ⟨S, hfv_sub, hcard_le⟩⟩ := hinv
  let t₁ := ve1Term xs₁ τs a σs Hs hHs_len
  let ϑ := singlePatternSubst F₁ t₁
  let subEqs := ve1SubEqs eq₁ xs₁ hxs_nodup hlen_xs hxs ss σs hlen_ss hss hss_pat Hs hHs_len hHs_ty
  let avoid' := avoid ∪ PatternUnifProb.fv (eq₁ :: Q₀) ∪ Hs.toFinset
  have hwt₁ : IsWellTypedPatternSubst sig ϑ := by
    intro X t ht; simp only [ϑ, singlePatternSubst_apply] at ht; split_ifs at ht with hX
    subst hX; injection ht with h_eq; subst h_eq; rw [hF]
    exact ve1Term_wellTyped hlen_xs hxs hr ha hin Hs hHs_len hHs_ty
  have hpat₁ : IsPatternPatternSubst ϑ := by
    intro X t ht; simp only [ϑ, singlePatternSubst_apply] at ht; split_ifs at ht with hX
    subst hX; injection ht with h_eq; subst h_eq; exact ve1Term_isNipkowPattern hr σs Hs hHs_len
  have hsub_len : subEqs.length = Hs.length := by simp [subEqs, ve1SubEqs, hlen_ss, hHs_len]
  have hsub_lhs : subEqs.lhsVars = Hs.toFinset := by
    ext Z
    simp only [subEqs, ve1SubEqs, PatternUnifProb.lhsVars, mem_foldr_union_iff,
      List.mem_toFinset, List.mem_iff_getElem]
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, hZ⟩
      simp at hk
      simp only [List.getElem_ofFn, NipkowTerm.etaExpandFlex_def,
        nipkowTerm_toTerm_fv_lams_flex, Finset.mem_singleton] at hZ
      subst hZ; exact ⟨k, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      refine ⟨_, ⟨k, by simp; omega, rfl⟩, ?_⟩
      simp [NipkowTerm.etaExpandFlex_def, Term.fv_apps]
  have hsub_rhs : subEqs.rhsVars = eq₁.rhs.toTerm.fv := by
    ext Z
    simp only [subEqs, ve1SubEqs, PatternUnifProb.rhsVars, hrhs₁, nipkowTerm_toTerm_fv_rigid,
      headAtom_fv_eq_empty_of_isRigid hr, Finset.empty_union, mem_foldr_union_iff,
      List.mem_iff_getElem]
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, hZ⟩
      have hk' : k < ss.length := by simp at hk; omega
      simp only [List.getElem_ofFn] at hZ
      exact ⟨ss[k]'hk', ⟨k, hk', rfl⟩, hZ⟩
    · rintro ⟨u, ⟨k, hk, rfl⟩, hZ⟩
      refine ⟨_, ⟨k, by simp; omega, rfl⟩, ?_⟩; simpa using hZ
  have hcard' : (insert F₁ Q₀.lhsVars).card = Q₀.length + 1 := by
    have hc := hcard
    simp only [PatternUnifProb.lhsVars, hlhs₁, nipkowTerm_toTerm_fv_flex, List.foldr_cons,
      Finset.singleton_union, List.length_cons] at hc
    exact hc
  have hF₁_not_Q₀ : F₁ ∉ Q₀.lhsVars := by
    intro hmem; have h1 := hcard'; rw [Finset.insert_eq_of_mem hmem] at h1
    have hle := PatternUnifProb.lhsVars_card_le fun e he ↦ hflexs e (List.mem_cons_of_mem _ he)
    omega
  have hQ₀_card : Q₀.lhsVars.card = Q₀.length := by
    have h1 := hcard'; rw [Finset.card_insert_of_notMem hF₁_not_Q₀] at h1; omega
  have hHs_disj : Disjoint subEqs.lhsVars (PatternUnifProb.fv (eq₁ :: Q₀)) := by
    rw [hsub_lhs, Finset.disjoint_left]
    exact fun H hH hfv ↦ hHs_fresh H (List.mem_toFinset.mp hH) (Finset.mem_union_right _ hfv)
  have hdisj_lhs : Disjoint subEqs.lhsVars Q₀.lhsVars := by
    refine hHs_disj.mono_right ?_
    rw [PatternUnifProb.fv_eq_lhsVars_union_rhsVars (eq₁ :: Q₀)]
    refine Finset.Subset.trans ?_ Finset.subset_union_left
    simp only [PatternUnifProb.lhsVars, hlhs₁, nipkowTerm_toTerm_fv_flex, List.foldr_cons]
    exact Finset.subset_union_right
  have havoid_sub : avoid ⊆ avoid' :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have hHs_sub_new : Hs.toFinset ⊆ avoid' \ avoid₀ := by
    intro H hH
    have hnot : H ∉ avoid ∪ PatternUnifProb.fv (eq₁ :: Q₀) :=
      hHs_fresh H (List.mem_toFinset.mp hH)
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hH, fun h0 ↦ ?_⟩
    exact hnot (Finset.mem_union_left _ (havoid₀ h0))
  have hfv_new_sub : PatternUnifProb.fv (subEqs ++ Q₀) ⊆
      Hs.toFinset ∪ PatternUnifProb.fv (eq₁ :: Q₀) := by
    intro Y hY
    rw [PatternUnifProb.fv_eq_lhsVars_union_rhsVars, PatternUnifProb.lhsVars_append,
      PatternUnifProb.rhsVars_append, hsub_lhs, hsub_rhs] at hY
    rw [PatternUnifProb.fv_eq_lhsVars_union_rhsVars (eq₁ :: Q₀)]
    simp only [PatternUnifProb.lhsVars, PatternUnifProb.rhsVars, List.foldr_cons,
      Finset.mem_union] at hY ⊢
    tauto
  refine ⟨hwt.comp hwt₁, IsPatternPatternSubst.comp hwt hpat hwt₁ hpat₁, ?_, ?_, ?_,
    havoid₀.trans havoid_sub, hV₀, ?_, ?_, ?_, ?_, ⟨S \ {F₁}, ?_, ?_⟩⟩
  · intro e he; rcases List.mem_append.mp he with he | he
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he; exact ⟨_, _, _, rfl⟩
    · exact hflexs e (List.mem_cons_of_mem _ he)
  · rw [PatternUnifProb.lhsVars_append, Finset.card_union_of_disjoint hdisj_lhs,
      hsub_lhs, List.toFinset_card_of_nodup hHs_nodup, ← hsub_len, hQ₀_card, List.length_append]
  · rw [PatternUnifProb.lhsVars_append, PatternUnifProb.rhsVars_append, hsub_rhs]
    have hrhs_eq : eq₁.rhs.toTerm.fv ∪ Q₀.rhsVars = PatternUnifProb.rhsVars (eq₁ :: Q₀) := by
      simp [PatternUnifProb.rhsVars]
    rw [hrhs_eq, Finset.disjoint_union_left]
    refine ⟨hHs_disj.mono_right ?_, hdisj.mono_left ?_⟩
    · rw [PatternUnifProb.fv_eq_lhsVars_union_rhsVars (eq₁ :: Q₀)]; exact Finset.subset_union_right
    · simp [PatternUnifProb.lhsVars]
  · intro Y hY
    rcases Finset.mem_union.mp (hfv_new_sub hY) with hHs | hQ
    · exact Finset.mem_union_right _ hHs
    · exact havoid_sub (hQfv_av hQ)
  · intro Y hY
    rcases Finset.mem_union.mp (hfv_new_sub hY) with hHs | hQ
    · exact Finset.mem_union_right _ (hHs_sub_new hHs)
    · rcases Finset.mem_union.mp (hQfv_new hQ) with h0 | h1
      · exact Finset.mem_union_left _ h0
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
          ⟨havoid_sub (Finset.mem_sdiff.mp h1).1, (Finset.mem_sdiff.mp h1).2⟩)
  · intro X hX
    have hXav : X ∉ avoid := fun h ↦ hX (havoid_sub h)
    have hXF₁ : X ≠ F₁ := by
      rintro rfl
      exact hX (Finset.mem_union_left _ (Finset.mem_union_right _ (by
        simp [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, hlhs₁, Term.fv_apps])))
    simp [compPatternSubst_apply, hφ_none X hXav, singlePatternSubst_apply, hXF₁]
  · intro X u hu
    rw [compPatternSubst_apply] at hu
    cases h1 : φ X with
    | none =>
      rw [h1] at hu
      simp only [singlePatternSubst_apply] at hu
      split_ifs at hu with hXF
      cases hu
      exact fun Y hY ↦ Finset.mem_union_right _
        (hHs_sub_new (ve1Term_fv_subset hr σs Hs hHs_len hY))
    | some u₀ =>
      rw [h1] at hu; injection hu with hu_eq; subst hu_eq
      intro Y hY
      obtain ⟨Z, hZ, hYZ⟩ := Finset.mem_biUnion.mp
        (NipkowTerm.toTerm_fv_subst_subset ϑ (hpat X u₀ h1) hY)
      simp only [ϑ, singlePatternSubst_apply] at hYZ
      split_ifs at hYZ with hZF
      · exact Finset.mem_union_right _ (hHs_sub_new (ve1Term_fv_subset hr σs Hs hHs_len hYZ))
      · rw [Finset.mem_singleton] at hYZ; subst hYZ
        rcases Finset.mem_union.mp (hφ_fv X u₀ h1 hZ) with h0 | hdiff
        · exact Finset.mem_union_left _ h0
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
            ⟨havoid_sub (Finset.mem_sdiff.mp hdiff).1, (Finset.mem_sdiff.mp hdiff).2⟩)
  · refine (PatternSubst.fvOn_comp_subset hpat ϑ V₀).trans ?_
    refine (PatternSubst.fvOn_mono hfv_sub ϑ).trans ?_
    refine (PatternSubst.fvOn_singlePatternSubst_subset _ F₁
      (ve1Term_fv_subset hr σs Hs hHs_len)).trans ?_
    intro Y hY
    rw [PatternUnifProb.lhsVars_append, PatternUnifProb.rhsVars_append]
    change Y ∈ subEqs.lhsVars ∪ Q₀.lhsVars ∪ (subEqs.rhsVars ∪ Q₀.rhsVars) ∪ S \ {F₁}
    rw [hsub_lhs, hsub_rhs]
    simp only [PatternUnifProb.lhsVars, PatternUnifProb.rhsVars, hlhs₁,
      nipkowTerm_toTerm_fv_flex, List.foldr_cons, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_singleton] at hY ⊢
    tauto
  · have hunion : (subEqs ++ Q₀).lhsVars ∪ (subEqs ++ Q₀).rhsVars ∪ (S \ {F₁}) =
        subEqs.lhsVars ∪ (Q₀.lhsVars ∪ PatternUnifProb.rhsVars (eq₁ :: Q₀) ∪ (S \ {F₁})) := by
      rw [PatternUnifProb.lhsVars_append, PatternUnifProb.rhsVars_append, hsub_rhs]
      have hrhs_eq : eq₁.rhs.toTerm.fv ∪ Q₀.rhsVars = PatternUnifProb.rhsVars (eq₁ :: Q₀) := by
        simp [PatternUnifProb.rhsVars]
      rw [hrhs_eq]; ac_rfl
    have hnotF₁ : F₁ ∉ Q₀.lhsVars ∪ PatternUnifProb.rhsVars (eq₁ :: Q₀) ∪ (S \ {F₁}) := by
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, not_or]
      refine ⟨⟨hF₁_not_Q₀, fun hmem ↦ Finset.disjoint_left.mp hdisj
        (by simp only [PatternUnifProb.lhsVars, hlhs₁, nipkowTerm_toTerm_fv_flex,
          List.foldr_cons, Finset.mem_union]; exact Or.inl (Finset.mem_singleton_self _))
        hmem⟩, fun h ↦ (h.2 trivial).elim⟩
    have hinsF₁ : insert F₁ (Q₀.lhsVars ∪ PatternUnifProb.rhsVars (eq₁ :: Q₀) ∪ (S \ {F₁})) =
        PatternUnifProb.lhsVars (eq₁ :: Q₀) ∪ PatternUnifProb.rhsVars (eq₁ :: Q₀) ∪ S := by
      ext Z
      simp only [PatternUnifProb.lhsVars, hlhs₁, nipkowTerm_toTerm_fv_flex, List.foldr_cons,
        Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff]
      tauto
    have hrest_le : (Q₀.lhsVars ∪ PatternUnifProb.rhsVars (eq₁ :: Q₀) ∪ (S \ {F₁})).card ≤
        Q₀.length + k := by
      have h1 := Finset.card_insert_of_notMem hnotF₁
      rw [hinsF₁] at h1; simp only [List.length_cons] at hcard_le; omega
    have hlen_app : (ve1SubEqs eq₁ xs₁ hxs_nodup hlen_xs hxs ss σs hlen_ss hss hss_pat
        Hs hHs_len hHs_ty ++ Q₀).length = subEqs.length + Q₀.length := List.length_append
    rw [hunion, hlen_app]
    refine (Finset.card_union_le _ _).trans ?_
    rw [hsub_lhs, List.toFinset_card_of_nodup hHs_nodup, ← hsub_len]; omega

private lemma PatternUnifProb.lhsVars_subst_of_lhs_eq [DecidableEq V] {sig : Signature B F V}
    {ϑ : PatternSubst B F V} (hwt : IsWellTypedPatternSubst sig ϑ)
    (hpat : IsPatternPatternSubst ϑ) :
    ∀ {Q : PatternUnifProb sig},
      (∀ e ∈ Q, (e.subst hwt hpat).lhs = e.lhs) →
      (PatternUnifProb.subst hwt hpat Q).lhsVars = Q.lhsVars
  | [], _ => rfl
  | e :: Q, h => by
    simp only [PatternUnifProb.subst, List.map_cons, PatternUnifProb.lhsVars, List.foldr_cons]
    rw [h e List.mem_cons_self]
    have ih := PatternUnifProb.lhsVars_subst_of_lhs_eq hwt hpat
      fun u hu ↦ h u (List.mem_cons_of_mem _ hu)
    simp only [PatternUnifProb.subst_def, PatternUnifProb.lhsVars] at ih
    rw [ih]

private lemma varElimInv_step_ve2 [DecidableEq V] {sig : Signature B F V}
    {V₀ avoid₀ : Finset V} {k : ℕ} {eq₁ : PatternUnifEq sig} {Q₀ : PatternUnifProb sig}
    {φ : PatternSubst B F V} {avoid : Finset V}
    {F₁ G₁ H : V} {xs₁ ys₁ : List ℕ} {ϑ : PatternSubst B F V}
    (hinv : VarElimInv sig V₀ avoid₀ k (eq₁ :: Q₀) φ avoid)
    (hlhs₁ : eq₁.lhs = .flex F₁ xs₁) (hrhs₁ : eq₁.rhs = .flex G₁ ys₁)
    (hH_fresh : H ∉ avoid ∪ PatternUnifProb.fv (eq₁ :: Q₀))
    (hwt₂ : IsWellTypedPatternSubst sig ϑ) (hpat₂ : IsPatternPatternSubst ϑ)
    (hϑ_supp : ∀ X, X ≠ F₁ → X ≠ G₁ → ϑ X = none)
    (hϑ_F : ∃ tF, ϑ F₁ = some tF) (hϑ_G : ∃ tG, ϑ G₁ = some tG)
    (hϑ_fv : ∀ X u, ϑ X = some u → u.toTerm.fv = {H}) :
    VarElimInv sig V₀ avoid₀ k (Q₀.subst hwt₂ hpat₂) (compPatternSubst φ ϑ)
      (insert H (avoid ∪ PatternUnifProb.fv (eq₁ :: Q₀))) := by
  obtain ⟨hwt, hpat, hflexs, hcard, hdisj, havoid₀, hV₀, hQfv_av, hQfv_new, hφ_none, hφ_fv,
    ⟨S, hfv_sub, hcard_le⟩⟩ := hinv
  let avoid' := insert H (avoid ∪ PatternUnifProb.fv (eq₁ :: Q₀))
  have havoid_sub : avoid ⊆ avoid' :=
    Finset.subset_union_left.trans (Finset.subset_insert _ _)
  have hH_new : H ∈ avoid' \ avoid₀ := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, fun h0 ↦ ?_⟩
    exact hH_fresh (Finset.mem_union_left _ (havoid₀ h0))
  have hcard' : (insert F₁ Q₀.lhsVars).card = Q₀.length + 1 := by
    have hc := hcard
    simp only [PatternUnifProb.lhsVars, hlhs₁, nipkowTerm_toTerm_fv_flex, List.foldr_cons,
      Finset.singleton_union, List.length_cons] at hc
    exact hc
  have hF₁_not_Q₀ : F₁ ∉ Q₀.lhsVars := by
    intro hmem; have h1 := hcard'; rw [Finset.insert_eq_of_mem hmem] at h1
    have hle := PatternUnifProb.lhsVars_card_le fun e he ↦ hflexs e (List.mem_cons_of_mem _ he)
    omega
  have hG₁_not_Q₀ : G₁ ∉ Q₀.lhsVars := fun hmem ↦
    Finset.disjoint_left.mp hdisj (Finset.mem_union_right _ hmem)
      (by simp only [PatternUnifProb.rhsVars, hrhs₁, nipkowTerm_toTerm_fv_flex,
        List.foldr_cons, Finset.mem_union]; exact Or.inl (Finset.mem_singleton_self _))
  have hF₁_ne_G₁ : F₁ ≠ G₁ := by
    intro hEq; subst hEq
    exact Finset.disjoint_left.mp hdisj
      (by simp only [PatternUnifProb.lhsVars, hlhs₁, nipkowTerm_toTerm_fv_flex,
        List.foldr_cons, Finset.mem_union]; exact Or.inl (Finset.mem_singleton_self _))
      (by simp only [PatternUnifProb.rhsVars, hrhs₁, nipkowTerm_toTerm_fv_flex,
        List.foldr_cons, Finset.mem_union]; exact Or.inl (Finset.mem_singleton_self _))
  have hmem_lhs : ∀ (R : PatternUnifProb sig) (e : PatternUnifEq sig),
      e ∈ R → e.lhs.toTerm.fv ⊆ R.lhsVars := by
    intro R e he
    induction R with
    | nil => cases he
    | cons e' R ih =>
      simp only [PatternUnifProb.lhsVars, List.foldr_cons]
      rcases List.mem_cons.mp he with rfl | he
      · exact Finset.subset_union_left
      · exact (ih he).trans Finset.subset_union_right
  have hQ₀_lhs_subst : ∀ e ∈ Q₀, (e.subst hwt₂ hpat₂).lhs = e.lhs := by
    intro e he
    obtain ⟨Δ, X, zs, hXe⟩ := hflexs e (List.mem_cons_of_mem _ he)
    have hX_mem : X ∈ Q₀.lhsVars := hmem_lhs Q₀ e he
      (by simp only [hXe, nipkowTerm_toTerm_fv_lams_flex, Finset.mem_singleton])
    simp [PatternUnifEq.subst_lhs, hXe, NipkowTerm.subst_flex,
      hϑ_supp X (fun h ↦ hF₁_not_Q₀ (h ▸ hX_mem)) (fun h ↦ hG₁_not_Q₀ (h ▸ hX_mem))]
  have hQ'_lhs : (Q₀.subst hwt₂ hpat₂).lhsVars = Q₀.lhsVars :=
    PatternUnifProb.lhsVars_subst_of_lhs_eq hwt₂ hpat₂ hQ₀_lhs_subst
  have hQ₀_card : Q₀.lhsVars.card = Q₀.length := by
    have h1 := hcard'; rw [Finset.card_insert_of_notMem hF₁_not_Q₀] at h1; omega
  have hQ'_rhs : (Q₀.subst hwt₂ hpat₂).rhsVars ⊆ (Q₀.rhsVars \ {F₁, G₁}) ∪ {H} :=
    (Q₀.rhsVars_subst_subset hwt₂ hpat₂).trans
      (PatternSubst.fvOn_ve2_subset Q₀.rhsVars F₁ G₁ H hϑ_supp hϑ_F hϑ_G hϑ_fv)
  have hQ'_fv_sub : PatternUnifProb.fv (Q₀.subst hwt₂ hpat₂) ⊆
      insert H (PatternUnifProb.fv (eq₁ :: Q₀)) := by
    intro Y hY
    have hY1 := (Q₀.fv_subst_subset hwt₂ hpat₂) hY
    have hY2 := PatternSubst.fvOn_ve2_subset (PatternUnifProb.fv Q₀)
      F₁ G₁ H hϑ_supp hϑ_F hϑ_G hϑ_fv hY1
    rcases Finset.mem_union.mp hY2 with hQ | hH
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_sdiff.mp hQ).1)
    · rw [Finset.mem_singleton.mp hH]; exact Finset.mem_insert_self _ _
  refine ⟨hwt.comp hwt₂, IsPatternPatternSubst.comp hwt hpat hwt₂ hpat₂, ?_, ?_, ?_,
    havoid₀.trans havoid_sub, hV₀, ?_, ?_, ?_, ?_, ⟨insert H (S \ {F₁, G₁}), ?_, ?_⟩⟩
  · intro e he; obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    obtain ⟨Δ, X, zs, hXe⟩ := hflexs e₀ (List.mem_cons_of_mem _ he₀)
    rw [hQ₀_lhs_subst e₀ he₀]; exact ⟨Δ, X, zs, hXe⟩
  · rw [hQ'_lhs, hQ₀_card, PatternUnifProb.subst_def, List.length_map]
  · rw [hQ'_lhs, Finset.disjoint_left]
    intro Y hYL hYR
    rcases Finset.mem_union.mp (hQ'_rhs hYR) with hR | hH
    · exact Finset.disjoint_left.mp hdisj
        (Finset.mem_union_right _ hYL)
        (Finset.mem_union_right _ (Finset.mem_sdiff.mp hR).1)
    · rw [Finset.mem_singleton] at hH; subst hH
      exact hH_fresh (Finset.mem_union_right _ (by
        rw [PatternUnifProb.fv_eq_lhsVars_union_rhsVars (eq₁ :: Q₀)]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ hYL)))
  · intro Y hY
    rcases Finset.mem_insert.mp (hQ'_fv_sub hY) with rfl | hQ
    · exact Finset.mem_insert_self _ _
    · exact havoid_sub (hQfv_av hQ)
  · intro Y hY
    rcases Finset.mem_insert.mp (hQ'_fv_sub hY) with rfl | hQ
    · exact Finset.mem_union_right _ hH_new
    · rcases Finset.mem_union.mp (hQfv_new hQ) with h0 | hdiff
      · exact Finset.mem_union_left _ h0
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
          ⟨havoid_sub (Finset.mem_sdiff.mp hdiff).1, (Finset.mem_sdiff.mp hdiff).2⟩)
  · intro X hX
    have hXav : X ∉ avoid := fun h ↦ hX (havoid_sub h)
    have hXF₁ : X ≠ F₁ := by
      rintro rfl
      exact hX (Finset.mem_insert_of_mem (Finset.mem_union_right _ (by
        simp [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, hlhs₁, Term.fv_apps])))
    have hXG₁ : X ≠ G₁ := by
      rintro rfl
      exact hX (Finset.mem_insert_of_mem (Finset.mem_union_right _ (by
        simp [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, hrhs₁, Term.fv_apps])))
    simp [compPatternSubst_apply, hφ_none X hXav, hϑ_supp X hXF₁ hXG₁]
  · intro X u hu
    rw [compPatternSubst_apply] at hu
    cases h1 : φ X with
    | none =>
      rw [h1] at hu
      exact fun Y hY ↦ by
        rw [hϑ_fv X u hu, Finset.mem_singleton] at hY; subst hY
        exact Finset.mem_union_right _ hH_new
    | some u₀ =>
      rw [h1] at hu; injection hu with hu_eq; subst hu_eq
      intro Y hY
      obtain ⟨Z, hZ, hYZ⟩ := Finset.mem_biUnion.mp
        (NipkowTerm.toTerm_fv_subst_subset ϑ (hpat X u₀ h1) hY)
      cases h2 : ϑ Z with
      | some tZ =>
        rw [h2] at hYZ; dsimp only at hYZ
        rw [hϑ_fv Z tZ h2, Finset.mem_singleton] at hYZ; subst hYZ
        exact Finset.mem_union_right _ hH_new
      | none =>
        rw [h2, Finset.mem_singleton] at hYZ; subst hYZ
        rcases Finset.mem_union.mp (hφ_fv X u₀ h1 hZ) with h0 | hdiff
        · exact Finset.mem_union_left _ h0
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
            ⟨havoid_sub (Finset.mem_sdiff.mp hdiff).1, (Finset.mem_sdiff.mp hdiff).2⟩)
  · refine (PatternSubst.fvOn_comp_subset hpat ϑ V₀).trans ?_
    refine (PatternSubst.fvOn_mono hfv_sub ϑ).trans ?_
    refine (PatternSubst.fvOn_ve2_subset _ F₁ G₁ H hϑ_supp hϑ_F hϑ_G hϑ_fv).trans ?_
    intro Y hY
    simp only [PatternUnifProb.lhsVars, PatternUnifProb.rhsVars, hlhs₁, hrhs₁,
      nipkowTerm_toTerm_fv_flex, List.foldr_cons, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton, not_or] at hY
    rw [hQ'_lhs]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton, not_or]
    rcases hY with ⟨(hL | hR) | hS, hYF, hYG⟩ | hH
    · rcases hL with rfl | hL
      · exact absurd rfl hYF
      · exact Or.inl (Or.inl hL)
    · rcases hR with rfl | hR
      · exact absurd rfl hYG
      · exact Or.inl (Or.inr (Q₀.mem_rhsVars_subst_of_none hwt₂ hpat₂ (hϑ_supp Y hYF hYG) hR))
    · exact Or.inr (Or.inr ⟨hS, hYF, hYG⟩)
    · subst hH; exact Or.inr (Or.inl rfl)
  · let U := (Q₀.subst hwt₂ hpat₂).lhsVars ∪ (Q₀.subst hwt₂ hpat₂).rhsVars ∪
        insert H (S \ {F₁, G₁})
    let T := PatternUnifProb.lhsVars (eq₁ :: Q₀) ∪ PatternUnifProb.rhsVars (eq₁ :: Q₀) ∪ S
    have hH_ne_F₁ : H ≠ F₁ := fun h ↦ hH_fresh (Finset.mem_union_right _ (by
      rw [PatternUnifProb.fv_eq_lhsVars_union_rhsVars (eq₁ :: Q₀)]
      simp [PatternUnifProb.lhsVars, hlhs₁, Term.fv_apps, h]))
    have hH_ne_G₁ : H ≠ G₁ := fun h ↦ hH_fresh (Finset.mem_union_right _ (by
      rw [PatternUnifProb.fv_eq_lhsVars_union_rhsVars (eq₁ :: Q₀)]
      simp [PatternUnifProb.rhsVars, hrhs₁, Term.fv_apps, h]))
    have hnotF₁_U : F₁ ∉ U := by
      simp only [U, hQ'_lhs, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff,
        Finset.mem_singleton, not_or]
      refine ⟨⟨hF₁_not_Q₀, fun hmem ↦ ?_⟩, hH_ne_F₁.symm, fun h ↦ (h.2.1 trivial).elim⟩
      rcases Finset.mem_union.mp (hQ'_rhs hmem) with hR | hH
      · exact Finset.disjoint_left.mp hdisj
          (by simp only [PatternUnifProb.lhsVars, hlhs₁, nipkowTerm_toTerm_fv_flex,
            List.foldr_cons, Finset.mem_union]; exact Or.inl (Finset.mem_singleton_self _))
          (by simp only [PatternUnifProb.rhsVars, List.foldr_cons, Finset.mem_union]
              exact Or.inr (Finset.mem_sdiff.mp hR).1)
      · exact hH_ne_F₁ (Finset.mem_singleton.mp hH).symm
    have hnotG₁_U : G₁ ∉ U := by
      simp only [U, hQ'_lhs, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff,
        Finset.mem_singleton, not_or]
      refine ⟨⟨hG₁_not_Q₀, fun hmem ↦ ?_⟩, hH_ne_G₁.symm, fun h ↦ (h.2.2 trivial).elim⟩
      rcases Finset.mem_union.mp (hQ'_rhs hmem) with hR | hH
      · exact (Finset.mem_sdiff.mp hR).2 (by simp)
      · exact hH_ne_G₁ (Finset.mem_singleton.mp hH).symm
    have hsub_T : insert F₁ (insert G₁ U) ⊆ insert H T := by
      intro Z hZ
      dsimp only [U] at hZ
      rw [hQ'_lhs] at hZ
      simp only [T, PatternUnifProb.lhsVars, PatternUnifProb.rhsVars, hlhs₁, hrhs₁,
        nipkowTerm_toTerm_fv_flex, List.foldr_cons, Finset.mem_insert, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_sdiff] at hZ ⊢
      rcases hZ with rfl | rfl | (hL | hR) | hH | ⟨hS, _⟩
      · exact Or.inr (Or.inl (Or.inl (Or.inl rfl)))
      · exact Or.inr (Or.inl (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inl (Or.inl (Or.inr hL)))
      · rcases Finset.mem_union.mp (hQ'_rhs hR) with hR0 | hH
        · exact Or.inr (Or.inl (Or.inr (Or.inr (Finset.mem_sdiff.mp hR0).1)))
        · exact Or.inl (Finset.mem_singleton.mp hH)
      · exact Or.inl hH
      · exact Or.inr (Or.inr hS)
    have hcard_ins : (insert F₁ (insert G₁ U)).card = U.card + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hF₁_ne_G₁, hnotF₁_U]),
        Finset.card_insert_of_notMem hnotG₁_U]
    have hle_ins : (insert F₁ (insert G₁ U)).card ≤ T.card + 1 :=
      (Finset.card_le_card hsub_T).trans (Finset.card_insert_le H T)
    have hlen_sub : (Q₀.subst hwt₂ hpat₂).length = Q₀.length := by
      simp [PatternUnifProb.subst_def]
    simp only [List.length_cons] at hcard_le
    change T.card ≤ Q₀.length + 1 + k at hcard_le
    change U.card ≤ (Q₀.subst hwt₂ hpat₂).length + k
    omega

/-- Every `VarElimStep` preserves `VarElimInv`. -/
theorem varElimStep_inv [DecidableEq V] {sig : Signature B F V}
    {V₀ avoid₀ : Finset V} {k : ℕ}
    {s s' : PatternUnifProb sig × PatternSubst B F V × Finset V}
    (hinv : VarElimInv sig V₀ avoid₀ k s.1 s.2.1 s.2.2) (hstep : VarElimStep sig s s') :
    VarElimInv sig V₀ avoid₀ k s'.1 s'.2.1 s'.2.2 := by
  cases hstep with
  | @abs eq₁ Q₀ φ avoid τ τ' lhs' rhs' hlhs₁ hrhs₁ hty hlhs_wt hrhs_wt hlhs_pat hrhs_pat =>
    obtain ⟨hwt, hpat, hflexs, hcard, hdisj, havoid₀, hV₀, hQfv_av, hQfv_new, hφ_none, hφ_fv,
      ⟨S, hfv_sub, hcard_le⟩⟩ := hinv
    let eq₁' : PatternUnifEq sig :=
      ⟨τ :: eq₁.ctx, lhs', rhs', τ', hlhs_wt, hrhs_wt, hlhs_pat, hrhs_pat⟩
    have hlhs_eq : PatternUnifProb.lhsVars (eq₁' :: Q₀) =
        PatternUnifProb.lhsVars (eq₁ :: Q₀) := by
      simp [eq₁', PatternUnifProb.lhsVars, hlhs₁]
    have hrhs_eq : PatternUnifProb.rhsVars (eq₁' :: Q₀) =
        PatternUnifProb.rhsVars (eq₁ :: Q₀) := by
      simp [eq₁', PatternUnifProb.rhsVars, hrhs₁]
    have hfv_eq : PatternUnifProb.fv (eq₁' :: Q₀) = PatternUnifProb.fv (eq₁ :: Q₀) := by
      rw [PatternUnifProb.fv_eq_lhsVars_union_rhsVars,
        PatternUnifProb.fv_eq_lhsVars_union_rhsVars, hlhs_eq, hrhs_eq]
    change VarElimInv sig V₀ avoid₀ k (eq₁' :: Q₀) φ avoid
    rw [VarElimInv, hlhs_eq, hrhs_eq, hfv_eq]
    refine ⟨hwt, hpat, ?_, hcard, hdisj, havoid₀, hV₀, hQfv_av, hQfv_new, hφ_none, hφ_fv,
      ⟨S, hfv_sub, hcard_le⟩⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · obtain ⟨Δ, F₁, xs₁, hΔ⟩ := hflexs eq₁ List.mem_cons_self
      cases Δ with
      | nil => rw [hlhs₁] at hΔ; cases hΔ
      | cons σ Δ' =>
        simp only [NipkowTerm.lams_cons, hlhs₁, NipkowTerm.lam.injEq] at hΔ
        exact ⟨Δ', F₁, xs₁, hΔ.2⟩
    · exact hflexs e (List.mem_cons_of_mem _ he)
  | @ve1 eq₁ Q₀ _ _ F₁ xs₁ τs δ a ss σs Hs hlhs₁ hrhs₁ hty hF hlen_xs hxs hr ha hin
      hlen_ss hss hHs_len hHs_nodup hHs_fresh hHs_ty hxs_nodup hss_pat =>
    exact varElimInv_step_ve1 hinv hlhs₁ hrhs₁ hF hlen_xs hxs hr ha hin hlen_ss hss
      hHs_len hHs_nodup hHs_fresh hHs_ty hxs_nodup hss_pat
  | @ve2 eq₁ Q₀ _ _ F₁ G₁ xs₁ ys₁ τs σs δ H hlhs₁ hrhs₁ _ hF_ne_G _ _ _ _
      hH_fresh hwt₂ hpat₂ =>
    exact varElimInv_step_ve2 hinv hlhs₁ hrhs₁ hH_fresh hwt₂ hpat₂
      (fun X hXF hXG ↦ by simp [ve2Subst, hXF, hXG])
      ⟨projFlexTerm F xs₁ τs H (commonBoundVars xs₁ ys₁), by simp [ve2Subst]⟩
      ⟨projFlexTerm F ys₁ σs H (commonBoundVars xs₁ ys₁), by simp [ve2Subst, hF_ne_G.symm]⟩
      (fun X u hu ↦ by
        simp only [ve2Subst] at hu
        split_ifs at hu <;> cases hu <;> simp)

/-- `varelimsu` preserves `VarElimInv`. -/
theorem varelimsu_inv [DecidableEq V] (sig : Signature B F V) (V₀ avoid₀ : Finset V) (k : ℕ) :
    ∀ (Q : PatternUnifProb sig) (φ : PatternSubst B F V) (avoid : Finset V),
      VarElimInv sig V₀ avoid₀ k Q φ avoid →
      let res := varelimsu sig Q φ avoid
      VarElimInv sig V₀ avoid₀ k res.1 res.2.1 res.2.2 := by
  intro Q
  induction Q using (InvImage.wf PatternUnifProb.rhsSizeMultiset
    Multiset.wellFounded_isDershowitzMannaLT).induction with
  | h Q ih =>
    intro φ avoid hinv
    rw [varelimsu, WellFounded.fix_eq]
    cases hdet : varelimStepDet sig (Q, φ, avoid) with
    | none => exact hinv
    | some p =>
      rcases p with ⟨s', hstep⟩
      exact ih s'.1 (varElimStep_measure_lt hstep) s'.2.1 s'.2.2
        (varElimStep_inv hinv hstep)

/-- Initial invariant `VarElimInv` for `[eq]` with `eq.lhs = .flex F₀ xs`, `F₀ ∉ eq.rhs.fv`,
and `insert F₀ eq.rhs.fv ⊆ avoid₀`. -/
theorem varElimInv_init [DecidableEq V] (sig : Signature B F V)
    (eq : PatternUnifEq sig) (F₀ : V) (xs : List ℕ) (avoid₀ : Finset V)
    (hlhs : eq.lhs = .flex F₀ xs) (hnotmem : F₀ ∉ eq.rhs.toTerm.fv)
    (hsub : insert F₀ eq.rhs.toTerm.fv ⊆ avoid₀) :
    VarElimInv sig (insert F₀ eq.rhs.toTerm.fv) avoid₀ eq.rhs.toTerm.fv.card
      [eq] idPatternSubst avoid₀ := by
  refine ⟨fun _ _ h ↦ by simp [idPatternSubst_apply] at h,
    fun _ _ h ↦ by simp [idPatternSubst_apply] at h, ?_, ?_, ?_,
    Finset.Subset.rfl, hsub, ?_, ?_, fun _ _ ↦ rfl, fun _ _ h ↦ (by cases h), ⟨∅, ?_, ?_⟩⟩
  · intro e he; rcases List.mem_singleton.mp he with rfl; exact ⟨[], F₀, xs, hlhs⟩
  · simp only [PatternUnifProb.lhsVars, hlhs, nipkowTerm_toTerm_fv_flex, List.foldr_cons,
      List.foldr_nil, Finset.union_empty, Finset.card_singleton, List.length_singleton]
  · simp only [PatternUnifProb.lhsVars, PatternUnifProb.rhsVars, hlhs,
      nipkowTerm_toTerm_fv_flex, List.foldr_cons, List.foldr_nil, Finset.union_empty,
      Finset.disjoint_singleton_left, hnotmem, not_false_eq_true]
  · intro X hX
    apply hsub
    simp only [PatternUnifProb.fv_cons, PatternUnifProb.fv_nil, Finset.union_empty,
      PatternUnifEq.fv_apply, hlhs, nipkowTerm_toTerm_fv_flex, Finset.singleton_union] at hX
    exact hX
  · intro X hX
    apply Finset.mem_union_left
    simp only [PatternUnifProb.fv_cons, PatternUnifProb.fv_nil, Finset.union_empty,
      PatternUnifEq.fv_apply, hlhs, nipkowTerm_toTerm_fv_flex, Finset.singleton_union] at hX
    exact hX
  · intro X hX
    simp only [PatternSubst.fvOn_def, idPatternSubst_apply, Finset.mem_biUnion,
      Finset.mem_singleton] at hX
    obtain ⟨Y, hY, rfl⟩ := hX
    simp only [PatternUnifProb.lhsVars, PatternUnifProb.rhsVars, hlhs,
      nipkowTerm_toTerm_fv_flex, List.foldr_cons, List.foldr_nil, Finset.union_empty,
      Finset.mem_union]
    rcases Finset.mem_insert.mp hY with rfl | hY
    · exact Or.inl (Finset.mem_singleton_self _)
    · exact Or.inr hY
  · simp only [PatternUnifProb.lhsVars, PatternUnifProb.rhsVars, hlhs,
      nipkowTerm_toTerm_fv_flex, List.foldr_cons, List.foldr_nil, Finset.union_empty,
      List.length_singleton]
    exact (Finset.card_union_le _ _).trans (by simp)

/-- Well-typedness, pattern preservation, fresh-variable containment, and free-variable bound for
`varelimsu` on an initial equation `F(xs) ≃^? rhs` with `F ∉ rhs.fv`
(lines 415–416, 457–463, 524). -/
theorem varelimsu_spec [DecidableEq V] (sig : Signature B F V)
    (eq : PatternUnifEq sig) (F₀ : V) (xs : List ℕ) (avoid₀ : Finset V)
    (hlhs : eq.lhs = .flex F₀ xs) (hnotmem : F₀ ∉ eq.rhs.toTerm.fv)
    (hsub : insert F₀ eq.rhs.toTerm.fv ⊆ avoid₀) :
    let res := varelimsu sig [eq] idPatternSubst avoid₀
    let V₀ := insert F₀ eq.rhs.toTerm.fv
    let ϑ := restrictPatternSubst V₀ res.2.1
    IsWellTypedPatternSubst sig ϑ ∧ IsPatternPatternSubst ϑ ∧
    avoid₀ ⊆ res.2.2 ∧
    (∀ X u, ϑ X = some u → u.toTerm.fv ⊆ V₀ ∪ (res.2.2 \ avoid₀)) ∧
    (res.1 = [] → (PatternSubst.fvOn V₀ ϑ).card ≤ eq.rhs.toTerm.fv.card) := by
  let V₀ := insert F₀ eq.rhs.toTerm.fv
  obtain ⟨hwt_res, hpat_res, _, _, _, havoid, _, _, _, _, hfv_res, ⟨S, hfv_sub, hcard_le⟩⟩ :=
    varelimsu_inv sig V₀ avoid₀ eq.rhs.toTerm.fv.card [eq] idPatternSubst avoid₀
      (varElimInv_init sig eq F₀ xs avoid₀ hlhs hnotmem hsub)
  refine ⟨?_, ?_, havoid, ?_, ?_⟩
  · intro X u hu; simp only [restrictPatternSubst_apply] at hu; split_ifs at hu with hX
    exact hwt_res X u hu
  · intro X u hu; simp only [restrictPatternSubst_apply] at hu; split_ifs at hu with hX
    exact hpat_res X u hu
  · intro X u hu; simp only [restrictPatternSubst_apply] at hu; split_ifs at hu with hX
    exact hfv_res X u hu
  · intro hnil
    have hfv_rest :
        PatternSubst.fvOn V₀
          (restrictPatternSubst V₀ (varelimsu sig [eq] idPatternSubst avoid₀).2.1) =
          PatternSubst.fvOn V₀ (varelimsu sig [eq] idPatternSubst avoid₀).2.1 := by
      ext Y; simp only [PatternSubst.fvOn_def, restrictPatternSubst_apply, Finset.mem_biUnion]
      constructor <;> rintro ⟨X, hX, hY⟩ <;> refine ⟨X, hX, ?_⟩
      · simpa [hX] using hY
      · simpa [hX] using hY
    rw [hfv_rest]; rw [hnil] at hfv_sub hcard_le
    simp only [PatternUnifProb.lhsVars, PatternUnifProb.rhsVars, List.foldr_nil,
      Finset.empty_union, List.length_nil, zero_add] at hfv_sub hcard_le
    exact (Finset.card_le_card hfv_sub).trans hcard_le

end VariableElimination

end Papers.arxiv_2507_13208
