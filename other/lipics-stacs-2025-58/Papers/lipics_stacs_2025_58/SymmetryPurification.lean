module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Kawałek and Armin Weiß, "Violating
   Constant Degree Hypothesis Requires Breaking Symmetry", lipics-stacs-2025-58, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2025.58. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.lipics_stacs_2025_58.Circuits
public import Papers.lipics_stacs_2025_58.DegreeDecreasing
public import Papers.lipics_stacs_2025_58.SymmetryPurificationPsp
public import Papers.lipics_stacs_2025_58.Hypergraph

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Symmetry Purification (Lemma 14)

This file formalizes Lemma 14 of `lipics-stacs-2025-58` (DOI: `10.4230/LIPIcs.STACS.2025.58`):
every symmetric closure `s(G; u)` of an `𝔽_p`-labeled `d`-hypergraph with a maximal fully
symmetric subset `C` of size `|C| > |V| / 2` is equivalent over `{0, 1}^V` to an `𝔽_q`-linear
combination of expressions `s(H; r)` with `H ∈ sp(V, C)` (`d`-bounded).
-/

public section

namespace Papers.lipics_stacs_2025_58

open Finset


section Lemma14Part2

private noncomputable def badEdgesComp {p : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : LabeledHypergraph p V) (C' : Finset V) : Finset (Finset V) :=
  Finset.univ.filter fun e : Finset V ↦
    H.lam e ≠ 0 ∧ (∀ v ∈ e, v ∉ C') ∧ 2 ≤ e.card

private theorem no_nonunary_in_sdiff_of_psp {p : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H₀ : LabeledHypergraph p V} {C C' : Finset V}
    (hpsp : IsPartiallySymmetryPurified H₀ C)
    (hCC' : C ⊆ C') (hC'_fs : H₀.IsFullySymmetric C')
    (hbig : Fintype.card V < 2 * C.card) :
    ∀ e : Finset V, H₀.lam e ≠ 0 → e ⊆ C' → e ⊆ C ∨ e.card = 1 := by
  intro e hlam heC'
  by_cases hsubC : e ⊆ C
  · exact Or.inl hsubC
  · right
    have heCb : ∀ v ∈ e, v ∉ C := by
      rcases hpsp.2 e hlam with h1 | h2
      · exact absurd h1 hsubC
      · exact h2
    have he_ne : e.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      subst hemp
      exact hlam H₀.lam_empty
    by_contra hcard1
    have he2 : 2 ≤ e.card := by
      have hpos : 1 ≤ e.card := Finset.card_pos.2 he_ne
      omega
    have hCne : C.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨a, haC⟩ := hCne
    obtain ⟨b, hbe⟩ := he_ne
    let e' : Finset V := insert a (e.erase b)
    have ha_not : a ∉ e.erase b := fun h ↦ heCb a (Finset.mem_of_mem_erase h) haC
    have hcard_eq : e'.card = e.card := by
      rw [Finset.card_insert_of_notMem ha_not, Finset.card_erase_of_mem hbe]
      omega
    have hsdiff_eq : e' \ C' = e \ C' := by
      have he1 : e' ⊆ C' := by
        intro v hv
        rcases Finset.mem_insert.1 hv with rfl | hv
        · exact hCC' haC
        · exact heC' (Finset.mem_of_mem_erase hv)
      rw [Finset.sdiff_eq_empty_iff_subset.2 he1, Finset.sdiff_eq_empty_iff_subset.2 heC']
    have hlam' : H₀.lam e' ≠ 0 := by
      rw [hC'_fs e' e hcard_eq hsdiff_eq]
      exact hlam
    rcases hpsp.2 e' hlam' with hsub' | hcomp'
    · have hpos_er : 0 < (e.erase b).card := by
        rw [Finset.card_erase_of_mem hbe]
        omega
      obtain ⟨x, hx⟩ := Finset.card_pos.1 hpos_er
      exact absurd (hsub' (Finset.mem_insert_of_mem hx)) (heCb x (Finset.mem_of_mem_erase hx))
    · exact absurd haC (hcomp' a (Finset.mem_insert_self _ _))

private theorem no_nonunary_on_strict_superset {p : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H₀ : LabeledHypergraph p V} {C C' : Finset V}
    (hpsp : IsPartiallySymmetryPurified H₀ C)
    (hCC' : C ⊆ C') (hne : C' ≠ C) (hC'_fs : H₀.IsFullySymmetric C')
    (hbig : Fintype.card V < 2 * C.card) :
    ∀ e : Finset V, H₀.lam e ≠ 0 → e ⊆ C' → e.card = 1 := by
  intro e hlam heC'
  have he_ne : e.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    exact hlam H₀.lam_empty
  by_contra hcard1
  have he2 : 2 ≤ e.card := by
    have hpos : 1 ≤ e.card := Finset.card_pos.2 he_ne
    omega
  have hss : C ⊂ C' := Finset.ssubset_iff_subset_ne.2 ⟨hCC', hne.symm⟩
  obtain ⟨v₀, hv₀C', hv₀C⟩ := Finset.exists_of_ssubset hss
  have hCne : C.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨a, haC⟩ := hCne
  have hav : a ≠ v₀ := fun h ↦ hv₀C (h ▸ haC)
  have hsub2 : ({a, v₀} : Finset V) ⊆ C' := by
    intro v hv
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact hCC' haC
    · rw [Finset.mem_singleton] at hv; exact hv ▸ hv₀C'
  have hcard_sdiff : e.card - 2 ≤ (C' \ {a, v₀}).card := by
    rw [Finset.card_sdiff_of_subset hsub2, Finset.card_pair hav]
    have hle : e.card ≤ C'.card := Finset.card_le_card heC'
    omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcard_sdiff
  let e' : Finset V := insert a (insert v₀ S)
  have hv₀S : v₀ ∉ S := fun h ↦
    (Finset.mem_sdiff.1 (hS_sub h)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₀))
  have haS : a ∉ insert v₀ S := by
    intro h
    rcases Finset.mem_insert.1 h with h | h
    · exact hav h
    · exact (Finset.mem_sdiff.1 (hS_sub h)).2 (Finset.mem_insert_self a _)
  have hcard_eq : e'.card = e.card := by
    rw [Finset.card_insert_of_notMem haS, Finset.card_insert_of_notMem hv₀S, hS_card]
    omega
  have he'C' : e' ⊆ C' := by
    intro v hv
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact hCC' haC
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · exact hv₀C'
      · exact (Finset.mem_sdiff.1 (hS_sub hv)).1
  have hsdiff_eq : e' \ C' = e \ C' := by
    rw [Finset.sdiff_eq_empty_iff_subset.2 he'C', Finset.sdiff_eq_empty_iff_subset.2 heC']
  have hlam' : H₀.lam e' ≠ 0 := by
    rw [hC'_fs e' e hcard_eq hsdiff_eq]
    exact hlam
  rcases hpsp.2 e' hlam' with hsub | hcomp
  · exact hv₀C (hsub (Finset.mem_insert_of_mem (Finset.mem_insert_self v₀ S)))
  · exact hcomp a (Finset.mem_insert_self a _) haC

private theorem isSymmetryPurified_of_badEdgesComp_empty
    {p : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : LabeledHypergraph p V} {C C' : Finset V}
    (hCC' : C ⊆ C') (hC'_fs : H.IsFullySymmetric C')
    (hsplit : ∀ e : Finset V, H.lam e ≠ 0 → e ⊆ C' ∨ ∀ v ∈ e, v ∉ C')
    (hsdiff : ∀ e : Finset V, H.lam e ≠ 0 → e ⊆ C' → e ⊆ C ∨ e.card = 1)
    (hemp : badEdgesComp H C' = ∅) :
    IsSymmetryPurified H C := by
  have hfsC : H.IsFullySymmetric C := IsFullySymmetric.mono hCC' hC'_fs
  have hpsp : IsPartiallySymmetryPurified H C := by
    refine ⟨hfsC, fun e he ↦ ?_⟩
    rcases hsplit e he with heC' | heCb'
    · rcases hsdiff e he heC' with heC | hcard1
      · exact Or.inl heC
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hcard1
        by_cases hvC : v ∈ C
        · exact Or.inl (Finset.singleton_subset_iff.2 hvC)
        · exact Or.inr fun w hw ↦ by simp only [Finset.mem_singleton] at hw; rwa [hw]
    · exact Or.inr fun v hv hvC ↦ heCb' v hv (hCC' hvC)
  refine ⟨hpsp, fun e he heCb ↦ ?_⟩
  rcases hsplit e he with heC' | heCb'
  · rcases hsdiff e he heC' with heC | hcard1
    · exfalso
      have he_ne : e.Nonempty := by
        by_contra hemp'
        rw [Finset.not_nonempty_iff_eq_empty] at hemp'
        subst hemp'
        exact he H.lam_empty
      obtain ⟨v, hv⟩ := he_ne
      exact heCb v hv (heC hv)
    · exact hcard1
  · have hnotin : e ∉ badEdgesComp H C' := by rw [hemp]; simp
    simp only [badEdgesComp, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hnotin
    have hnot2 : ¬ 2 ≤ e.card := hnotin he heCb'
    have he_ne : e.Nonempty := by
      by_contra hemp'
      rw [Finset.not_nonempty_iff_eq_empty] at hemp'
      subst hemp'
      exact he H.lam_empty
    have hpos : 1 ≤ e.card := Finset.card_pos.2 he_ne
    omega

private def matPow {p q : ℕ} [NeZero p] (β : ZMod p → ZMod p → ZMod q) :
    ℕ → ZMod p → ZMod p → ZMod q
  | 0, r, u => if r = u then 1 else 0
  | a + 1, r, u => ∑ t : ZMod p, matPow β a r t * β t u

section ElimExpr

private noncomputable def isValidChoice {V : Type*} (T : Finset (Finset V))
    (φ : ↥T → Option (Finset V)) : Prop :=
  ∀ f : ↥T, match φ f with | none => True | some A => A ⊆ f.1

private noncomputable def countSome {V : Type*} (T : Finset (Finset V))
    (φ : ↥T → Option (Finset V)) : ℕ :=
  (Finset.univ.filter fun f : ↥T ↦ (φ f).isSome).card

private noncomputable def sumCard {V : Type*} (T : Finset (Finset V))
    (φ : ↥T → Option (Finset V)) : ℕ :=
  ∑ f : ↥T, match φ f with | none => 0 | some A => A.card

private noncomputable def edgeSum {p : ℕ} {V : Type*} [DecidableEq V]
    (γ₀ : ZMod p) (T : Finset (Finset V))
    (φ : ↥T → Option (Finset V)) : LabeledHypergraph p V :=
  ∑ f : ↥T, match φ f with | none => 0 | some A => ∑ v ∈ A, LabeledHypergraph.single {v} γ₀

private noncomputable def elimExpr {p q : ℕ} [NeZero p] {V : Type*} [Fintype V] [DecidableEq V]
    (T : Finset (Finset V)) (H' : LabeledHypergraph p V) (γ₀ r : ZMod p)
    (β : ZMod p → ZMod p → ZMod q) : Expr p q V :=
  ∑ φ ∈ @Finset.filter _ (isValidChoice T) (Classical.decPred _) Finset.univ,
    ∑ u : ZMod p,
      (matPow β (countSome T φ) r u * (-1 : ZMod q) ^ (sumCard T φ)) •
        Finsupp.single (H' + edgeSum γ₀ T φ, u) 1

private theorem elimExpr_eval {p q : ℕ} [hp : Fact p.Prime]
    {V : Type*} [Fintype V] [DecidableEq V]
    {γ₀ : ZMod p} {l : ℕ} (hl : 1 ≤ l) (β : ZMod p → ZMod p → ZMod q)
    (hβ : ∀ (f : Finset V), f.card = l → ∀ (t : ZMod p) (x : V → Bool) (y : ZMod p),
      (bVal (γ₀ * LabeledHypergraph.edgeVal f x + y) t : ZMod q) =
        bVal y t + ∑ r : ZMod p, β t r * ∑ A ∈ f.powerset,
          (-1 : ZMod q) ^ A.card *
            bVal (γ₀ * (∑ v ∈ A, if x v then (1 : ZMod p) else 0) + y) r)
    (T : Finset (Finset V)) (hT : ∀ f ∈ T, f.card = l) :
    ∀ (H' : LabeledHypergraph p V) (r : ZMod p) (x : V → Bool),
      (elimExpr T H' γ₀ r β).eval x =
        bVal ((H' + ∑ f ∈ T, LabeledHypergraph.single f γ₀).eval x) r := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro H' r x
    have : IsEmpty (↥(∅ : Finset (Finset V))) := ⟨fun ⟨_, h⟩ ↦ by simp at h⟩
    let φ₀ : ↥(∅ : Finset (Finset V)) → Option (Finset V) := fun f ↦ isEmptyElim f
    have hflt : Finset.univ.filter (isValidChoice (∅ : Finset (Finset V))) = {φ₀} := by
      ext φ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _; funext f; exact isEmptyElim f
      · intro h; subst h; intro f; exact isEmptyElim f
    have hc0 : countSome ∅ φ₀ = 0 := by simp [countSome]
    have hs0 : sumCard ∅ φ₀ = 0 := by simp [sumCard]
    have he0 : edgeSum γ₀ ∅ φ₀ = 0 := by simp [edgeSum]
    simp only [elimExpr, hflt, Finset.sum_singleton, hc0, hs0, he0, pow_zero, mul_one,
      add_zero, Finset.sum_empty, Expr.eval_finset_sum, Expr.eval_smul, Expr.eval_single,
      one_mul]
    rw [Finset.sum_eq_single r]
    · simp [matPow]
    · intro u _ hu
      simp [matPow, Ne.symm hu]
    · intro h; exact absurd (Finset.mem_univ _) h
  | @insert f₀ T' hf₀ ih =>
    intro H' r x
    have hf₀_card : f₀.card = l := hT f₀ (Finset.mem_insert_self _ _)
    have hT'_card : ∀ f ∈ T', f.card = l := fun f hf ↦ hT f (Finset.mem_insert_of_mem hf)
    have hf₀_ne : f₀.Nonempty := Finset.card_pos.1 (hf₀_card ▸ hl)
    let splitChoice : (Option (Finset V) × (↥T' → Option (Finset V))) ≃
        (↥(insert f₀ T') → Option (Finset V)) :=
      { toFun := fun ⟨a, ψ⟩ f ↦
          if h : f.1 = f₀ then a else ψ ⟨f.1, Finset.mem_of_mem_insert_of_ne f.2 h⟩
        invFun := fun φ ↦
          (φ ⟨f₀, Finset.mem_insert_self _ _⟩, fun f ↦ φ ⟨f.1, Finset.mem_insert_of_mem f.2⟩)
        left_inv := fun ⟨a, ψ⟩ ↦ by
          dsimp only
          refine Prod.ext (by simp) (funext fun ⟨f, hf⟩ ↦ ?_)
          have hne : f ≠ f₀ := fun h ↦ hf₀ (h ▸ hf)
          simp [hne]
        right_inv := fun φ ↦ by
          dsimp only
          funext ⟨f, hf⟩
          by_cases h : f = f₀
          · subst h; simp
          · simp [h] }
    let splitDom : (Unit ⊕ ↥T') ≃ ↥(insert f₀ T') :=
      { toFun := fun s ↦ match s with
          | Sum.inl () => ⟨f₀, Finset.mem_insert_self _ _⟩
          | Sum.inr f => ⟨f.1, Finset.mem_insert_of_mem f.2⟩
        invFun := fun f ↦
          if h : f.1 = f₀ then Sum.inl ()
          else Sum.inr ⟨f.1, Finset.mem_of_mem_insert_of_ne f.2 h⟩
        left_inv := fun s ↦ by
          cases s with
          | inl u => cases u; simp
          | inr f =>
            have hne : f.1 ≠ f₀ := fun h ↦ hf₀ (h ▸ f.2)
            simp [hne]
        right_inv := fun ⟨f, hf⟩ ↦ by
          dsimp only
          by_cases h : f = f₀
          · subst h; simp
          · simp [h] }
    have hvalid : ∀ a ψ, isValidChoice (insert f₀ T') (splitChoice (a, ψ)) ↔
        (match a with | none => True | some A => A ⊆ f₀) ∧ isValidChoice T' ψ := by
      intro a ψ
      constructor
      · intro h
        refine ⟨?_, fun f ↦ ?_⟩
        · have h1 := h ⟨f₀, Finset.mem_insert_self _ _⟩
          simpa [splitChoice] using h1
        · have hne : f.1 ≠ f₀ := fun heq ↦ hf₀ (heq ▸ f.2)
          have h1 := h ⟨f.1, Finset.mem_insert_of_mem f.2⟩
          simpa [splitChoice, hne] using h1
      · rintro ⟨ha, hψ⟩ ⟨f, hf⟩
        by_cases h : f = f₀
        · subst h; simpa [splitChoice] using ha
        · simpa [splitChoice, h] using hψ ⟨f, Finset.mem_of_mem_insert_of_ne hf h⟩
    have hcount : ∀ a ψ, countSome (insert f₀ T') (splitChoice (a, ψ)) =
        (if a.isSome then 1 else 0) + countSome T' ψ := by
      intro a ψ
      simp only [countSome]
      have hcard_eq : (Finset.univ.filter fun f : ↥(insert f₀ T') ↦
            (splitChoice (a, ψ) f).isSome).card =
          (Finset.univ.filter fun s : Unit ⊕ ↥T' ↦
            (splitChoice (a, ψ) (splitDom s)).isSome).card := by
        refine Finset.card_nbij' (fun f ↦ splitDom.symm f) (fun s ↦ splitDom s)
          ?_ ?_ ?_ ?_
        · intro f hf
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
          simpa using hf
        · intro s hs
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          exact hs
        · intro f _; simp
        · intro s _; simp
      rw [hcard_eq]
      have hsum_unit : (Finset.univ.filter fun s : Unit ⊕ ↥T' ↦
            (splitChoice (a, ψ) (splitDom s)).isSome).card =
          ∑ s : Unit ⊕ ↥T', if (splitChoice (a, ψ) (splitDom s)).isSome then 1 else 0 := by
        rw [Finset.card_filter]
      rw [hsum_unit, Fintype.sum_sum_type, Fintype.sum_unique]
      have h1 : (splitChoice (a, ψ) (splitDom (Sum.inl ()))) = a := by simp [splitChoice, splitDom]
      have h2 : ∀ f : ↥T', (splitChoice (a, ψ) (splitDom (Sum.inr f))) = ψ f := by
        intro f
        have hne : f.1 ≠ f₀ := fun h ↦ hf₀ (h ▸ f.2)
        simp [splitChoice, splitDom, hne]
      rw [h1]
      simp_rw [h2]
      congr 1
      rw [Finset.card_filter]
    have hsumC : ∀ a ψ, sumCard (insert f₀ T') (splitChoice (a, ψ)) =
        (match a with | none => 0 | some A => A.card) + sumCard T' ψ := by
      intro a ψ
      simp only [sumCard]
      rw [← Fintype.sum_equiv splitDom _ _ fun _ ↦ rfl, Fintype.sum_sum_type, Fintype.sum_unique]
      have h1 : (splitChoice (a, ψ) (splitDom (Sum.inl ()))) = a := by simp [splitChoice, splitDom]
      have h2 : ∀ f : ↥T', (splitChoice (a, ψ) (splitDom (Sum.inr f))) = ψ f := by
        intro f
        have hne : f.1 ≠ f₀ := fun h ↦ hf₀ (h ▸ f.2)
        simp [splitChoice, splitDom, hne]
      rw [h1]
      simp_rw [h2]
    have hedgeS : ∀ a ψ, edgeSum γ₀ (insert f₀ T') (splitChoice (a, ψ)) =
        (match a with | none => 0 | some A => ∑ v ∈ A, LabeledHypergraph.single {v} γ₀) +
          edgeSum γ₀ T' ψ := by
      intro a ψ
      simp only [edgeSum]
      rw [← Fintype.sum_equiv splitDom _ _ fun _ ↦ rfl, Fintype.sum_sum_type, Fintype.sum_unique]
      have h1 : (splitChoice (a, ψ) (splitDom (Sum.inl ()))) = a := by simp [splitChoice, splitDom]
      have h2 : ∀ f : ↥T', (splitChoice (a, ψ) (splitDom (Sum.inr f))) = ψ f := by
        intro f
        have hne : f.1 ≠ f₀ := fun h ↦ hf₀ (h ▸ f.2)
        simp [splitChoice, splitDom, hne]
      rw [h1]
      simp_rw [h2]
    let validA : Finset (Option (Finset V)) := insert none (f₀.powerset.image some)
    have hmem_validA : ∀ a : Option (Finset V),
        a ∈ validA ↔ match a with | none => True | some A => A ⊆ f₀ := by
      intro a
      cases a with
      | none => simp [validA]
      | some A =>
        simp only [validA, Finset.mem_insert, reduceCtorEq, Finset.mem_image, Finset.mem_powerset,
          Option.some.injEq, false_or]
        exact ⟨by rintro ⟨B, hB, rfl⟩; exact hB, fun hA ↦ ⟨A, hA, rfl⟩⟩
    have hLHS : (elimExpr (insert f₀ T') H' γ₀ r β).eval x =
        ∑ ψ ∈ Finset.univ.filter (isValidChoice T'), ∑ a ∈ validA, ∑ u : ZMod p,
          matPow β (countSome (insert f₀ T') (splitChoice (a, ψ))) r u *
            (-1 : ZMod q) ^ (sumCard (insert f₀ T') (splitChoice (a, ψ))) *
            bVal ((H' + edgeSum γ₀ (insert f₀ T') (splitChoice (a, ψ))).eval x) u := by
      simp only [elimExpr, Expr.eval_finset_sum, Expr.eval_smul, Expr.eval_single, one_mul]
      let Sprod := validA ×ˢ (Finset.univ.filter (isValidChoice T'))
      have hbij : (Finset.univ.filter (isValidChoice (insert f₀ T'))).image splitChoice.symm =
          Sprod := by
        ext ⟨a, ψ⟩
        simp only [Sprod, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_product, hmem_validA]
        constructor
        · rintro ⟨φ, hφ, heq⟩
          have hφ' : splitChoice (a, ψ) = φ := by
            rw [← heq, Equiv.apply_symm_apply]
          rw [← hφ', hvalid] at hφ
          exact hφ
        · rintro ⟨ha, hψ⟩
          refine ⟨splitChoice (a, ψ), (hvalid a ψ).2 ⟨ha, hψ⟩, Equiv.symm_apply_apply _ _⟩
      have heq_sum : (∑ φ ∈ Finset.univ.filter (isValidChoice (insert f₀ T')),
          ∑ u : ZMod p, matPow β (countSome (insert f₀ T') φ) r u *
            (-1 : ZMod q) ^ sumCard (insert f₀ T') φ *
            bVal ((H' + edgeSum γ₀ (insert f₀ T') φ).eval x) u) =
          ∑ xp ∈ Sprod,
            ∑ u : ZMod p, matPow β (countSome (insert f₀ T') (splitChoice xp)) r u *
              (-1 : ZMod q) ^ sumCard (insert f₀ T') (splitChoice xp) *
              bVal ((H' + edgeSum γ₀ (insert f₀ T') (splitChoice xp)).eval x) u := by
        rw [← hbij, Finset.sum_image (fun φ₁ _ φ₂ _ h ↦ splitChoice.symm.injective h)]
        refine Finset.sum_congr rfl fun φ _ ↦ ?_
        simp
      rw [heq_sum, Finset.sum_product_right]
    rw [hLHS]
    have hnone_not : (none : Option (Finset V)) ∉ f₀.powerset.image some := by simp
    have hstep_ψ : ∀ ψ ∈ Finset.univ.filter (isValidChoice T'),
        (∑ a ∈ validA, ∑ u : ZMod p,
          matPow β (countSome (insert f₀ T') (splitChoice (a, ψ))) r u *
            (-1 : ZMod q) ^ (sumCard (insert f₀ T') (splitChoice (a, ψ))) *
            bVal ((H' + edgeSum γ₀ (insert f₀ T') (splitChoice (a, ψ))).eval x) u) =
        ∑ t : ZMod p, matPow β (countSome T' ψ) r t * (-1 : ZMod q) ^ (sumCard T' ψ) *
          bVal (((H' + LabeledHypergraph.single f₀ γ₀) + edgeSum γ₀ T' ψ).eval x) t := by
      intro ψ _
      dsimp only [validA]
      rw [Finset.sum_insert hnone_not]
      have h0 : (∑ u : ZMod p,
          matPow β (countSome (insert f₀ T') (splitChoice (none, ψ))) r u *
            (-1 : ZMod q) ^ sumCard (insert f₀ T') (splitChoice (none, ψ)) *
            bVal ((H' + edgeSum γ₀ (insert f₀ T') (splitChoice (none, ψ))).eval x) u) =
          ∑ t : ZMod p, matPow β (countSome T' ψ) r t * (-1 : ZMod q) ^ sumCard T' ψ *
            bVal ((H' + edgeSum γ₀ T' ψ).eval x) t := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp [hcount, hsumC, hedgeS]
      have hs : (∑ a ∈ f₀.powerset.image some, ∑ u : ZMod p,
          matPow β (countSome (insert f₀ T') (splitChoice (a, ψ))) r u *
            (-1 : ZMod q) ^ sumCard (insert f₀ T') (splitChoice (a, ψ)) *
            bVal ((H' + edgeSum γ₀ (insert f₀ T') (splitChoice (a, ψ))).eval x) u) =
          ∑ t : ZMod p, matPow β (countSome T' ψ) r t * (-1 : ZMod q) ^ sumCard T' ψ *
            ∑ u : ZMod p, β t u * ∑ A ∈ f₀.powerset, (-1 : ZMod q) ^ A.card *
              bVal (γ₀ * (∑ v ∈ A, if x v then (1 : ZMod p) else 0) +
                (H' + edgeSum γ₀ T' ψ).eval x) u := by
        rw [Finset.sum_image (fun A _ B _ h ↦ Option.some.inj h)]
        have htermA : ∀ A ∈ f₀.powerset, (∑ u : ZMod p,
            matPow β (countSome (insert f₀ T') (splitChoice (some A, ψ))) r u *
              (-1 : ZMod q) ^ sumCard (insert f₀ T') (splitChoice (some A, ψ)) *
              bVal ((H' + edgeSum γ₀ (insert f₀ T') (splitChoice (some A, ψ))).eval x) u) =
            ∑ t : ZMod p, matPow β (countSome T' ψ) r t * (-1 : ZMod q) ^ sumCard T' ψ *
              ∑ u : ZMod p, β t u * ((-1 : ZMod q) ^ A.card *
                bVal (γ₀ * (∑ v ∈ A, if x v then (1 : ZMod p) else 0) +
                  (H' + edgeSum γ₀ T' ψ).eval x) u) := by
          intro A _
          have hcnt : countSome (insert f₀ T') (splitChoice (some A, ψ)) = countSome T' ψ + 1 := by
            rw [hcount]; simp [add_comm]
          have hsc : sumCard (insert f₀ T') (splitChoice (some A, ψ)) =
              sumCard T' ψ + A.card := by
            rw [hsumC]; simp [add_comm]
          have hed : (H' + edgeSum γ₀ (insert f₀ T') (splitChoice (some A, ψ))).eval x =
              γ₀ * (∑ v ∈ A, if x v then (1 : ZMod p) else 0) +
                (H' + edgeSum γ₀ T' ψ).eval x := by
            rw [hedgeS]
            have hadd : H' + ((∑ v ∈ A, LabeledHypergraph.single {v} γ₀) + edgeSum γ₀ T' ψ) =
                (∑ v ∈ A, LabeledHypergraph.single {v} γ₀) + (H' + edgeSum γ₀ T' ψ) := by
              ext e; simp; ring
            rw [hadd, LabeledHypergraph.eval_add, LabeledHypergraph.eval_finset_sum, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [LabeledHypergraph.eval_single _ (Finset.singleton_nonempty v)]
            simp only [Finset.mem_singleton, forall_eq]
            split_ifs <;> ring
          simp only [hcnt, hsc, hed, matPow, pow_add]
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          conv_rhs => rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          ring
        rw [Finset.sum_congr rfl htermA, Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.mul_sum]
      rw [h0, hs, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← mul_add, ← hβ f₀ hf₀_card t x ((H' + edgeSum γ₀ T' ψ).eval x)]
      congr 2
      have hadd' : (H' + LabeledHypergraph.single f₀ γ₀) + edgeSum γ₀ T' ψ =
          LabeledHypergraph.single f₀ γ₀ + (H' + edgeSum γ₀ T' ψ) := by
        ext e; simp; ring
      conv_rhs =>
        rw [hadd', LabeledHypergraph.eval_add, LabeledHypergraph.eval_single _ hf₀_ne]
      simp only [LabeledHypergraph.edgeVal_eq]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hstep_ψ]
    have hIH := ih hT'_card (H' + LabeledHypergraph.single f₀ γ₀) r x
    have hIH' : (elimExpr T' (H' + LabeledHypergraph.single f₀ γ₀) γ₀ r β).eval x =
        ∑ ψ ∈ Finset.univ.filter (isValidChoice T'), ∑ t : ZMod p,
          matPow β (countSome T' ψ) r t * (-1 : ZMod q) ^ sumCard T' ψ *
            bVal (((H' + LabeledHypergraph.single f₀ γ₀) + edgeSum γ₀ T' ψ).eval x) t := by
      simp only [elimExpr, Expr.eval_finset_sum, Expr.eval_smul, Expr.eval_single, one_mul]
    rw [← hIH', hIH, Finset.sum_insert hf₀]
    congr 2
    ext e; simp; ring

private theorem elimExpr_perm_smul_eq {p q : ℕ} [NeZero p] {V : Type*} [Fintype V] [DecidableEq V]
    (T : Finset (Finset V)) (H' : LabeledHypergraph p V) (γ₀ r : ZMod p)
    (β : ZMod p → ZMod p → ZMod q) (s : Equiv.Perm V)
    (hH' : s • H' = H') (hT : ∀ f : Finset V, f.map s.toEmbedding ∈ T ↔ f ∈ T) :
    s • elimExpr T H' γ₀ r β = elimExpr T H' γ₀ r β := by
  classical
  have hT_inv : ∀ f : Finset V, f.map s.symm.toEmbedding ∈ T ↔ f ∈ T := by
    intro f
    have h1 := hT (f.map s.symm.toEmbedding)
    have hid : (f.map s.symm.toEmbedding).map s.toEmbedding = f := by
      rw [Finset.map_map]; ext v; simp
    rw [hid] at h1
    exact h1.symm
  let actT : ↥T ≃ ↥T :=
    { toFun := fun f ↦ ⟨f.1.map s.toEmbedding, (hT f.1).2 f.2⟩
      invFun := fun f ↦ ⟨f.1.map s.symm.toEmbedding, (hT_inv f.1).2 f.2⟩
      left_inv := fun ⟨f, _⟩ ↦ Subtype.ext (by
        change (f.map s.toEmbedding).map s.symm.toEmbedding = f
        rw [Finset.map_map]; ext v; simp)
      right_inv := fun ⟨f, _⟩ ↦ Subtype.ext (by
        change (f.map s.symm.toEmbedding).map s.toEmbedding = f
        rw [Finset.map_map]; ext v; simp) }
  let actChoice : (↥T → Option (Finset V)) ≃ (↥T → Option (Finset V)) :=
    { toFun := fun φ f ↦ (φ (actT.symm f)).map (Finset.map s.toEmbedding)
      invFun := fun φ f ↦ (φ (actT f)).map (Finset.map s.symm.toEmbedding)
      left_inv := fun φ ↦ by
        funext f
        change ((φ (actT.symm (actT f))).map (Finset.map s.toEmbedding)).map
          (Finset.map s.symm.toEmbedding) = φ f
        rw [actT.symm_apply_apply]
        cases φ f with
        | none => rfl
        | some A => simp [Finset.map_map]
      right_inv := fun φ ↦ by
        funext f
        change ((φ (actT (actT.symm f))).map (Finset.map s.symm.toEmbedding)).map
          (Finset.map s.toEmbedding) = φ f
        rw [actT.apply_symm_apply]
        cases φ f with
        | none => rfl
        | some A => simp [Finset.map_map] }
  have hact_valid : ∀ φ, isValidChoice T (actChoice φ) ↔ isValidChoice T φ := by
    intro φ
    constructor
    · intro h f
      have h1 := h (actT f)
      change match (φ (actT.symm (actT f))).map (Finset.map s.toEmbedding) with
        | none => True | some A => A ⊆ (actT f).1 at h1
      rw [actT.symm_apply_apply] at h1
      cases hφ : φ f with
      | none => trivial
      | some A =>
        rw [hφ] at h1
        intro v hv
        have hv' : s v ∈ (actT f).1 := h1 (Finset.mem_map_of_mem _ hv)
        obtain ⟨w, hw, hwv⟩ := Finset.mem_map.1 hv'
        exact (s.injective hwv) ▸ hw
    · intro h f
      have h1 := h (actT.symm f)
      change match (φ (actT.symm f)).map (Finset.map s.toEmbedding) with
        | none => True | some A => A ⊆ f.1
      cases hφ : φ (actT.symm f) with
      | none => simp
      | some A =>
        rw [hφ] at h1
        intro v hv
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv
        obtain ⟨y, hy, hyw⟩ := Finset.mem_map.1 (h1 hw)
        change s.symm y = w at hyw
        simpa [← hyw] using hy
  have hact_cnt : ∀ φ, countSome T (actChoice φ) = countSome T φ := by
    intro φ
    simp only [countSome]
    refine Finset.card_nbij' (fun f ↦ actT.symm f) (fun f ↦ actT f) ?_ ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      change ((φ (actT.symm f)).map (Finset.map s.toEmbedding)).isSome = true at hf
      simpa [Option.isSome_map] using hf
    · intro f hf
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      change ((φ (actT.symm (actT f))).map (Finset.map s.toEmbedding)).isSome = true
      rw [actT.symm_apply_apply]
      simpa [Option.isSome_map] using hf
    · intro f _; simp
    · intro f _; simp
  have hact_sum : ∀ φ, sumCard T (actChoice φ) = sumCard T φ := by
    intro φ
    simp only [sumCard]
    refine (Fintype.sum_equiv actT.symm _ _ fun f ↦ ?_).trans rfl
    change (match (φ (actT.symm f)).map (Finset.map s.toEmbedding) with
      | none => 0 | some A => A.card) = _
    cases φ (actT.symm f) with
    | none => rfl
    | some A => simp
  have hact_edge : ∀ φ, s • edgeSum γ₀ T φ = edgeSum γ₀ T (actChoice φ) := by
    intro φ
    simp only [edgeSum, LabeledHypergraph.perm_smul_finset_sum]
    conv_rhs => rw [← Fintype.sum_equiv actT _ _ fun f ↦ rfl]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    change s • (match φ f with | none => 0 | some A => ∑ v ∈ A, LabeledHypergraph.single {v} γ₀) =
      match (φ (actT.symm (actT f))).map (Finset.map s.toEmbedding) with
      | none => 0 | some A => ∑ v ∈ A, LabeledHypergraph.single {v} γ₀
    rw [actT.symm_apply_apply]
    cases φ f with
    | none => ext e; simp
    | some A =>
      simp only [Option.map_some, LabeledHypergraph.perm_smul_finset_sum,
        LabeledHypergraph.perm_smul_single]
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun v _ ↦ by simp
  dsimp only [elimExpr]
  simp only [Expr.perm_smul_finset_sum, Expr.perm_smul_smul, Expr.perm_smul_single]
  have hbij_flt : (Finset.univ.filter (isValidChoice T)).image actChoice =
      Finset.univ.filter (isValidChoice T) := by
    ext φ
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ψ, hψ, rfl⟩; exact (hact_valid ψ).2 hψ
    · intro hφ
      refine ⟨actChoice.symm φ, (hact_valid _).1 ?_, actChoice.apply_symm_apply φ⟩
      simpa using hφ
  conv_rhs => rw [← hbij_flt, Finset.sum_image (fun φ₁ _ φ₂ _ h ↦ actChoice.injective h)]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [hact_cnt, hact_sum, LabeledHypergraph.perm_smul_add, hH', hact_edge]

end ElimExpr

private theorem lemma_14_sp_of_psp_step {p q d : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hpq : p ≠ q) {V : Type*} [Fintype V] [DecidableEq V]
    (H₀ : LabeledHypergraph p V) {C' : Finset V}
    (hC'_fs : H₀.IsFullySymmetric C')
    (hΓ₁_C' : ∀ γ ∈ H₀.autGroup, C'.map γ.toEmbedding = C')
    (H : LabeledHypergraph p V) (r : ZMod p)
    (hHbd : H.IsBounded d) (hHC'_fs : H.IsFullySymmetric C')
    (hHsplit : ∀ f : Finset V, H.lam f ≠ 0 → f ⊆ C' ∨ ∀ v ∈ f, v ∉ C')
    {e : Finset V} (he : e ∈ badEdgesComp H C') :
    ∃ (Stab : Subgroup (Equiv.Perm V)) (E_H : Expr p q V),
      Stab = H₀.autGroup ⊓ H.autGroup ∧
      (∀ s ∈ Stab, s • E_H = E_H) ∧
      (∀ x : V → Bool, E_H.eval x = bVal (H.eval x) r) ∧
      (∀ gr ∈ E_H.support, gr.1.IsBounded d ∧ gr.1.IsFullySymmetric C' ∧
        (∀ f : Finset V, gr.1.lam f ≠ 0 → f ⊆ C' ∨ ∀ v ∈ f, v ∉ C') ∧
        (∀ f : Finset V, f ⊆ C' → gr.1.lam f = H.lam f) ∧
        (badEdgesComp gr.1 C').card < (badEdgesComp H C').card) := by
  classical
  let Stab : Subgroup (Equiv.Perm V) := H₀.autGroup ⊓ H.autGroup
  have hmem := Finset.mem_filter.1 he
  have hlam : H.lam e ≠ 0 := hmem.2.1
  have heCb' : ∀ v ∈ e, v ∉ C' := hmem.2.2.1
  have he2 : 2 ≤ e.card := hmem.2.2.2
  have he_bd : e.card ≤ d := by
    by_contra hlt
    push Not at hlt
    exact hlam (hHbd e hlt)
  let γ₀ : ZMod p := H.lam e
  let O : Finset (Finset V) :=
    Finset.univ.filter fun f : Finset V ↦ ∃ s ∈ Stab, e.map s.toEmbedding = f
  have hO_props : ∀ f ∈ O,
      f.card = e.card ∧ (∀ v ∈ f, v ∉ C') ∧ H.lam f = γ₀ := by
    intro f hf
    obtain ⟨s, hs, rfl⟩ := (Finset.mem_filter.1 hf).2
    refine ⟨Finset.card_map _, fun v hv ↦ ?_, ?_⟩
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv
      intro hmemC'
      exact heCb' w hw ((perm_mem_iff_of_map_eq (hΓ₁_C' s hs.1) w).1 hmemC')
    · exact (LabeledHypergraph.mem_autGroup_iff_lam.1 hs.2) e
  let H' : LabeledHypergraph p V := H - ∑ f ∈ O, LabeledHypergraph.single f γ₀
  have hStab_O : ∀ s ∈ Stab, ∀ f : Finset V, f.map s.toEmbedding ∈ O ↔ f ∈ O := by
    intro s hs f
    simp only [O, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨σ, hσ, hmap⟩
      refine ⟨s⁻¹ * σ, Stab.mul_mem (Stab.inv_mem hs) hσ, ?_⟩
      ext v
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, Equiv.Perm.mul_apply]
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hmem : σ w ∈ f.map s.toEmbedding := hmap ▸ Finset.mem_map_of_mem _ hw
        obtain ⟨y, hy, hyw⟩ := Finset.mem_map.1 hmem
        exact (show y = s⁻¹ (σ w) by rw [← hyw]; simp) ▸ hy
      · intro hv
        have hmem : s v ∈ e.map σ.toEmbedding := hmap.symm ▸ Finset.mem_map_of_mem _ hv
        obtain ⟨w, hw, hwv⟩ := Finset.mem_map.1 hmem
        change σ w = s v at hwv
        exact ⟨w, hw, by rw [hwv]; simp⟩
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨s * σ, Stab.mul_mem hs hσ, by rw [Finset.map_map]; rfl⟩
  have hStab_H' : ∀ s ∈ Stab, s • H' = H' := by
    intro s hs
    rw [← LabeledHypergraph.mem_autGroup_iff, LabeledHypergraph.mem_autGroup_iff_lam]
    intro f
    simp only [H', LabeledHypergraph.sub_lam, LabeledHypergraph.finset_sum_lam,
      LabeledHypergraph.single_lam]
    have hH_eq := (LabeledHypergraph.mem_autGroup_iff_lam.1 hs.2) f
    have hsum_eq : (∑ g ∈ O, if (f.map s.toEmbedding).Nonempty ∧ f.map s.toEmbedding = g
        then γ₀ else 0) =
        ∑ g ∈ O, if f.Nonempty ∧ f = g then γ₀ else 0 := by
      let mapO : ↥O → ↥O := fun g ↦ ⟨g.1.map s.toEmbedding, (hStab_O s hs g.1).2 g.2⟩
      have hmap_bij : Function.Bijective mapO := Finite.injective_iff_bijective.1 (fun g₁ g₂ h ↦ by
        apply Subtype.ext
        have heq : g₁.1.map s.toEmbedding = g₂.1.map s.toEmbedding := congrArg Subtype.val h
        ext v; simpa [Finset.mem_map] using Finset.ext_iff.1 heq (s v))
      calc
        (∑ g ∈ O, if (f.map s.toEmbedding).Nonempty ∧ f.map s.toEmbedding = g then γ₀ else 0)
            = ∑ g : ↥O, if (f.map s.toEmbedding).Nonempty ∧ f.map s.toEmbedding = g.1
                then γ₀ else 0 := (Finset.sum_coe_sort O fun g ↦
                  if (f.map s.toEmbedding).Nonempty ∧ f.map s.toEmbedding = g then γ₀ else 0).symm
        _ = ∑ g : ↥O, if (f.map s.toEmbedding).Nonempty ∧
                f.map s.toEmbedding = (mapO g).1 then γ₀ else 0 :=
              (Fintype.sum_bijective mapO hmap_bij _ _ fun _ ↦ rfl).symm
        _ = ∑ g : ↥O, if f.Nonempty ∧ f = g.1 then γ₀ else 0 := by
              refine Finset.sum_congr rfl fun g _ ↦ ?_
              have hne : (f.map s.toEmbedding).Nonempty ↔ f.Nonempty := Finset.map_nonempty
              have heq_f : f.map s.toEmbedding = g.1.map s.toEmbedding ↔ f = g.1 :=
                ⟨fun h ↦ by ext v; simpa [Finset.mem_map] using Finset.ext_iff.1 h (s v),
                  fun h ↦ by rw [h]⟩
              simp only [mapO, hne, heq_f]
        _ = ∑ g ∈ O, if f.Nonempty ∧ f = g then γ₀ else 0 := Finset.sum_coe_sort O fun g ↦
              if f.Nonempty ∧ f = g then γ₀ else 0
    rw [hH_eq, hsum_eq]
  obtain ⟨β, hβ⟩ := lemma_12_finset (q := q) hpq hlam e.card
  let E_H : Expr p q V := elimExpr O H' γ₀ r β
  refine ⟨Stab, E_H, rfl, fun s hs ↦ elimExpr_perm_smul_eq O H' γ₀ r β s (hStab_H' s hs)
    (hStab_O s hs), fun x ↦ ?_, ?_⟩
  · have hev := elimExpr_eval (by omega : 1 ≤ e.card) β
      (fun f hf t x' y' ↦ hβ f hf t x' y') O (fun f hf ↦ (hO_props f hf).1) H' r x
    have hH_eq : H' + ∑ f ∈ O, LabeledHypergraph.single f γ₀ = H := sub_add_cancel _ _
    rw [hev, hH_eq]
  · rintro ⟨K, u⟩ hKu
    rw [Finsupp.mem_support_iff] at hKu
    by_contra hnot
    apply hKu
    dsimp only [E_H, elimExpr]
    simp only [Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    refine Finset.sum_eq_zero fun φ hφ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
    rw [ite_eq_right (fun heq ↦ by
      have hKeq : H' + edgeSum γ₀ O φ = K := congrArg Prod.fst heq
      subst hKeq
      apply hnot
      have hφ_valid : isValidChoice O φ := (Finset.mem_filter.1 hφ).2
      have hK_bd : (H' + edgeSum γ₀ O φ).IsBounded d := by
        intro g hg
        simp only [LabeledHypergraph.add_lam, H', LabeledHypergraph.sub_lam,
          LabeledHypergraph.finset_sum_lam, edgeSum, LabeledHypergraph.single_lam]
        have hH0 : H.lam g = 0 := hHbd g hg
        have hO0 : (∑ f ∈ O, if g.Nonempty ∧ g = f then γ₀ else 0) = 0 := by
          refine Finset.sum_eq_zero fun f hf ↦ ?_
          rw [ite_eq_right]
          rintro ⟨_, rfl⟩
          have := (hO_props g hf).1
          omega
        have he0 : (∑ f : ↥O, (match φ f with
            | none => (0 : LabeledHypergraph p V)
            | some A => ∑ v ∈ A, LabeledHypergraph.single {v} γ₀).lam g) = 0 := by
          refine Finset.sum_eq_zero fun f _ ↦ ?_
          cases φ f with
          | none => rfl
          | some A =>
            simp only [LabeledHypergraph.finset_sum_lam, LabeledHypergraph.single_lam]
            refine Finset.sum_eq_zero fun v _ ↦ ?_
            rw [ite_eq_right]
            rintro ⟨_, rfl⟩
            simp at hg
            omega
        rw [hH0, hO0, sub_zero, zero_add]
        exact he0
      have hsym_le_Stab : LabeledHypergraph.symSubgroup C' ≤ Stab := by
        intro σ hσ
        exact ⟨(LabeledHypergraph.isFullySymmetric_iff_symSubgroup_le H₀ C').1 hC'_fs hσ,
          (LabeledHypergraph.isFullySymmetric_iff_symSubgroup_le H C').1 hHC'_fs hσ⟩
      have hK_fs : (H' + edgeSum γ₀ O φ).IsFullySymmetric C' := by
        rw [LabeledHypergraph.isFullySymmetric_iff_symSubgroup_le]
        intro σ hσ
        rw [LabeledHypergraph.mem_autGroup_iff, LabeledHypergraph.perm_smul_add,
          hStab_H' σ (hsym_le_Stab hσ)]
        congr 1
        simp only [edgeSum, LabeledHypergraph.perm_smul_finset_sum]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        cases hφf : φ f with
        | none => ext e; simp
        | some A =>
          simp only [LabeledHypergraph.perm_smul_finset_sum, LabeledHypergraph.perm_smul_single]
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hvCb' : v ∉ C' :=
            (hO_props f.1 f.2).2.1 v (by
              have := hφ_valid f
              rw [hφf] at this
              exact this hv)
          have hfix : σ v = v := hσ v hvCb'
          simp [hfix]
      have hK_not_C'_edge : ∀ f : Finset V, (edgeSum γ₀ O φ).lam f ≠ 0 →
          ∃ v : V, f = {v} ∧ v ∉ C' := by
        intro f hf
        simp only [edgeSum, LabeledHypergraph.finset_sum_lam] at hf
        have hex : ∃ g : ↥O, (match φ g with
            | none => (0 : LabeledHypergraph p V)
            | some A => ∑ v ∈ A, LabeledHypergraph.single {v} γ₀).lam f ≠ 0 := by
          by_contra hnone
          push Not at hnone
          exact hf (Finset.sum_eq_zero fun g _ ↦ hnone g)
        obtain ⟨g, hg⟩ := hex
        cases hφg : φ g with
        | none => rw [hφg] at hg; exact absurd rfl hg
        | some A =>
          rw [hφg] at hg
          simp only [LabeledHypergraph.finset_sum_lam, LabeledHypergraph.single_lam] at hg
          have hexv : ∃ v ∈ A, (if f.Nonempty ∧ f = {v} then γ₀ else 0) ≠ 0 := by
            by_contra hnone
            push Not at hnone
            exact hg (Finset.sum_eq_zero hnone)
          obtain ⟨v, hvA, hv⟩ := hexv
          by_cases hcond : f.Nonempty ∧ f = {v}
          · refine ⟨v, hcond.2, (hO_props g.1 g.2).2.1 v ?_⟩
            have hsub := hφ_valid g
            rw [hφg] at hsub
            exact hsub hvA
          · rw [ite_eq_right hcond] at hv
            exact absurd rfl hv
      have hK_split : ∀ f : Finset V, (H' + edgeSum γ₀ O φ).lam f ≠ 0 →
          f ⊆ C' ∨ ∀ v ∈ f, v ∉ C' := by
        intro f hf
        by_cases he0 : (edgeSum γ₀ O φ).lam f = 0
        · simp only [LabeledHypergraph.add_lam, he0, add_zero] at hf
          have hf_not_O_or : f ∉ O → H.lam f ≠ 0 := by
            intro hfO hH0
            apply hf
            simp only [H', LabeledHypergraph.sub_lam, LabeledHypergraph.finset_sum_lam,
              LabeledHypergraph.single_lam, hH0]
            have hsum0 : (∑ g ∈ O, if f.Nonempty ∧ f = g then γ₀ else 0) = 0 := by
              refine Finset.sum_eq_zero fun g hg ↦ ?_
              rw [ite_eq_right]
              rintro ⟨_, rfl⟩
              exact hfO hg
            rw [hsum0, sub_zero]
          by_cases hfO : f ∈ O
          · exact Or.inr (hO_props f hfO).2.1
          · exact hHsplit f (hf_not_O_or hfO)
        · obtain ⟨v, rfl, hvCb'⟩ := hK_not_C'_edge f he0
          exact Or.inr fun w hw ↦ by simp only [Finset.mem_singleton] at hw; rwa [hw]
      have hK_eq_C' : ∀ f : Finset V, f ⊆ C' → (H' + edgeSum γ₀ O φ).lam f = H.lam f := by
        intro f hfC'
        have he0 : (edgeSum γ₀ O φ).lam f = 0 := by
          by_contra hne
          obtain ⟨v, rfl, hvCb'⟩ := hK_not_C'_edge f hne
          exact hvCb' (hfC' (Finset.mem_singleton_self v))
        have hf_not_O : f ∉ O := by
          intro hfO
          by_cases hf_ne : f.Nonempty
          · obtain ⟨v, hv⟩ := hf_ne
            exact (hO_props f hfO).2.1 v hv (hfC' hv)
          · rw [Finset.not_nonempty_iff_eq_empty] at hf_ne
            subst hf_ne
            obtain ⟨s, _, hs_eq⟩ := (Finset.mem_filter.1 hfO).2
            have he_emp : e = ∅ := by
              have hcard := congrArg Finset.card hs_eq
              rw [Finset.card_map, Finset.card_empty] at hcard
              exact Finset.card_eq_zero.1 hcard
            rw [he_emp] at he2
            simp at he2
        simp only [LabeledHypergraph.add_lam, he0, add_zero, H', LabeledHypergraph.sub_lam,
          LabeledHypergraph.finset_sum_lam, LabeledHypergraph.single_lam]
        have hsum0 : (∑ g ∈ O, if f.Nonempty ∧ f = g then γ₀ else 0) = 0 := by
          refine Finset.sum_eq_zero fun g hg ↦ ?_
          rw [ite_eq_right]
          rintro ⟨_, rfl⟩
          exact hf_not_O hg
        rw [hsum0, sub_zero]
      have hsub_bad : badEdgesComp (H' + edgeSum γ₀ O φ) C' ⊂ badEdgesComp H C' := by
        rw [Finset.ssubset_iff_subset_ne]
        constructor
        · intro f hf
          rw [badEdgesComp, Finset.mem_filter] at hf ⊢
          have he0 : (edgeSum γ₀ O φ).lam f = 0 := by
            by_contra hne
            obtain ⟨v, rfl, _⟩ := hK_not_C'_edge f hne
            have := hf.2.2.2
            simp at this
          have hlam' : H'.lam f ≠ 0 := by
            intro h0
            apply hf.2.1
            simp [h0, he0]
          have hf_not_O : f ∉ O := by
            intro hfO
            apply hlam'
            simp only [H', LabeledHypergraph.sub_lam, LabeledHypergraph.finset_sum_lam,
              LabeledHypergraph.single_lam, (hO_props f hfO).2.2]
            rw [Finset.sum_eq_single f]
            · have hf_ne : f.Nonempty := Finset.card_pos.1 (by omega)
              simp [hf_ne]
            · intro g _ hgf
              rw [ite_eq_right]
              rintro ⟨_, rfl⟩
              exact hgf rfl
            · intro h; exact absurd hfO h
          simp only [H', LabeledHypergraph.sub_lam, LabeledHypergraph.finset_sum_lam,
            LabeledHypergraph.single_lam] at hlam'
          have hsum0 : (∑ g ∈ O, if f.Nonempty ∧ f = g then γ₀ else 0) = 0 := by
            refine Finset.sum_eq_zero fun g hg ↦ ?_
            rw [ite_eq_right]
            rintro ⟨_, rfl⟩
            exact hf_not_O hg
          rw [hsum0, sub_zero] at hlam'
          exact ⟨Finset.mem_univ _, hlam', hf.2.2⟩
        · intro heq
          have he_in : e ∈ badEdgesComp (H' + edgeSum γ₀ O φ) C' := heq ▸ he
          rw [badEdgesComp, Finset.mem_filter] at he_in
          have he0 : (edgeSum γ₀ O φ).lam e = 0 := by
            by_contra hne
            obtain ⟨v, hv, _⟩ := hK_not_C'_edge e hne
            rw [hv] at he2
            simp at he2
          have he_O : e ∈ O := Finset.mem_filter.2 ⟨Finset.mem_univ _, 1, Stab.one_mem,
            by ext v; simp only [Finset.mem_map, Equiv.toEmbedding_apply,
              Equiv.Perm.coe_one, id_eq, exists_eq_right]⟩
          have hH'_0 : H'.lam e = 0 := by
            simp only [H', LabeledHypergraph.sub_lam, LabeledHypergraph.finset_sum_lam,
              LabeledHypergraph.single_lam, γ₀]
            rw [Finset.sum_eq_single e]
            · have he_ne : e.Nonempty := Finset.card_pos.1 (by omega)
              simp [he_ne]
            · intro g _ hge
              rw [ite_eq_right]
              rintro ⟨_, rfl⟩
              exact hge rfl
            · intro h; exact absurd he_O h
          apply he_in.2.1
          simp [hH'_0, he0]
      exact ⟨hK_bd, hK_fs, hK_split, hK_eq_C', Finset.card_lt_card hsub_bad⟩), mul_zero]

/-- **Lemma 14 (Part 2, Reduction from `psp(V, C)` to `sp(V, C)`)**: Every symmetric closure
`s(H₀; u)` of a `d`-bounded hypergraph `H₀ ∈ psp(V, C)` with `|C| > |V| / 2` evaluates
identically to an `𝔽_q`-linear combination of `s(H; r)` with `H ∈ sp(V, C)` and `d`-bounded. -/
theorem lemma_14_sp_of_psp {p q d : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hpq : p ≠ q)
    {V : Type*} [Fintype V] [DecidableEq V]
    (H₀ : LabeledHypergraph p V) {C : Finset V}
    (hH₀_bd : H₀.IsBounded d) (hH₀_psp : IsPartiallySymmetryPurified H₀ C)
    (hbig : Fintype.card V < 2 * C.card) (u : ZMod p) :
    ∃ (S : Finset (LabeledHypergraph p V × ZMod p))
      (β : (LabeledHypergraph p V × ZMod p) → ZMod q),
      (∀ hr ∈ S, hr.1.IsBounded d ∧ IsSymmetryPurified hr.1 C) ∧
      ∀ x : V → Bool,
        (Expr.symClosure H₀ u : Expr p q V).eval x =
          ∑ hr ∈ S, β hr * (Expr.symClosure hr.1 hr.2 : Expr p q V).eval x := by
  classical
  let fsSets : Finset (Finset V) :=
    Finset.univ.filter fun D : Finset V ↦ C ⊆ D ∧ H₀.IsFullySymmetric D
  have hfs_ne : fsSets.Nonempty :=
    ⟨C, Finset.mem_filter.2 ⟨Finset.mem_univ _, Subset.rfl, hH₀_psp.1⟩⟩
  obtain ⟨C', hC'_mem, hC'_max_card⟩ := Finset.exists_max_image fsSets Finset.card hfs_ne
  have hC'_flt := Finset.mem_filter.1 hC'_mem
  have hCC' : C ⊆ C' := hC'_flt.2.1
  have hC'_fs : H₀.IsFullySymmetric C' := hC'_flt.2.2
  have hC'_max : ∀ D : Finset V, H₀.IsFullySymmetric D → C' ⊆ D → D = C' := by
    intro D hD hC'D
    have hD_mem : D ∈ fsSets := Finset.mem_filter.2 ⟨Finset.mem_univ _, hCC'.trans hC'D, hD⟩
    exact (Finset.eq_of_subset_of_card_le hC'D (hC'_max_card D hD_mem)).symm
  have hbig' : Fintype.card V < 2 * C'.card := by
    have hcard : C.card ≤ C'.card := Finset.card_le_card hCC'
    omega
  have hΓ₁_C' : ∀ γ ∈ H₀.autGroup, C'.map γ.toEmbedding = C' :=
    fun _ hγ ↦ LabeledHypergraph.mem_map_of_mem_autGroup_of_maximal hC'_fs hC'_max hbig' hγ
  have hrec : ∀ k : ℕ, ∀ m : ℕ, ∀ E : Expr p q V,
      (∀ γ ∈ H₀.autGroup, γ • E = E) →
      (∀ gr ∈ E.support, gr.1.IsBounded d ∧ gr.1.IsFullySymmetric C' ∧
        (∀ e : Finset V, gr.1.lam e ≠ 0 → e ⊆ C' ∨ ∀ v ∈ e, v ∉ C') ∧
        (C' = C ∨ ∀ e : Finset V, gr.1.lam e ≠ 0 → e ⊆ C' → e.card = 1) ∧
        (badEdgesComp gr.1 C').card ≤ k) →
      (E.support.filter fun gr ↦ (badEdgesComp gr.1 C').card = k).card ≤ m →
      ∃ E₀ : Expr p q V,
        (∀ γ ∈ H₀.autGroup, γ • E₀ = E₀) ∧
        (∀ x : V → Bool, E₀.eval x = E.eval x) ∧
        (∀ gr ∈ E₀.support, gr.1.IsBounded d ∧ IsSymmetryPurified gr.1 C) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ihk =>
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ihm =>
        intro E hEinv hEgood hEm
        by_cases hk0 : k = 0
        · refine ⟨E, hEinv, fun _ ↦ rfl, fun gr hgr ↦ ?_⟩
          obtain ⟨hbd, hfs', hsp, hsd, hcard⟩ := hEgood gr hgr
          have hcard0 : (badEdgesComp gr.1 C').card = 0 := by omega
          have hemp : badEdgesComp gr.1 C' = ∅ := Finset.card_eq_zero.1 hcard0
          have hsd' : ∀ e : Finset V, gr.1.lam e ≠ 0 → e ⊆ C' → e ⊆ C ∨ e.card = 1 := by
            intro e he heC'
            rcases hsd with rfl | h1
            · exact Or.inl heC'
            · exact Or.inr (h1 e he heC')
          exact ⟨hbd, isSymmetryPurified_of_badEdgesComp_empty hCC' hfs' hsp hsd' hemp⟩
        · by_cases hemp : (E.support.filter fun gr ↦ (badEdgesComp gr.1 C').card = k) = ∅
          · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
            have hle_k' : ∀ gr ∈ E.support, gr.1.IsBounded d ∧ gr.1.IsFullySymmetric C' ∧
                (∀ e : Finset V, gr.1.lam e ≠ 0 → e ⊆ C' ∨ ∀ v ∈ e, v ∉ C') ∧
                (C' = C ∨ ∀ e : Finset V, gr.1.lam e ≠ 0 → e ⊆ C' → e.card = 1) ∧
                (badEdgesComp gr.1 C').card ≤ k' := by
              intro gr hgr
              obtain ⟨hbd, hfs', hsp, hsd, hle⟩ := hEgood gr hgr
              have hne : (badEdgesComp gr.1 C').card ≠ k' + 1 := by
                intro heq
                have hmem : gr ∈ E.support.filter fun x ↦ (badEdgesComp x.1 C').card = k' + 1 :=
                  Finset.mem_filter.2 ⟨hgr, heq⟩
                rw [hemp] at hmem
                simp at hmem
              exact ⟨hbd, hfs', hsp, hsd, by omega⟩
            exact ihk k' (Nat.lt_succ_self k') _ E hEinv hle_k' le_rfl
          · obtain ⟨⟨H, r⟩, hHr⟩ := Finset.nonempty_iff_ne_empty.2 hemp
            have hHr_mem : (H, r) ∈ E.support := (Finset.mem_filter.1 hHr).1
            have hHr_card : (badEdgesComp H C').card = k := (Finset.mem_filter.1 hHr).2
            obtain ⟨hHbd, hHC'_fs, hHsp, hHsd, _⟩ := hEgood (H, r) hHr_mem
            have hbad_ne : (badEdgesComp H C').Nonempty := Finset.card_pos.1 (by omega)
            obtain ⟨e, he⟩ := hbad_ne
            obtain ⟨Stab, E_H, hStab_eq, hEH_inv, hEH_eval, hEH_good⟩ :=
              lemma_14_sp_of_psp_step (q := q) hpq H₀ hC'_fs hΓ₁_C' H r
                hHbd hHC'_fs hHsp he
            have hStab_le : Stab ≤ H₀.autGroup := by rw [hStab_eq]; exact inf_le_left
            obtain ⟨R, hRH, hcov, hinj⟩ := subgroup_transversal H₀.autGroup Stab hStab_le
            let c : ZMod q := E (H, r)
            let E_orb : Expr p q V := c • ∑ τ ∈ R, Finsupp.single (τ • H, r) 1
            let E_orb' : Expr p q V := c • ∑ τ ∈ R, τ • E_H
            let E' : Expr p q V := (E - E_orb) + E_orb'
            have hs_single : ∀ s ∈ Stab, s • (Finsupp.single (H, r) (1 : ZMod q) : Expr p q V) =
                Finsupp.single (H, r) 1 := by
              intro s hs
              rw [hStab_eq] at hs
              rw [Expr.perm_smul_single, LabeledHypergraph.mem_autGroup_iff.1 hs.2]
            have hEorb_inv : ∀ γ ∈ H₀.autGroup, γ • E_orb = E_orb := by
              intro γ hγ
              dsimp only [E_orb]
              rw [Expr.perm_smul_smul]
              congr 1
              simp_rw [← Expr.perm_smul_single]
              exact sum_transversal_perm_smul_invariant H₀.autGroup Stab R hRH hcov hinj
                hs_single γ hγ
            have hEorb'_inv : ∀ γ ∈ H₀.autGroup, γ • E_orb' = E_orb' := by
              intro γ hγ
              dsimp only [E_orb']
              rw [Expr.perm_smul_smul]
              congr 1
              exact sum_transversal_perm_smul_invariant H₀.autGroup Stab R hRH hcov hinj
                hEH_inv γ hγ
            have hE'_inv : ∀ γ ∈ H₀.autGroup, γ • E' = E' := by
              intro γ hγ
              rw [Expr.perm_smul_add, Expr.perm_smul_sub, hEinv γ hγ, hEorb_inv γ hγ,
                hEorb'_inv γ hγ]
            have hE'_eval : ∀ x : V → Bool, E'.eval x = E.eval x := by
              intro x
              have heq_orb : E_orb'.eval x = E_orb.eval x := by
                dsimp only [E_orb', E_orb]
                simp only [Expr.eval_smul, Expr.eval_finset_sum]
                congr 1
                refine Finset.sum_congr rfl fun τ _ ↦ ?_
                rw [Expr.perm_smul_eval, hEH_eval, Expr.eval_single, one_mul,
                  LabeledHypergraph.perm_smul_eval]
              simp only [E', Expr.eval_add, Expr.eval_sub, heq_orb]
              ring
            have hbad_perm : ∀ (τ : Equiv.Perm V) (K : LabeledHypergraph p V),
                τ ∈ H₀.autGroup → (badEdgesComp (τ • K) C').card = (badEdgesComp K C').card := by
              intro τ K hτ
              refine Finset.card_nbij' (fun f ↦ f.map τ.symm.toEmbedding)
                (fun f ↦ f.map τ.toEmbedding) ?_ ?_ ?_ ?_
              · intro f hf
                simp only [Finset.mem_coe, badEdgesComp, Finset.mem_filter, Finset.mem_univ,
                  true_and, LabeledHypergraph.perm_smul_lam, Finset.card_map] at hf ⊢
                refine ⟨hf.1, fun v hv ↦ ?_, hf.2.2⟩
                obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv
                intro hmemC'
                exact hf.2.1 w hw (by
                  simpa using (perm_mem_iff_of_map_eq (hΓ₁_C' τ hτ) (τ.symm w)).2
                    (by simpa using hmemC'))
              · intro f hf
                simp only [Finset.mem_coe, badEdgesComp, Finset.mem_filter, Finset.mem_univ,
                  true_and, LabeledHypergraph.perm_smul_lam_map, Finset.card_map] at hf ⊢
                refine ⟨hf.1, fun v hv ↦ ?_, hf.2.2⟩
                obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv
                intro hmemC'
                exact hf.2.1 w hw ((perm_mem_iff_of_map_eq (hΓ₁_C' τ hτ) w).1 hmemC')
              · intro f _; dsimp only; rw [Finset.map_map]; ext v; simp
              · intro f _; dsimp only; rw [Finset.map_map]; ext v; simp
            have hEorb'_mem : ∀ gr ∈ E_orb'.support,
                ∃ τ ∈ R, ∃ gr₀ ∈ E_H.support, gr = (τ • gr₀.1, gr₀.2) := by
              rintro ⟨K, t⟩ hKt
              rw [Finsupp.mem_support_iff] at hKt
              have hex : ∃ τ ∈ R, (τ • E_H) (K, t) ≠ 0 := by
                by_contra hnone
                push Not at hnone
                apply hKt
                simp only [E_orb', Finsupp.smul_apply, smul_eq_mul, Finset.sum_apply']
                rw [Finset.sum_eq_zero hnone, mul_zero]
              obtain ⟨τ, hτR, hτnz⟩ := hex
              rw [Expr.perm_smul_apply] at hτnz
              refine ⟨τ, hτR, (τ⁻¹ • K, t), Finsupp.mem_support_iff.2 hτnz, ?_⟩
              simp
            have hE_good_τ : ∀ τ ∈ R, ∀ K t, (K, t) ∈ E_H.support →
                (τ • K).IsBounded d ∧ (τ • K).IsFullySymmetric C' ∧
                (∀ e : Finset V, (τ • K).lam e ≠ 0 → e ⊆ C' ∨ ∀ v ∈ e, v ∉ C') ∧
                (C' = C ∨ ∀ e : Finset V, (τ • K).lam e ≠ 0 → e ⊆ C' → e.card = 1) ∧
                (badEdgesComp (τ • K) C').card < k := by
              intro τ hτR K t hKt
              have hτH₀ : τ ∈ H₀.autGroup := hRH τ hτR
              obtain ⟨hKbd, hKfs', hKsp, hKeq, hKlt⟩ := hEH_good (K, t) hKt
              refine ⟨LabeledHypergraph.perm_smul_isBounded τ hKbd, ?_, ?_, ?_, ?_⟩
              · rw [LabeledHypergraph.isFullySymmetric_iff_symSubgroup_le] at hKfs' ⊢
                intro σ hσ
                have hconj : τ⁻¹ * σ * τ ∈ LabeledHypergraph.symSubgroup C' := by
                  intro v hvC'
                  have hnv : τ v ∉ C' :=
                    fun h ↦ hvC' ((perm_mem_iff_of_map_eq (hΓ₁_C' τ hτH₀) v).1 h)
                  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hσ (τ v) hnv]
                  simp
                have hmemK := hKfs' hconj
                rw [LabeledHypergraph.mem_autGroup_iff] at hmemK ⊢
                calc
                  σ • (τ • K) = (σ * τ) • K := (mul_smul _ _ _).symm
                  _ = (τ * (τ⁻¹ * σ * τ)) • K := by congr 1; rw [← mul_assoc, mul_inv_cancel_left]
                  _ = τ • ((τ⁻¹ * σ * τ) • K) := mul_smul _ _ _
                  _ = τ • K := by rw [hmemK]
              · intro f hf
                rw [LabeledHypergraph.perm_smul_lam] at hf
                rcases hKsp _ hf with h1 | h2
                · left
                  intro v hv
                  have hvm : τ⁻¹ v ∈ C' := h1 (Finset.mem_map_of_mem _ hv)
                  have := (perm_mem_iff_of_map_eq (hΓ₁_C' τ hτH₀) (τ⁻¹ v)).2 hvm
                  simpa using this
                · right
                  intro v hv hmemC'
                  have hinv : τ⁻¹ v ∈ C' := (perm_mem_iff_of_map_eq (hΓ₁_C' τ hτH₀) (τ⁻¹ v)).1
                    (by simpa using hmemC')
                  exact h2 (τ⁻¹ v) (Finset.mem_map_of_mem _ hv) hinv
              · rcases hHsd with rfl | h1
                · exact Or.inl rfl
                · right
                  intro f hf hfC'
                  rw [LabeledHypergraph.perm_smul_lam] at hf
                  have hf'C' : f.map τ.symm.toEmbedding ⊆ C' := by
                    intro v hv
                    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv
                    exact (perm_mem_iff_of_map_eq (hΓ₁_C' τ hτH₀) (τ⁻¹ w)).1
                      (by simpa using hfC' hw)
                  rw [hKeq _ hf'C'] at hf
                  have hcard1 := h1 _ hf hf'C'
                  simpa using hcard1
              · rw [hbad_perm τ K hτH₀]
                exact hKlt.trans_eq hHr_card
            have hEorb_apply : ∀ τ ∈ R, E_orb (τ • H, r) = c := by
              intro τ hτR
              dsimp only [E_orb]
              rw [Finsupp.smul_apply, smul_eq_mul, Finset.sum_apply']
              rw [Finset.sum_eq_single τ]
              · simp
              · intro τ' hτ'R hne
                rw [Finsupp.single_apply, ite_eq_right]
                intro heq
                apply hne
                have hK : τ' • H = τ • H := congrArg Prod.fst heq
                have hstab : τ⁻¹ * τ' ∈ Stab := by
                  rw [hStab_eq]
                  refine ⟨H₀.autGroup.mul_mem (H₀.autGroup.inv_mem (hRH τ hτR)) (hRH τ' hτ'R), ?_⟩
                  change τ⁻¹ * τ' ∈ H.autGroup
                  rw [LabeledHypergraph.mem_autGroup_iff, mul_smul, hK, inv_smul_smul]
                exact (hinj τ hτR τ' hτ'R hstab).symm
              · intro h; exact absurd hτR h
            have hE_τ_apply : ∀ τ ∈ R, E (τ • H, r) = c := by
              intro τ hτR
              have hinv := hEinv τ (hRH τ hτR)
              have hap := congrArg (fun f : Expr p q V ↦ f (τ • H, r)) hinv
              rw [Expr.perm_smul_apply, inv_smul_smul] at hap
              exact hap.symm
            have hsub_sup : ∀ gr ∈ (E - E_orb).support,
                gr ∈ E.support ∧ ∀ τ ∈ R, gr ≠ (τ • H, r) := by
              intro gr hgr
              rw [Finsupp.mem_support_iff, Finsupp.sub_apply] at hgr
              have hnotR : ∀ τ ∈ R, gr ≠ (τ • H, r) := by
                intro τ hτR heq
                subst heq
                apply hgr
                rw [hE_τ_apply τ hτR, hEorb_apply τ hτR, sub_self]
              have hEorb0 : E_orb gr = 0 := by
                dsimp only [E_orb]
                rw [Finsupp.smul_apply, smul_eq_mul, Finset.sum_apply']
                have hzero : (∑ τ ∈ R, (Finsupp.single (τ • H, r) (1 : ZMod q) : Expr p q V) gr) =
                    0 := by
                  refine Finset.sum_eq_zero fun τ hτR ↦ ?_
                  rw [Finsupp.single_apply, ite_eq_right]
                  intro heq
                  exact absurd heq.symm (hnotR τ hτR)
                rw [hzero, mul_zero]
              rw [hEorb0, sub_zero] at hgr
              exact ⟨Finsupp.mem_support_iff.2 hgr, hnotR⟩
            have hHr_not_sub : (H, r) ∉ (E - E_orb).support := by
              intro hmem
              obtain ⟨τ₀, hτ₀R, hstab⟩ := hcov 1 H₀.autGroup.one_mem
              rw [mul_one] at hstab
              have hτ₀_stab : τ₀ ∈ Stab := by
                have := Stab.inv_mem hstab
                simpa using this
              rw [hStab_eq] at hτ₀_stab
              have hτ₀H : τ₀ • H = H := LabeledHypergraph.mem_autGroup_iff.1 hτ₀_stab.2
              exact (hsub_sup (H, r) hmem).2 τ₀ hτ₀R (Prod.ext hτ₀H.symm rfl)
            have hE'_sup : ∀ gr ∈ E'.support,
                (gr ∈ E.support ∧ ∀ τ ∈ R, gr ≠ (τ • H, r)) ∨ gr ∈ E_orb'.support := by
              intro gr hgr
              rw [Finsupp.mem_support_iff] at hgr
              by_cases h1 : gr ∈ (E - E_orb).support
              · exact Or.inl (hsub_sup gr h1)
              · by_cases h2 : gr ∈ E_orb'.support
                · exact Or.inr h2
                · exfalso
                  apply hgr
                  rw [Finsupp.add_apply, Finsupp.notMem_support_iff.1 h1,
                    Finsupp.notMem_support_iff.1 h2, add_zero]
            have hE'_good : ∀ gr ∈ E'.support, gr.1.IsBounded d ∧ gr.1.IsFullySymmetric C' ∧
                (∀ e : Finset V, gr.1.lam e ≠ 0 → e ⊆ C' ∨ ∀ v ∈ e, v ∉ C') ∧
                (C' = C ∨ ∀ e : Finset V, gr.1.lam e ≠ 0 → e ⊆ C' → e.card = 1) ∧
                (badEdgesComp gr.1 C').card ≤ k := by
              intro gr hgr
              rcases hE'_sup gr hgr with ⟨h1, _⟩ | h2
              · exact hEgood gr h1
              · obtain ⟨τ, hτR, ⟨K, t⟩, hKt, rfl⟩ := hEorb'_mem gr h2
                obtain ⟨g1, g2, g3, g4, g5⟩ := hE_good_τ τ hτR K t hKt
                exact ⟨g1, g2, g3, g4, g5.le⟩
            have hHr_not_E' : (H, r) ∉ E'.support := by
              dsimp only [E']
              rw [Finsupp.mem_support_iff, not_not, Finsupp.add_apply]
              have h1 : (E - E_orb) (H, r) = 0 := Finsupp.notMem_support_iff.1 hHr_not_sub
              have h2 : E_orb' (H, r) = 0 := by
                by_contra hne
                obtain ⟨τ, hτR, ⟨K, t⟩, hKt, heq⟩ :=
                  hEorb'_mem (H, r) (Finsupp.mem_support_iff.2 hne)
                have hlt := (hE_good_τ τ hτR K t hKt).2.2.2.2
                have hHeq : τ • K = H := (congrArg Prod.fst heq).symm
                rw [hHeq, hHr_card] at hlt
                omega
              rw [h1, h2, add_zero]
            have hsub_flt :
                (E'.support.filter fun gr ↦ (badEdgesComp gr.1 C').card = k) ⊂
                  (E.support.filter fun gr ↦ (badEdgesComp gr.1 C').card = k) := by
              rw [Finset.ssubset_iff_subset_ne]
              constructor
              · intro gr hgr
                rw [Finset.mem_filter] at hgr ⊢
                rcases hE'_sup gr hgr.1 with ⟨h1, _⟩ | h2
                · exact ⟨h1, hgr.2⟩
                · exfalso
                  obtain ⟨τ, hτR, ⟨K, t⟩, hKt, rfl⟩ := hEorb'_mem gr h2
                  have hlt := (hE_good_τ τ hτR K t hKt).2.2.2.2
                  dsimp only at hgr
                  omega
              · intro heq
                have : (H, r) ∈ E'.support.filter fun gr ↦ (badEdgesComp gr.1 C').card = k := by
                  rw [heq]; exact hHr
                exact hHr_not_E' (Finset.mem_filter.1 this).1
            have hm_lt :
                (E'.support.filter fun gr ↦ (badEdgesComp gr.1 C').card = k).card < m :=
              (Finset.card_lt_card hsub_flt).trans_le hEm
            obtain ⟨E₀, hE₀inv, hE₀eval, hE₀good⟩ :=
              ihm _ hm_lt E' hE'_inv hE'_good le_rfl
            exact ⟨E₀, hE₀inv, fun x ↦ (hE₀eval x).trans (hE'_eval x), hE₀good⟩
  let E_init : Expr p q V := Finsupp.single (H₀, u) 1
  have hinit_inv : ∀ γ ∈ H₀.autGroup, γ • E_init = E_init := by
    intro γ hγ
    simp only [E_init, Expr.perm_smul_single, LabeledHypergraph.mem_autGroup_iff.1 hγ]
  have hinit_good : ∀ gr ∈ E_init.support,
      gr.1.IsBounded d ∧ gr.1.IsFullySymmetric C' ∧
      (∀ e : Finset V, gr.1.lam e ≠ 0 → e ⊆ C' ∨ ∀ v ∈ e, v ∉ C') ∧
      (C' = C ∨ ∀ e : Finset V, gr.1.lam e ≠ 0 → e ⊆ C' → e.card = 1) ∧
      (badEdgesComp gr.1 C').card ≤ (badEdgesComp H₀ C').card := by
    intro gr hgr
    rw [Finsupp.mem_support_iff] at hgr
    have heq : gr = (H₀, u) := by
      by_contra hne
      exact hgr (Finsupp.single_eq_of_ne hne)
    subst heq
    refine ⟨hH₀_bd, hC'_fs, ?_, ?_, le_rfl⟩
    · intro e he
      rcases hH₀_psp.2 e he with heC | heCb
      · exact Or.inl (heC.trans hCC')
      · by_cases heC' : e ⊆ C'
        · exact Or.inl heC'
        · right
          intro w hw hwC'
          obtain ⟨v, hv, hvCb'⟩ := Finset.not_subset.1 heC'
          have hCne : C.Nonempty := Finset.card_pos.1 (by omega)
          obtain ⟨a, haC⟩ := hCne
          have ha_not : a ∉ e.erase w := fun h ↦ heCb a (Finset.mem_of_mem_erase h) haC
          let e' : Finset V := insert a (e.erase w)
          have hcard_eq : e'.card = e.card := by
            rw [Finset.card_insert_of_notMem ha_not, Finset.card_erase_of_mem hw]
            have hpos : 1 ≤ e.card := Finset.card_pos.2 ⟨w, hw⟩
            omega
          have hsdiff_eq : e' \ C' = e \ C' := by
            ext x
            simp only [e', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨rfl | ⟨hxw, hxe⟩, hxC'⟩
              · exact absurd (hCC' haC) hxC'
              · exact ⟨hxe, hxC'⟩
            · rintro ⟨hxe, hxC'⟩
              exact ⟨Or.inr ⟨fun hxw ↦ hxC' (hxw ▸ hwC'), hxe⟩, hxC'⟩
          have hlam' : H₀.lam e' ≠ 0 := by
            rw [hC'_fs e' e hcard_eq hsdiff_eq]
            exact he
          rcases hH₀_psp.2 e' hlam' with he'C | he'Cb
          · have hv_ne_w : v ≠ w := fun hvw ↦ hvCb' (hvw ▸ hwC')
            have hv_in : v ∈ e' := Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hv_ne_w, hv⟩)
            exact hvCb' (hCC' (he'C hv_in))
          · exact he'Cb a (Finset.mem_insert_self a _) haC
    · by_cases hCeq : C' = C
      · exact Or.inl hCeq
      · exact Or.inr (no_nonunary_on_strict_superset hH₀_psp hCC' hCeq hC'_fs hbig)
  obtain ⟨E₀, hE₀inv, hE₀eval, hE₀good⟩ :=
    hrec (badEdgesComp H₀ C').card _ E_init hinit_inv hinit_good le_rfl
  obtain ⟨β, hβ⟩ := exists_expr_eq_sum_symClosure_of_subgroup_invariant H₀ u E₀ hE₀inv
    fun x ↦ by rw [hE₀eval x]; simp [E_init, Expr.eval_single]
  exact ⟨E₀.support, β, hE₀good, hβ⟩

end Lemma14Part2

/-- **Lemma 14 (Symmetry Purification)**: Every symmetric closure `s(G; u)` of an `𝔽_p`-labeled
`d`-hypergraph `G` with a maximal fully symmetric subset `C` of size `|C| > |V| / 2` evaluates
identically over `{0, 1}^V` to an `𝔽_q`-linear combination of `s(H; r)` with `H ∈ sp(V, C)`
and `d`-bounded. -/
theorem lemma_14 {p q d : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hpq : p ≠ q)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : LabeledHypergraph p V) {C : Finset V}
    (hC : G.IsFullySymmetric C)
    (hmax : ∀ D : Finset V, G.IsFullySymmetric D → C ⊆ D → D = C)
    (hbig : Fintype.card V < 2 * C.card) (hGbd : G.IsBounded d) (u : ZMod p) :
    ∃ (S : Finset (LabeledHypergraph p V × ZMod p))
      (β : (LabeledHypergraph p V × ZMod p) → ZMod q),
      (∀ hr ∈ S, hr.1.IsBounded d ∧ IsSymmetryPurified hr.1 C) ∧
      ∀ x : V → Bool,
        (Expr.symClosure G u : Expr p q V).eval x =
          ∑ hr ∈ S, β hr * (Expr.symClosure hr.1 hr.2 : Expr p q V).eval x := by
  classical
  obtain ⟨S₁, β₁, hS₁_good, hS₁_eval⟩ := lemma_14_psp hpq G hC hmax hbig hGbd u
  choose S₂ β₂ hS₂_good hS₂_eval using fun hr : ↥S₁ ↦
    lemma_14_sp_of_psp (q := q) hpq hr.1.1 (hS₁_good hr.1 hr.2).1 (hS₁_good hr.1 hr.2).2
      hbig hr.1.2
  let S : Finset (LabeledHypergraph p V × ZMod p) := S₁.attach.biUnion S₂
  let β : (LabeledHypergraph p V × ZMod p) → ZMod q := fun kv ↦
    ∑ hr ∈ S₁.attach, if kv ∈ S₂ hr then β₁ hr.1 * β₂ hr kv else 0
  refine ⟨S, β, ?_, ?_⟩
  · intro kv hkv
    rw [Finset.mem_biUnion] at hkv
    obtain ⟨hr, _, hmem⟩ := hkv
    exact hS₂_good hr kv hmem
  · intro x
    rw [hS₁_eval x]
    have hstep : ∀ hr : ↥S₁,
        β₁ hr.1 * (Expr.symClosure hr.1.1 hr.1.2 : Expr p q V).eval x =
          ∑ kv ∈ S, (if kv ∈ S₂ hr then β₁ hr.1 * β₂ hr kv else 0) *
            (Expr.symClosure kv.1 kv.2 : Expr p q V).eval x := by
      intro hr
      rw [hS₂_eval hr x, Finset.mul_sum]
      have hterm : ∀ kv ∈ S,
          (if kv ∈ S₂ hr then β₁ hr.1 * β₂ hr kv else 0) *
            (Expr.symClosure kv.1 kv.2 : Expr p q V).eval x =
          if kv ∈ S₂ hr then
            β₁ hr.1 * (β₂ hr kv * (Expr.symClosure kv.1 kv.2 : Expr p q V).eval x) else 0 := by
        intro kv _
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm]
      have hsub : S₂ hr ⊆ S := Finset.subset_biUnion_of_mem S₂ (Finset.mem_attach S₁ hr)
      have hsub_eq : S.filter (fun kv ↦ kv ∈ S₂ hr) = S₂ hr := by
        ext kv
        simp only [Finset.mem_filter]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub h, h⟩⟩
      rw [← Finset.sum_filter, hsub_eq]
    calc
      (∑ hr ∈ S₁, β₁ hr * (Expr.symClosure hr.1 hr.2 : Expr p q V).eval x)
          = ∑ hr ∈ S₁.attach,
              β₁ hr.1 * (Expr.symClosure hr.1.1 hr.1.2 : Expr p q V).eval x :=
            (Finset.sum_attach S₁ fun hr ↦
              β₁ hr * (Expr.symClosure hr.1 hr.2 : Expr p q V).eval x).symm
      _ = ∑ hr ∈ S₁.attach, ∑ kv ∈ S,
            (if kv ∈ S₂ hr then β₁ hr.1 * β₂ hr kv else 0) *
              (Expr.symClosure kv.1 kv.2 : Expr p q V).eval x :=
            Finset.sum_congr rfl fun hr _ ↦ hstep hr
      _ = ∑ kv ∈ S, β kv * (Expr.symClosure kv.1 kv.2 : Expr p q V).eval x := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun kv _ ↦ ?_
            simp [β, Finset.sum_mul]

end Papers.lipics_stacs_2025_58

