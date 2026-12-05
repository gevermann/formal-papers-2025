module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony W. Lin, Pablo Barcelo, "The Role of
   Logic and Automata in Understanding Transformers", arXiv:2509.24024,
   https://arxiv.org/abs/2509.24024. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Languages.SyntacticMonoid
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import Papers.arxiv_2509_24024.CircuitProjections
public import Papers.arxiv_2509_24024.KampAndSolvable
public import Papers.arxiv_2509_24024.LocalDivisor
public import Papers.arxiv_2509_24024.Logics

import CslibFrontier.Computability.BranchingProgram.MonoidProgram
import CslibFrontier.Computability.Circuit.Boolean.BarringtonClass
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Solvable
import Mathlib.Tactic.FunProp

/-!
# Generalized Barrington Reduction for Non-Solvable Syntactic Monoids

This module provides the circuit-algebraic bridge for **Corollary 4** (`main.tex:670-673`): if a
regular language `L` over `Bool` has a non-solvable maximal subgroup in its syntactic monoid, then
every language in `NC¹` reduces to `L` by a polynomial-length literal projection, so `L ∈ TC⁰`
would force `NC¹ ⊆ TC⁰`. Under the standard complexity assumption `TC⁰ ⊊ NC¹`, every regular
language in `TC⁰` therefore has all maximal subgroups solvable and is definable in modular-counting
Past-LTL (`ModPastDefinable`).

## Main results

- `NC_one_subset_TC0_of_not_everySubgroupSolvable`: a regular language in `TC⁰` with a non-solvable
  maximal subgroup implies `NC¹ ⊆ TC⁰`.
- `regular_inter_TC0_subset_everySubgroupSolvable_of_TC0_ssubset_NC1`: under `TC⁰ ⊊ NC¹`, every
  regular language in `TC⁰` has solvable maximal subgroups in its syntactic monoid.
- `regular_inter_TC0_subset_modPastDefinable_of_TC0_ssubset_NC1`: under `TC⁰ ⊊ NC¹`, every regular
  language in `TC⁰` is `ModPastDefinable`.
-/

public section

namespace Papers.arxiv_2509_24024

open scoped commutatorElement
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString Cslib.BranchingPrograms
open PastLTLMod

/-! ### Part 1: Finite perfect subgroups and bounded commutator products -/

/-- Every finite non-solvable group contains a nontrivial subgroup `H` with `⁅H, H⁆ = H`. -/
private theorem exists_perfect_subgroup_of_not_solvable {G : Type*} [Group G] [Finite G]
    (hns : ¬ Group.IsSolvable G) :
    ∃ H : Subgroup G, H ≠ ⊥ ∧ ⁅H, H⁆ = H := by
  classical
  have _ : Fintype G := Fintype.ofFinite G
  have hnot_all : ¬ ∀ H : Subgroup G, H ≠ ⊥ → ⁅H, H⁆ < H := by
    intro hall
    exact hns (Group.isSolvable_iff_commutator_lt.mpr hall)
  push Not at hnot_all
  obtain ⟨H, hHbot, hnotlt⟩ := hnot_all
  have hle : ⁅H, H⁆ ≤ H := Subgroup.commutator_le.mpr fun a ha b hb =>
    H.mul_mem (H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha)) (H.inv_mem hb)
  refine ⟨H, hHbot, le_antisymm hle ?_⟩
  by_contra hnotle
  exact hnotlt (lt_of_le_of_ne hle (fun heq => hnotle (le_of_eq heq.symm)))

/-- In a finite perfect group (`⁅H, H⁆ = H`), every element is a product of at most `|H|`
commutators. -/
private theorem exists_commutator_list_of_perfect {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} (hperf : ⁅H, H⁆ = H) :
    ∀ x : H, ∃ l : List (H × H), l.length ≤ Nat.card H ∧
      (l.map fun p => ⁅p.1, p.2⁆).prod = x := by
  classical
  have _ : Fintype H := Fintype.ofFinite H
  let S : Finset H := (Finset.univ ×ˢ Finset.univ).image fun p : H × H => ⁅p.1, p.2⁆
  let P : ℕ → Finset H := Nat.rec {1} fun _ cur => cur ∪ (cur ×ˢ S).image fun p => p.1 * p.2
  have hP0 : P 0 = {1} := rfl
  have hPsucc : ∀ t, P (t + 1) = P t ∪ (P t ×ˢ S).image fun p => p.1 * p.2 := fun _ => rfl
  have hP_mono : ∀ t, P t ⊆ P (t + 1) := fun t => by rw [hPsucc]; exact Finset.subset_union_left
  have hP_repr : ∀ t, ∀ x ∈ P t,
      ∃ l : List (H × H), l.length ≤ t ∧ (l.map fun p => ⁅p.1, p.2⁆).prod = x := by
    intro t
    induction t with
    | zero =>
      intro x hx
      rw [hP0, Finset.mem_singleton] at hx
      rw [hx]; exact ⟨[], le_rfl, rfl⟩
    | succ t ih =>
      intro x hx
      rw [hPsucc] at hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · obtain ⟨l, hl, hprod⟩ := ih x h1
        exact ⟨l, le_trans hl (Nat.le_succ t), hprod⟩
      · obtain ⟨⟨y, s⟩, hys, rfl⟩ := Finset.mem_image.mp h2
        obtain ⟨hy, hs⟩ := Finset.mem_product.mp hys
        obtain ⟨l, hl, hprod⟩ := ih y hy
        obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_image.mp hs
        refine ⟨l ++ [(a, b)], by simp; omega, ?_⟩
        simp [hprod]
  have hP_stab : ∀ t, P (t + 1) = P t → P t = Finset.univ := by
    intro t hst
    have hmul_S : ∀ y ∈ P t, ∀ s ∈ S, y * s ∈ P t := by
      intro y hy s hs
      rw [← hst, hPsucc]
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(y, s), Finset.mem_product.mpr ⟨hy, hs⟩, rfl⟩)
    have h1_mem_all : ∀ k, (1 : H) ∈ P k := by
      intro k
      induction k with
      | zero => rw [hP0]; exact Finset.mem_singleton_self 1
      | succ k ih => exact hP_mono k ih
    have h1_mem : (1 : H) ∈ P t := h1_mem_all t
    let K : Subgroup H :=
      { carrier := { g : H | ∀ u ∈ P t, u * g ∈ P t }
        one_mem' := fun u hu => by simpa using hu
        mul_mem' := fun ha hb u hu => by rw [← mul_assoc]; exact hb _ (ha u hu)
        inv_mem' := fun {g} hg u hu => by
          have hpow : ∀ k : ℕ, u * g ^ k ∈ P t := by
            intro k
            induction k with
            | zero => simpa using hu
            | succ k ihk => rw [pow_succ, ← mul_assoc]; exact hg _ ihk
          have hcard : 0 < Fintype.card H := Fintype.card_pos
          have hinv_eq : g⁻¹ = g ^ (Fintype.card H - 1) := by
            have hc : g ^ Fintype.card H = 1 := pow_card_eq_one
            rw [← Nat.sub_add_cancel hcard, pow_succ] at hc
            exact (eq_inv_of_mul_eq_one_left hc).symm
          rw [hinv_eq]
          exact hpow (Fintype.card H - 1) }
    have hclK : Subgroup.closure (S : Set H) ≤ K :=
      (Subgroup.closure_le K).mpr fun s hs u hu => hmul_S u hu s hs
    have hcl_top : Subgroup.closure (S : Set H) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx_comm : (x : G) ∈ ⁅H, H⁆ := hperf.symm ▸ x.2
      have hcomm_le : ⁅H, H⁆ ≤ (Subgroup.closure (S : Set H)).map H.subtype := by
        rw [Subgroup.commutator_le]
        intro a ha b hb
        refine ⟨⁅(⟨a, ha⟩ : H), (⟨b, hb⟩ : H)⁆, Subgroup.subset_closure ?_, rfl⟩
        exact Finset.mem_image.mpr ⟨(⟨a, ha⟩, ⟨b, hb⟩), Finset.mem_univ _, rfl⟩
      obtain ⟨y, hy, hyx⟩ := hcomm_le hx_comm
      have : y = x := Subtype.ext hyx
      rwa [← this]
    ext x
    simp only [Finset.mem_univ, iff_true]
    have hxK : x ∈ K := hclK (hcl_top.symm ▸ Subgroup.mem_top x)
    simpa using hxK 1 h1_mem
  have hP_le : ∀ a b, a ≤ b → P a ⊆ P b := fun a b hab => by
    induction hab with
    | refl => exact Finset.Subset.refl _
    | step _ ih => exact ih.trans (hP_mono _)
  have hP_card_univ : P (Fintype.card H) = Finset.univ := by
    refine Classical.byContradiction fun hne => ?_
    have hstrict : ∀ t ≤ Fintype.card H, (P t).card < (P (t + 1)).card := by
      intro t ht
      refine Finset.card_lt_card (lt_of_le_of_ne (hP_mono t) ?_)
      intro heq
      have huniv := hP_stab t heq.symm
      have hle : Finset.univ ⊆ P (Fintype.card H) := huniv ▸ hP_le t (Fintype.card H) ht
      exact hne (Finset.eq_univ_iff_forall.mpr fun x => hle (Finset.mem_univ x))
    have hgrow : ∀ t ≤ Fintype.card H, t + 1 ≤ (P t).card := by
      intro t
      induction t with
      | zero => intro _; rw [hP0]; simp
      | succ t ih =>
        intro ht
        have h1 := ih (by omega)
        have h2 := hstrict t (by omega)
        omega
    have hbig := hgrow (Fintype.card H) le_rfl
    have hle : (P (Fintype.card H)).card ≤ Fintype.card H := Finset.card_le_univ _
    omega
  intro x
  have hx : x ∈ P (Fintype.card H) := hP_card_univ ▸ Finset.mem_univ x
  obtain ⟨l, hl, hprod⟩ := hP_repr (Fintype.card H) x hx
  rw [Nat.card_eq_fintype_card]
  exact ⟨l, hl, hprod⟩

/-! ### Part 2: Generalized Barrington over any finite perfect group -/

private theorem length_mulLeft_le_gen {n : ℕ} {G : Type*} [Group G] [NeZero n] {B : ℕ} (hB : 1 ≤ B)
    (σ : G) {P : MonoidProgram (Fin n) Bool G} {d : ℕ} (h : P.toList.length ≤ B ^ d) :
    (MonoidProgram.mulLeft σ P).toList.length ≤ B ^ d :=
  (MonoidProgram.length_mulLeft σ P).trans_le (max_le (Nat.one_le_pow _ _ hB) h)

/-- **Generalized Barrington construction**: if every element of a group `G` is a product of at
most `K` commutators (`1 ≤ K`), then every De Morgan formula `F` of binary depth `d` is
`σ`-computed by a `MonoidProgram` over `G` of length at most `(4 * K) ^ d`. -/
private theorem exists_monoidProgram_computes_of_bounded_commutators {n : ℕ} {G : Type*} [Group G]
    [NeZero n] {K : ℕ} (hK : 1 ≤ K)
    (hprod : ∀ σ : G, ∃ l : List (G × G), l.length ≤ K ∧ (l.map fun p => ⁅p.1, p.2⁆).prod = σ)
    (F : Formula Boolean.signature n) (σ : G) :
    ∃ P : MonoidProgram (Fin n) Bool G,
      P.toList.length ≤ (4 * K) ^ F.depthWith Boolean.binaryCost ∧
      P.Computes σ (F.eval Boolean.interpretation) := by
  have hB : 1 ≤ 4 * K := by omega
  induction F generalizing σ with
  | input i =>
    refine ⟨FreeMonoid.of (.cond i σ 1), by simp, fun x => ?_⟩
    cases h : x i <;> simp [h]
  | gate op args ih =>
    cases op with
    | const c =>
      cases c
      · exact ⟨1, by simp, fun x => by simp [Boolean.interpretation]⟩
      · exact ⟨FreeMonoid.of (.const 0 σ), by simp, fun x => by simp [Boolean.interpretation]⟩
    | not =>
      obtain ⟨P, hlen, hP⟩ := ih 0 σ⁻¹
      exact ⟨MonoidProgram.mulLeft σ P,
        length_mulLeft_le_gen hB σ (hlen.trans (Nat.pow_le_pow_right hB (by simp))),
        fun x => (hP.not x).trans (by simp [Boolean.interpretation])⟩
    | and =>
      obtain ⟨l, hlen_l, hl_prod⟩ := hprod σ
      let d0 := (args 0).depthWith Boolean.binaryCost
      let d1 := (args 1).depthWith Boolean.binaryCost
      let dm := max d0 d1
      have hdepth_eq :
          (Formula.gate (σ := Boolean.signature) Boolean.Op.and args).depthWith Boolean.binaryCost =
            dm + 1 := by
        simp [Formula.depthWith, Boolean.binaryCost, dm, d0, d1, Fin.univ_succ]
      have hstep : ∀ p : G × G, ∃ R : MonoidProgram (Fin n) Bool G,
          R.toList.length ≤ 4 * (4 * K) ^ dm ∧
          R.Computes ⁅p.1, p.2⁆ fun x =>
            (args 0).eval Boolean.interpretation x && (args 1).eval Boolean.interpretation x := by
        rintro ⟨α, β⟩
        obtain ⟨P, hPlen, hP⟩ := ih 0 α
        obtain ⟨Q, hQlen, hQ⟩ := ih 1 β
        have hP' : P.toList.length ≤ (4 * K) ^ dm :=
          hPlen.trans (Nat.pow_le_pow_right hB (le_max_left d0 d1))
        have hQ' : Q.toList.length ≤ (4 * K) ^ dm :=
          hQlen.trans (Nat.pow_le_pow_right hB (le_max_right d0 d1))
        refine ⟨P * Q * P.inv * Q.inv, ?_, fun x => ?_⟩
        · simp only [FreeMonoid.toList_mul, List.length_append, MonoidProgram.length_inv]
          omega
        · simpa [commutatorElement_def] using hP.and hQ x
      choose R_fn hR_len hR_comp using hstep
      have hlist_len : ∀ ls : List (G × G),
          (ls.map R_fn).prod.toList.length ≤ ls.length * (4 * (4 * K) ^ dm) := by
        intro ls
        induction ls with
        | nil => simp
        | cons p t iht =>
          rw [List.map_cons, List.prod_cons, FreeMonoid.toList_mul, List.length_append,
            List.length_cons, Nat.add_mul, one_mul]
          have := hR_len p
          omega
      have hlist_comp : ∀ (ls : List (G × G)) (x : BitString n),
          (ls.map R_fn).prod.eval x =
            if ((args 0).eval Boolean.interpretation x &&
                (args 1).eval Boolean.interpretation x) = true then
              (ls.map fun p => ⁅p.1, p.2⁆).prod
            else 1 := by
        intro ls x
        induction ls with
        | nil =>
          split_ifs <;> simp
        | cons p t iht =>
          rw [List.map_cons, List.prod_cons, MonoidProgram.eval_mul, hR_comp p x, iht,
            List.map_cons, List.prod_cons]
          by_cases hb : ((args 0).eval Boolean.interpretation x &&
              (args 1).eval Boolean.interpretation x) = true
          · simp [hb]
          · simp [hb]
      let Ptot : MonoidProgram (Fin n) Bool G := (l.map R_fn).prod
      refine ⟨Ptot, ?_, ?_⟩
      · rw [hdepth_eq, pow_succ']
        calc Ptot.toList.length
            ≤ l.length * (4 * (4 * K) ^ dm) := hlist_len l
          _ ≤ K * (4 * (4 * K) ^ dm) := Nat.mul_le_mul_right _ hlen_l
          _ = 4 * K * (4 * K) ^ dm := by ring
      · intro x
        have hc := hlist_comp l x
        rw [hl_prod] at hc
        simpa [Ptot, Boolean.interpretation] using hc
    | or =>
      obtain ⟨l, hlen_l, hl_prod⟩ := hprod σ⁻¹
      let d0 := (args 0).depthWith Boolean.binaryCost
      let d1 := (args 1).depthWith Boolean.binaryCost
      let dm := max d0 d1
      have hdepth_eq :
          (Formula.gate (σ := Boolean.signature) Boolean.Op.or args).depthWith Boolean.binaryCost =
            dm + 1 := by
        simp [Formula.depthWith, Boolean.binaryCost, dm, d0, d1, Fin.univ_succ]
      have hstep : ∀ p : G × G, ∃ R : MonoidProgram (Fin n) Bool G,
          R.toList.length ≤ 4 * (4 * K) ^ dm ∧
          R.Computes ⁅p.1, p.2⁆ fun x =>
            !(args 0).eval Boolean.interpretation x &&
              !(args 1).eval Boolean.interpretation x := by
        rintro ⟨α, β⟩
        obtain ⟨P, hPlen, hP⟩ := ih 0 α⁻¹
        obtain ⟨Q, hQlen, hQ⟩ := ih 1 β⁻¹
        let P' := MonoidProgram.mulLeft α P
        let Q' := MonoidProgram.mulLeft β Q
        have hP'len : P'.toList.length ≤ (4 * K) ^ dm :=
          length_mulLeft_le_gen hB α (hPlen.trans (Nat.pow_le_pow_right hB (le_max_left d0 d1)))
        have hQ'len : Q'.toList.length ≤ (4 * K) ^ dm :=
          length_mulLeft_le_gen hB β (hQlen.trans (Nat.pow_le_pow_right hB (le_max_right d0 d1)))
        refine ⟨P' * Q' * P'.inv * Q'.inv, ?_, fun x => ?_⟩
        · simp only [FreeMonoid.toList_mul, List.length_append, MonoidProgram.length_inv]
          omega
        · simpa [commutatorElement_def, P', Q'] using (hP.not.and hQ.not) x
      choose R_fn hR_len hR_comp using hstep
      have hlist_len : ∀ ls : List (G × G),
          (ls.map R_fn).prod.toList.length ≤ ls.length * (4 * (4 * K) ^ dm) := by
        intro ls
        induction ls with
        | nil => simp
        | cons p t iht =>
          rw [List.map_cons, List.prod_cons, FreeMonoid.toList_mul, List.length_append,
            List.length_cons, Nat.add_mul, one_mul]
          have := hR_len p
          omega
      have hlist_comp : ∀ (ls : List (G × G)) (x : BitString n),
          (ls.map R_fn).prod.eval x =
            if (!(args 0).eval Boolean.interpretation x &&
                !(args 1).eval Boolean.interpretation x) = true then
              (ls.map fun p => ⁅p.1, p.2⁆).prod
            else 1 := by
        intro ls x
        induction ls with
        | nil => split_ifs <;> simp
        | cons p t iht =>
          rw [List.map_cons, List.prod_cons, MonoidProgram.eval_mul, hR_comp p x, iht,
            List.map_cons, List.prod_cons]
          by_cases hb : (!(args 0).eval Boolean.interpretation x &&
              !(args 1).eval Boolean.interpretation x) = true
          · simp [hb]
          · simp [hb]
      let Rtot : MonoidProgram (Fin n) Bool G := (l.map R_fn).prod
      have hRtot_len : Rtot.toList.length ≤ (4 * K) ^ (dm + 1) := by
        rw [pow_succ']
        calc Rtot.toList.length
            ≤ l.length * (4 * (4 * K) ^ dm) := hlist_len l
          _ ≤ K * (4 * (4 * K) ^ dm) := Nat.mul_le_mul_right _ hlen_l
          _ = 4 * K * (4 * K) ^ dm := by ring
      have hRtot_comp : Rtot.Computes σ⁻¹ fun x =>
          !(args 0).eval Boolean.interpretation x && !(args 1).eval Boolean.interpretation x := by
        intro x
        have hc := hlist_comp l x
        rw [hl_prod] at hc
        exact hc
      refine ⟨MonoidProgram.mulLeft σ Rtot, ?_, fun x => ?_⟩
      · rw [hdepth_eq]
        exact length_mulLeft_le_gen hB σ hRtot_len
      · simpa [Boolean.interpretation] using hRtot_comp.not x

/-! ### Part 3: Equal-length commutator word encoding and `NC¹ ⊆ TC⁰` reduction -/

private theorem homSyntacticMonoid_surjective (L : Language Bool) :
    Function.Surjective (fun w : List Bool => L.homSyntacticMonoid (FreeMonoid.ofList w)) := by
  intro m
  obtain ⟨u, rfl⟩ := Quotient.exists_rep m
  exact ⟨u.toList, rfl⟩

private theorem hom_flatten_map (L : Language Bool) (bs : List (List Bool)) :
    L.homSyntacticMonoid (FreeMonoid.ofList bs.flatten) =
      (bs.map fun b => L.homSyntacticMonoid (FreeMonoid.ofList b)).prod := by
  induction bs with
  | nil => simp
  | cons b t ih =>
    rw [List.flatten_cons, FreeMonoid.ofList_append, map_mul, ih, List.map_cons, List.prod_cons]

private theorem flatten_length_uniform {α : Type*} (d : ℕ) (bs : List (List α))
    (hbs : ∀ b ∈ bs, b.length = d) : bs.flatten.length = bs.length * d := by
  induction bs with
  | nil => simp
  | cons b t ih =>
    rw [List.flatten_cons, List.length_append, List.length_cons,
      hbs b (List.mem_cons_self ..), ih (fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb'))]
    ring

private theorem flatten_getElem_uniform {α : Type*} {d : ℕ} (hd : 0 < d) (bs : List (List α))
    (hbs : ∀ b ∈ bs, b.length = d) (m : ℕ) (hm : m < bs.flatten.length) :
    have hk : m / d < bs.length := by
      have hfl := flatten_length_uniform d bs hbs
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hfl]; exact hm)
    bs.flatten[m] = bs[m / d][m % d]'(by
      rw [hbs _ (List.getElem_mem hk)]; exact Nat.mod_lt _ hd) := by
  induction bs generalizing m with
  | nil => simp at hm
  | cons b t ih =>
    have hb : b.length = d := hbs b (List.mem_cons_self ..)
    have ht : ∀ b' ∈ t, b'.length = d := fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb')
    by_cases hmb : m < d
    · have hdiv0 : m / d = 0 := Nat.div_eq_of_lt hmb
      have hmod : m % d = m := Nat.mod_eq_of_lt hmb
      have hget : (b :: t).flatten[m] = b[m]'(by omega) := by
        simp only [List.flatten_cons]
        rw [List.getElem_append_left (by omega)]
      rw [hget]
      simp [hdiv0, hmod]
    · have hdiv_s : m / d = (m - d) / d + 1 := by
        conv_lhs => rw [← Nat.sub_add_cancel (show d ≤ m by omega)]
        rw [Nat.add_div_right _ hd]
      have hmod_s : m % d = (m - d) % d := by
        conv_lhs => rw [← Nat.sub_add_cancel (show d ≤ m by omega)]
        rw [Nat.add_mod_right]
      have hm' : m - d < t.flatten.length := by
        rw [List.flatten_cons, List.length_append, hb] at hm; omega
      have hget : (b :: t).flatten[m] = t.flatten[m - d]'hm' := by
        simp only [List.flatten_cons]
        rw [List.getElem_append_right (by omega)]
        congr 1; rw [hb]
      rw [hget, ih ht (m - d) hm']
      simp [hdiv_s, hmod_s]

/-- Every finite perfect subgroup `H ≤ (LocalMonoid e he)ˣ` of `L.SyntacticMonoid` admits a
uniform-length word encoding `wordOf : H → List Bool` of constant length `L_H` with
`L.homSyntacticMonoid (ofList (wordOf x)) = x.1.val.val`. -/
private theorem exists_uniform_word_encoding {L : Language Bool} [Finite L.SyntacticMonoid]
    {e : L.SyntacticMonoid} (he : e * e = e)
    (H : Subgroup (Units (LocalMonoid e he))) (hHbot : H ≠ ⊥) (hHperf : ⁅H, H⁆ = H) :
    ∃ (L_H : ℕ) (wordOf : H → List Bool),
      0 < L_H ∧
      (∀ x : H, (wordOf x).length = L_H) ∧
      (∀ x : H, L.homSyntacticMonoid (FreeMonoid.ofList (wordOf x)) = x.1.val.val) := by
  classical
  have _ : Fintype H := Fintype.ofFinite H
  let K : ℕ := Fintype.card H
  have hH_nontriv : ∃ σ : H, σ ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hHbot
    rw [eq_bot_iff]
    intro g hg
    exact Subtype.ext_iff.mp (hall ⟨g, hg⟩)
  obtain ⟨σ, hσ_ne1⟩ := hH_nontriv
  have hK_ge2 : 2 ≤ K := by
    have h2 : ({(1 : H), σ} : Finset H).card = 2 := Finset.card_pair hσ_ne1.symm
    have hle : ({(1 : H), σ} : Finset H).card ≤ Fintype.card H := Finset.card_le_univ _
    omega
  have hK_pos : 1 ≤ K := by omega
  have hcomm_prod : ∀ x : H, ∃ l : List (H × H), l.length ≤ K ∧
      (l.map fun p => ⁅p.1, p.2⁆).prod = x := by
    intro x
    obtain ⟨l, hl, hp⟩ := exists_commutator_list_of_perfect hHperf x
    rw [Nat.card_eq_fintype_card] at hl
    exact ⟨l, hl, hp⟩
  let ι : H → L.SyntacticMonoid := fun x => x.1.val.val
  have hι_one : ι 1 = e := rfl
  have hι_mul : ∀ x y : H, ι (x * y) = ι x * ι y := fun _ _ => rfl
  have hι_inj : Function.Injective ι := fun _ _ h => Subtype.ext (Units.ext (LocalMonoid.ext h))
  have hι_left_e : ∀ x : H, e * ι x = ι x := fun x => x.1.val.left_eq
  have hι_right_e : ∀ x : H, ι x * e = ι x := fun x => x.1.val.right_eq
  have hι_pow : ∀ (x : H) (k : ℕ), 0 < k → (ι x) ^ k = ι (x ^ k) := by
    intro x k hk
    cases k with
    | zero => omega
    | succ k =>
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ih (Nat.succ_pos k), ← hι_mul, ← pow_succ]
  choose wOf hwOf_raw using fun x : H => homSyntacticMonoid_surjective L (ι x)
  have hwOf : ∀ x : H, L.homSyntacticMonoid (FreeMonoid.ofList (wOf x)) = ι x := hwOf_raw
  let commW (a b : H) : List Bool :=
    wOf a ++ wOf b ++ (List.replicate (K - 1) (wOf a)).flatten ++
      (List.replicate (K - 1) (wOf b)).flatten
  let idW (a b : H) : List Bool :=
    (List.replicate K (wOf a)).flatten ++ (List.replicate K (wOf b)).flatten
  have hlen_rep : ∀ (k : ℕ) (u : List Bool),
      (List.replicate k u).flatten.length = k * u.length := by
    intro k u
    rw [flatten_length_uniform u.length _ (fun b hb => by rw [List.eq_of_mem_replicate hb]),
      List.length_replicate]
  have hlen_commW : ∀ a b : H, (commW a b).length = (idW a b).length := by
    intro a b
    dsimp only [commW, idW]
    simp only [List.length_append, hlen_rep]
    have : 1 + (K - 1) = K := by omega
    nlinarith
  have hhom_rep : ∀ (k : ℕ) (x : H), 0 < k →
      L.homSyntacticMonoid (FreeMonoid.ofList (List.replicate k (wOf x)).flatten) = ι (x ^ k) := by
    intro k x hk
    rw [hom_flatten_map, List.map_replicate, List.prod_replicate, hwOf x, hι_pow x k hk]
  have hpowK : ∀ z : H, z ^ K = 1 := fun _ => pow_card_eq_one
  have hhom_commW : ∀ a b : H,
      L.homSyntacticMonoid (FreeMonoid.ofList (commW a b)) = ι ⁅a, b⁆ := by
    intro a b
    dsimp only [commW]
    simp only [FreeMonoid.ofList_append, map_mul, hwOf, hhom_rep (K - 1) _ (by omega)]
    rw [← hι_mul, ← hι_mul, ← hι_mul]
    congr 1
    have hinv_eq : ∀ z : H, z ^ (K - 1) = z⁻¹ := fun z => by
      have hc : z ^ K = 1 := hpowK z
      rw [← Nat.sub_add_cancel hK_pos, pow_succ] at hc
      exact eq_inv_of_mul_eq_one_left hc
    rw [hinv_eq a, hinv_eq b, commutatorElement_def]
  have hhom_idW : ∀ a b : H, L.homSyntacticMonoid (FreeMonoid.ofList (idW a b)) = e := by
    intro a b
    dsimp only [idW]
    rw [FreeMonoid.ofList_append, map_mul, hhom_rep K a (by omega), hhom_rep K b (by omega),
      hpowK a, hpowK b, hι_one]
    exact he
  let pairs : List (H × H) := (Finset.univ : Finset (H × H)).toList
  have hpairs_nodup : pairs.Nodup := Finset.nodup_toList _
  have hpairs_mem : ∀ p : H × H, p ∈ pairs := fun p => Finset.mem_toList.mpr (Finset.mem_univ p)
  have hpairs_ne : pairs ≠ [] := by
    intro h; have := hpairs_mem (1, 1); rw [h] at this; simp at this
  let oneCommW (p0 : H × H) : List Bool :=
    (pairs.map fun p => if p = p0 then commW p.1 p.2 else idW p.1 p.2).flatten
  let oneIdW : List Bool := (pairs.map fun p => idW p.1 p.2).flatten
  let L_comm : ℕ := oneIdW.length
  have hlen_oneCommW : ∀ p0 : H × H, (oneCommW p0).length = L_comm := by
    intro p0
    dsimp only [oneCommW, L_comm, oneIdW]
    rw [List.length_flatten, List.length_flatten]
    congr 1
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun p _ => ?_
    dsimp only [Function.comp_apply]
    split_ifs
    · exact hlen_commW p.1 p.2
    · rfl
  have hhom_oneIdW : L.homSyntacticMonoid (FreeMonoid.ofList oneIdW) = e := by
    dsimp only [oneIdW]
    rw [hom_flatten_map, List.map_map]
    have hprod_e : ∀ l : List (H × H), l ≠ [] →
        (l.map ((fun b => L.homSyntacticMonoid (FreeMonoid.ofList b)) ∘
          fun p => idW p.1 p.2)).prod = e := by
      intro l
      induction l with
      | nil => intro h; exact (h rfl).elim
      | cons p t ih =>
        intro _
        rw [List.map_cons, List.prod_cons, Function.comp_apply, hhom_idW p.1 p.2]
        cases t with
        | nil => simp
        | cons q t' => rw [ih (List.cons_ne_nil q t')]; exact he
    exact hprod_e pairs hpairs_ne
  have hhom_oneCommW : ∀ p0 : H × H,
      L.homSyntacticMonoid (FreeMonoid.ofList (oneCommW p0)) = ι ⁅p0.1, p0.2⁆ := by
    intro p0
    dsimp only [oneCommW]
    rw [hom_flatten_map, List.map_map]
    have hgen : ∀ (l : List (H × H)), l.Nodup →
        (l.map ((fun b => L.homSyntacticMonoid (FreeMonoid.ofList b)) ∘
          fun p => if p = p0 then commW p.1 p.2 else idW p.1 p.2)).prod =
          if p0 ∈ l then ι ⁅p0.1, p0.2⁆ else if l = [] then 1 else e := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons p t ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.prod_cons, Function.comp_apply, ih hnd.2]
        by_cases hp : p = p0
        · subst hp
          have hmem : p ∈ p :: t := List.mem_cons_self ..
          simp only [↓reduceIte, hhom_commW, hmem, hnd.1]
          cases t with
          | nil => simp
          | cons q t' => simp only [List.cons_ne_nil, ↓reduceIte]; exact hι_right_e _
        · have hne_sym : p0 ≠ p := Ne.symm hp
          simp only [hp, hne_sym, ↓reduceIte, hhom_idW, List.mem_cons, false_or, List.cons_ne_nil]
          by_cases hmemt : p0 ∈ t
          · simp only [hmemt, ↓reduceIte]; exact hι_left_e _
          · simp only [hmemt, ↓reduceIte]
            cases t with
            | nil => simp
            | cons q t' => simp only [List.cons_ne_nil, ↓reduceIte]; exact he
    have := hgen pairs hpairs_nodup
    simpa [hpairs_mem p0] using this
  choose commList hcommList_len hcommList_prod using hcomm_prod
  let wordOf (x : H) : List Bool :=
    ((commList x).map oneCommW).flatten ++ (List.replicate (K - (commList x).length) oneIdW).flatten
  let L_H : ℕ := K * L_comm
  have hlen_wordOf : ∀ x : H, (wordOf x).length = L_H := by
    intro x
    dsimp only [wordOf, L_H]
    rw [List.length_append,
      flatten_length_uniform L_comm _ (fun b hb => by
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hb; exact hlen_oneCommW p),
      List.length_map, hlen_rep]
    have hl := hcommList_len x
    have : (commList x).length + (K - (commList x).length) = K := by omega
    nlinarith
  have hhom_wordOf : ∀ x : H, L.homSyntacticMonoid (FreeMonoid.ofList (wordOf x)) = ι x := by
    intro x
    dsimp only [wordOf]
    rw [FreeMonoid.ofList_append, map_mul, hom_flatten_map, hom_flatten_map, List.map_map,
      List.map_replicate, List.prod_replicate, hhom_oneIdW]
    have hprod_comm : (List.map (fun p => L.homSyntacticMonoid (FreeMonoid.ofList (oneCommW p)))
        (commList x)).prod =
        if commList x = [] then 1 else ι ((commList x).map fun p => ⁅p.1, p.2⁆).prod := by
      generalize commList x = l
      induction l with
      | nil => simp
      | cons p t ih =>
        rw [List.map_cons, List.prod_cons, ih, hhom_oneCommW p, List.map_cons, List.prod_cons]
        simp only [List.cons_ne_nil, ↓reduceIte]
        split_ifs with ht
        · subst ht; simp
        · rw [hι_mul]
    change (List.map (fun p => L.homSyntacticMonoid (FreeMonoid.ofList (oneCommW p)))
      (commList x)).prod * e ^ (K - (commList x).length) = ι x
    rw [hprod_comm, hcommList_prod x]
    have he_pow : ∀ k : ℕ, 0 < k → e ^ k = e := by
      intro k hk
      cases k with
      | zero => omega
      | succ k =>
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, ih (Nat.succ_pos k), he]
    by_cases hl0 : commList x = []
    · have hx1 : x = 1 := by
        have := hcommList_prod x; rw [hl0] at this; exact this.symm
      rw [hl0, hx1]
      simp only [↓reduceIte, one_mul, List.length_nil, Nat.sub_zero, he_pow K (by omega), hι_one]
    · simp only [hl0, ↓reduceIte]
      by_cases hrem : K - (commList x).length = 0
      · rw [hrem, pow_zero, mul_one]
      · rw [he_pow _ (Nat.pos_of_ne_zero hrem), hι_right_e]
  have hLH_pos : 0 < L_H := by
    by_contra h0
    have hL0 : L_H = 0 := by omega
    have hwσ : wordOf σ = [] := List.eq_nil_of_length_eq_zero (by rw [hlen_wordOf σ, hL0])
    have hw1 : wordOf 1 = [] := List.eq_nil_of_length_eq_zero (by rw [hlen_wordOf 1, hL0])
    have heq : ι σ = ι 1 := by rw [← hhom_wordOf σ, ← hhom_wordOf 1, hwσ, hw1]
    exact hσ_ne1 (hι_inj heq)
  exact ⟨L_H, wordOf, hLH_pos, hlen_wordOf, hhom_wordOf⟩

/-- If a regular language `L ∈ TC⁰` has a non-solvable maximal subgroup in its syntactic monoid,
then `NC¹ ⊆ TC⁰`. -/
theorem NC_one_subset_TC0_of_not_everySubgroupSolvable {L : Language Bool}
    (hreg : L.IsRegular) (htc0 : L ∈ TC0)
    (hns : ¬ EverySubgroupSolvable L.SyntacticMonoid) :
    NC 1 ⊆ TC0 := by
  classical
  have _ : Finite L.SyntacticMonoid := (Language.IsRegular.iff_finite_syntacticMonoid L).mp hreg
  rw [everySubgroupSolvable_iff] at hns
  push Not at hns
  obtain ⟨e, he, hGns⟩ := hns
  have _ : Finite (Units (LocalMonoid e he)) := inferInstance
  obtain ⟨H, hHbot, hHperf⟩ := exists_perfect_subgroup_of_not_solvable hGns
  have _ : Fintype H := Fintype.ofFinite H
  let K : ℕ := Fintype.card H
  have hH_nontriv : ∃ σ : H, σ ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hHbot
    rw [eq_bot_iff]
    intro g hg
    exact Subtype.ext_iff.mp (hall ⟨g, hg⟩)
  obtain ⟨σ, hσ_ne1⟩ := hH_nontriv
  have hK_pos : 1 ≤ K := Fintype.card_pos
  have hcomm_prod : ∀ x : H, ∃ l : List (H × H), l.length ≤ K ∧
      (l.map fun p => ⁅p.1, p.2⁆).prod = x := by
    intro x
    obtain ⟨l, hl, hp⟩ := exists_commutator_list_of_perfect hHperf x
    rw [Nat.card_eq_fintype_card] at hl
    exact ⟨l, hl, hp⟩
  obtain ⟨L_H, wordOf, hLH_pos, hlen_wordOf, hhom_wordOf⟩ :=
    exists_uniform_word_encoding he H hHbot hHperf
  let ι : H → L.SyntacticMonoid := fun x => x.1.val.val
  have hι_one : ι 1 = e := rfl
  have hι_mul : ∀ x y : H, ι (x * y) = ι x * ι y := fun _ _ => rfl
  have hι_inj : Function.Injective ι := fun _ _ h => Subtype.ext (Units.ext (LocalMonoid.ext h))
  have hι_left_e : ∀ x : H, e * ι x = ι x := fun x => x.1.val.left_eq
  have hnot_mc : ¬ L.MyhillCongruence.eq (wordOf σ) (wordOf 1) := by
    intro hmc
    have hhom := Language.homSyntacticMonoid_iff_myhillCongruence.mpr hmc
    rw [hhom_wordOf σ, hhom_wordOf 1] at hhom
    exact hσ_ne1 (hι_inj hhom)
  change ¬ ∀ p s : List Bool, p ++ wordOf σ ++ s ∈ L ↔ p ++ wordOf 1 ++ s ∈ L at hnot_mc
  push Not at hnot_mc
  obtain ⟨p, s, hdiff⟩ := hnot_mc
  intro L' hL'
  obtain ⟨c, hc⟩ := mem_NC_one_iff_formulaDepth_le.mp hL'
  have hprog_exists : ∀ n : ℕ, 0 < n →
      ∃ P : MonoidProgram (Fin n) Bool H,
        P.toList.length ≤ (4 * K) ^ (c * (Nat.log 2 n + 1)) ∧ P.Computes σ (L'.slice n) := by
    intro n hn
    have _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
    obtain ⟨F, hFc, hFd⟩ := exists_computes_depthWith_eq_formulaDepth (L'.slice n)
    obtain ⟨P, hPlen, hPcomp⟩ :=
      exists_monoidProgram_computes_of_bounded_commutators hK_pos hcomm_prod F σ
    refine ⟨P, hPlen.trans (Nat.pow_le_pow_right (by omega) (hFd ▸ hc n)), fun x => ?_⟩
    rw [hPcomp x, hFc x]
  let progOf (n : ℕ) : MonoidProgram (Fin n) Bool H :=
    if hn : 0 < n then (hprog_exists n hn).choose else 1
  have hprog_len : ∀ n : ℕ, (progOf n).toList.length ≤ (4 * K) ^ (c * (Nat.log 2 n + 1)) := by
    intro n
    dsimp only [progOf]
    split_ifs with hn
    · exact (hprog_exists n hn).choose_spec.1
    · simp
  have hprog_comp : ∀ (n : ℕ) (hn : 0 < n), (progOf n).Computes σ (L'.slice n) := by
    intro n hn
    simp only [progOf, hn, ↓reduceDIte]
    exact (hprog_exists n hn).choose_spec.2
  let mLen (n : ℕ) : ℕ := p.length + L_H + (progOf n).toList.length * L_H + s.length
  have hmLen_poly : PolynomiallyBounded mLen := by
    let b := Nat.clog 2 (4 * K)
    have h4K_le : 4 * K ≤ 2 ^ b := Nat.le_pow_clog (by decide) (4 * K)
    have hpow_poly : PolynomiallyBounded fun n => 2 ^ ((b * c) * (Nat.log 2 n + 1)) :=
      polynomiallyBounded_two_pow_mul_log (b * c)
    have hprog_poly : PolynomiallyBounded fun n => (progOf n).toList.length := by
      refine hpow_poly.mono_of_le fun n => ?_
      calc (progOf n).toList.length
          ≤ (4 * K) ^ (c * (Nat.log 2 n + 1)) := hprog_len n
        _ ≤ (2 ^ b) ^ (c * (Nat.log 2 n + 1)) := Nat.pow_le_pow_left h4K_le _
        _ = 2 ^ ((b * c) * (Nat.log 2 n + 1)) := by rw [← pow_mul, mul_assoc]
    change PolynomiallyBounded fun n => p.length + L_H + (progOf n).toList.length * L_H + s.length
    exact (((PolynomiallyBounded.const (p.length + L_H)).add
      (hprog_poly.mul (PolynomiallyBounded.const L_H))).add (PolynomiallyBounded.const s.length))
  let litOf (n : ℕ) (j : Fin (mLen n)) : ProjLit n :=
    if h1 : j.val < p.length then
      .const (p[j.val]'h1)
    else if h2 : j.val < p.length + L_H then
      let w0 := if n = 0 then (if L'.slice 0 Fin.elim0 then wordOf σ else wordOf 1) else wordOf 1
      .const (w0[j.val - p.length]'(by
        dsimp only [w0]; split_ifs <;> rw [hlen_wordOf] <;> omega))
    else if h3 : j.val < p.length + L_H + (progOf n).toList.length * L_H then
      let off := j.val - (p.length + L_H)
      let k : ℕ := off / L_H
      have hk : k < (progOf n).toList.length := Nat.div_lt_of_lt_mul (by
        have : off < (progOf n).toList.length * L_H := by omega
        linarith)
      let t := off % L_H
      let I := (progOf n).toList[k]'hk
      let bt := (wordOf (I.select true))[t]'(by rw [hlen_wordOf]; exact Nat.mod_lt _ hLH_pos)
      let bf := (wordOf (I.select false))[t]'(by rw [hlen_wordOf]; exact Nat.mod_lt _ hLH_pos)
      if bt = bf then .const bt else if bt then .pos I.var else .neg I.var
    else
      .const (s[j.val - (p.length + L_H + (progOf n).toList.length * L_H)]'(by
        have := j.isLt; dsimp only [mLen] at this; omega))
  let L_tgt : Language Bool :=
    Language.ofSlices fun n x => L.slice (mLen n) (fun j => (litOf n j).eval x)
  have hLtgt_TC0 : L_tgt ∈ TC0 := by
    refine constDepth_of_projection Unbounded.toExt htc0 hmLen_poly litOf fun n x => ?_
    rw [Language.slice_ofSlices]
  have hword_eval : ∀ (n : ℕ) (x : BitString n),
      List.ofFn (fun j : Fin (mLen n) => (litOf n j).eval x) =
        if n = 0 then
          p ++ (if L'.slice 0 Fin.elim0 then wordOf σ else wordOf 1) ++ [] ++ s
        else
          p ++ wordOf 1 ++ ((progOf n).toList.map fun I => wordOf (I.eval x)).flatten ++ s := by
    intro n x
    let w0 := if n = 0 then (if L'.slice 0 Fin.elim0 then wordOf σ else wordOf 1) else wordOf 1
    have hw0_len : w0.length = L_H := by
      dsimp only [w0]; split_ifs <;> exact hlen_wordOf _
    let blocks : List (List Bool) := (progOf n).toList.map fun I => wordOf (I.eval x)
    have hbs : ∀ b ∈ blocks, b.length = L_H := by
      intro b hb
      obtain ⟨I, _, rfl⟩ := List.mem_map.mp hb
      exact hlen_wordOf _
    have hbl_len : blocks.flatten.length = (progOf n).toList.length * L_H := by
      rw [flatten_length_uniform L_H blocks hbs]; simp [blocks]
    have hpw0_len : (p ++ w0).length = p.length + L_H := by rw [List.length_append, hw0_len]
    have hpre_len : (p ++ w0 ++ blocks.flatten).length =
        p.length + L_H + (progOf n).toList.length * L_H := by
      rw [List.length_append, hpw0_len, hbl_len]
    have hrhs_eq : (if n = 0 then
          p ++ (if L'.slice 0 Fin.elim0 then wordOf σ else wordOf 1) ++ [] ++ s
        else
          p ++ wordOf 1 ++ ((progOf n).toList.map fun I => wordOf (I.eval x)).flatten ++ s) =
        p ++ w0 ++ blocks.flatten ++ s := by
      by_cases hn0 : n = 0
      · subst hn0
        have h0 : (progOf 0).toList = [] := by simp [progOf]
        simp only [↓reduceIte, w0, blocks, h0, List.map_nil, List.flatten_nil]
      · simp only [hn0, ↓reduceIte, w0, blocks]
    rw [hrhs_eq]
    change _ = p ++ w0 ++ blocks.flatten ++ s
    refine List.ext_getElem (by rw [List.length_ofFn, List.length_append, hpre_len])
      fun j hj1 hj2 => ?_
    rw [List.getElem_ofFn]
    have hj : j < mLen n := by simpa using hj1
    by_cases h1 : j < p.length
    · simp only [litOf, h1, ↓reduceDIte, ProjLit.eval_const]
      rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
        List.getElem_append_left h1]
    · by_cases h2 : j < p.length + L_H
      · simp only [litOf, h1, h2, ↓reduceDIte, ProjLit.eval_const]
        rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_append_right (by omega)]
      · by_cases h3 : j < p.length + L_H + (progOf n).toList.length * L_H
        · simp only [litOf, h1, h2, h3, ↓reduceDIte]
          let off := j - (p.length + L_H)
          have hoff_lt : off < (progOf n).toList.length * L_H := by omega
          have hk : off / L_H < (progOf n).toList.length := Nat.div_lt_of_lt_mul (by linarith)
          have ht : off % L_H < L_H := Nat.mod_lt _ hLH_pos
          let I := (progOf n).toList[off / L_H]'hk
          have hrhs : (p ++ w0 ++ blocks.flatten ++ s)[j] =
              (wordOf (I.eval x))[off % L_H]'(by rw [hlen_wordOf]; exact ht) := by
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            have hfl :=
              flatten_getElem_uniform hLH_pos blocks hbs off (by rw [hbl_len]; exact hoff_lt)
            have hbeq : blocks.flatten[j - (p ++ w0).length]'(by omega) =
                blocks.flatten[off]'(by rw [hbl_len]; exact hoff_lt) := by
              congr 1; dsimp only [off]; rw [hpw0_len]
            rw [hbeq, hfl]
            simp [blocks, I]
          rw [hrhs]
          have hIeval : I.eval x = I.select (x I.var) := rfl
          have hI_eq : I = (progOf n).toList[(j - (p.length + L_H)) / L_H]'(by
              have : j - (p.length + L_H) < (progOf n).toList.length * L_H := by omega
              exact Nat.div_lt_of_lt_mul (by linarith)) := rfl
          cases hbt : (wordOf (I.select true))[off % L_H]'(by rw [hlen_wordOf]; exact ht) <;>
            cases hbf : (wordOf (I.select false))[off % L_H]'(by rw [hlen_wordOf]; exact ht) <;>
            cases hx : x I.var <;>
            simp [ProjLit.eval_const, ProjLit.eval_pos, ProjLit.eval_neg,
              hIeval, ← hI_eq, hx, hbt, hbf]
        · simp only [litOf, h1, h2, h3, ↓reduceDIte, ProjLit.eval_const]
          rw [List.getElem_append_right (by omega)]
          congr 1; rw [hpre_len]
  have hhom_word : ∀ (n : ℕ) (x : BitString n),
      L.homSyntacticMonoid (FreeMonoid.ofList
        (List.ofFn fun j : Fin (mLen n) => (litOf n j).eval x)) =
      L.homSyntacticMonoid (FreeMonoid.ofList
        (p ++ (if L'.slice n x then wordOf σ else wordOf 1) ++ s)) := by
    intro n x
    rw [hword_eval n x]
    by_cases hn0 : n = 0
    · subst hn0
      have hx0 : x = Fin.elim0 := Subsingleton.elim x Fin.elim0
      subst hx0
      simp
    · simp only [hn0, ↓reduceIte]
      have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
      have hcomp := hprog_comp n hnpos x
      have hbl_hom :
          L.homSyntacticMonoid (FreeMonoid.ofList
            ((progOf n).toList.map fun I => wordOf (I.eval x)).flatten) =
          if (progOf n).toList = [] then 1 else ι ((progOf n).eval x) := by
        rw [hom_flatten_map, List.map_map, MonoidProgram.eval_eq_prod]
        generalize (progOf n).toList = ls
        induction ls with
        | nil => simp
        | cons I t iht =>
          rw [List.map_cons, List.prod_cons, iht, List.map_cons, List.prod_cons]
          change L.homSyntacticMonoid (FreeMonoid.ofList (wordOf (I.eval x))) * _ = _
          rw [hhom_wordOf]
          simp only [List.cons_ne_nil, ↓reduceIte]
          split_ifs with ht
          · subst ht; simp [ι]
          · change ι (I.eval x) * ι _ = _; rw [hι_mul]
      have hmid : e * (if (progOf n).toList = [] then 1 else ι ((progOf n).eval x)) =
          L.homSyntacticMonoid (FreeMonoid.ofList
            (if L'.slice n x then wordOf σ else wordOf 1)) := by
        by_cases hl0 : (progOf n).toList = []
        · simp only [hl0, ↓reduceIte, mul_one]
          have heval1 : (progOf n).eval x = 1 := by
            rw [MonoidProgram.eval_eq_prod, hl0]; simp
          cases hls : L'.slice n x with
          | true =>
            rw [heval1, hls] at hcomp
            simp only [↓reduceIte] at hcomp
            exact (hσ_ne1 hcomp.symm).elim
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hhom_wordOf 1]; rfl
        · simp only [hl0, ↓reduceIte]
          cases hls : L'.slice n x with
          | true =>
            simp only [↓reduceIte]
            rw [hhom_wordOf σ, hcomp]
            simp only [hls, ↓reduceIte]
            exact hι_left_e σ
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hhom_wordOf 1, hcomp]
            simp only [hls, Bool.false_eq_true, ↓reduceIte]
            exact hι_left_e 1
      simp only [FreeMonoid.ofList_append, map_mul, hhom_wordOf 1]
      change L.homSyntacticMonoid (FreeMonoid.ofList p) * e * _ * _ = _
      rw [hbl_hom, mul_assoc (L.homSyntacticMonoid (FreeMonoid.ofList p)), hmid]
  by_cases hacc : p ++ wordOf σ ++ s ∈ L
  · have hrej : p ++ wordOf 1 ++ s ∉ L := by
      rcases hdiff with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact (h1 hacc).elim
    have heq : L' = L_tgt := by
      ext w
      have hw : w = List.ofFn (w[·]) := by
        refine List.ext_getElem (by simp) fun i _ _ => by simp
      have h1 : w ∈ L_tgt ↔
          L.slice (mLen w.length) (fun j => (litOf w.length j).eval (w[·])) = true := by
        simp [L_tgt, Language.mem_ofSlices]
      rw [h1, Language.slice_eq_true_iff]
      have hmc :=
        (Language.homSyntacticMonoid_iff_myhillCongruence.mp (hhom_word w.length (w[·]))) [] []
      simp only [List.nil_append, List.append_nil] at hmc
      rw [hmc]
      have hsl : L'.slice w.length (w[·]) = true ↔ w ∈ L' := by
        rw [Language.slice_eq_true_iff, ← hw]
      cases hval : L'.slice w.length (w[·]) with
      | true =>
        simp only [↓reduceIte, hacc, iff_true]
        exact hsl.mp hval
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hrej, iff_false]
        intro hw'; exact Bool.false_ne_true (hval.symm.trans (hsl.mpr hw'))
    rwa [heq]
  · have hrej : p ++ wordOf 1 ++ s ∈ L := by
      rcases hdiff with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact (hacc h1).elim
      · exact h2
    have heq : L' = L_tgtᶜ := by
      ext w
      have hw : w = List.ofFn (w[·]) := by
        refine List.ext_getElem (by simp) fun i _ _ => by simp
      have h1 : w ∈ L_tgtᶜ ↔
          ¬ (L.slice (mLen w.length) (fun j => (litOf w.length j).eval (w[·])) = true) := by
        change w ∉ L_tgt ↔ _
        simp [L_tgt, Language.mem_ofSlices]
      rw [h1, Language.slice_eq_true_iff]
      have hmc :=
        (Language.homSyntacticMonoid_iff_myhillCongruence.mp (hhom_word w.length (w[·]))) [] []
      simp only [List.nil_append, List.append_nil] at hmc
      rw [hmc]
      have hsl : L'.slice w.length (w[·]) = true ↔ w ∈ L' := by
        rw [Language.slice_eq_true_iff, ← hw]
      cases hval : L'.slice w.length (w[·]) with
      | true =>
        simp only [↓reduceIte, hacc, not_false_eq_true, iff_true]
        exact hsl.mp hval
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hrej, not_true_eq_false, iff_false]
        intro hw'; exact Bool.false_ne_true (hval.symm.trans (hsl.mpr hw'))
    rw [heq]
    exact ConstDepth.compl Unbounded.toExt hLtgt_TC0

/-- Under `TC⁰ ⊊ NC¹`, every regular language over `Bool` in `TC⁰` has solvable maximal subgroups
in its syntactic monoid. -/
theorem regular_inter_TC0_subset_everySubgroupSolvable_of_TC0_ssubset_NC1
    (hsep : TC0 ⊂ NC 1) {L : Language Bool} (hreg : L.IsRegular) (htc0 : L ∈ TC0) :
    EverySubgroupSolvable L.SyntacticMonoid := by
  by_contra hns
  have hsub := NC_one_subset_TC0_of_not_everySubgroupSolvable hreg htc0 hns
  exact hsep.2 hsub

/-- Bridge for **Corollary 4 (`main.tex:670-673`)**: assuming `TC⁰ ⊊ NC¹`, every regular language
over `Bool` in `TC⁰` is definable in modular-counting Past-LTL (`ModPastDefinable`). -/
theorem regular_inter_TC0_subset_modPastDefinable_of_TC0_ssubset_NC1
    (hsep : TC0 ⊂ NC 1) {L : Language Bool} (hreg : L.IsRegular) (htc0 : L ∈ TC0) :
    ModPastDefinable L := by
  have _ : Finite L.SyntacticMonoid := (Language.IsRegular.iff_finite_syntacticMonoid L).mp hreg
  have hsolv := regular_inter_TC0_subset_everySubgroupSolvable_of_TC0_ssubset_NC1 hsep hreg htc0
  let F : Set L.SyntacticMonoid :=
    { m | ∃ w ∈ L, L.homSyntacticMonoid (FreeMonoid.ofList w) = m }
  have hpre : (L.homSyntacticMonoid ∘ FreeMonoid.ofList) ⁻¹' F = L := by
    ext w
    change (∃ w0 ∈ L, L.homSyntacticMonoid (FreeMonoid.ofList w0) =
      L.homSyntacticMonoid (FreeMonoid.ofList w)) ↔ w ∈ L
    constructor
    · rintro ⟨w0, hw0, heq⟩
      have hmc := (Language.homSyntacticMonoid_iff_myhillCongruence.mp heq) [] []
      simp only [List.nil_append, List.append_nil] at hmc
      exact hmc.mp hw0
    · intro hw; exact ⟨w, hw, rfl⟩
  rw [← hpre]
  exact solvable_monoid_modPastDefinable hsolv L.homSyntacticMonoid F

end Papers.arxiv_2509_24024
