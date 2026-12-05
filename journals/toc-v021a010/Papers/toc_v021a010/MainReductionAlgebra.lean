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

public import Papers.toc_v021a010.GrassmannCounting
public import Papers.toc_v021a010.OuterPCP

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Computability.PolyTime.CSP.Vars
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
# Section 4.2.1: Legitimate Tuples, Side-Condition Subspaces, and Extension Lemmas

This module formalizes the constant-factor disjoint blow-up `disjointCSP`, legitimate `k`-tuples
`IsLegitimate` and their density bound (`card_nonLegitimate_le`), canonical local side-condition
subspaces (`stdSideSpace`, `BlockVertex`, `embedU`, `sideSpaceU`), the unified Private-Variable
Lemma (`privateVar_decomp`), **Lemma 4.3** (`lemma_4_3_dim_sum`), and **Lemma 4.4**
(`lemma_4_4_unique_extension`) of Khot–Minzer–Safra (`toc-v021a010`).

## Main definitions

* `Papers.«toc-v021a010».disjointCSP`: `N` disjoint copies of a `CSP Bool ℕ`.
* `Papers.«toc-v021a010».IsLegitimate`: legitimate `k`-tuples `𝒰` (§4.2).
* `Papers.«toc-v021a010».stdSideVec`, `Papers.«toc-v021a010».stdSideSpace`,
  `Papers.«toc-v021a010».BlockVertex`: canonical local block space `L ⊕ H_U`.
* `Papers.«toc-v021a010».embedU`, `Papers.«toc-v021a010».sideSpaceU`,
  `Papers.«toc-v021a010».coordSpaceU`: ambient embedding into `ThreeLinVar F → ZMod 2`.
* `Papers.«toc-v021a010».RespectsEqTuple`: side-condition respect predicate.

## Main results

* `Papers.«toc-v021a010».card_nonLegitimate_le`: at most `225 * k^2 * |F|^(k - 1)` non-legitimate
  `k`-tuples (§4.2).
* `Papers.«toc-v021a010».privateVar_decomp`: unified Private-Variable Lemma.
* `Papers.«toc-v021a010».lemma_4_3_dim_sum`: **Lemma 4.3**.
* `Papers.«toc-v021a010».existsUnique_extension_side` and
  `Papers.«toc-v021a010».lemma_4_4_unique_extension`: **Lemma 4.4**.
-/

public section

namespace Papers.toc_v021a010

open Finset Cslib.Logic.PL Cslib.Complexity Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM
open scoped BigOperators

/-! ### Constant-factor disjoint blow-up of regular 3-Lin instances -/

/-- Disjoint union of `N` isomorphic copies of a `CSP Bool ℕ` (renaming variable `v` in copy `c`
to `Nat.pair c v`). -/
def disjointCSP (N : ℕ) (F : CSP Bool ℕ) : CSP Bool ℕ :=
  (List.range N).flatMap fun c => F.relabel (Nat.pair c)

theorem length_disjointCSP (N : ℕ) (F : CSP Bool ℕ) :
    (disjointCSP N F).length = N * F.length := by
  simp [disjointCSP, List.length_flatMap, CSP.relabel, List.map_const']

theorem computableInPolyTime_disjointCSP (N : ℕ) :
    ComputableInPolyTime (disjointCSP N) (encCSP encBool encNat) (encCSP encBool encNat) := by
  unfold disjointCSP
  refine ComputableInPolyTime.flatMapConst (List.range N) fun c _ => ?_
  have hvar : ComputableInPolyTime (fun v : ℕ => Nat.pair c v) encNat encNat :=
    ComputableInPolyTime.binary_pair.comp
      ((ComputableInPolyTime.const c).prod ComputableInPolyTime.id')
  unfold CSP.relabel Constraint.relabel
  have hcon : ComputableInPolyTime
      (fun e : Constraint Bool ℕ => (⟨e.rel, e.scope.map (Nat.pair c)⟩ : Constraint Bool ℕ))
      (encConstraint encBool encNat) (encConstraint encBool encNat) := by
    have hmap := ComputableInPolyTime.map hvar
    fun_prop
  exact ComputableInPolyTime.map hcon

theorem isRegularThreeLin_disjointCSP {d N : ℕ} (hN : 1 ≤ N) {F : CSP Bool ℕ}
    (hne : F ≠ []) (hreg : IsRegularThreeLin d F) :
    disjointCSP N F ≠ [] ∧ IsRegularThreeLin d (disjointCSP N F) := by
  have hlen : (disjointCSP N F).length = N * F.length := length_disjointCSP N F
  have hne' : disjointCSP N F ≠ [] := by
    intro h; rw [h, List.length_nil] at hlen
    have := List.length_pos_of_ne_nil hne; nlinarith
  refine ⟨hne', ?_, ?_, ?_⟩
  · intro e he
    simp only [disjointCSP, List.mem_flatMap, List.mem_range, CSP.relabel, List.mem_map] at he
    obtain ⟨c, _, e₀, he₀, rfl⟩ := he
    obtain ⟨hl, hnod⟩ := hreg.1 e₀ he₀
    exact ⟨by simp [Constraint.relabel, hl], hnod.map fun _ _ h => (Nat.pair_eq_pair.1 h).2⟩
  · intro x hx
    have hvars : (disjointCSP N F).vars =
        (List.range N).flatMap fun c => F.vars.map (Nat.pair c) := by
      unfold disjointCSP CSP.vars
      rw [List.flatMap_assoc]
      refine List.flatMap_congr fun c _ => ?_
      change (F.relabel (Nat.pair c)).vars = _
      exact CSP.vars_relabel _ _
    rw [hvars] at hx ⊢
    simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hx
    obtain ⟨c, hc, v, hv, rfl⟩ := hx
    have hcount_flat : ∀ (l : List ℕ) (f : ℕ → List ℕ) (a : ℕ),
        (l.flatMap f).count a = (l.map fun i => (f i).count a).sum := by
      intro l f a; induction l with
      | nil => simp
      | cons b t ih => simp [List.flatMap_cons, List.count_append, ih]
    rw [hcount_flat]
    have hsum : ((List.range N).map fun c' => (F.vars.map (Nat.pair c')).count (Nat.pair c v)).sum =
        (F.vars.map (Nat.pair c)).count (Nat.pair c v) := by
      have hterm (c' : ℕ) : (F.vars.map (Nat.pair c')).count (Nat.pair c v) =
          if c' = c then F.vars.count v else 0 := by
        by_cases h : c' = c
        · subst h; rw [ite_eq_left rfl,
          List.count_map_of_injective _ _ fun _ _ h => (Nat.pair_eq_pair.1 h).2]
        · rw [ite_eq_right h, List.count_eq_zero]; intro hm
          obtain ⟨_, _, heq⟩ := List.mem_map.1 hm
          exact h (Nat.pair_eq_pair.1 heq).1
      simp_rw [hterm]
      rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
        Finset.sum_ite_eq' (Finset.range N) c, ite_eq_left (Finset.mem_range.2 hc)]
      simp
    rw [hsum, List.count_map_of_injective _ _ fun _ _ h => (Nat.pair_eq_pair.1 h).2]
    exact hreg.2.1 v hv
  · intro i j hij
    have hget (k : ℕ) (hk : k < (disjointCSP N F).length) :
        (disjointCSP N F)[k]'hk =
          (F[k % F.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne))).relabel
            (Nat.pair (k / F.length)) := by
      have hk' : k < N * F.length := hlen ▸ hk
      have hlen_m (m : ℕ) :
          ((List.range m).flatMap fun c => F.relabel (Nat.pair c)).length = m * F.length := by
        simp [List.length_flatMap, CSP.relabel, List.map_const']
      have hgen (m : ℕ) (a : ℕ) (ha : a < m * F.length) :
          ((List.range m).flatMap fun c => F.relabel (Nat.pair c))[a]'(by rw [hlen_m]; exact ha) =
          (F[a % F.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne))).relabel
            (Nat.pair (a / F.length)) := by
        induction m generalizing a with
        | zero => simp at ha
        | succ m ih =>
          have hlist : ((List.range (m + 1)).flatMap fun c => F.relabel (Nat.pair c)) =
              ((List.range m).flatMap fun c => F.relabel (Nat.pair c)) ++
                F.relabel (Nat.pair m) := by
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
          rw [List.getElem_of_eq hlist]
          by_cases ham : a < m * F.length
          · rw [List.getElem_append_left (by rw [hlen_m]; exact ham)]
            exact ih a ham
          · rw [List.getElem_append_right (by rw [hlen_m]; omega)]
            have hFpos : 0 < F.length := List.length_pos_of_ne_nil hne
            have hq : a / F.length = m := by
              have h1 : m * F.length ≤ a := by omega
              have h2 : a < (m + 1) * F.length := by linarith
              exact Nat.div_eq_of_lt_le h1 h2
            have hr : a % F.length = a - m * F.length := by
              have := Nat.div_add_mod a F.length
              rw [hq, Nat.mul_comm] at this; omega
            have hsub : a - ((List.range m).flatMap fun c => F.relabel (Nat.pair c)).length =
                a % F.length := by rw [hlen_m, hr]
            simp only [CSP.relabel, List.getElem_map, hq]
            congr 1; congr 1
      exact hgen N k hk'
    change ((disjointCSP N F)[i.1].scope.toFinset ∩ (disjointCSP N F)[j.1].scope.toFinset).card ≤ 1
    rw [hget i.1 i.2, hget j.1 j.2]
    by_cases hc : i.1 / F.length = j.1 / F.length
    · rw [hc]
      have hne_mod : (⟨i.1 % F.length,
        Nat.mod_lt _ (List.length_pos_of_ne_nil hne)⟩ : Fin F.length) ≠
          ⟨j.1 % F.length, Nat.mod_lt _ (List.length_pos_of_ne_nil hne)⟩ := by
        intro h; apply hij; apply Fin.ext
        have hm : i.1 % F.length = j.1 % F.length := congrArg Fin.val h
        have hi := Nat.div_add_mod i.1 F.length
        rw [hc] at hi
        have hj := Nat.div_add_mod j.1 F.length
        omega
      have himg : ((F[i.1 % F.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne))).relabel
            (Nat.pair (j.1 / F.length))).scope.toFinset ∩
          ((F[j.1 % F.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne))).relabel
            (Nat.pair (j.1 / F.length))).scope.toFinset =
          ((F[i.1 % F.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne))).scope.toFinset ∩
            (F[j.1 % F.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne))).scope.toFinset).image
            (Nat.pair (j.1 / F.length)) := by
        ext x
        simp only [Constraint.relabel, Finset.mem_inter, Finset.mem_image, List.mem_toFinset,
          List.mem_map]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
          exact ⟨a, ⟨ha, (Nat.pair_eq_pair.1 hba).2 ▸ hb⟩, rfl⟩
        · rintro ⟨a, ⟨ha, hb⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, ⟨a, hb, rfl⟩⟩
      rw [himg, Finset.card_image_of_injective _ fun _ _ h => (Nat.pair_eq_pair.1 h).2]
      exact hreg.2.2 _ _ hne_mod
    · have hemp : ((F[i.1 % F.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne))).relabel
            (Nat.pair (i.1 / F.length))).scope.toFinset ∩
          ((F[j.1 % F.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne))).relabel
            (Nat.pair (j.1 / F.length))).scope.toFinset = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
        simp only [Constraint.relabel, Finset.mem_inter, List.mem_toFinset, List.mem_map] at hx
        obtain ⟨⟨_, _, rfl⟩, ⟨_, _, heq⟩⟩ := hx
        exact hc (Nat.pair_eq_pair.1 heq).1.symm
      rw [hemp]; simp

theorem unsatVal_disjointCSP {N : ℕ} (hN : 1 ≤ N) (F : CSP Bool ℕ) :
    (disjointCSP N F).unsatVal CSP.paritySem = F.unsatVal CSP.paritySem := by
  by_cases hnil : F = []
  · subst hnil
    have hdisj_nil : disjointCSP N [] = [] := by simp [disjointCSP, CSP.relabel]
    rw [hdisj_nil, CSP.unsatVal_nil]
  have hcount_flat : ∀ (l : List ℕ) (f : ℕ → CSP Bool ℕ) (p : Constraint Bool ℕ → Bool),
      (l.flatMap f).countP p = (l.map fun i => (f i).countP p).sum := by
    intro l f p; induction l with
    | nil => simp
    | cons b t ih => simp [List.flatMap_cons, List.countP_append, ih]
  have hFpos : (0 : ℝ) < F.length := Nat.cast_pos.2 (List.length_pos_of_ne_nil hnil)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := CSP.exists_countUnsat_div_eq_unsatVal CSP.paritySem F
    let τ : ℕ → Bool := fun x => σ (Nat.unpair x).2
    have hle := CSP.unsatVal_le CSP.paritySem (disjointCSP N F) τ
    have hcnt : (disjointCSP N F).countP (fun c => !Constraint.eval CSP.paritySem τ c) =
        N * F.countP (fun c => !Constraint.eval CSP.paritySem σ c) := by
      unfold disjointCSP; rw [hcount_flat]
      have hterm (c : ℕ) : (F.relabel (Nat.pair c)).countP
          (fun e => !Constraint.eval CSP.paritySem τ e) =
          F.countP (fun e => !Constraint.eval CSP.paritySem σ e) := by
        unfold CSP.relabel; rw [List.countP_map]
        refine List.countP_congr fun e _ => ?_
        simp only [Function.comp_apply, Constraint.eval_relabel]
        have : τ ∘ Nat.pair c = σ := funext fun v => by simp [τ]
        rw [this]
      simp [hterm, List.map_const']
    rw [hcnt, length_disjointCSP, Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_left _ _ hNpos.ne', hσ] at hle
    exact hle
  · rw [CSP.le_unsatVal_iff]
    intro τ
    let u (c : Fin N) : ℕ :=
      F.countP (fun e => !Constraint.eval CSP.paritySem (fun v => τ (Nat.pair c.1 v)) e)
    obtain ⟨c₀, _, hc₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin N)) u
      (Finset.univ_nonempty_iff.2 ⟨⟨0, hN⟩⟩)
    have hge : N * u c₀ ≤
      (disjointCSP N F).countP (fun e => !Constraint.eval CSP.paritySem τ e) := by
      unfold disjointCSP; rw [hcount_flat]
      have hmap : ((List.range N).map fun c =>
          (F.relabel (Nat.pair c)).countP (fun e => !Constraint.eval CSP.paritySem τ e)) =
          (List.finRange N).map u := by
        apply List.ext_getElem (by simp)
        intro k hk1 hk2
        simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, u, CSP.relabel,
          List.countP_map]
        exact List.countP_congr fun e _ => by
          simp only [Function.comp_apply, Constraint.eval_relabel]; rfl
      rw [hmap, ← Fin.sum_univ_def]
      calc N * u c₀ = ∑ _c : Fin N, u c₀ := by simp
        _ ≤ ∑ c : Fin N, u c := Finset.sum_le_sum fun c _ => hc₀ c (Finset.mem_univ c)
    have h1 := CSP.unsatVal_le CSP.paritySem F (fun v => τ (Nat.pair c₀.1 v))
    have h2 : (u c₀ : ℝ) / F.length ≤
        ((disjointCSP N F).countP (fun e => !Constraint.eval CSP.paritySem τ e) : ℝ) /
          (disjointCSP N F).length := by
      rw [length_disjointCSP, Nat.cast_mul, div_le_div_iff₀ hFpos (mul_pos hNpos hFpos)]
      have hge' : (N : ℝ) * (u c₀ : ℝ) ≤
          ((disjointCSP N F).countP (fun e => !Constraint.eval CSP.paritySem τ e) : ℝ) := by
        exact_mod_cast hge
      nlinarith
    exact h1.trans h2

/-! ### Section 4.2: Legitimate `k`-tuples `𝒰` and density bound -/

/-- A `k`-tuple of equation indices `U : Fin k → Fin F.length` is **legitimate** (§4.2) if:
1. the equations `U 0, ..., U (k - 1)` are distinct;
2. for `a ≠ b`, `F[U a]` and `F[U b]` share no variables;
3. for `a ≠ b`,
  no equation `e ∈ F` contains both a variable of `F[U a]` and a variable of `F[U b]`. -/
@[expose] def IsLegitimate (F : CSP Bool ℕ) {k : ℕ} (U : Fin k → Fin F.length) : Prop :=
  Function.Injective U ∧
  (∀ a b : Fin k, a ≠ b → ∀ v ∈ F[(U a).1].scope, v ∉ F[(U b).1].scope) ∧
  (∀ a b : Fin k, a ≠ b → ∀ e ∈ F, ∀ x ∈ F[(U a).1].scope, ∀ y ∈ F[(U b).1].scope,
    ¬ (x ∈ e.scope ∧ y ∈ e.scope))

/-- **Section 4.2 density bound**: In a `5`-regular `3`-Lin instance `F`, at most
`225 * k^2 * F.length^(k - 1)` of the `F.length^k` equation tuples fail to be legitimate. -/
theorem card_nonLegitimate_le {F : CSP Bool ℕ} (_hF : F ≠
    []) (hreg : IsRegularThreeLin 5 F) (k : ℕ)
    [DecidablePred fun U : Fin k → Fin F.length => ¬ IsLegitimate F U] :
    (Finset.univ.filter fun U : Fin k → Fin F.length => ¬ IsLegitimate F U).card ≤
      225 * k ^ 2 * F.length ^ (k - 1) := by
  classical
  -- For any fixed equation `e₀ : Fin F.length`, define the 2-hop neighborhood `badPartner e₀` of
  -- equations equal to `e₀`, sharing a var with `e₀`, or sharing a var with some equation sharing
  -- a var with `e₀`!
  let sharesVar (i j : Fin F.length) : Prop :=
    ∃ v, v ∈ F[i.1].scope ∧ v ∈ F[j.1].scope
  let hop1 (i : Fin F.length) : Finset (Fin F.length) :=
    Finset.univ.filter fun j => sharesVar i j
  let hop2 (i : Fin F.length) : Finset (Fin F.length) :=
    Finset.univ.filter fun j => j = i ∨ sharesVar i j ∨ ∃ m : Fin F.length, sharesVar i m ∧
      sharesVar m j
  -- Bound `#(hop1 i) ≤ 3 * 5 = 15`:
  have hvar_eqs (v : ℕ) : (Finset.univ.filter fun j : Fin F.length => v ∈ F[j.1].scope).card ≤
    5 := by
    by_cases hv : v ∈ F.vars
    · have hcnt : F.vars.count v = 5 := hreg.2.1 v hv
      have hle : (Finset.univ.filter fun j : Fin F.length => v ∈ F[j.1].scope).card ≤
        F.vars.count v := by
        have hgen : ∀ l : CSP Bool ℕ,
            (Finset.univ.filter fun j : Fin l.length => v ∈ l[j.1].scope).card ≤
              l.vars.count v := by
          intro l; induction l with
          | nil => simp [CSP.vars]
          | cons e t ih =>
            have hcard :
                (Finset.univ.filter fun j : Fin (e :: t).length => v ∈ (e :: t)[j.1].scope).card =
                  (if v ∈ e.scope then 1 else 0) +
                    (Finset.univ.filter fun j : Fin t.length => v ∈ t[j.1].scope).card := by
              rw [Finset.card_filter, Finset.card_filter]
              exact Fin.sum_univ_succ fun j : Fin (t.length + 1) =>
                if v ∈ (e :: t)[j.1].scope then 1 else 0
            rw [hcard, CSP.vars, List.flatMap_cons, List.count_append]
            unfold CSP.vars at ih
            by_cases h : v ∈ e.scope
            · have hpos : 1 ≤ e.scope.count v := List.count_pos_iff.2 h
              simp only [h, ↓reduceIte]; omega
            · simp only [h, ↓reduceIte]; omega
        exact hgen F
      omega
    · have hemp : (Finset.univ.filter fun j : Fin F.length => v ∈ F[j.1].scope) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro j hj
        exact hv (List.mem_flatMap.2 ⟨F[j.1], List.getElem_mem j.2, (Finset.mem_filter.1 hj).2⟩)
      rw [hemp]; simp
  have hhop1_le (i : Fin F.length) : (hop1 i).card ≤ 15 := by
    have hsub : hop1 i ⊆ F[i.1].scope.toFinset.biUnion fun v =>
        Finset.univ.filter fun j : Fin F.length => v ∈ F[j.1].scope := by
      intro j hj
      obtain ⟨v, hv1, hv2⟩ := (Finset.mem_filter.1 hj).2
      exact Finset.mem_biUnion.2 ⟨v, List.mem_toFinset.2 hv1,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hv2⟩⟩
    calc (hop1 i).card ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ v ∈ F[i.1].scope.toFinset,
        (Finset.univ.filter fun j : Fin F.length => v ∈ F[j.1].scope).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ F[i.1].scope.toFinset, 5 := Finset.sum_le_sum fun v _ => hvar_eqs v
      _ = F[i.1].scope.toFinset.card * 5 := by simp
      _ ≤ F[i.1].scope.length * 5 := Nat.mul_le_mul_right 5 (List.toFinset_card_le _)
      _ = 15 := by rw [(hreg.1 F[i.1] (List.getElem_mem i.2)).1]
  have hhop2_le (i : Fin F.length) : (hop2 i).card ≤ 225 := by
    -- Every `j ∈ hop2 i` is in `hop1 m` for some `m ∈ hop1 i` (since `i ∈ hop1 i` as `F[i].scope`
    -- has length 3)!
    have hi_self : i ∈ hop1 i := by
      have hl : F[i.1].scope.length = 3 := (hreg.1 F[i.1] (List.getElem_mem i.2)).1
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, F[i.1].scope[0]'(by omega),
        List.getElem_mem _, List.getElem_mem _⟩
    have hsub : hop2 i ⊆ (hop1 i).biUnion hop1 := by
      intro j hj
      rcases (Finset.mem_filter.1 hj).2 with rfl | h1 | ⟨m, h1, h2⟩
      · exact Finset.mem_biUnion.2 ⟨j, hi_self, hi_self⟩
      · exact Finset.mem_biUnion.2 ⟨i, hi_self, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩⟩
      · exact Finset.mem_biUnion.2 ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩⟩
    calc (hop2 i).card ≤ ((hop1 i).biUnion hop1).card := Finset.card_le_card hsub
      _ ≤ ∑ m ∈ hop1 i, (hop1 m).card := Finset.card_biUnion_le
      _ ≤ ∑ _m ∈ hop1 i, 15 := Finset.sum_le_sum fun m _ => hhop1_le m
      _ = (hop1 i).card * 15 := by simp
      _ ≤ 15 * 15 := Nat.mul_le_mul_right 15 (hhop1_le i)
      _ = 225 := by norm_num
  -- Every non-legitimate `U` has some `a ≠ b` with `U b ∈ hop2 (U a)`!
  let badPair (p : Fin k × Fin k) : Finset (Fin k → Fin F.length) :=
    if p.1 = p.2 then ∅ else Finset.univ.filter fun U => U p.2 ∈ hop2 (U p.1)
  have hcov : (Finset.univ.filter fun U : Fin k → Fin F.length => ¬ IsLegitimate F U) ⊆
      (Finset.univ : Finset (Fin k × Fin k)).biUnion badPair := by
    intro U hU
    have hnot := (Finset.mem_filter.1 hU).2
    by_contra hnone
    apply hnot
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab
      by_contra hne
      apply hnone
      refine Finset.mem_biUnion.2 ⟨(a, b), Finset.mem_univ _, ?_⟩
      simp only [badPair, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl hab.symm⟩
    · intro a b hne v hva hvb
      apply hnone
      refine Finset.mem_biUnion.2 ⟨(a, b), Finset.mem_univ _, ?_⟩
      simp only [badPair, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr (Or.inl ⟨v, hva, hvb⟩)⟩
    · intro a b hne e he x hx y hy ⟨hxe, hye⟩
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 he
      apply hnone
      refine Finset.mem_biUnion.2 ⟨(a, b), Finset.mem_univ _, ?_⟩
      simp only [badPair, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        Or.inr (Or.inr ⟨⟨m, hm⟩, ⟨x, hx, hxe⟩, ⟨y, hye, hy⟩⟩)⟩
  have hbadPair_card (p : Fin k × Fin k) : (badPair p).card ≤ 225 * F.length ^ (k - 1) := by
    by_cases heq : p.1 = p.2
    · simp [badPair, heq]
    · simp only [badPair, heq, ↓reduceIte]
      let imgSet : Finset (Σ r : {i : Fin k // i ≠ p.2} → Fin F.length, Fin F.length) :=
        Finset.univ.sigma fun r => hop2 (r ⟨p.1, heq⟩)
      have hcard_le : (Finset.univ.filter fun U : Fin k →
        Fin F.length => U p.2 ∈ hop2 (U p.1)).card ≤
          imgSet.card := by
        refine Finset.card_le_card_of_injOn (fun U => ⟨fun i => U i.1, U p.2⟩) ?_ ?_
        · intro U hU
          exact Finset.mem_sigma.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hU).2⟩
        · intro U₁ _ U₂ _ h
          have h1 : (fun i : {i : Fin k // i ≠ p.2} => U₁ i.1) = fun i => U₂ i.1 :=
            congrArg Sigma.fst h
          have h2 : U₁ p.2 = U₂ p.2 := by
            have := congrArg Sigma.snd h; simpa using this
          funext i
          by_cases hi : i = p.2
          · rw [hi, h2]
          · exact congrFun h1 ⟨i, hi⟩
      refine hcard_le.trans ?_
      rw [Finset.card_sigma]
      calc ∑ r : {i : Fin k // i ≠ p.2} → Fin F.length, (hop2 (r ⟨p.1, heq⟩)).card
          ≤ ∑ _r : {i : Fin k // i ≠ p.2} → Fin F.length, 225 :=
            Finset.sum_le_sum fun r _ => hhop2_le _
        _ = Fintype.card ({i : Fin k // i ≠ p.2} → Fin F.length) * 225 := by simp
        _ = 225 * F.length ^ (k - 1) := by
            rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
              Fintype.card_subtype_eq, Fintype.card_fin, Nat.mul_comm]
  calc _ ≤ ((Finset.univ : Finset (Fin k × Fin k)).biUnion badPair).card := Finset.card_le_card hcov
    _ ≤ ∑ p : Fin k × Fin k, (badPair p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p : Fin k × Fin k, 225 * F.length ^ (k - 1) :=
      Finset.sum_le_sum fun p _ => hbadPair_card p
    _ = 225 * k ^ 2 * F.length ^ (k - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
        ring

/-! ### Canonical local side-condition space `H_std`, ambient embedding `embedU`,
  and Private-Variable Lemma -/

/-- Standard local equation vector `v_i ∈ 𝔽₂^{3k}` with `1` on coordinates `(i, 0)`, `(i, 1)`,
`(i, 2)`. -/
@[expose] def stdSideVec (k : ℕ) (i : Fin k) : F2Vec (3 * k) := fun idx =>
  if (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 3 k) idx)).1 = i then 1 else 0

/-- Coordinate formula for `stdSideVec`. -/
theorem stdSideVec_apply (k : ℕ) (i : Fin k) (idx : Fin (3 * k)) :
    stdSideVec k i idx =
      if (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 3 k) idx)).1 = i then 1 else 0 := rfl

/-- Standard local side-condition subspace `H_std = Span{v_0, ..., v_{k-1}} ≤ 𝔽₂^{3k}`. -/
@[expose] def stdSideSpace (k : ℕ) : Submodule (ZMod 2) (F2Vec (3 * k)) :=
  Submodule.span (ZMod 2) (Set.range (stdSideVec k))

theorem linearIndependent_stdSideVec (k : ℕ) : LinearIndependent (ZMod 2) (stdSideVec k) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrFun hg (Fin.cast (Nat.mul_comm k 3) (finProdFinEquiv (i, (0 : Fin 3))))
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, stdSideVec,
    Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply] at h
  rw [Finset.sum_eq_single i] at h
  · simpa using h
  · intro j _ hne; simp [hne.symm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem finrank_stdSideSpace (k : ℕ) : Module.finrank (ZMod 2) (stdSideSpace k) = k := by
  rw [stdSideSpace, finrank_span_eq_card (linearIndependent_stdSideVec k), Fintype.card_fin]

/-- Canonical `SideCondition` in `F2Vec (3 * k)` given RHS bits `rhs : Fin k → Bool`. -/
@[expose] def stdSideCondition (k : ℕ) (rhs : Fin k → Bool) : SideCondition (3 * k) k where
  vecs := stdSideVec k
  linearIndependent := linearIndependent_stdSideVec k
  vals := fun i => if rhs i then 1 else 0

/-- Fixed finite type of vertices in `Block[U]`: `(ℓ + k)`-subspaces `S` of `𝔽₂^{3k}` containing
`stdSideSpace k` (equivalently `L ⊕ H_U` with `dim L = ℓ, L ∩ H_U = {0}`, Footnote 11). -/
abbrev BlockVertex (k ℓ : ℕ) : Type :=
  {W : Submodule (ZMod 2) (F2Vec (3 * k)) //
    stdSideSpace k ≤ W ∧ Module.finrank (ZMod 2) W = ℓ + k}

/-- Ambient `𝔽₂`-vector space `ThreeLinVar F → ZMod 2` for a `3`-Lin instance `F`. -/
abbrev AmbientSpace (F : CSP Bool ℕ) : Type := ThreeLinVar F → ZMod 2

/-- Indicator vector `v_e ∈ AmbientSpace F` of equation `e : Fin F.length` on its 3 variables. -/
@[expose] def eqIndicator {F : CSP Bool ℕ} (_h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    (e : Fin F.length) : AmbientSpace F :=
  fun v => if v.1 ∈ F[e.1].scope then 1 else 0

/-- Coordinate formula for `eqIndicator`. -/
theorem eqIndicator_apply {F : CSP Bool ℕ} (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    (e : Fin F.length) (v : ThreeLinVar F) :
    eqIndicator h3 e v = if v.1 ∈ F[e.1].scope then 1 else 0 := rfl

/-- Canonical linear embedding `embedU F h3 U : F2Vec (3 * k) →ₗ[ZMod 2] AmbientSpace F` mapping
local coordinate `(i, r)` to the global variable `eqVar h3 (U i) r`. -/
@[expose] noncomputable def embedU {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {k : ℕ} (U : Fin k → Fin F.length) : F2Vec (3 * k) →ₗ[ZMod 2] AmbientSpace F where
  toFun x v := ∑ p : Fin k × Fin 3,
    if eqVar h3 (U p.1) p.2 = v then x (Fin.cast (Nat.mul_comm k 3) (finProdFinEquiv p)) else 0
  map_add' x y := by
    funext v; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
  map_smul' c x := by
    funext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp

/-- Coordinate formula for `embedU`. -/
theorem embedU_apply {F : CSP Bool ℕ} (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {k : ℕ} (U : Fin k → Fin F.length) (x : F2Vec (3 * k)) (v : ThreeLinVar F) :
    embedU h3 U x v = ∑ p : Fin k × Fin 3,
      if eqVar h3 (U p.1) p.2 = v then x (Fin.cast (Nat.mul_comm k 3) (finProdFinEquiv p))
      else 0 := rfl

/-- For a legitimate `k`-tuple `U`, the `3 * k` coordinate variables `(i, r) ↦ eqVar (U i) r` are
pairwise distinct, so `embedU` is injective! -/
theorem eqVar_tuple_injective {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {k : ℕ} {U : Fin k → Fin F.length} (hU : IsLegitimate F U) :
    Function.Injective (fun p : Fin k × Fin 3 => eqVar h3 (U p.1) p.2) := by
  intro ⟨a, r₁⟩ ⟨b, r₂⟩ h
  by_cases hab : a = b
  · subst hab
    exact Prod.ext rfl (eqVar_injective h3 (U a) h)
  · exfalso
    have hmem1 : (eqVar h3 (U a) r₁).1 ∈ F[(U a).1].scope := List.getElem_mem _
    have hmem2 : (eqVar h3 (U b) r₂).1 ∈ F[(U b).1].scope := List.getElem_mem _
    rw [congrArg Subtype.val h] at hmem1
    exact hU.2.1 a b hab _ hmem1 hmem2

theorem embedU_apply_eqVar {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {k : ℕ} {U : Fin k → Fin F.length} (hU : IsLegitimate F U)
    (x : F2Vec (3 * k)) (i : Fin k) (r : Fin 3) :
    embedU h3 U x (eqVar h3 (U i) r) =
      x (Fin.cast (Nat.mul_comm k 3) (finProdFinEquiv (i, r))) := by
  simp only [embedU, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single (i, r)]
  · simp
  · intro p _ hne
    rw [ite_eq_right]; intro h; exact hne (eqVar_tuple_injective h3 hU h)
  · intro h; exact absurd (Finset.mem_univ _) h

theorem embedU_injective {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {k : ℕ} {U : Fin k → Fin F.length} (hU : IsLegitimate F U) :
    Function.Injective (embedU h3 U) := by
  intro x y h
  funext idx
  let p := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 3 k) idx)
  have h1 := embedU_apply_eqVar h3 hU x p.1 p.2
  have h2 := embedU_apply_eqVar h3 hU y p.1 p.2
  have hcast : Fin.cast (Nat.mul_comm k 3) (finProdFinEquiv p) = idx := by
    dsimp only [p]; rw [Equiv.apply_symm_apply, Fin.cast_cast, Fin.cast_eq_self]
  rw [hcast] at h1 h2
  rw [← h1, ← h2, h]

theorem embedU_stdSideVec {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {k : ℕ} {U : Fin k → Fin F.length} (hU : IsLegitimate F U) (i : Fin k) :
    embedU h3 U (stdSideVec k i) = eqIndicator h3 (U i) := by
  funext v
  simp only [embedU, LinearMap.coe_mk, AddHom.coe_mk, stdSideVec, eqIndicator,
    Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
  by_cases hv : v.1 ∈ F[(U i).1].scope
  · rw [ite_eq_left hv]
    have hlen : F[(U i).1].scope.length = 3 := (h3 F[(U i).1] (List.getElem_mem _)).1
    obtain ⟨r, hr, hvr⟩ := List.mem_iff_getElem.1 hv
    let r₀ : Fin 3 := ⟨r, hlen ▸ hr⟩
    have heq_v : eqVar h3 (U i) r₀ = v := Subtype.ext hvr
    rw [Finset.sum_eq_single (i, r₀)]
    · simp [heq_v]
    · intro p _ hne
      by_cases hp : eqVar h3 (U p.1) p.2 = v
      · exact absurd (eqVar_tuple_injective h3 hU (hp.trans heq_v.symm)) hne
      · simp [hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hv]
    apply Finset.sum_eq_zero; intro ⟨j, r⟩ _
    by_cases hji : j = i
    · subst hji
      have hne : eqVar h3 (U j) r ≠ v := fun h => hv (h ▸ List.getElem_mem _)
      simp [hne]
    · simp [hji]

/-- Ambient subspace `H_U = Span{v_{e_1}, ..., v_{e_k}} ≤ AmbientSpace F`. -/
@[expose] def sideSpaceU {F : CSP Bool ℕ} (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {k : ℕ} (U : Fin k → Fin F.length) : Submodule (ZMod 2) (AmbientSpace F) :=
  Submodule.span (ZMod 2) (Set.range fun i : Fin k => eqIndicator h3 (U i))

/-- Span formula for `sideSpaceU`. -/
theorem sideSpaceU_eq_span {F : CSP Bool ℕ} (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {k : ℕ} (U : Fin k → Fin F.length) :
    sideSpaceU h3 U =
      Submodule.span (ZMod 2) (Set.range fun i : Fin k => eqIndicator h3 (U i)) := rfl

theorem map_stdSideSpace_eq_sideSpaceU {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {k : ℕ} {U : Fin k → Fin F.length} (hU : IsLegitimate F U) :
    (stdSideSpace k).map (embedU h3 U) = sideSpaceU h3 U := by
  rw [stdSideSpace, Submodule.map_span, ← Set.range_comp]
  congr 1; ext v; simp [Function.comp_def, embedU_stdSideVec h3 hU]

/-- Ambient coordinate subspace `𝔽₂^U = range (embedU h3 U) ≤ AmbientSpace F`. -/
@[expose] noncomputable def coordSpaceU {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {k : ℕ} (U : Fin k → Fin F.length) : Submodule (ZMod 2) (AmbientSpace F) :=
  LinearMap.range (embedU h3 U)

private theorem mem_coordSpaceU_support {F : CSP Bool ℕ}
    (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {k : ℕ} {U : Fin k → Fin F.length} {x : AmbientSpace F}
    (hx : x ∈ coordSpaceU h3 U) {v : ThreeLinVar F}
    (hnot : ∀ i : Fin k, v.1 ∉ F[(U i).1].scope) : x v = 0 := by
  obtain ⟨y, rfl⟩ := hx
  simp only [embedU, LinearMap.coe_mk, AddHom.coe_mk]
  apply Finset.sum_eq_zero; intro ⟨i, r⟩ _
  rw [ite_eq_right]; intro h; exact hnot i (h ▸ List.getElem_mem _)

/-- **Unified Private-Variable Lemma** (drives Lemmas 4.3, 4.4, 7.1, and 7.2):
For any three legitimate `k`-tuples `U₁, U₂, U₃` of a linear 3-Lin instance `F`, decompose
`H_{U₃} = A ⊔ B` where `A ≤ H_{U₁} ⊔ H_{U₂}` (equations shared with `U₁` or `U₂`) and `B` is the
span of `{v_e | e ∈ U₃ \ (U₁ ∪ U₂)}`. Then:
1. every `e ∈ U₃ \ (U₁ ∪ U₂)` has a private variable outside `U₁ ∪ U₂ ∪ (U₃ \ {e})`;
2. `B` is disjoint from `𝔽₂^{U₁} ⊔ 𝔽₂^{U₂}`;
3. `finrank B = #{i | U₃ i ∉ range U₁ ∪ range U₂}`;
4. any linear functional on `W ≤ 𝔽₂^{U₁} ⊔ 𝔽₂^{U₂}` respecting `H_{U₁}, H_{U₂}` extends uniquely
   to `W ⊔ H_{U₃}` respecting `H_{U₃}` (if `H_{U₁} ⊔ H_{U₂} ≤ W` or on `A ≤ W`)! -/
theorem privateVar_decomp {F : CSP Bool ℕ} (hreg : IsRegularThreeLin 5 F)
    {k : ℕ} {U₁ U₂ U₃ : Fin k → Fin F.length}
    (hU₁ : IsLegitimate F U₁) (hU₂ : IsLegitimate F U₂) (hU₃ : IsLegitimate F U₃) :
    let h3 := hreg.1
    let privIdx : Finset (Fin k) :=
      Finset.univ.filter fun i => (∀ a : Fin k, U₁ a ≠ U₃ i) ∧ (∀ b : Fin k, U₂ b ≠ U₃ i)
    let B : Submodule (ZMod 2) (AmbientSpace F) :=
      Submodule.span (ZMod 2) ((privIdx : Set (Fin k)).image fun i => eqIndicator h3 (U₃ i))
    let A : Submodule (ZMod 2) (AmbientSpace F) :=
      Submodule.span (ZMod 2) (((Finset.univ \ privIdx : Finset (Fin k)) : Set (Fin k)).image
        fun i => eqIndicator h3 (U₃ i))
    sideSpaceU h3 U₃ = A ⊔ B ∧
    A ≤ sideSpaceU h3 U₁ ⊔ sideSpaceU h3 U₂ ∧
    Disjoint B (coordSpaceU h3 U₁ ⊔ coordSpaceU h3 U₂) ∧
    Module.finrank (ZMod 2) B = privIdx.card ∧
    LinearIndependent (ZMod 2) (fun i : {i : Fin k // i ∈ privIdx} => eqIndicator h3 (U₃ i.1)) := by
  intro h3 privIdx B A
  -- Step 1: Private variable for each `i ∈ privIdx`!
  have hex_priv : ∀ i ∈ privIdx, ∃ v : ThreeLinVar F,
      v.1 ∈ F[(U₃ i).1].scope ∧
      (∀ a : Fin k, v.1 ∉ F[(U₁ a).1].scope) ∧
      (∀ b : Fin k, v.1 ∉ F[(U₂ b).1].scope) ∧
      (∀ j : Fin k, j ≠ i → v.1 ∉ F[(U₃ j).1].scope) := by
    intro i hi
    obtain ⟨hne1, hne2⟩ := (Finset.mem_filter.1 hi).2
    -- At most 1 variable of `F[U₃ i]` appears in `U₁`, and at most 1 appears in `U₂`!
    have hatmost1 (U : Fin k → Fin F.length) (hU : IsLegitimate F U)
        (hne : ∀ a : Fin k, U a ≠ U₃ i) :
        (F[(U₃ i).1].scope.toFinset.filter fun x => ∃ a : Fin k, x ∈ F[(U a).1].scope).card ≤
          1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      by_contra hxy
      obtain ⟨hx_s, a, hxa⟩ := Finset.mem_filter.1 hx
      obtain ⟨hy_s, b, hyb⟩ := Finset.mem_filter.1 hy
      by_cases hab : a = b
      · subst hab
        -- `F[U a]` and `F[U₃ i]` are two distinct equations sharing `{x, y}` (`card ≥ 2`)!
        have hle := hreg.2.2 (U a) (U₃ i) (hne a)
        simp only [List.get_eq_getElem] at hle
        have h2 : ({x, y} : Finset ℕ) ⊆ F[(U a).1].scope.toFinset ∩ F[(U₃ i).1].scope.toFinset := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.2 ⟨List.mem_toFinset.2 hxa, hx_s⟩
          · exact Finset.mem_inter.2 ⟨List.mem_toFinset.2 hyb, hy_s⟩
        have hcard2 : 2 ≤ (F[(U a).1].scope.toFinset ∩ F[(U₃ i).1].scope.toFinset).card := by
          calc 2 = ({x, y} : Finset ℕ).card := (Finset.card_pair hxy).symm
            _ ≤ _ := Finset.card_le_card h2
        omega
      · exact hU.2.2 a b hab F[(U₃ i).1] (List.getElem_mem _) x hxa y hyb
          ⟨List.mem_toFinset.1 hx_s, List.mem_toFinset.1 hy_s⟩
    set S₁ := F[(U₃ i).1].scope.toFinset.filter fun x => ∃ a : Fin k, x ∈ F[(U₁ a).1].scope
    set S₂ := F[(U₃ i).1].scope.toFinset.filter fun x => ∃ b : Fin k, x ∈ F[(U₂ b).1].scope
    have hc1 : S₁.card ≤ 1 := hatmost1 U₁ hU₁ hne1
    have hc2 : S₂.card ≤ 1 := hatmost1 U₂ hU₂ hne2
    have htot : F[(U₃ i).1].scope.toFinset.card = 3 := by
      rw [List.toFinset_card_of_nodup (h3 _ (List.getElem_mem _)).2,
        (h3 _ (List.getElem_mem _)).1]
    have hne_sdiff : (F[(U₃ i).1].scope.toFinset \ (S₁ ∪ S₂)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have hsub : F[(U₃ i).1].scope.toFinset ⊆ S₁ ∪ S₂ := Finset.sdiff_eq_empty_iff_subset.1 hemp
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le S₁ S₂)
      omega
    obtain ⟨x, hx⟩ := hne_sdiff
    obtain ⟨hxs, hnot⟩ := Finset.mem_sdiff.1 hx
    have hxs' : x ∈ F[(U₃ i).1].scope := List.mem_toFinset.1 hxs
    have hv_mem : x ∈ F.vars.toFinset :=
      List.mem_toFinset.2 (List.mem_flatMap.2 ⟨F[(U₃ i).1], List.getElem_mem _, hxs'⟩)
    refine ⟨⟨x, hv_mem⟩, hxs', ?_, ?_, ?_⟩
    · intro a hxa; exact hnot (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hxs, a, hxa⟩))
    · intro b hxb; exact hnot (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hxs, b, hxb⟩))
    · intro j hji hxj; exact hU₃.2.1 i j hji.symm x hxs' hxj
  -- Step 2: `sideSpaceU = A ⊔ B` and `A ≤ sideSpaceU U₁ ⊔ sideSpaceU U₂`.
  have hsup : sideSpaceU h3 U₃ = A ⊔ B := by
    rw [sideSpaceU, ← Submodule.span_union]
    congr 1; ext v
    simp only [Set.mem_range, Set.mem_union, Set.mem_image, Finset.mem_coe, Finset.mem_sdiff,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : i ∈ privIdx
      · exact Or.inr ⟨i, hi, rfl⟩
      · exact Or.inl ⟨i, hi, rfl⟩
    · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> exact ⟨i, rfl⟩
  have hA_le : A ≤ sideSpaceU h3 U₁ ⊔ sideSpaceU h3 U₂ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    have hnot : ¬ ((∀ a : Fin k, U₁ a ≠ U₃ i) ∧ (∀ b : Fin k, U₂ b ≠ U₃ i)) := by
      have := (Finset.mem_sdiff.1 hi).2
      simpa [privIdx] using this
    rw [not_and_or] at hnot
    push Not at hnot
    rcases hnot with ⟨a, ha⟩ | ⟨b, hb⟩
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨a, by dsimp only; rw [ha]⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨b, by dsimp only; rw [hb]⟩)
  -- Step 3: Linear independence of `{v_i | i ∈ privIdx}` and disjointness of `B` from `𝔽₂^{U₁} ⊔
  -- 𝔽₂^{U₂}`!
  have hli : LinearIndependent (ZMod 2)
      (fun i : {i : Fin k // i ∈ privIdx} => eqIndicator h3 (U₃ i.1)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    obtain ⟨v, hv3, _, _, hv_other⟩ := hex_priv i.1 i.2
    have h := congrFun hg v
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, eqIndicator] at h
    rw [Finset.sum_eq_single i] at h
    · simpa [hv3] using h
    · intro j _ hne
      have hne1 : j.1 ≠ i.1 := fun h => hne (Subtype.ext h)
      simp [hv_other j.1 hne1]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hdisj : Disjoint B (coordSpaceU h3 U₁ ⊔ coordSpaceU h3 U₂) := by
    rw [Submodule.disjoint_def]
    intro x hxB hx12
    -- Write `x = ∑ i ∈ privIdx, g i • eqIndicator (U₃ i)` and also `x = y₁ + y₂` with `y₁ ∈
    -- 𝔽₂^{U₁}, y₂ ∈ 𝔽₂^{U₂}`!
    have hB_eq : B = Submodule.span (ZMod 2)
        (Set.range fun i : {i : Fin k // i ∈ privIdx} => eqIndicator h3 (U₃ i.1)) := by
      dsimp only [B]; congr 1; ext y; simp
    rw [hB_eq, Submodule.mem_span_range_iff_exists_fun] at hxB
    obtain ⟨g, rfl⟩ := hxB
    obtain ⟨y₁, hy₁, y₂, hy₂, hsum⟩ := Submodule.mem_sup.1 hx12
    have hg0 : ∀ i : {i : Fin k // i ∈ privIdx}, g i = 0 := by
      intro i
      obtain ⟨v, hv3, hv1, hv2, hv_other⟩ := hex_priv i.1 i.2
      have h1 : y₁ v = 0 := mem_coordSpaceU_support h3 hy₁ hv1
      have h2 : y₂ v = 0 := mem_coordSpaceU_support h3 hy₂ hv2
      have hv_eq := congrFun hsum v
      simp only [Pi.add_apply, h1, h2, add_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        eqIndicator] at hv_eq
      rw [Finset.sum_eq_single i] at hv_eq
      · simpa [hv3] using hv_eq.symm
      · intro j _ hne
        simp [hv_other j.1 (fun h => hne (Subtype.ext h))]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp [hg0]
  have hdimB : Module.finrank (ZMod 2) B = privIdx.card := by
    have hB_eq : B = Submodule.span (ZMod 2)
        (Set.range fun i : {i : Fin k // i ∈ privIdx} => eqIndicator h3 (U₃ i.1)) := by
      dsimp only [B]; congr 1; ext y; simp
    rw [hB_eq, finrank_span_eq_card hli, Fintype.card_coe]
  exact ⟨hsup, hA_le, hdisj, hdimB, hli⟩

/-- **Lemma 4.3**: For legitimate `U, U'` and any `S = L ⊕ H_U` (`BlockVertex k ℓ`),
`dim(embedU U S ⊔ H_{U'}) = ℓ + 2 * k - |Eq[U] ∩ Eq[U']|`. -/
theorem lemma_4_3_dim_sum {F : CSP Bool ℕ} (hreg : IsRegularThreeLin 5 F)
    {k ℓ : ℕ} {U U' : Fin k → Fin F.length}
    (hU : IsLegitimate F U) (hU' : IsLegitimate F U') (S : BlockVertex k ℓ) :
    Module.finrank (ZMod 2) ↥(S.1.map (embedU hreg.1 U) ⊔ sideSpaceU hreg.1 U') =
      ℓ + 2 * k - ((Finset.univ.image U) ∩ (Finset.univ.image U')).card := by
  classical
  have hdec := privateVar_decomp hreg hU hU hU'
  set privIdx := Finset.univ.filter fun i => (∀ a : Fin k, U a ≠ U' i) ∧ (∀ b : Fin k, U b ≠ U' i)
  set B := Submodule.span (ZMod 2)
    ((privIdx : Set (Fin k)).image fun i => eqIndicator hreg.1 (U' i))
  set A := Submodule.span (ZMod 2) (((Finset.univ \ privIdx : Finset (Fin k)) : Set (Fin k)).image
    fun i => eqIndicator hreg.1 (U' i))
  obtain ⟨hsup, hA_le, hdisj, hdimB, _⟩ := hdec
  have hHU_le_S : sideSpaceU hreg.1 U ≤ S.1.map (embedU hreg.1 U) := by
    rw [← map_stdSideSpace_eq_sideSpaceU hreg.1 hU]
    exact Submodule.map_mono S.2.1
  have hA_le_S : A ≤ S.1.map (embedU hreg.1 U) :=
    hA_le.trans (sup_le hHU_le_S hHU_le_S)
  have hS_le_coord : S.1.map (embedU hreg.1 U) ≤ coordSpaceU hreg.1 U := by
    rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
  have hdisj_SB : Disjoint (S.1.map (embedU hreg.1 U)) B :=
    (hdisj.mono_right (hS_le_coord.trans le_sup_left)).symm
  have heq_sup : S.1.map (embedU hreg.1 U) ⊔ sideSpaceU hreg.1 U' =
      S.1.map (embedU hreg.1 U) ⊔ B := by
    rw [hsup, ← sup_assoc, sup_eq_left.2 hA_le_S]
  rw [heq_sup]
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq (S.1.map (embedU hreg.1 U)) B
  rw [disjoint_iff.1 hdisj_SB, finrank_bot, add_zero] at hadd
  rw [hadd, finrank_map_of_injective (embedU_injective hreg.1 hU),
    S.2.2, hdimB]
  -- `privIdx.card = k - |(image U) ∩ (image U')|`!
  have hpriv_card : privIdx.card + ((Finset.univ.image U) ∩ (Finset.univ.image U')).card = k := by
    have hbij : ((Finset.univ.image U) ∩ (Finset.univ.image U')).card =
        (Finset.univ \ privIdx).card := by
      refine Finset.card_bij
        (fun e he => (Finset.mem_image.1 (Finset.mem_inter.1 he).2).choose) ?_ ?_ ?_
      · intro e he
        have he1 := (Finset.mem_inter.1 he).1
        have he2 := (Finset.mem_inter.1 he).2
        have hspec := (Finset.mem_image.1 he2).choose_spec.2
        obtain ⟨a, _, ha⟩ := Finset.mem_image.1 he1
        refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hp => ?_⟩
        exact (Finset.mem_filter.1 hp).2.1 a (ha.trans hspec.symm)
      · intro e₁ h₁ e₂ h₂ h
        have hs1 := (Finset.mem_image.1 (Finset.mem_inter.1 h₁).2).choose_spec.2
        have hs2 := (Finset.mem_image.1 (Finset.mem_inter.1 h₂).2).choose_spec.2
        rw [← hs1, ← hs2, h]
      · intro i hi
        have hnot : ¬ (∀ a : Fin k, U a ≠ U' i) := by
          have := (Finset.mem_sdiff.1 hi).2
          simp only [privIdx, Finset.mem_filter, Finset.mem_univ, true_and, and_self] at this
          exact this
        push Not at hnot
        obtain ⟨a, ha⟩ := hnot
        have hmem : U' i ∈ Finset.univ.image U ∩ Finset.univ.image U' :=
          Finset.mem_inter.2 ⟨Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩,
            Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩
        refine ⟨U' i, hmem, hU'.1 (Finset.mem_image.1 (Finset.mem_inter.1 hmem).2).choose_spec.2⟩
    rw [hbij, add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
  omega

/-- Ambient side-condition respect predicate on a subspace `W ≤ AmbientSpace F` for tuple `U`. -/
@[expose] def RespectsEqTuple {F : CSP Bool ℕ} (h3 : ∀ c ∈ F, c.scope.length = 3 ∧ c.scope.Nodup)
    {k : ℕ} (U : Fin k → Fin F.length) {W : Submodule (ZMod 2) (AmbientSpace F)}
    (ψ : W →ₗ[ZMod 2] ZMod 2) : Prop :=
  ∀ (i : Fin k) (h : eqIndicator h3 (U i) ∈ W),
    ψ ⟨eqIndicator h3 (U i), h⟩ = if F[(U i).1].rel then 1 else 0

/-- **Unified Extension Lemma (generalizes Lemma 4.4 and Section 7 extension)**:
Given legitimate `U₁, U₂, U₃` and `W ≤ 𝔽₂^{U₁} ⊔ 𝔽₂^{U₂}` containing `H_{U₁} ⊔ H_{U₂}`, any linear
functional `β : W →ₗ[ZMod 2] ZMod 2` respecting `U₁` and `U₂` has a **unique** linear extension
`γ : (W ⊔ H_{U₃}) →ₗ[ZMod 2] ZMod 2` respecting `U₁`, `U₂`, and `U₃`! -/
theorem existsUnique_extension_side {F : CSP Bool ℕ} (hreg : IsRegularThreeLin 5 F)
    {k : ℕ} {U₁ U₂ U₃ : Fin k → Fin F.length}
    (hU₁ : IsLegitimate F U₁) (hU₂ : IsLegitimate F U₂) (hU₃ : IsLegitimate F U₃)
    {W : Submodule (ZMod 2) (AmbientSpace F)}
    (hW_lo : sideSpaceU hreg.1 U₁ ⊔ sideSpaceU hreg.1 U₂ ≤ W)
    (hW_hi : W ≤ coordSpaceU hreg.1 U₁ ⊔ coordSpaceU hreg.1 U₂)
    (β : W →ₗ[ZMod 2] ZMod 2)
    (hβ1 : RespectsEqTuple hreg.1 U₁ β) (hβ2 : RespectsEqTuple hreg.1 U₂ β) :
    ∃! γ : (↥(W ⊔ sideSpaceU hreg.1 U₃)) →ₗ[ZMod 2] ZMod 2,
      (∀ (x : AmbientSpace F) (hx : x ∈ W),
        γ ⟨x, Submodule.mem_sup_left hx⟩ = β ⟨x, hx⟩) ∧
      RespectsEqTuple hreg.1 U₃ γ := by
  have hdec := privateVar_decomp hreg hU₁ hU₂ hU₃
  set privIdx := Finset.univ.filter fun i => (∀ a : Fin k, U₁ a ≠ U₃ i) ∧ (∀ b : Fin k, U₂ b ≠ U₃ i)
  set B := Submodule.span (ZMod 2)
    ((privIdx : Set (Fin k)).image fun i => eqIndicator hreg.1 (U₃ i))
  set A := Submodule.span (ZMod 2) (((Finset.univ \ privIdx : Finset (Fin k)) : Set (Fin k)).image
    fun i => eqIndicator hreg.1 (U₃ i))
  obtain ⟨hsup, hA_le, hdisj, _, hli⟩ := hdec
  have hA_le_W : A ≤ W := hA_le.trans hW_lo
  have hdisj_WB : Disjoint W B := (hdisj.mono_right hW_hi).symm
  have hWB_eq : W ⊔ sideSpaceU hreg.1 U₃ = W ⊔ B := by
    rw [hsup, ← sup_assoc, sup_eq_left.2 hA_le_W]
  -- Define `γ_B : B →ₗ[ZMod 2] ZMod 2` on the basis `{v_i | i ∈ privIdx}`!
  have hB_eq : B = Submodule.span (ZMod 2)
      (Set.range fun i : {i : Fin k // i ∈ privIdx} => eqIndicator hreg.1 (U₃ i.1)) := by
    dsimp only [B]; congr 1; ext y; simp
  let bB : Module.Basis {i : Fin k // i ∈ privIdx} (ZMod 2) B :=
    (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hB_eq.symm)
  let γB : B →ₗ[ZMod 2] ZMod 2 :=
    bB.constr (ZMod 2) fun i => if F[(U₃ i.1).1].rel then 1 else 0
  have hγB_apply (i : {i : Fin k // i ∈ privIdx}) (hi : eqIndicator hreg.1 (U₃ i.1) ∈ B) :
      γB ⟨eqIndicator hreg.1 (U₃ i.1), hi⟩ = if F[(U₃ i.1).1].rel then 1 else 0 := by
    have hbi : bB i = ⟨eqIndicator hreg.1 (U₃ i.1), hi⟩ := by
      apply Subtype.ext; simp [bB, Module.Basis.span_apply]
    rw [← hbi, Module.Basis.constr_basis]
  -- Combine `β` on `W` and `γB` on `B` via the internal direct sum `W × B ≃ₗ W ⊔ B`!
  let fSum : W × B →ₗ[ZMod 2] ↥(W ⊔ B) :=
    { toFun := fun p => ⟨p.1.1 + p.2.1, Submodule.add_mem_sup p.1.2 p.2.2⟩
      map_add' := fun _ _ => Subtype.ext (by simp [add_add_add_comm])
      map_smul' := fun _ _ => Subtype.ext (by simp [smul_add]) }
  let eSum : (W × B) ≃ₗ[ZMod 2] ↥(W ⊔ B) :=
    LinearEquiv.ofBijective fSum
      ⟨fun ⟨⟨w₁, hw₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨w₂, hw₂⟩, ⟨b₂, hb₂⟩⟩ h => by
        have heq : w₁ + b₁ = w₂ + b₂ := congrArg Subtype.val h
        have hsub : w₁ - w₂ = b₂ - b₁ := by
          have := congrArg (· - w₂ -
            b₁) heq; simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
        have h0 : w₁ - w₂ = 0 :=
          Submodule.disjoint_def.1 hdisj_WB (w₁ - w₂) (W.sub_mem hw₁ hw₂) (hsub ▸ B.sub_mem hb₂ hb₁)
        have hw : w₁ = w₂ := sub_eq_zero.1 h0
        have hb : b₁ = b₂ := by rw [hw] at heq; exact add_left_cancel heq
        exact Prod.ext (Subtype.ext hw) (Subtype.ext hb),
       fun ⟨z, hz⟩ => by
        obtain ⟨w, hw, b, hb, rfl⟩ := Submodule.mem_sup.1 hz
        exact ⟨(⟨w, hw⟩, ⟨b, hb⟩), rfl⟩⟩
  let γ_WB : ↥(W ⊔ B) →ₗ[ZMod 2] ZMod 2 := (β.coprod γB).comp eSum.symm.toLinearMap
  let γ : ↥(W ⊔ sideSpaceU hreg.1 U₃) →ₗ[ZMod 2] ZMod 2 :=
    γ_WB.comp (LinearEquiv.ofEq _ _ hWB_eq).toLinearMap
  have hγ_W (x : AmbientSpace F) (hx : x ∈ W) :
      γ ⟨x, Submodule.mem_sup_left hx⟩ = β ⟨x, hx⟩ := by
    have he : eSum (⟨x, hx⟩, 0) = ⟨x, Submodule.mem_sup_left hx⟩ := Subtype.ext (add_zero x)
    have hsymm : eSum.symm ⟨x, Submodule.mem_sup_left hx⟩ = (⟨x, hx⟩, 0) :=
      eSum.symm_apply_eq.2 he.symm
    change (β.coprod γB) (eSum.symm ⟨x, Submodule.mem_sup_left hx⟩) = β ⟨x, hx⟩
    rw [hsymm]; simp
  have hγ_B (x : AmbientSpace F) (hx : x ∈ B) :
      γ ⟨x, hWB_eq.symm ▸ Submodule.mem_sup_right hx⟩ = γB ⟨x, hx⟩ := by
    have he : eSum (0, ⟨x, hx⟩) = ⟨x, Submodule.mem_sup_right hx⟩ := Subtype.ext (zero_add x)
    have hsymm : eSum.symm ⟨x, Submodule.mem_sup_right hx⟩ = (0, ⟨x, hx⟩) :=
      eSum.symm_apply_eq.2 he.symm
    change (β.coprod γB) (eSum.symm ⟨x, Submodule.mem_sup_right hx⟩) = γB ⟨x, hx⟩
    rw [hsymm]; simp
  refine ⟨γ, ⟨hγ_W, fun i hi => ?_⟩, ?_⟩
  · by_cases hip : i ∈ privIdx
    · have hiB : eqIndicator hreg.1 (U₃ i) ∈ B :=
        Submodule.subset_span ⟨i, hip, rfl⟩
      exact (hγ_B _ hiB).trans (hγB_apply ⟨i, hip⟩ hiB)
    · have hnot : ¬ ((∀ a : Fin k, U₁ a ≠ U₃ i) ∧ (∀ b : Fin k, U₂ b ≠ U₃ i)) := by
        simpa [privIdx] using hip
      rw [not_and_or] at hnot; push Not at hnot
      rcases hnot with ⟨a, ha⟩ | ⟨b, hb⟩
      · have hWmem : eqIndicator hreg.1 (U₃ i) ∈ W :=
          hW_lo (Submodule.mem_sup_left (Submodule.subset_span ⟨a, by dsimp only; rw [ha]⟩))
        rw [hγ_W _ hWmem]
        have := hβ1 a (ha.symm ▸ hWmem)
        simpa [ha] using this
      · have hWmem : eqIndicator hreg.1 (U₃ i) ∈ W :=
          hW_lo (Submodule.mem_sup_right (Submodule.subset_span ⟨b, by dsimp only; rw [hb]⟩))
        rw [hγ_W _ hWmem]
        have := hβ2 b (hb.symm ▸ hWmem)
        simpa [hb] using this
  · -- Uniqueness!
    intro γ' ⟨hγ'W, hγ'3⟩
    apply LinearMap.ext; intro ⟨z, hz⟩
    have hz' : z ∈ W ⊔ B := hWB_eq ▸ hz
    obtain ⟨w, hw, b, hb, rfl⟩ := Submodule.mem_sup.1 hz'
    have hsplit : (⟨w + b, hz⟩ : ↥(W ⊔ sideSpaceU hreg.1 U₃)) =
        ⟨w, Submodule.mem_sup_left hw⟩ + ⟨b, hWB_eq.symm ▸ Submodule.mem_sup_right hb⟩ :=
      Subtype.ext rfl
    rw [hsplit, map_add, map_add, hγ'W w hw, hγ_W w hw, hγ_B b hb]
    congr 1
    -- Both agree on the basis `bB` of `B`!
    have hB_le : B ≤ W ⊔ sideSpaceU hreg.1 U₃ := by
      rw [hWB_eq]; exact le_sup_right
    let res : B →ₗ[ZMod 2] ZMod 2 := γ'.comp (Submodule.inclusion hB_le)
    have hres_eq : res = γB := bB.ext fun i => by
      have hiB : eqIndicator hreg.1 (U₃ i.1) ∈ B := Submodule.subset_span ⟨i.1, i.2, rfl⟩
      have hbi : bB i = ⟨eqIndicator hreg.1 (U₃ i.1), hiB⟩ := by
        apply Subtype.ext; simp [bB, Module.Basis.span_apply]
      rw [hbi, hγB_apply i hiB]
      exact hγ'3 i.1 (hB_le hiB)
    exact congrArg (fun f : B →ₗ[ZMod 2] ZMod 2 => f ⟨b, hb⟩) hres_eq

/-- **Lemma 4.4**: For legitimate `U, U'` and `S ∈ BlockVertex k ℓ`, every linear function on
`S_U = embedU U S` respecting `H_U` has a unique extension to `S_U ⊔ H_{U'}` respecting both
`H_U` and `H_{U'}`. -/
theorem lemma_4_4_unique_extension {F : CSP Bool ℕ} (hreg : IsRegularThreeLin 5 F)
    {k ℓ : ℕ} {U U' : Fin k → Fin F.length}
    (hU : IsLegitimate F U) (hU' : IsLegitimate F U') (S : BlockVertex k ℓ)
    (ψ : ↥(S.1.map (embedU hreg.1 U)) →ₗ[ZMod 2] ZMod 2)
    (hψ : RespectsEqTuple hreg.1 U ψ) :
    ∃! γ : ↥(S.1.map (embedU hreg.1 U) ⊔ sideSpaceU hreg.1 U') →ₗ[ZMod 2] ZMod 2,
      (∀ (x : AmbientSpace F) (hx : x ∈ S.1.map (embedU hreg.1 U)),
        γ ⟨x, Submodule.mem_sup_left hx⟩ = ψ ⟨x, hx⟩) ∧
      RespectsEqTuple hreg.1 U' γ := by
  have hHU_le : sideSpaceU hreg.1 U ≤ S.1.map (embedU hreg.1 U) := by
    rw [← map_stdSideSpace_eq_sideSpaceU hreg.1 hU]; exact Submodule.map_mono S.2.1
  have hS_le : S.1.map (embedU hreg.1 U) ≤ coordSpaceU hreg.1 U := by
    rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
  exact existsUnique_extension_side hreg hU hU hU' (sup_le hHU_le hHU_le)
    (hS_le.trans le_sup_left) ψ hψ hψ


end Papers.toc_v021a010
