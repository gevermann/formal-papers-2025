module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bertrand Meyer, "The nature of loops in
   programming", arXiv:2504.08126, https://arxiv.org/abs/2504.08126. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_08126.Defs

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.OrderIsoNat

/-!
# Theory of Noetherian Relations, Limits, Seeds, and Loops

This module formalizes Section 3 (§3.1–§3.5) of Bertrand Meyer, *"The nature of loops in
programming"* (`arXiv:2504.08126`), including:

- §3.1: Characterizations of Noetherian relations and minima via chains and domains.
- §3.2: Acyclicity, irreflexivity, asymmetry, positive powers, transitive closure, and a
  counterexample + sharp repairs for composition of Noetherian relations.
- §3.3: Finitary closure (with counterexamples showing Noetherian relations need not be
  finitary and `r^{M(a)}(a)` need not consist of or capture all minima, plus König-style
  repairs for image-finite relations), properties of the limit `r·`, and the Limit Subset
  Theorem (`limit r ≤ limit s` with counterexample to literal equality `limit r = limit s`
  and sharp equality under unique minima).
- §3.4: Unified partial correctness and termination for `NoetherianLoop`, plus equivalence
  with the §2 formula `i ; (C' : b)*` restricted to the exit condition.
- §3.5: Dual ascending-chain and non-strict eventually-stationary chain variants.

## Main results

- `Papers.arxiv_2504_08126.not_isNoetherian_comp_counterexample`
- `Papers.arxiv_2504_08126.not_isFinitary_of_isNoetherian_counterexample`
- `Papers.arxiv_2504_08126.isFinitary_of_isNoetherian_of_finite_successors`
- `Papers.arxiv_2504_08126.limit_ne_of_isSeed_counterexample`
- `Papers.arxiv_2504_08126.limit_le_of_isSeed`
- `Papers.arxiv_2504_08126.limit_eq_of_isSeed_of_unique_min`
- `Papers.arxiv_2504_08126.NoetherianLoop.termination`
- `Papers.arxiv_2504_08126.NoetherianLoop.correctness`
- `Papers.arxiv_2504_08126.isNoetherian_strictPart_iff_eventually_stationary`
-/

public section

namespace Papers.arxiv_2504_08126

universe u

variable {α : Type u}

/-! ### Section 3.1: Chains and minima -/

/-- A relation is Noetherian iff it has no infinite descending chain `f 0 > f 1 > ...` (§3.1). -/
theorem isNoetherian_iff_no_infinite_chain {r : α → α → Prop} :
    IsNoetherian r ↔ ∀ f : ℕ → α, ¬ ∀ n, r (f n) (f (n + 1)) :=
  Relation.Terminating.iff_isEmpty_chain.trans (isEmpty_subtype _)

/-- An element is a minimum of `r` iff it does not belong to `dom r` (§3.1). -/
theorem isMinimum_iff_not_mem_dom {r : α → α → Prop} {a : α} :
    IsMinimum r a ↔ a ∉ Relation.dom r :=
  Iff.rfl

/-- An element is a minimum of `r` iff its image `r(a)` is empty (§3.1). -/
theorem isMinimum_iff_successors_empty {r : α → α → Prop} {a : α} :
    IsMinimum r a ↔ Relation.successors r a = ∅ :=
  (Relation.normal_iff r a).trans
    (Set.eq_empty_iff_forall_notMem (s := Relation.successors r a)).symm

/-- Characterization of the transitive closure `r+` as the union of positive powers `r^n` (§2). -/
theorem transGen_iff_exists_relatesInSteps_pos {r : α → α → Prop} {a b : α} :
    Relation.TransGen r a b ↔ ∃ n > 0, Relation.RelatesInSteps r a b n := by
  constructor
  · intro h
    induction h with
    | single hab => exact ⟨1, Nat.one_pos, Relation.RelatesInSteps.single hab⟩
    | tail _ hbc ih =>
      obtain ⟨n, hn, hsteps⟩ := ih
      exact ⟨n + 1, Nat.succ_pos n, Relation.RelatesInSteps.tail _ _ _ n hsteps hbc⟩
  · rintro ⟨n, hn, hsteps⟩
    cases n with
    | zero => exact absurd hn (Nat.lt_irrefl 0)
    | succ k =>
      obtain ⟨c, hkc, hcb⟩ := hsteps.succ
      exact Relation.TransGen.tail'_iff.mpr ⟨c, hkc.reflTransGen, hcb⟩

/-! ### Section 3.2: Properties of Noetherian relations -/

/-- Every Noetherian relation is acyclic (§3.2, bullet 1). -/
theorem IsNoetherian.acyclic {r : α → α → Prop} (hr : IsNoetherian r) : Relation.Acyclic r :=
  hr.to_acyclic

/-- The usual strict order `>` on `ℤ` is acyclic (§3.2, bullet 1). -/
theorem acyclic_int_gt : Relation.Acyclic ((· > ·) : ℤ → ℤ → Prop) := by
  have hgt : ∀ {a b : ℤ}, Relation.TransGen (· > ·) a b → a > b := by
    intro a b h
    induction h with
    | single hab => exact hab
    | tail _ hbc ih => exact lt_trans hbc ih
  exact ⟨fun a h ↦ lt_irrefl a (hgt h)⟩

/-- Not every acyclic relation is Noetherian: `>` on `ℤ` admits an infinite descending chain
(§3.2, bullet 1). -/
theorem not_isNoetherian_int_gt : ¬ IsNoetherian ((· > ·) : ℤ → ℤ → Prop) := by
  rw [isNoetherian_iff_no_infinite_chain]
  push Not
  refine ⟨fun n ↦ -(n : ℤ), fun n ↦ ?_⟩
  dsimp only
  omega

/-- Every Noetherian relation is irreflexive (§3.2, bullet 2). -/
theorem IsNoetherian.irrefl {r : α → α → Prop} (hr : IsNoetherian r) : Std.Irrefl r :=
  ⟨fun a haa ↦ hr.acyclic.irrefl a (Relation.TransGen.single haa)⟩

/-- Every Noetherian relation is asymmetric (§3.2, bullet 2). -/
theorem IsNoetherian.asymm {r : α → α → Prop} (hr : IsNoetherian r) : Std.Asymm r :=
  ⟨fun a _ hab hba ↦
    hr.acyclic.irrefl a (Relation.TransGen.tail (Relation.TransGen.single hab) hba)⟩

/-- Every positive power `r^n` (`n > 0`) of a Noetherian relation is Noetherian (§3.2, bullet 3). -/
theorem IsNoetherian.pow {r : α → α → Prop} (hr : IsNoetherian r) {n : ℕ} (hn : 0 < n) :
    IsNoetherian (fun a b ↦ Relation.RelatesInSteps r a b n) := by
  apply hr.to_transGen.of_le
  intro a b hab
  exact transGen_iff_exists_relatesInSteps_pos.mpr ⟨n, hn, hab⟩

/-- The transitive closure `r+` of a Noetherian relation is Noetherian (§3.2, bullet 3). -/
theorem IsNoetherian.transGen {r : α → α → Prop} (hr : IsNoetherian r) :
    IsNoetherian (Relation.TransGen r) :=
  hr.to_transGen

/-- The transitive closure of an acyclic relation is a strict partial order (§3.2, bullet 3). -/
theorem isStrictOrder_transGen_of_acyclic {r : α → α → Prop} (ha : Relation.Acyclic r) :
    IsStrictOrder α (Relation.TransGen r) where
  irrefl := ha.irrefl
  trans _ _ _ := Relation.TransGen.trans

/-- The transitive closure of a Noetherian relation is a Noetherian strict order (§3.2, bullet 3).
-/
theorem isNoetherianOrder_transGen {r : α → α → Prop} (hr : IsNoetherian r) :
    IsNoetherianOrder (Relation.TransGen r) :=
  isNoetherianOrder_iff.mpr ⟨isStrictOrder_transGen_of_acyclic hr.acyclic, hr.transGen⟩

/-- The reflexive closure `a > a' ∨ a = a'` of a strict partial order is a non-strict partial
order (§3.2 reminder). -/
theorem isPartialOrder_reflGen_of_isStrictOrder {r : α → α → Prop} (hs : IsStrictOrder α r) :
    IsPartialOrder α (Relation.ReflGen r) where
  refl _ := Relation.ReflGen.refl
  trans a b c hab hbc := by
    cases hab with
    | refl => exact hbc
    | single hab =>
      cases hbc with
      | refl => exact Relation.ReflGen.single hab
      | single hbc => exact Relation.ReflGen.single (hs.trans a b c hab hbc)
  antisymm a b hab hba := by
    cases hab with
    | refl => rfl
    | single hab =>
      cases hba with
      | refl => rfl
      | single hba => exact absurd (hs.trans a b a hab hba) (hs.irrefl a)

/-- Counterexample refuting the literal claim of §3.2 (bullet 4) and §4 (`[COMPOSE]`) that the
composition of two Noetherian relations is Noetherian: on `Fin 2`, `r = {(0, 1)}` and
`s = {(1, 0)}` are both Noetherian strict orders, yet `r ; s` has a self-loop at `0` and is not
Noetherian. -/
theorem not_isNoetherian_comp_counterexample :
    ∃ r s : Fin 2 → Fin 2 → Prop,
      IsNoetherianOrder r ∧ IsNoetherianOrder s ∧ ¬ IsNoetherian (Relation.Comp r s) := by
  refine ⟨fun a b ↦ a = 0 ∧ b = 1, fun a b ↦ a = 1 ∧ b = 0, ?_, ?_, ?_⟩
  · rw [isNoetherianOrder_iff]
    refine ⟨{ irrefl := fun _ ⟨h0, h1⟩ ↦ absurd (h0.symm.trans h1) (by decide)
              trans := fun _ _ _ ⟨_, hb1⟩ ⟨hb0, _⟩ ↦ absurd (hb0.symm.trans hb1) (by decide) },
      ?_⟩
    rw [isNoetherian_iff_no_infinite_chain]
    intro f hf
    exact absurd ((hf 1).1.symm.trans (hf 0).2) (by decide)
  · rw [isNoetherianOrder_iff]
    refine ⟨{ irrefl := fun _ ⟨h1, h0⟩ ↦ absurd (h0.symm.trans h1) (by decide)
              trans := fun _ _ _ ⟨_, hb0⟩ ⟨hb1, _⟩ ↦ absurd (hb0.symm.trans hb1) (by decide) },
      ?_⟩
    rw [isNoetherian_iff_no_infinite_chain]
    intro f hf
    exact absurd ((hf 0).2.symm.trans (hf 1).1) (by decide)
  · rw [isNoetherian_iff_no_infinite_chain]
    push Not
    exact ⟨fun _ ↦ 0, fun _ ↦ ⟨1, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩

/-- Repair 1 of `[COMPOSE]`: if `r ∪ s` is Noetherian, then `r ; s` is Noetherian. -/
theorem isNoetherian_comp_of_sup {r s : α → α → Prop} (h : IsNoetherian (r ⊔ s)) :
    IsNoetherian (Relation.Comp r s) := by
  apply h.transGen.of_le
  rintro a c ⟨b, hab, hbc⟩
  exact Relation.TransGen.tail (Relation.TransGen.single (Or.inl hab)) (Or.inr hbc)

/-- Repair 2 of `[COMPOSE]`: if `r` and `s` are both contained in a common Noetherian strict
order `u`, then `r ; s` is Noetherian. -/
theorem isNoetherian_comp_of_le_order {r s u : α → α → Prop}
    (hu : IsNoetherianOrder u) (hr : r ≤ u) (hs : s ≤ u) :
    IsNoetherian (Relation.Comp r s) := by
  apply hu.noetherian.of_le
  rintro a c ⟨b, hab, hbc⟩
  exact hu.strict.trans a b c (hr a b hab) (hs b c hbc)

private lemma commute_reflTransGen {r s : α → α → Prop}
    (hcomm : Relation.Comp s r ≤ Relation.Comp r s) {x y w : α}
    (hxy : Relation.ReflTransGen s x y) (hyw : r y w) :
    ∃ x', r x x' ∧ Relation.ReflTransGen s x' w := by
  induction hxy generalizing w with
  | refl => exact ⟨w, hyw, Relation.ReflTransGen.refl⟩
  | tail _ hstep ih =>
    obtain ⟨u, hru, hsu⟩ := hcomm _ _ ⟨_, hstep, hyw⟩
    obtain ⟨x', hrx', hx'u⟩ := ih hru
    exact ⟨x', hrx', Relation.ReflTransGen.tail hx'u hsu⟩

/-- Repair 3 of `[COMPOSE]` (quasi-commutation): if `r` is Noetherian and `s ; r ⊆ r ; s`, then
`r ; s` is Noetherian. -/
theorem isNoetherian_comp_of_commute {r s : α → α → Prop}
    (hr : IsNoetherian r) (hcomm : Relation.Comp s r ≤ Relation.Comp r s) :
    IsNoetherian (Relation.Comp r s) := by
  have aux : ∀ x, Relation.SN r x →
      ∀ y, Relation.ReflTransGen s x y → Relation.SN (Relation.Comp r s) y := by
    intro x hx
    induction hx with
    | intro x _ ih =>
      intro y hxy
      refine Relation.SN.intro fun z hcomp ↦ ?_
      obtain ⟨w, hyw, hwz⟩ := hcomp
      obtain ⟨x', hrx', hx'w⟩ := commute_reflTransGen hcomm hxy hyw
      exact ih x' hrx' z (Relation.ReflTransGen.tail hx'w hwz)
  exact Relation.Terminating.iff_forall_sn.mpr fun a ↦
    aux a (hr.apply a) a Relation.ReflTransGen.refl

/-! ### Section 3.3: Finitary closure, limits, and the Limit Subset Theorem -/

/-- Every transitive relation is finitary with uniform height bound `M = 1`. -/
theorem isFinitary_of_isTrans {r : α → α → Prop} (ht : IsTrans α r) : IsFinitary r := by
  rw [isFinitary_iff]
  intro a
  refine ⟨1, fun b ↦ ⟨fun h ↦ ?_, fun ⟨_, _, hm⟩ ↦ hm.reflTransGen⟩⟩
  induction h with
  | refl => exact (Relation.RelatesWithinSteps.refl a).mono (Nat.zero_le 1)
  | tail _ hbc ih =>
    obtain ⟨m, hm, hsteps⟩ := ih
    cases m with
    | zero =>
      rw [Relation.RelatesInSteps.zero_iff] at hsteps
      subst hsteps
      exact Relation.RelatesWithinSteps.single hbc
    | succ k =>
      have hk : k = 0 := by omega
      subst hk
      obtain ⟨t', h0, hstep⟩ := hsteps.succ
      rw [Relation.RelatesInSteps.zero_iff] at h0
      subst h0
      exact Relation.RelatesWithinSteps.single (ht.trans a _ _ hstep hbc)

/-- `>` on `ℕ` is finitary (§3.3). -/
theorem isFinitary_nat_gt : IsFinitary ((· > ·) : ℕ → ℕ → Prop) :=
  isFinitary_of_isTrans ⟨fun _ _ _ hab hbc ↦ lt_trans hbc hab⟩

/-- Because `>` on `ℤ` is transitive, `>` on `ℤ` is actually finitary with `M = 1` (clarifying
the §3.3 prose remark; the non-finitary relation on `ℤ` is predecessor `a = b + 1`). -/
theorem isFinitary_int_gt : IsFinitary ((· > ·) : ℤ → ℤ → Prop) :=
  isFinitary_of_isTrans ⟨fun _ _ _ hab hbc ↦ lt_trans hbc hab⟩

/-- The predecessor step relation `a = b + 1` on `ℕ` is finitary with `M(a) = a`. -/
theorem isFinitary_nat_pred : IsFinitary (fun a b : ℕ ↦ a = b + 1) := by
  rw [isFinitary_iff]
  intro a
  refine ⟨a, fun b ↦ ⟨fun h ↦ ?_, fun ⟨_, _, hm⟩ ↦ hm.reflTransGen⟩⟩
  obtain ⟨m, hm⟩ := h.relatesInSteps
  have hadd : ∀ x y k, Relation.RelatesInSteps (fun a b : ℕ ↦ a = b + 1) x y k →
      x = y + k := by
    intro x y k h
    induction h with
    | refl => simp
    | tail _ _ _ _ hstep ih => omega
  have := hadd a b m hm
  exact ⟨m, by omega, hm⟩

/-- The predecessor step relation `a = b + 1` on `ℤ` is not finitary (repaired non-finitary
example on `ℤ` for §3.3). -/
theorem not_isFinitary_int_pred : ¬ IsFinitary (fun a b : ℤ ↦ a = b + 1) := by
  rw [isFinitary_iff]
  intro hf
  obtain ⟨M, hM⟩ := hf 0
  have hstep : ∀ k : ℕ, Relation.RelatesInSteps (fun a b : ℤ ↦ a = b + 1) 0 (-(k : ℤ)) k := by
    intro k
    induction k with
    | zero => exact Relation.RelatesInSteps.refl 0
    | succ k ih =>
      refine Relation.RelatesInSteps.tail 0 (-(k : ℤ)) (-((k + 1 : ℕ) : ℤ)) k ih ?_
      omega
  have hreach : Relation.ReflTransGen (fun a b : ℤ ↦ a = b + 1) 0 (-((M + 1 : ℕ) : ℤ)) :=
    (hstep (M + 1)).reflTransGen
  obtain ⟨m, hmle, hm⟩ := (hM _).mp hreach
  have heq : ∀ x y k, Relation.RelatesInSteps (fun a b : ℤ ↦ a = b + 1) x y k →
      x = y + (k : ℤ) := by
    intro x y k h
    induction h with
    | refl => simp
    | tail _ _ _ _ hstep' ih => omega
  have := heq _ _ _ hm
  omega

/-- Auxiliary infinitely branching tree relation on `Option (ℕ × ℕ)`:
`none → some (k, k)` for every `k : ℕ`, and `some (k, m + 1) → some (k, m)`. -/
private def branchTreeRel : Option (ℕ × ℕ) → Option (ℕ × ℕ) → Prop
  | none, some (k, m) => k = m
  | some (k, m + 1), some (k', m') => k = k' ∧ m = m'
  | _, _ => False

private lemma branchTreeRel_steps_some {k m n : ℕ} {y : Option (ℕ × ℕ)}
    (h : Relation.RelatesInSteps branchTreeRel (some (k, m)) y n) :
    ∃ m', y = some (k, m') ∧ m = m' + n := by
  induction h with
  | refl => exact ⟨m, rfl, by simp⟩
  | tail _ t'' _ _ hstep ih =>
    obtain ⟨m₁, rfl, hm₁⟩ := ih
    cases m₁ with
    | zero => cases t'' <;> simp [branchTreeRel] at hstep
    | succ m₂ =>
      cases t'' with
      | none => simp [branchTreeRel] at hstep
      | some p =>
        rcases p with ⟨k', m'⟩
        simp only [branchTreeRel] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        exact ⟨m₂, rfl, by omega⟩

private lemma branchTreeRel_steps_none_zero {k : ℕ} {n : ℕ}
    (h : Relation.RelatesInSteps branchTreeRel none (some (k, 0)) n) :
    n = k + 1 := by
  cases n with
  | zero => simp at h
  | succ j =>
    obtain ⟨t', h0, hj⟩ := h.succ'
    cases t' with
    | none => simp [branchTreeRel] at h0
    | some p =>
      rcases p with ⟨k₁, m₁⟩
      simp only [branchTreeRel] at h0
      subst h0
      obtain ⟨m', heq, hsum⟩ := branchTreeRel_steps_some hj
      injection heq with hp
      injection hp with hk hm
      subst hk hm
      omega

private lemma branchTreeRel_reaches_zero (k : ℕ) :
    Relation.ReflTransGen branchTreeRel none (some (k, 0)) := by
  have down : ∀ m : ℕ, Relation.ReflTransGen branchTreeRel (some (k, m)) (some (k, 0)) := by
    intro m
    induction m with
    | zero => exact Relation.ReflTransGen.refl
    | succ m ih =>
      have hstep : branchTreeRel (some (k, m + 1)) (some (k, m)) := ⟨rfl, rfl⟩
      exact Relation.ReflTransGen.head hstep ih
  have hroot : branchTreeRel none (some (k, k)) := rfl
  exact Relation.ReflTransGen.head hroot (down k)

/-- Counterexample refuting the literal §3.3 claim that every Noetherian relation is finitary:
the infinitely branching tree `branchTreeRel` on `Option (ℕ × ℕ)` is Noetherian, yet has chains of
arbitrarily large finite length starting from `none`, so no finite union `⋃_{0 ≤ i ≤ M} r^i`
covers `r*(none)`. -/
theorem not_isFinitary_of_isNoetherian_counterexample :
    ∃ (β : Type) (r : β → β → Prop), IsNoetherian r ∧ ¬ IsFinitary r := by
  refine ⟨Option (ℕ × ℕ), branchTreeRel, ?_, ?_⟩
  · have hsn_some : ∀ k m, Relation.SN branchTreeRel (some (k, m)) := by
      intro k m
      induction m with
      | zero =>
        refine Relation.SN.intro fun y hy ↦ ?_
        cases y <;> simp [branchTreeRel] at hy
      | succ m ih =>
        refine Relation.SN.intro fun y hy ↦ ?_
        cases y with
        | none => simp [branchTreeRel] at hy
        | some p =>
          rcases p with ⟨k', m'⟩
          simp only [branchTreeRel] at hy
          rcases hy with ⟨rfl, rfl⟩
          exact ih
    refine Relation.Terminating.iff_forall_sn.mpr fun x ↦ ?_
    cases x with
    | some p => exact hsn_some p.1 p.2
    | none =>
      refine Relation.SN.intro fun y hy ↦ ?_
      cases y with
      | none => simp [branchTreeRel] at hy
      | some p => exact hsn_some p.1 p.2
  · rw [isFinitary_iff]
    intro hf
    obtain ⟨M, hM⟩ := hf none
    obtain ⟨m, hmle, hm⟩ := (hM (some (M, 0))).mp (branchTreeRel_reaches_zero M)
    have hEq := branchTreeRel_steps_none_zero hm
    omega

/-- Repair of the §3.3 height claim: for any Noetherian relation that is finitely branching
(`(r(x)).Finite` for all `x`), every element `a` admits a finite upper bound `M` on the length of
all chains starting at `a`. -/
theorem exists_chain_bound_of_isNoetherian_of_finite_successors {r : α → α → Prop}
    (hr : IsNoetherian r) (hfin : ∀ x, (Relation.successors r x).Finite) :
    ∀ a, ∃ M : ℕ, ∀ b n, Relation.RelatesInSteps r a b n → n ≤ M := by
  classical
  intro a
  induction hr.apply a with
  | intro x _ ih =>
    choose f hf using fun y : {y // r x y} ↦ ih y.1 y.2
    let s : Finset α := (hfin x).toFinset
    let M : ℕ := s.sup fun y ↦ if h : r x y then f ⟨y, h⟩ + 1 else 0
    refine ⟨M, fun b n hn ↦ ?_⟩
    cases n with
    | zero => exact Nat.zero_le M
    | succ k =>
      obtain ⟨y, hxy, hyb⟩ := hn.succ'
      have hle : k ≤ f ⟨y, hxy⟩ := hf ⟨y, hxy⟩ b k hyb
      have hmem : y ∈ s := (hfin x).mem_toFinset.mpr hxy
      have hsup : (if h : r x y then f ⟨y, h⟩ + 1 else 0) ≤ M :=
        Finset.le_sup (f := fun z ↦ if h : r x z then f ⟨z, h⟩ + 1 else 0) hmem
      simp only [hxy, ↓reduceDIte] at hsup
      omega

/-- Repair of §3.3: every finitely branching (in particular, finite) Noetherian relation is
finitary. -/
theorem isFinitary_of_isNoetherian_of_finite_successors {r : α → α → Prop}
    (hr : IsNoetherian r) (hfin : ∀ x, (Relation.successors r x).Finite) : IsFinitary r := by
  rw [isFinitary_iff]
  intro a
  obtain ⟨M, hM⟩ := exists_chain_bound_of_isNoetherian_of_finite_successors hr hfin a
  refine ⟨M, fun b ↦ ⟨fun h ↦ ?_, fun ⟨_, _, hm⟩ ↦ hm.reflTransGen⟩⟩
  obtain ⟨n, hn⟩ := h.relatesInSteps
  exact ⟨n, hM b n hn, hn⟩

/-- Counterexample refuting the literal §3.3 claim that `r^{M(a)}(a) ∩ dom r = ∅` for the
finitary closure height `M(a)`: for the strict order `>` on `Fin 3`, the minimal finitary bound
at `2` is `M = 1`, yet `1 ∈ r¹(2) ∩ dom r`. -/
theorem not_disjoint_pow_dom_counterexample :
    let r : Fin 3 → Fin 3 → Prop := (· > ·)
    IsNoetherianOrder r ∧
      (∀ b, Relation.ReflTransGen r 2 b ↔ Relation.RelatesWithinSteps r 2 b 1) ∧
      (¬ ∀ b, Relation.ReflTransGen r 2 b ↔ Relation.RelatesWithinSteps r 2 b 0) ∧
      ∃ y, Relation.RelatesInSteps r 2 y 1 ∧ y ∈ Relation.dom r := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isNoetherianOrder_iff]
    refine ⟨{ irrefl := fun _ h ↦ lt_irrefl _ h
              trans := fun _ _ _ h₁ h₂ ↦ lt_trans h₂ h₁ }, ?_⟩
    exact WellFounded.onFun (f := Fin.val) Nat.lt_wfRel.wf
  · intro b
    constructor
    · intro h
      have hle : b ≤ 2 := by
        induction h with
        | refl => exact le_rfl
        | tail _ hbc ih => exact le_trans (le_of_lt hbc) ih
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact (Relation.RelatesWithinSteps.refl 2).mono (Nat.zero_le 1)
      · exact Relation.RelatesWithinSteps.single hlt
    · rintro ⟨_, _, hm⟩
      exact hm.reflTransGen
  · intro h
    have hreach : Relation.ReflTransGen ((· > ·) : Fin 3 → Fin 3 → Prop) 2 1 :=
      Relation.ReflTransGen.single (by decide)
    have h0 := (h 1).mp hreach
    rw [Relation.RelatesWithinSteps.zero_iff] at h0
    exact absurd h0 (by decide)
  · exact ⟨1, Relation.RelatesInSteps.single (by decide), ⟨0, by decide⟩⟩

/-- Auxiliary 4-element DAG `0 → 1`, `0 → 2 → 3` with two minima at different depths. -/
private def forkDagRel (a b : Fin 4) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 3)

/-- Counterexample refuting the literal §3.3 characterization of the limit as `r^{M(a)}(a)` even
when `M(a)` is the maximum chain length from `a`: in the 4-element Noetherian DAG
`0 → 1`, `0 → 2 → 3`, the maximum chain length from `0` is `2`, `1` is a minimum reachable from
`0`, yet `1 ∉ r²(0)`. -/
theorem pow_maxHeight_misses_min_counterexample :
    ∃ r : Fin 4 → Fin 4 → Prop,
      IsNoetherian r ∧
      (∀ b n, Relation.RelatesInSteps r 0 b n → n ≤ 2) ∧
      (∃ b, Relation.RelatesInSteps r 0 b 2) ∧
      limit r 0 1 ∧ ¬ Relation.RelatesInSteps r 0 1 2 := by
  refine ⟨forkDagRel, ?_, ?_, ?_, ?_, ?_⟩
  · have hlt : ∀ a b, forkDagRel a b → a.val < b.val := by
      intro a b h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hwf : WellFounded (fun a b : Fin 4 ↦ 4 - a.val < 4 - b.val) :=
      InvImage.wf (fun x : Fin 4 ↦ 4 - x.val) Nat.lt_wfRel.wf
    refine WellFounded.mono hwf ?_
    intro a b hab
    have := hlt b a hab
    omega
  · intro b n hn
    cases n with
    | zero => omega
    | succ k =>
      obtain ⟨c, h0c, hcb⟩ := hn.succ'
      cases k with
      | zero => omega
      | succ j =>
        obtain ⟨d, hcd, hdb⟩ := hcb.succ'
        cases j with
        | zero => omega
        | succ i =>
          obtain ⟨e, hde, _⟩ := hdb.succ'
          rcases h0c with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h02, _⟩
          · rcases hcd with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (by decide)
          · rcases hcd with ⟨h2, _⟩ | ⟨h2, _⟩ | ⟨_, rfl⟩
            · exact absurd h2 (by decide)
            · exact absurd h2 (by decide)
            · rcases hde with ⟨h3, _⟩ | ⟨h3, _⟩ | ⟨h3, _⟩ <;> exact absurd h3 (by decide)
          · exact absurd h02 (by decide)
  · exact ⟨3, Relation.RelatesInSteps.tail 0 2 3 1
      (Relation.RelatesInSteps.single (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  · rw [limit_iff]
    refine ⟨Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩), ?_⟩
    rintro ⟨y, hy⟩
    rcases hy with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (by decide)
  · intro h
    obtain ⟨c, h0c, hc1⟩ := h.succ'
    obtain ⟨d, hcd, hd1⟩ := hc1.succ'
    rw [Relation.RelatesInSteps.zero_iff] at hd1
    subst hd1
    rcases h0c with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h02, _⟩
    · rcases hcd with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (by decide)
    · rcases hcd with ⟨h2, _⟩ | ⟨h2, _⟩ | ⟨_, h13⟩
      · exact absurd h2 (by decide)
      · exact absurd h2 (by decide)
      · exact absurd h13 (by decide)
    · exact absurd h02 (by decide)

/-! #### Properties of the repaired limit `limit r` (§3.3) -/

/-- Every minimum of `r` is also a minimum of `r+` (§3.3). -/
theorem IsMinimum.transGen {r : α → α → Prop} {m : α} (hm : IsMinimum r m) :
    IsMinimum (Relation.TransGen r) m := by
  rintro ⟨y, hy⟩
  rcases Relation.TransGen.head'_iff.mp hy with ⟨z, hmz, _⟩
  exact hm ⟨z, hmz⟩

/-- Every output of `limit r` is a minimum of both `r` and `r+` (§3.3). -/
theorem limit_isMinimum_transGen {r : α → α → Prop} {a m : α} (h : limit r a m) :
    IsMinimum (Relation.TransGen r) m :=
  (limit_isMinimum h).transGen

/-- Every minimum of `r` is related to itself by `limit r`. -/
theorem limit_self_of_isMinimum {r : α → α → Prop} {m : α} (hm : IsMinimum r m) :
    limit r m m :=
  limit_iff.mpr ⟨Relation.ReflTransGen.refl, hm⟩

/-- From a minimum of `r`, `limit r` can only yield that same minimum. -/
theorem limit_eq_of_isMinimum {r : α → α → Prop} {a b : α}
    (ha : IsMinimum r a) (hab : limit r a b) : a = b :=
  ha.reflTransGen_eq (limit_le_reflTransGen r a b hab)

/-- `limit r` is transitive (note that the paper remarked `r·` is not transitive in general,
whereas for `limit r a m ↔ r*(a, m) ∧ Normal r m`, transitivity always holds). -/
theorem limit_trans {r : α → α → Prop} {a b c : α} (hab : limit r a b) (hbc : limit r b c) :
    limit r a c := by
  have hEq : b = c := limit_eq_of_isMinimum (limit_isMinimum hab) hbc
  rwa [← hEq]

/-- Composition idempotence of the limit: `r· ; r· = r·` (§3.3). -/
theorem comp_limit_self (r : α → α → Prop) :
    Relation.Comp (limit r) (limit r) = limit r := by
  ext a c
  constructor
  · rintro ⟨b, hab, hbc⟩
    exact limit_trans hab hbc
  · intro hac
    exact ⟨c, hac, limit_self_of_isMinimum (limit_isMinimum hac)⟩

/-- Every chain in the irreflexive part of `limit r` has length at most `1` (§3.3). -/
theorem limit_irrefl_no_two_step {r : α → α → Prop} {a b c : α}
    (hab : limit r a b ∧ a ≠ b) (hbc : limit r b c ∧ b ≠ c) : False :=
  hbc.2 (limit_eq_of_isMinimum (limit_isMinimum hab.1) hbc.1)

/-- The irreflexive part of `limit r` is a Noetherian strict order (§3.3). -/
theorem isNoetherianOrder_limit_irrefl (r : α → α → Prop) :
    IsNoetherianOrder (fun a b ↦ limit r a b ∧ a ≠ b) := by
  rw [isNoetherianOrder_iff]
  refine ⟨{ irrefl := fun _ h ↦ h.2 rfl
            trans := fun _ _ _ hab hbc ↦ (limit_irrefl_no_two_step hab hbc).elim }, ?_⟩
  rw [isNoetherian_iff_no_infinite_chain]
  intro f hf
  exact limit_irrefl_no_two_step (hf 0) (hf 1)

/-- Whenever `r` is Noetherian, every element reaches at least one minimum via `limit r` (§3.3). -/
theorem limit_exists_of_isNoetherian {r : α → α → Prop} (hr : IsNoetherian r) (a : α) :
    ∃ m, limit r a m := by
  obtain ⟨m, hm1, hm2⟩ := hr.to_normalizing a
  exact ⟨m, limit_iff.mpr ⟨hm1, hm2⟩⟩

/-- For a deterministic relation `r`, `limit r` is deterministic (§3.3). -/
theorem limit_isDeterministic {r : α → α → Prop} (hdet : IsDeterministic r) :
    IsDeterministic (limit r) := by
  rw [isDeterministic_iff]
  intro a m₁ m₂ h₁ h₂
  rcases limit_iff.mp h₁ with ⟨hr₁, hm₁⟩
  rcases limit_iff.mp h₂ with ⟨hr₂, hm₂⟩
  clear h₁ h₂
  induction hr₁ using Relation.ReflTransGen.head_induction_on with
  | refl => exact hm₁.reflTransGen_eq hr₂
  | head hab _ ih =>
    cases hr₂ using Relation.ReflTransGen.head_induction_on with
    | refl => exact absurd ⟨_, hab⟩ hm₂
    | head hac hcm =>
      have hbc := isDeterministic_iff.mp hdet _ _ _ hab hac
      subst hbc
      exact ih hcm

/-- For a deterministic Noetherian relation, every element has a unique limit (§3.3). -/
theorem limit_existsUnique_of_isNoetherian_of_isDeterministic {r : α → α → Prop}
    (hr : IsNoetherian r) (hdet : IsDeterministic r) (a : α) :
    ∃! m, limit r a m := by
  obtain ⟨m, hm⟩ := limit_exists_of_isNoetherian hr a
  exact ⟨m, hm, fun m' hm' ↦ isDeterministic_iff.mp (limit_isDeterministic hdet) a m' m hm' hm⟩

/-- Reconciliation with `r^{M(a)}(a)`: if every chain from `a` has length `≤ M`, and every
reachable minimum from `a` lies at distance `M` (uniform height), then `limit r a m` coincides
with `RelatesInSteps r a m M`. -/
theorem limit_iff_pow_of_uniform_height {r : α → α → Prop} {a : α} {M : ℕ}
    (hbound : ∀ b n, Relation.RelatesInSteps r a b n → n ≤ M)
    (hunif : ∀ m, limit r a m → Relation.RelatesInSteps r a m M) :
    ∀ m, limit r a m ↔ Relation.RelatesInSteps r a m M := by
  intro m
  refine ⟨hunif m, fun hsteps ↦ limit_iff.mpr ⟨hsteps.reflTransGen, ?_⟩⟩
  rintro ⟨y, hmy⟩
  have hM1 := hbound y (M + 1) (Relation.RelatesInSteps.tail a m y M hsteps hmy)
  omega

/-- Counterexample refuting the literal equality `r· = s·` in the §3.3 Limit Subset Theorem:
on `Fin 3`, `s = {(0, 1), (0, 2)}` and `r = {(0, 1)}` are both finite Noetherian strict orders,
`r` is a seed of `s`, yet `limit r ≠ limit s` (and also `r¹(0) ≠ s¹(0)` with `M(0) = 1`). -/
theorem limit_ne_of_isSeed_counterexample :
    ∃ r s : Fin 3 → Fin 3 → Prop,
      IsNoetherianOrder r ∧ IsNoetherianOrder s ∧ IsSeed r s ∧
      limit r ≠ limit s ∧ ¬ limit r 0 2 ∧ limit s 0 2 := by
  let r : Fin 3 → Fin 3 → Prop := fun a b ↦ a = 0 ∧ b = 1
  let s : Fin 3 → Fin 3 → Prop := fun a b ↦ a = 0 ∧ (b = 1 ∨ b = 2)
  have hs02 : limit s 0 2 := by
    rw [limit_iff]
    refine ⟨Relation.ReflTransGen.single ⟨rfl, Or.inr rfl⟩, ?_⟩
    rintro ⟨_, h20, _⟩
    exact absurd h20 (by decide)
  have hnotr02 : ¬ limit r 0 2 := by
    intro hr02
    have hreach := limit_le_reflTransGen r 0 2 hr02
    cases hreach using Relation.ReflTransGen.head_induction_on with
    | head h0b hb2 =>
      rcases h0b with ⟨_, rfl⟩
      cases hb2 using Relation.ReflTransGen.head_induction_on with
      | head h1c _ => exact absurd h1c.1 (by decide)
  refine ⟨r, s, ?_, ?_, ?_, ?_, hnotr02, hs02⟩
  · rw [isNoetherianOrder_iff]
    refine ⟨{ irrefl := fun _ ⟨h0, h1⟩ ↦ absurd (h0.symm.trans h1) (by decide)
              trans := fun _ _ _ ⟨_, hb1⟩ ⟨hb0, _⟩ ↦ absurd (hb0.symm.trans hb1) (by decide) },
      ?_⟩
    rw [isNoetherian_iff_no_infinite_chain]
    intro f hf
    exact absurd ((hf 1).1.symm.trans (hf 0).2) (by decide)
  · rw [isNoetherianOrder_iff]
    refine ⟨{ irrefl := fun _ ⟨h0, h12⟩ ↦ by
                rcases h12 with h1 | h2 <;> exact absurd (h0.symm.trans ‹_›) (by decide)
              trans := fun _ _ _ ⟨_, hb12⟩ ⟨hb0, _⟩ ↦ by
                rcases hb12 with h1 | h2 <;> exact absurd (hb0.symm.trans ‹_›) (by decide) },
      ?_⟩
    rw [isNoetherian_iff_no_infinite_chain]
    intro f hf
    rcases (hf 0).2 with h1 | h2 <;> exact absurd ((hf 1).1.symm.trans ‹_›) (by decide)
  · rw [isSeed_iff]
    refine ⟨fun _ _ ⟨h0, h1⟩ ↦ ⟨h0, Or.inl h1⟩, ?_⟩
    ext a
    constructor
    · rintro ⟨b, h0, h1⟩
      exact ⟨b, h0, Or.inl h1⟩
    · rintro ⟨_, h0, _⟩
      exact ⟨1, h0, rfl⟩
  · intro heq
    exact hnotr02 (heq.symm ▸ hs02)

/-- The repaired Limit Subset Theorem (§3.3): if `r` is a seed of `s`, then `r· ⊆ s·`. -/
theorem limit_le_of_isSeed {r s : α → α → Prop} (hseed : IsSeed r s) :
    limit r ≤ limit s := by
  intro a m h
  rcases limit_iff.mp h with ⟨hreach, hmin⟩
  rw [limit_iff]
  refine ⟨Relation.ReflTransGen.mono hseed.le a m hreach, ?_⟩
  rw [isMinimum_iff_not_mem_dom, ← hseed.dom_eq]
  exact hmin

/-- Sharp equality form of the Limit Subset Theorem (§3.3): if `s` is Noetherian, `r` is a seed
of `s`, and every element reaches at most one minimum of `s`, then `r· = s·`. -/
theorem limit_eq_of_isSeed_of_unique_min {r s : α → α → Prop}
    (hs : IsNoetherian s) (hseed : IsSeed r s) (huniq : IsDeterministic (limit s)) :
    limit r = limit s := by
  apply le_antisymm (limit_le_of_isSeed hseed)
  intro a m hsm
  have hr : IsNoetherian r := hs.of_le hseed.le
  obtain ⟨m', hrm'⟩ := limit_exists_of_isNoetherian hr a
  have hsm' : limit s a m' := limit_le_of_isSeed hseed a m' hrm'
  have hEq : m' = m := isDeterministic_iff.mp huniq a m' m hsm' hsm
  rwa [← hEq]

/-- The §3.3 example on `ℕ`: the predecessor relation `a = b + 1` is a seed of `>` on `ℕ`, and
both have the same limit sending every `n : ℕ` to `0`. -/
theorem limit_natPred_eq_limit_natGt :
    IsSeed (fun a b : ℕ ↦ a = b + 1) ((· > ·) : ℕ → ℕ → Prop) ∧
    limit (fun a b : ℕ ↦ a = b + 1) = limit ((· > ·) : ℕ → ℕ → Prop) ∧
    ∀ n m : ℕ, limit ((· > ·) : ℕ → ℕ → Prop) n m ↔ m = 0 := by
  have hseed : IsSeed (fun a b : ℕ ↦ a = b + 1) ((· > ·) : ℕ → ℕ → Prop) := by
    rw [isSeed_iff]
    refine ⟨fun a b h ↦ by omega, ?_⟩
    ext a
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨b, Nat.lt_succ_self b⟩
    · rintro ⟨b, hab⟩
      cases a with
      | zero => omega
      | succ k => exact ⟨k, rfl⟩
  have hchar : ∀ n m : ℕ, limit ((· > ·) : ℕ → ℕ → Prop) n m ↔ m = 0 := by
    intro n m
    rw [limit_iff]
    constructor
    · rintro ⟨_, hmin⟩
      cases m with
      | zero => rfl
      | succ k => exact absurd ⟨k, Nat.lt_succ_self k⟩ hmin
    · rintro rfl
      refine ⟨?_, fun ⟨k, hk⟩ ↦ Nat.not_lt_zero k hk⟩
      cases n with
      | zero => exact Relation.ReflTransGen.refl
      | succ k => exact Relation.ReflTransGen.single (Nat.succ_pos k)
  have hdet : IsDeterministic (limit ((· > ·) : ℕ → ℕ → Prop)) := by
    rw [isDeterministic_iff]
    intro a m₁ m₂ h₁ h₂
    rw [(hchar a m₁).mp h₁, (hchar a m₂).mp h₂]
  have hgt_noeth : IsNoetherian ((· > ·) : ℕ → ℕ → Prop) := Nat.lt_wfRel.wf
  exact ⟨hseed, limit_eq_of_isSeed_of_unique_min hgt_noeth hseed hdet, hchar⟩

/-! ### Section 3.4: Unified correctness and termination of loops -/

namespace NoetherianLoop

/-- The body of a `NoetherianLoop` is Noetherian (§3.4). -/
theorem body_isNoetherian {S : Type u} (L : NoetherianLoop S) : IsNoetherian L.bodyRel :=
  L.order_noetherian.of_le L.body_seed.le

/-- Loop refinement theorem (§3.4): `i ; b· ⊆ i ; (>·)`. -/
theorem rel_le_comp_order_limit {S : Type u} (L : NoetherianLoop S) :
    L.rel ≤ Relation.Comp L.initRel (limit L.orderRel) := by
  intro a m h
  obtain ⟨x, hix, hbm⟩ := L.rel_iff.mp h
  exact ⟨x, hix, limit_le_of_isSeed L.body_seed x m hbm⟩

/-- Loop termination theorem (§3.4): from every state in `dom i`, the loop terminates and yields
an output state. -/
theorem termination {S : Type u} (L : NoetherianLoop S) {s₀ : S}
    (hs₀ : s₀ ∈ Relation.dom L.initRel) : ∃ m, L.rel s₀ m := by
  obtain ⟨x, hx⟩ := hs₀
  obtain ⟨m, hm⟩ := limit_exists_of_isNoetherian L.body_isNoetherian x
  exact ⟨m, L.rel_iff.mpr ⟨x, hx, hm⟩⟩

/-- Unified loop correctness theorem (§3.4): every output `m` of `L.rel s₀ m` comes from an
initialized state `x ∈ X`, satisfies `x ≥ m` (in `L.orderRel*`), belongs to `X`, is a minimum of
`L.orderRel`, and satisfies the exit condition `L.exitCond`. -/
theorem correctness {S : Type u} (L : NoetherianLoop S) {s₀ m : S} (h : L.rel s₀ m) :
    ∃ x ∈ L.domain,
      L.initRel s₀ x ∧
      Relation.ReflTransGen L.orderRel x m ∧
      m ∈ L.domain ∧
      IsMinimum L.orderRel m ∧
      m ∈ L.exitCond := by
  obtain ⟨x, hix, hbm⟩ := L.rel_iff.mp h
  have hx : x ∈ L.domain := L.init_cod ⟨s₀, hix⟩
  have hord : limit L.orderRel x m := limit_le_of_isSeed L.body_seed x m hbm
  have hm_dom : m ∈ L.domain :=
    L.reflTransGen_body_mem hx (limit_le_reflTransGen L.bodyRel x m hbm)
  exact ⟨x, hx, hix, limit_le_reflTransGen L.orderRel x m hord, hm_dom, limit_isMinimum hord,
    L.mem_exitCond_iff.mpr ⟨hm_dom, limit_isMinimum hbm⟩⟩

/-- If both initialization and body are deterministic, then the loop relation is deterministic
(§2, §3.3–§3.4). -/
theorem rel_isDeterministic {S : Type u} (L : NoetherianLoop S)
    (hinit : IsDeterministic L.initRel) (hbody : IsDeterministic L.bodyRel) :
    IsDeterministic L.rel := by
  rw [isDeterministic_iff]
  intro s₀ m₁ m₂ h₁ h₂
  obtain ⟨x₁, hi₁, hb₁⟩ := L.rel_iff.mp h₁
  obtain ⟨x₂, hi₂, hb₂⟩ := L.rel_iff.mp h₂
  have hx : x₁ = x₂ := isDeterministic_iff.mp hinit s₀ x₁ x₂ hi₁ hi₂
  subst hx
  exact isDeterministic_iff.mp (limit_isDeterministic hbody) x₁ m₁ m₂ hb₁ hb₂

/-- Equivalence between the §3.4 loop formula `i ; b·` and the §2 formula `i ; (C' : b)*`
restricted to outputs satisfying the exit condition `C` (§2, §3.4). -/
theorem rel_iff_domRestrict_exit {S : Type u} (L : NoetherianLoop S) {s₀ m : S} :
    L.rel s₀ m ↔
      ∃ x, L.initRel s₀ x ∧
        Relation.ReflTransGen (domRestrict L.contCond L.bodyRel) x m ∧
        m ∈ L.exitCond := by
  constructor
  · intro h
    obtain ⟨x, hix, hbm⟩ := L.rel_iff.mp h
    rcases limit_iff.mp hbm with ⟨hreach, hmin⟩
    have hx : x ∈ L.domain := L.init_cod ⟨s₀, hix⟩
    have hm_dom : m ∈ L.domain := L.reflTransGen_body_mem hx hreach
    refine ⟨x, hix, ?_, L.mem_exitCond_iff.mpr ⟨hm_dom, hmin⟩⟩
    rwa [L.contCond_eq, domRestrict_dom]
  · rintro ⟨x, hix, hreach, hexit⟩
    rw [L.contCond_eq, domRestrict_dom] at hreach
    exact L.rel_iff.mpr ⟨x, hix, limit_iff.mpr ⟨hreach, (L.mem_exitCond_iff.mp hexit).2⟩⟩

end NoetherianLoop

/-- Non-degenerate intended-domain non-vacuity witness for `NoetherianLoop`: counting down in `ℕ`
from any `n` to `0` via predecessor inside the Noetherian order `>` on `ℕ`. -/
theorem noetherianLoop_nonvacuity_witness :
    ∃ L : NoetherianLoop ℕ,
      IsDeterministic L.initRel ∧ IsDeterministic L.bodyRel ∧
      L.rel 5 0 ∧ ∀ n m, L.rel n m ↔ m = 0 := by
  let L : NoetherianLoop ℕ := {
    domain := Set.univ
    domain_nonempty := ⟨0, trivial⟩
    order := {p | p.1 > p.2}
    order_mem := fun _ _ _ ↦ ⟨trivial, trivial⟩
    order_strict := { irrefl := fun a h ↦ lt_irrefl a h
                      trans := fun a b c h₁ h₂ ↦ lt_trans (a := c) (b := b) (c := a) h₂ h₁ }
    order_noetherian := Nat.lt_wfRel.wf
    init := {p | p.1 = p.2}
    init_cod := fun _ _ ↦ trivial
    body := {p | p.1 = p.2 + 1}
    body_seed := limit_natPred_eq_limit_natGt.1
  }
  have hrel : ∀ n m, L.rel n m ↔ m = 0 := by
    intro n m
    rw [L.rel_iff]
    change (∃ x, n = x ∧ limit (fun a b : ℕ ↦ a = b + 1) x m) ↔ m = 0
    rw [limit_natPred_eq_limit_natGt.2.1]
    constructor
    · rintro ⟨x, rfl, hx⟩
      exact (limit_natPred_eq_limit_natGt.2.2 n m).mp hx
    · rintro rfl
      exact ⟨n, rfl, (limit_natPred_eq_limit_natGt.2.2 n 0).mpr rfl⟩
  refine ⟨L, ?_, ?_, (hrel 5 0).mpr rfl, hrel⟩
  · rw [isDeterministic_iff]
    intro _ _ _ h₁ h₂
    exact h₁.symm.trans h₂
  · rw [isDeterministic_iff]
    intro _ _ _ h₁ h₂
    change _ = _ + 1 at h₁ h₂
    omega

/-! ### Section 3.5: Mathematical variants (ascending chains and non-strict orders) -/

/-- Dual variant (§3.5): `Function.swap r` is Noetherian iff `r` has no infinite ascending chain
`f 0 < f 1 < ...`. -/
theorem isNoetherian_swap_iff_no_ascending_chain {r : α → α → Prop} :
    IsNoetherian (Function.swap r) ↔ ∀ f : ℕ → α, ¬ ∀ n, r (f (n + 1)) (f n) :=
  isNoetherian_iff_no_infinite_chain

/-- Non-strict partial-order variant (§3.5, repaired): for a partial order `≤`, its strict
greater-than part `>` is Noetherian iff every infinite descending `≥`-chain is eventually
stationary (`∃ N, ∀ n ≥ N, f n = f N`). -/
theorem isNoetherian_strictPart_iff_eventually_stationary [PartialOrder α] :
    IsNoetherian ((· > ·) : α → α → Prop) ↔
      ∀ f : ℕ → α, (∀ n, f (n + 1) ≤ f n) → ∃ N, ∀ n ≥ N, f n = f N := by
  constructor
  · intro hnoeth f hf
    have _ : WellFoundedLT α := ⟨hnoeth.apply⟩
    let g : ℕ →o αᵒᵈ := ⟨fun n ↦ OrderDual.toDual (f n), by
      intro i j hij
      change f j ≤ f i
      induction hij with
      | refl => exact le_rfl
      | @step k _ ih => exact le_trans (hf k) ih⟩
    obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition g
    exact ⟨N, fun n hn ↦ (hN n hn).symm⟩
  · intro hstat
    rw [isNoetherian_iff_no_infinite_chain]
    intro f hf
    obtain ⟨N, hN⟩ := hstat f fun n ↦ le_of_lt (hf n)
    have hEq : f (N + 1) = f N := hN (N + 1) (Nat.le_succ N)
    have hlt : f (N + 1) < f N := hf N
    rw [hEq] at hlt
    exact lt_irrefl _ hlt

/-- Clarification of the §3.5 polarity slip ("no stationary chains"): any reflexive relation on a
nonempty type admits a constant (hence stationary) infinite chain. -/
theorem reflexive_has_stationary_chain {r : α → α → Prop} [Std.Refl r] [Nonempty α] :
    ∃ f : ℕ → α, (∀ n, r (f n) (f (n + 1))) ∧ ∃ N, ∀ n ≥ N, f n = f N := by
  obtain ⟨a⟩ := ‹Nonempty α›
  exact ⟨fun _ ↦ a, fun _ ↦ refl a, 0, fun _ _ ↦ rfl⟩

end Papers.arxiv_2504_08126
