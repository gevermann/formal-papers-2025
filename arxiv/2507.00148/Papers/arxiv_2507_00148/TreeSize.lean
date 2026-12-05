module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepu Benson, Balagopal Komarath, Nikhil
   Mande, Sai Soumya Nalli, Jayalal Sarma, Karteek Sreenivasaiah, "Sensitivity and Query
   Complexity under Uncertainty", arXiv:2507.00148, https://arxiv.org/abs/2507.00148. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00148.Defs
public import CslibFrontier.Computability.DecisionTree.Prune
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Decision Tree Size and Limited Uncertainty Bounds

This module formalizes Sections 5 and 6 of *Sensitivity and Query Complexity under Uncertainty*
(`arXiv:2507.00148`):

- Lemma 5.1 (`lem_lalpha`) and Theorem 1.5 (`thm_muxsize`):
  `2 * 4^n ≤ size_u(MUX_n) ≤ 4^(n+1) - 3^n` (plus the `k`-bit size lower bound remark).
- Theorem 1.6 (`thm_andsize`): `size_u(AND_n) = 2^(n+1) - 1`.
- Theorem 5.3 (`thm_pisize`): `size_u(f) ≥ m + M` (prime implicants plus prime implicates),
  and its application to `cm_{3k}` (`cmFun_uSize_lower_bound`).
- Theorem 1.7 (`thm_dttoudt`): `2 * size(f) - 1 ≤ size_u(f) ≤ 2^size(f) - 1`, with tightness
  witnessed by `PARITY_n` and `AND_n`.
- Theorem 1.9 (`thm_kbitsize`): from a Boolean decision tree of size `s` and depth `d` for `f`,
  there is a ternary decision tree computing `f̃` on inputs with at most `k` uncertain bits of
  size at most `s^(2^(k+1) - 1)` and depth at most `2^k * d`.
-/

public section

namespace Papers.arxiv_2507_00148

open Finset

/-! ## Helper: Converting Boolean Decision Trees via Pruning & Product Construction -/

/-- The product construction for `u`-subtrees (Sections 5.3 and 6): replace every `.false` leaf
of `t0` with `t1` relabeled so `.true ↦ .unknown`, and every `.true` leaf of `t0` with `t1`
relabeled so `.false ↦ .unknown`, keeping `.unknown` leaves unchanged. -/
@[expose] def TernaryTree.product {ι : Type*} (t0 t1 : TernaryTree ι K3) : TernaryTree ι K3 :=
  match t0 with
  | .leaf .unknown => .leaf .unknown
  | .leaf .false => t1.map fun v => if v = .false then .false else .unknown
  | .leaf .true => t1.map fun v => if v = .true then .true else .unknown
  | .node i a0 au a1 => .node i (a0.product t1) (au.product t1) (a1.product t1)

theorem TernaryTree.eval_product {ι : Type*} (t0 t1 : TernaryTree ι K3) (x : ι → K3) :
    (t0.product t1).eval x =
      if t0.eval x = t1.eval x then t0.eval x else .unknown := by
  induction t0 with
  | leaf v =>
    cases v <;> cases h1 : t1.eval x <;> simp [TernaryTree.product, h1]
  | node i a0 au a1 ih0 ihu ih1 =>
    simp only [TernaryTree.product, TernaryTree.eval_node]
    have hcases : x i = .false ∨ x i = .unknown ∨ x i = .true := by cases x i <;> simp
    rcases hcases with h | h | h <;> simp [h, ih0, ihu, ih1]

theorem TernaryTree.leafCount_product_le {ι : Type*} (t0 t1 : TernaryTree ι K3) :
    (t0.product t1).leafCount ≤ t0.leafCount * t1.leafCount := by
  induction t0 with
  | leaf v =>
    have hpos := t1.leafCount_pos
    cases v <;> simp [TernaryTree.product]; omega
  | node i a0 au a1 ih0 ihu ih1 =>
    simp only [TernaryTree.product, TernaryTree.leafCount_node]
    nlinarith

theorem TernaryTree.depth_product_le {ι : Type*} (t0 t1 : TernaryTree ι K3) :
    (t0.product t1).depth ≤ t0.depth + t1.depth := by
  induction t0 with
  | leaf v =>
    cases v <;> simp [TernaryTree.product]
  | node i a0 au a1 ih0 ihu ih1 =>
    simp only [TernaryTree.product, TernaryTree.depth_node]
    omega

/-- Helper: pruning a Boolean decision tree does not increase `leafCount` or `depth`. -/
theorem leafCount_prune_le {ι β : Type*} [DecidableEq ι]
    (t : Cslib.DecisionTree ι β) (ρ : Cslib.BitString.PartialAssignment ι) :
    (t.prune ρ).leafCount ≤ t.leafCount := by
  induction t generalizing ρ with
  | leaf => simp [Cslib.DecisionTree.prune]
  | node i left right ihl ihr =>
    simp only [Cslib.DecisionTree.prune, Cslib.DecisionTree.leafCount]
    cases ρ i with
    | none =>
      simp only [Cslib.DecisionTree.leafCount]
      exact Nat.add_le_add (ihl _) (ihr _)
    | some b =>
      cases b with
      | false => exact (ihl ρ).trans (Nat.le_add_right _ _)
      | true => exact (ihr ρ).trans (Nat.le_add_left _ _)

theorem depth_prune_le {ι β : Type*} [DecidableEq ι]
    (t : Cslib.DecisionTree ι β) (ρ : Cslib.BitString.PartialAssignment ι) :
    (t.prune ρ).depth ≤ t.depth := by
  induction t generalizing ρ with
  | leaf => simp [Cslib.DecisionTree.prune]
  | node i left right ihl ihr =>
    simp only [Cslib.DecisionTree.prune, Cslib.DecisionTree.depth_node]
    cases ρ i with
    | none =>
      simp only [Cslib.DecisionTree.depth_node]
      have hl := ihl (Function.update ρ i (some false))
      have hr := ihr (Function.update ρ i (some true))
      omega
    | some b =>
      cases b with
      | false => exact (ihl ρ).trans (Nat.le_succ_of_le (Nat.le_max_left _ _))
      | true => exact (ihr ρ).trans (Nat.le_succ_of_le (Nat.le_max_right _ _))

/-- A Boolean decision tree is *read-once* with respect to `ρ` if it never queries any variable
already fixed in `ρ` and never re-queries a variable along any path. -/
@[expose] def IsReadOnce {ι β : Type*} [DecidableEq ι] :
    Cslib.DecisionTree ι β → Cslib.BitString.PartialAssignment ι → Prop
  | .leaf _, _ => True
  | .node i left right, ρ =>
    ρ i = none ∧ IsReadOnce left (Function.update ρ i (some false)) ∧
      IsReadOnce right (Function.update ρ i (some true))

theorem isReadOnce_prune {ι β : Type*} [DecidableEq ι]
    (t : Cslib.DecisionTree ι β) (ρ : Cslib.BitString.PartialAssignment ι) :
    IsReadOnce (t.prune ρ) ρ := by
  induction t generalizing ρ with
  | leaf => trivial
  | node i left right ihl ihr =>
    simp only [Cslib.DecisionTree.prune]
    cases hρ : ρ i with
    | none => exact ⟨hρ, ihl _, ihr _⟩
    | some b =>
      cases b with
      | false => exact ihl ρ
      | true => exact ihr ρ

/-- `K3` agreement with a Boolean `PartialAssignment`. -/
@[expose] def K3Agrees {ι : Type*} (ρ : Cslib.BitString.PartialAssignment ι) (x : ι → K3) : Prop :=
  ∀ i b, ρ i = some b → x i = .ofBool b

/-- Full hazard-free conversion of a Boolean decision tree (Theorem 1.7 upper bound). -/
@[expose] def boolToHazardFreeTree {ι : Type*} :
    Cslib.DecisionTree ι Bool → TernaryTree ι K3
  | .leaf b => .leaf (.ofBool b)
  | .node i left right =>
    let t0 := boolToHazardFreeTree left
    let t1 := boolToHazardFreeTree right
    .node i t0 (t0.product t1) t1

private theorem eval_boolToHazardFreeTree {n : ℕ} (t : Cslib.DecisionTree (Fin n) Bool)
    (ρ : Cslib.BitString.PartialAssignment (Fin n)) (hro : IsReadOnce t ρ)
    (f : Cslib.BooleanFunction n)
    (hf : ∀ y : Cslib.BitString n, ρ.Agrees y → t.eval y = f y)
    (x : K3String n) (hx : K3Agrees ρ x) :
    (boolToHazardFreeTree t).eval x = hazardFreeExt f x := by
  induction t generalizing ρ x with
  | leaf b =>
    simp only [boolToHazardFreeTree, TernaryTree.eval_leaf]
    symm
    rw [hazardFreeExt_eq_ofBool_iff]
    intro y hy
    have hya : ρ.Agrees y := fun i c hc =>
      mem_resolutions_iff.mp hy i c (hx i c hc)
    exact (hf y hya).symm
  | node i left right ihl ihr =>
    obtain ⟨hρi, hroL, hroR⟩ := hro
    have hfL : ∀ y : Cslib.BitString n,
        Cslib.BitString.PartialAssignment.Agrees (Function.update ρ i (some false)) y →
          left.eval y = f y := fun y hy => by
      have hya : ρ.Agrees y := fun j c hj => by
        by_cases hji : j = i
        · subst hji; rw [hρi] at hj; cases hj
        · exact hy j c (by rwa [Function.update_of_ne hji])
      have hyi : y i = false := hy i false (by simp)
      have := hf y hya
      simpa [Cslib.DecisionTree.eval_node, hyi] using this
    have hfR : ∀ y : Cslib.BitString n,
        Cslib.BitString.PartialAssignment.Agrees (Function.update ρ i (some true)) y →
          right.eval y = f y := fun y hy => by
      have hya : ρ.Agrees y := fun j c hj => by
        by_cases hji : j = i
        · subst hji; rw [hρi] at hj; cases hj
        · exact hy j c (by rwa [Function.update_of_ne hji])
      have hyi : y i = true := hy i true (by simp)
      have := hf y hya
      simpa [Cslib.DecisionTree.eval_node, hyi] using this
    simp only [boolToHazardFreeTree, TernaryTree.eval_node]
    cases hxi : x i with
    | false =>
      refine ihl (Function.update ρ i (some false)) hroL hfL x fun j c hj => ?_
      by_cases hji : j = i
      · subst hji; simp only [Function.update_self, Option.some.injEq] at hj; rw [← hj, hxi]; rfl
      · exact hx j c (by rwa [Function.update_of_ne hji] at hj)
    | true =>
      refine ihr (Function.update ρ i (some true)) hroR hfR x fun j c hj => ?_
      by_cases hji : j = i
      · subst hji; simp only [Function.update_self, Option.some.injEq] at hj; rw [← hj, hxi]; rfl
      · exact hx j c (by rwa [Function.update_of_ne hji] at hj)
    | unknown =>
      rw [TernaryTree.eval_product]
      -- `left` and `right` evaluate identically on `x` and `Function.update x i b` because
      -- `ρ i = none` and `IsReadOnce` guarantees neither queries `i`!
      have hagree_upd : ∀ (b : Bool),
          K3Agrees (Function.update ρ i (some b)) (Function.update x i (.ofBool b)) :=
            fun b j c hj => by
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self, Option.some.injEq] at hj; simp [hj]
        · rw [Function.update_of_ne hji] at hj ⊢; exact hx j c hj
      have hindep : ∀ (s : Cslib.DecisionTree (Fin n) Bool)
        (σ : Cslib.BitString.PartialAssignment (Fin n))
          (z : K3String n) (v : K3),
          IsReadOnce s σ → σ i ≠ none → (boolToHazardFreeTree s).eval (Function.update z i v) =
            (boolToHazardFreeTree s).eval z := by
        intro s
        induction s with
        | leaf => intro _ _ _ _ _; rfl
        | node k l r ihll ihrr =>
          intro σ z v ⟨hσk, hl, hr⟩ hσi
          have hki : k ≠ i := fun h => hσi (h ▸ hσk)
          simp only [boolToHazardFreeTree, TernaryTree.eval_node,
            Function.update_of_ne hki]
          cases z k with
          | false =>
            exact ihll (Function.update σ k (some false)) z v hl
              (by rwa [Function.update_of_ne hki.symm])
          | true =>
            exact ihrr (Function.update σ k (some true)) z v hr
              (by rwa [Function.update_of_ne hki.symm])
          | unknown =>
            rw [TernaryTree.eval_product, TernaryTree.eval_product,
              ihll _ z v hl (by rwa [Function.update_of_ne hki.symm]),
              ihrr _ z v hr (by rwa [Function.update_of_ne hki.symm])]
      have hev0 : (boolToHazardFreeTree left).eval x =
          hazardFreeExt f (Function.update x i .false) := by
        rw [← hindep left (Function.update ρ i (some false)) x .false hroL (by simp)]
        exact ihl _ hroL hfL _ (hagree_upd false)
      have hev1 : (boolToHazardFreeTree right).eval x =
          hazardFreeExt f (Function.update x i .true) := by
        rw [← hindep right (Function.update ρ i (some true)) x .true hroR (by simp)]
        exact ihr _ hroR hfR _ (hagree_upd true)
      rw [hev0, hev1]
      have hupd_eq : ∀ b : Bool,
          (hazardFreeExt f (Function.update x i .false) = .ofBool b ∧
            hazardFreeExt f (Function.update x i .true) = .ofBool b) ↔
          hazardFreeExt f x = .ofBool b := fun b => (hazardFreeExt_update_unknown f hxi b).symm
      cases h0 : hazardFreeExt f (Function.update x i .false) with
      | false =>
        cases h1 : hazardFreeExt f (Function.update x i .true) with
        | false => simp [((hupd_eq false).mp ⟨h0, h1⟩)]
        | true =>
          simp only [reduceCtorEq, ↓reduceIte]
          cases hu : hazardFreeExt f x with
          | unknown => rfl
          | false => have := (hupd_eq false).mpr hu; rw [this.2] at h1; cases h1
          | true => have := (hupd_eq true).mpr hu; rw [this.1] at h0; cases h0
        | unknown =>
          simp only [reduceCtorEq, ↓reduceIte]
          cases hu : hazardFreeExt f x with
          | unknown => rfl
          | false => have := (hupd_eq false).mpr hu; rw [this.2] at h1; cases h1
          | true => have := (hupd_eq true).mpr hu; rw [this.1] at h0; cases h0
      | true =>
        cases h1 : hazardFreeExt f (Function.update x i .true) with
        | true => simp [((hupd_eq true).mp ⟨h0, h1⟩)]
        | false =>
          simp only [reduceCtorEq, ↓reduceIte]
          cases hu : hazardFreeExt f x with
          | unknown => rfl
          | false => have := (hupd_eq false).mpr hu; rw [this.1] at h0; cases h0
          | true => have := (hupd_eq true).mpr hu; rw [this.2] at h1; cases h1
        | unknown =>
          simp only [reduceCtorEq, ↓reduceIte]
          cases hu : hazardFreeExt f x with
          | unknown => rfl
          | false => have := (hupd_eq false).mpr hu; rw [this.1] at h0; cases h0
          | true => have := (hupd_eq true).mpr hu; rw [this.2] at h1; cases h1
      | unknown =>
        cases h1 : hazardFreeExt f (Function.update x i .true) with
        | unknown =>
          simp only [↓reduceIte]
          cases hu : hazardFreeExt f x with
          | unknown => rfl
          | false => have := (hupd_eq false).mpr hu; rw [this.1] at h0; cases h0
          | true => have := (hupd_eq true).mpr hu; rw [this.1] at h0; cases h0
        | false =>
          simp only [reduceCtorEq, ↓reduceIte]
          cases hu : hazardFreeExt f x with
          | unknown => rfl
          | false => have := (hupd_eq false).mpr hu; rw [this.1] at h0; cases h0
          | true => have := (hupd_eq true).mpr hu; rw [this.1] at h0; cases h0
        | true =>
          simp only [reduceCtorEq, ↓reduceIte]
          cases hu : hazardFreeExt f x with
          | unknown => rfl
          | false => have := (hupd_eq false).mpr hu; rw [this.1] at h0; cases h0
          | true => have := (hupd_eq true).mpr hu; rw [this.1] at h0; cases h0

private theorem leafCount_boolToHazardFreeTree_add_one {ι : Type*}
    (t : Cslib.DecisionTree ι Bool) :
    (boolToHazardFreeTree t).leafCount + 1 ≤ 2 ^ t.leafCount := by
  induction t with
  | leaf b => simp [boolToHazardFreeTree, Cslib.DecisionTree.leafCount]
  | node i left right ihl ihr =>
    simp only [boolToHazardFreeTree, TernaryTree.leafCount_node, Cslib.DecisionTree.leafCount,
      pow_add]
    have hprod := TernaryTree.leafCount_product_le (boolToHazardFreeTree left)
      (boolToHazardFreeTree right)
    nlinarith

/-! ## Section 5.3: Theorem 1.7 (`thm:dttoudt`) -/

/-- **Theorem 1.7 (`thm:dttoudt`) of `arXiv:2507.00148`**:
`2 * size(f) - 1 ≤ size_u(f) ≤ 2^size(f) - 1`. -/
theorem thm_dttoudt {n : ℕ} (f : Cslib.BooleanFunction n) :
    2 * TernaryTree.dtSize f - 1 ≤ TernaryTree.uSize f ∧
      TernaryTree.uSize f ≤ 2 ^ (TernaryTree.dtSize f) - 1 := by
  constructor
  · obtain ⟨t, ht, hcard⟩ := TernaryTree.exists_computes_leafCount_eq_uSize f
    have hbool : (t.toBoolTree.map fun v => v == .true).Computes f := fun y => by
      rw [Cslib.DecisionTree.eval_map, TernaryTree.eval_toBoolTree]
      change ((t.eval (ofBitString y)) == .true) = f y
      rw [ht (ofBitString y), hazardFreeExt_ofBitString]
      cases f y <;> rfl
    have hdt : TernaryTree.dtSize f ≤ t.toBoolTree.leafCount := by
      have hmap : (t.toBoolTree.map fun v => v == .true).leafCount = t.toBoolTree.leafCount := by
        induction t.toBoolTree with
        | leaf => rfl
        | node _ _ _ ih0 ih1 => simp [Cslib.DecisionTree.map, Cslib.DecisionTree.leafCount, ih0,
          ih1]
      exact hmap ▸ TernaryTree.dtSize_le_leafCount hbool
    have hrel := t.leafCount_toBoolTree_add_nodeCount_le
    have hnode := t.toBoolTree.leafCount_eq_nodeCount_add_one
    omega
  · obtain ⟨t, ht, hcard⟩ := TernaryTree.exists_computes_leafCount_eq_dtSize f
    let tp := t.prune Cslib.BitString.PartialAssignment.empty
    have hcomp : (boolToHazardFreeTree tp).Computes (hazardFreeExt f) := fun x =>
      eval_boolToHazardFreeTree tp _ (isReadOnce_prune t _) f
        (fun y _ => by rw [Cslib.DecisionTree.eval_prune_empty]; exact ht y) x
        (fun _ _ h => by simp [Cslib.BitString.PartialAssignment.empty] at h)
    have hle1 : TernaryTree.uSize f ≤ (boolToHazardFreeTree tp).leafCount :=
      TernaryTree.uSize_le_leafCount hcomp
    have hle2 := leafCount_boolToHazardFreeTree_add_one tp
    have hle3 : tp.leafCount ≤ t.leafCount := leafCount_prune_le t _
    have hpow : 2 ^ tp.leafCount ≤ 2 ^ t.leafCount := Nat.pow_le_pow_right (by decide) hle3
    have hpos : 1 ≤ 2 ^ tp.leafCount := Nat.one_le_pow _ _ (by decide)
    rw [← hcard]; omega

/-! ## Section 5.2: Theorem 5.3 (`thm:pisize`) and `cm_n` -/

/-- **Claim (L868) and Theorem 5.3 (`thm:pisize`) of `arXiv:2507.00148`**:
Every prime implicant (resp. prime implicate) input `ofPartial p` reaches a leaf querying all
variables in `support p`, and `size_u(f) ≥ m + M`. -/
theorem thm_pisize {n : ℕ} (f : Cslib.BooleanFunction n) :
    primeImplicantCount f + primeImplicateCount f ≤ TernaryTree.uSize f := by
  obtain ⟨t, ht, hcard⟩ := TernaryTree.exists_computes_leafCount_eq_uSize f
  -- Every prime implicant `p` has `support p ⊆ t.queries (ofPartial p)`.
  have hpi_q : ∀ p, IsPrimeImplicant f p →
      Cslib.QueryComplexity.support p ⊆ t.queries (ofPartial p) := by
    intro p hp i hi
    by_contra hnot
    -- Construct `q` agreeing with `ofPartial p` on `t.queries (ofPartial p)` and `none` elsewhere.
    let q : Cslib.QueryComplexity.PartialAssignment n :=
      fun j => if j ∈ t.queries (ofPartial p) then p j else none
    have hsub : SubAssignment q p := fun j b hj => by
      by_cases hjm : j ∈ t.queries (ofPartial p)
      · simpa [q, hjm] using hj
      · simp [q, hjm] at hj
    have hqimp : IsImplicant f q := by
      rw [isImplicant_iff_hazardFreeExt, ← ht]
      have hpath : t.eval (ofPartial q) = t.eval (ofPartial p) :=
        t.eval_eq_of_forall_mem_queries fun j hj => by simp [ofPartial_apply, q, hj]
      rw [hpath, ht, isImplicant_iff_hazardFreeExt.mp hp.1]
    have hqp : q = p := hp.2 q hsub hqimp
    have hpi : p i = none := by
      have := congrFun hqp i
      simpa [q, hnot] using this.symm
    rw [Cslib.QueryComplexity.mem_support, hpi] at hi
    simp at hi
  have hpe_q : ∀ p, IsPrimeImplicate f p →
      Cslib.QueryComplexity.support p ⊆ t.queries (ofPartial p) := by
    intro p hp i hi
    by_contra hnot
    let q : Cslib.QueryComplexity.PartialAssignment n :=
      fun j => if j ∈ t.queries (ofPartial p) then p j else none
    have hsub : SubAssignment q p := fun j b hj => by
      by_cases hjm : j ∈ t.queries (ofPartial p)
      · simpa [q, hjm] using hj
      · simp [q, hjm] at hj
    have hqimp : IsImplicate f q := by
      rw [isImplicate_iff_hazardFreeExt, ← ht]
      have hpath : t.eval (ofPartial q) = t.eval (ofPartial p) :=
        t.eval_eq_of_forall_mem_queries fun j hj => by simp [ofPartial_apply, q, hj]
      rw [hpath, ht, isImplicate_iff_hazardFreeExt.mp hp.1]
    have hqp : q = p := hp.2 q hsub hqimp
    have hpi : p i = none := by
      have := congrFun hqp i
      simpa [q, hnot] using this.symm
    rw [Cslib.QueryComplexity.mem_support, hpi] at hi
    simp at hi
  -- Distinct prime implicants/implicates follow distinct paths in `t`.
  let S : Finset (K3String n) :=
    (primeImplicants f ∪ primeImplicates f).image ofPartial
  have hdisj : Disjoint (primeImplicants f) (primeImplicates f) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp0
    have h1 := isImplicant_iff_hazardFreeExt.mp (mem_primeImplicants.mp hp1).1
    have h0 := isImplicate_iff_hazardFreeExt.mp (mem_primeImplicates.mp hp0).1
    exact absurd (h0.symm.trans h1) (by decide)
  have hofP_inj : Function.Injective (ofPartial (n := n)) :=
    fun p q h => by simpa using congrArg toPartial h
  have hS_card : S.card = primeImplicantCount f + primeImplicateCount f := by
    rw [Finset.card_image_of_injective _ hofP_inj, Finset.card_union_of_disjoint hdisj]
    rfl
  -- Show `t.path` is injective on `S`.
  have hpath_inj : Set.InjOn t.path (S : Set (K3String n)) := by
    intro x hx y hy hxy
    have heval : hazardFreeExt f x = hazardFreeExt f y := by
      rw [← ht x, ← ht y]; exact t.eval_eq_of_path_eq hxy
    -- Recover `p, q` with `x = ofPartial p`, `y = ofPartial q`.
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    -- Two inputs following the same path agree on all queried variables!
    have hsame_q : ∀ (s : TernaryTree (Fin n) K3) (a b : K3String n),
        s.path a = s.path b → ∀ i ∈ s.queries a, a i = b i := by
      intro s
      induction s with
      | leaf => intro _ _ _ _ hi; simp at hi
      | node i a0 au a1 ih0 ihu ih1 =>
        intro a b hpath j hj
        simp only [TernaryTree.path_node, List.cons.injEq] at hpath
        simp only [TernaryTree.queries_node, Finset.mem_insert] at hj
        rcases hj with rfl | hj
        · exact hpath.1
        · cases ha : a i <;> simp only [ha, ← hpath.1] at hpath hj
          · exact ih1 a b hpath.2 j hj
          · exact ih0 a b hpath.2 j hj
          · exact ihu a b hpath.2 j hj
    have hag : ∀ i ∈ t.queries (ofPartial p), ofPartial p i = ofPartial q i :=
      hsame_q t (ofPartial p) (ofPartial q) hxy
    have hag' : ∀ i ∈ t.queries (ofPartial q), ofPartial q i = ofPartial p i :=
      hsame_q t (ofPartial q) (ofPartial p) hxy.symm
    rcases Finset.mem_union.mp hp with hp1 | hp0
    · have hp' := mem_primeImplicants.mp hp1
      have hq1 : q ∈ primeImplicants f := by
        rcases Finset.mem_union.mp hq with hq1 | hq0
        · exact hq1
        · exfalso
          have h1 := isImplicant_iff_hazardFreeExt.mp hp'.1
          have h0 := isImplicate_iff_hazardFreeExt.mp (mem_primeImplicates.mp hq0).1
          rw [h1, h0] at heval; exact absurd heval (by decide)
      have hq' := mem_primeImplicants.mp hq1
      have hsub1 : SubAssignment p q := fun i b hpi => by
        have hip : i ∈ Cslib.QueryComplexity.support p := by
          rw [Cslib.QueryComplexity.mem_support, hpi]; rfl
        have heqi := hag i (hpi_q p hp' hip)
        cases hqi : q i
        · simp [ofPartial_apply, hpi, hqi] at heqi
        · simp [ofPartial_apply, hpi, hqi] at heqi; exact congrArg some heqi.symm
      have hsub2 : SubAssignment q p := fun i b hqi => by
        have hiq : i ∈ Cslib.QueryComplexity.support q := by
          rw [Cslib.QueryComplexity.mem_support, hqi]; rfl
        have heqi := hag' i (hpi_q q hq' hiq)
        cases hpi : p i
        · simp [ofPartial_apply, hpi, hqi] at heqi
        · simp [ofPartial_apply, hpi, hqi] at heqi; exact congrArg some heqi.symm
      have heq_pq : p = q := (hq'.2 p hsub1 hp'.1)
      rw [heq_pq]
    · have hp' := mem_primeImplicates.mp hp0
      have hq0 : q ∈ primeImplicates f := by
        rcases Finset.mem_union.mp hq with hq1 | hq0
        · exfalso
          have h0 := isImplicate_iff_hazardFreeExt.mp hp'.1
          have h1 := isImplicant_iff_hazardFreeExt.mp (mem_primeImplicants.mp hq1).1
          rw [h0, h1] at heval; exact absurd heval (by decide)
        · exact hq0
      have hq' := mem_primeImplicates.mp hq0
      have hsub1 : SubAssignment p q := fun i b hpi => by
        have hip : i ∈ Cslib.QueryComplexity.support p := by
          rw [Cslib.QueryComplexity.mem_support, hpi]; rfl
        have heqi := hag i (hpe_q p hp' hip)
        cases hqi : q i
        · simp [ofPartial_apply, hpi, hqi] at heqi
        · simp [ofPartial_apply, hpi, hqi] at heqi; exact congrArg some heqi.symm
      have hsub2 : SubAssignment q p := fun i b hqi => by
        have hiq : i ∈ Cslib.QueryComplexity.support q := by
          rw [Cslib.QueryComplexity.mem_support, hqi]; rfl
        have heqi := hag' i (hpe_q q hq' hiq)
        cases hpi : p i
        · simp [ofPartial_apply, hpi, hqi] at heqi
        · simp [ofPartial_apply, hpi, hqi] at heqi; exact congrArg some heqi.symm
      have heq_pq : p = q := (hq'.2 p hsub1 hp'.1)
      rw [heq_pq]
  calc
    primeImplicantCount f + primeImplicateCount f = S.card := hS_card.symm
    _ = (S.image t.path).card := (Finset.card_image_of_injOn hpath_inj).symm
    _ ≤ t.leafCount := t.card_image_path_le_leafCount S
    _ = TernaryTree.uSize f := hcard

/-- **Lower bound for `cm_{3k}` (Section 5.2)**: `cm_{3k}` has at least `C(3k, k) * C(2k, k)`
prime implicants, so `size_u(cm_{3k}) ≥ C(3k, k) * C(2k, k)`. -/
theorem cmFun_uSize_lower_bound (k : ℕ) :
    (3 * k).choose k * (2 * k).choose k ≤ primeImplicantCount (cmFun (3 * k)) ∧
      (3 * k).choose k * (2 * k).choose k ≤ TernaryTree.uSize (cmFun (3 * k)) := by
  -- Every pair of disjoint `k`-subsets `(A, B)` of `Fin (3k)` yields a prime implicant:
  -- `1` on `A`, `0` on `B`, `none` outside `A ∪ B`.
  let mkPA (A B : Finset (Fin (3 * k))) : Cslib.QueryComplexity.PartialAssignment (3 * k) :=
    fun i => if i ∈ A then some true else if i ∈ B then some false else none
  let pairs := (Finset.powersetCard k (Finset.univ : Finset (Fin (3 * k)))).sigma fun A =>
    Finset.powersetCard k (Finset.univ \ A)
  have hpairs_card : pairs.card = (3 * k).choose k * (2 * k).choose k := by
    rw [Finset.card_sigma]
    have hterm : ∀ A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin (3 * k))),
        (Finset.powersetCard k (Finset.univ \ A)).card = (2 * k).choose k := fun A hA => by
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ A),
        Finset.card_univ, Fintype.card_fin, (Finset.mem_powersetCard.mp hA).2]
      have : 3 * k - k = 2 * k := by omega
      rw [this]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hmaps : ∀ ab ∈ pairs, mkPA ab.1 ab.2 ∈ primeImplicants (cmFun (3 * k)) := by
    rintro ⟨A, B⟩ hab
    rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powersetCard] at hab
    obtain ⟨⟨_, hAcard⟩, ⟨hBsub, hBcard⟩⟩ := hab
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro i hiA hiB
      have := hBsub hiB
      rw [Finset.mem_sdiff] at this
      exact this.2 hiA
    rw [mem_primeImplicants]
    refine ⟨?_, ?_⟩
    · -- Implicant: any agreeing `y` has `≥ k` ones and `≥ k` zeros, hence `≤ 2k` of each.
      intro y hy
      have hA : A ⊆ Finset.univ.filter fun i => y i = true := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy i true (by simp [mkPA, hi])⟩
      have hB : B ⊆ Finset.univ.filter fun i => y i = false := fun i hi => by
        have hnotA : i ∉ A := Finset.disjoint_right.mp hdisj hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy i false (by simp [mkPA, hnotA, hi])⟩
      have h1 : k ≤ (Finset.univ.filter fun i => y i = true).card :=
        le_trans (le_of_eq hAcard.symm) (Finset.card_le_card hA)
      have h0 : k ≤ (Finset.univ.filter fun i => y i = false).card :=
        le_trans (le_of_eq hBcard.symm) (Finset.card_le_card hB)
      have hsp : (Finset.univ.filter fun i => y i = true).card +
          (Finset.univ.filter fun i => y i = false).card = 3 * k := by
        have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i : Fin (3 * k) =>
          y i = true)
        have hnot : (Finset.univ.filter fun i : Fin (3 * k) => ¬ y i = true) =
            Finset.univ.filter fun i => y i = false := by ext i; cases y i <;> simp
        rw [hnot, Finset.card_univ, Fintype.card_fin] at h; exact h
      simp only [cmFun_apply, decide_eq_true_eq]
      omega
    · -- Minimal: dropping any `i₀ ∈ A` (or `i₀ ∈ B`) allows setting all unfixed bits to `false`
      -- (resp. `true`), leaving only `k - 1` ones (resp. zeros).
      intro q hqsub hqimp
      funext i
      by_cases hiA : i ∈ A
      · cases hqi : q i with
        | some b => exact (hqsub i b hqi).symm
        | none =>
          exfalso
          let y : Cslib.BitString (3 * k) := fun j => if q j = some true then true else false
          have hy : Cslib.QueryComplexity.Agrees q y := fun j b hqj => by
            cases b <;> simp [y, hqj]
          have hfy := hqimp y hy
          simp only [cmFun_apply, decide_eq_true_eq] at hfy
          have hsub1 : (Finset.univ.filter fun j => y j = true) ⊆ A.erase i := by
            intro j hj
            have hyj : q j = some true := by
              have := (Finset.mem_filter.mp hj).2
              simpa [y] using this
            have hjA : j ∈ A := by
              have h := hqsub j true hyj
              by_contra hnotA
              by_cases hjB : j ∈ B
              · simp [mkPA, hnotA, hjB] at h
              · simp [mkPA, hnotA, hjB] at h
            have hji : j ≠ i := fun heq => by rw [heq, hqi] at hyj; cases hyj
            exact Finset.mem_erase.mpr ⟨hji, hjA⟩
          have hcard1 := (Finset.card_le_card hsub1).trans_eq (Finset.card_erase_of_mem hiA)
          rw [hAcard] at hcard1
          have hkpos : 1 ≤ k := by rw [← hAcard]; exact Finset.card_pos.mpr ⟨i, hiA⟩
          omega
      · by_cases hiB : i ∈ B
        · cases hqi : q i with
          | some b => exact (hqsub i b hqi).symm
          | none =>
            exfalso
            let y : Cslib.BitString (3 * k) := fun j => if q j = some false then false else true
            have hy : Cslib.QueryComplexity.Agrees q y := fun j b hqj => by
              cases b <;> simp [y, hqj]
            have hfy := hqimp y hy
            simp only [cmFun_apply, decide_eq_true_eq] at hfy
            have hsub0 : (Finset.univ.filter fun j => y j = false) ⊆ B.erase i := by
              intro j hj
              have hyj : q j = some false := by
                have := (Finset.mem_filter.mp hj).2
                simpa [y] using this
              have hjB : j ∈ B := by
                have h := hqsub j false hyj
                by_contra hnotB
                by_cases hjA : j ∈ A
                · simp [mkPA, hjA] at h
                · simp [mkPA, hjA, hnotB] at h
              have hji : j ≠ i := fun heq => by rw [heq, hqi] at hyj; cases hyj
              exact Finset.mem_erase.mpr ⟨hji, hjB⟩
            have hcard0 := (Finset.card_le_card hsub0).trans_eq (Finset.card_erase_of_mem hiB)
            rw [hBcard] at hcard0
            have hkpos : 1 ≤ k := by rw [← hBcard]; exact Finset.card_pos.mpr ⟨i, hiB⟩
            omega
        · cases hqi : q i with
          | none => simp [mkPA, hiA, hiB]
          | some b =>
            have h := hqsub i b hqi
            simp [mkPA, hiA, hiB] at h
  have hinj : Set.InjOn (fun ab : Σ _ : Finset (Fin (3 * k)), Finset (Fin (3 * k)) =>
      mkPA ab.1 ab.2) (pairs : Set _) := by
    rintro ⟨A1, B1⟩ h1 ⟨A2, B2⟩ h2 heq
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powersetCard] at h1 h2
    have hdisj1 : Disjoint A1 B1 := by
      rw [Finset.disjoint_left]; intro i hiA hiB; exact (Finset.mem_sdiff.mp (h1.2.1 hiB)).2 hiA
    have hdisj2 : Disjoint A2 B2 := by
      rw [Finset.disjoint_left]; intro i hiA hiB; exact (Finset.mem_sdiff.mp (h2.2.1 hiB)).2 hiA
    have hAeq : A1 = A2 := by
      ext i
      have hi := congrFun heq i
      by_cases h1A : i ∈ A1 <;> by_cases h2A : i ∈ A2 <;>
        by_cases h1B : i ∈ B1 <;> by_cases h2B : i ∈ B2 <;>
        simp [mkPA, h1A, h2A, h1B, h2B] at hi ⊢
    have hBeq : B1 = B2 := by
      ext i
      have hi := congrFun heq i
      rw [hAeq] at hi
      by_cases h2A : i ∈ A2
      · exact ⟨fun h => absurd h (Finset.disjoint_left.mp hdisj1 (hAeq ▸ h2A)),
          fun h => absurd h (Finset.disjoint_left.mp hdisj2 h2A)⟩
      · by_cases h1B : i ∈ B1 <;> by_cases h2B : i ∈ B2 <;>
          simp [mkPA, h2A, h1B, h2B] at hi ⊢
    exact Sigma.ext hAeq (heq_of_eq hBeq)
  have hle : (3 * k).choose k * (2 * k).choose k ≤ primeImplicantCount (cmFun (3 * k)) := by
    rw [← hpairs_card, ← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
  exact ⟨hle, hle.trans ((Nat.le_add_right _ _).trans (thm_pisize (cmFun (3 * k))))⟩

/-! ## Section 5.1: Theorem 1.6 (`thm:andsize`) and Tightness of Theorem 1.7 -/

/-- Exact ternary decision tree for `AND_n` of leaf count `2^(n+1) - 1`. -/
private def andTree (n : ℕ) : Bool → TernaryTree (Fin n) K3 :=
  match n with
  | 0 => fun sawU => if sawU then .leaf .unknown else .leaf .true
  | m + 1 => fun sawU =>
    .node 0 (.leaf .false)
      ((andTree m true).mapQueries Fin.succ)
      ((andTree m sawU).mapQueries Fin.succ)

private theorem leafCount_andTree (n : ℕ) (sawU : Bool) :
    (andTree n sawU).leafCount = 2 ^ (n + 1) - 1 := by
  induction n generalizing sawU with
  | zero => cases sawU <;> simp [andTree]
  | succ m ih =>
    simp only [andTree, TernaryTree.leafCount_node, TernaryTree.leafCount_leaf,
      TernaryTree.leafCount_mapQueries, ih]
    have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by decide)
    have h2 : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by ring
    omega

private theorem eval_andTree (n : ℕ) (sawU : Bool) (x : K3String n) :
    (andTree n sawU).eval x =
      if ∃ i, x i = .false then .false
      else if sawU ∨ ∃ i, x i = .unknown then .unknown
      else .true := by
  induction n generalizing sawU with
  | zero =>
    cases sawU <;> simp [andTree]
  | succ m ih =>
    simp only [andTree, TernaryTree.eval_leaf, TernaryTree.eval_node, TernaryTree.eval_mapQueries]
    cases hx0 : x 0 with
    | false =>
      have hex : ∃ i : Fin (m + 1), x i = .false := ⟨0, hx0⟩
      simp [hex]
    | unknown =>
      rw [ih true (x ∘ Fin.succ)]
      by_cases hf : ∃ i : Fin m, x i.succ = .false
      · have ⟨i, hi⟩ := hf
        have hex : ∃ j : Fin (m + 1), x j = .false := ⟨i.succ, hi⟩
        simp [hex, hf]
      · have hnf : ¬ ∃ j : Fin (m + 1), x j = .false := by
          rintro ⟨j, hj⟩
          refine Fin.cases ?_ (fun k hk => hf ⟨k, hk⟩) j hj
          intro h; rw [hx0] at h; exact absurd h (by decide)
        have hu : ∃ j : Fin (m + 1), x j = .unknown := ⟨0, hx0⟩
        simp [hnf, hf, hu]
    | true =>
      rw [ih sawU (x ∘ Fin.succ)]
      have hiff_f : (∃ j : Fin (m + 1), x j = .false) ↔ ∃ i : Fin m, x i.succ = .false := by
        constructor
        · rintro ⟨j, hj⟩
          refine Fin.cases ?_ (fun k hk => ⟨k, hk⟩) j hj
          intro h; rw [hx0] at h; exact absurd h (by decide)
        · rintro ⟨i, hi⟩; exact ⟨i.succ, hi⟩
      have hiff_u : (∃ j : Fin (m + 1), x j = .unknown) ↔ ∃ i : Fin m, x i.succ = .unknown := by
        constructor
        · rintro ⟨j, hj⟩
          refine Fin.cases ?_ (fun k hk => ⟨k, hk⟩) j hj
          intro h; rw [hx0] at h; exact absurd h (by decide)
        · rintro ⟨i, hi⟩; exact ⟨i.succ, hi⟩
      simp [hiff_f, hiff_u]

private theorem hazardFreeExt_andFun (n : ℕ) (x : K3String n) :
    hazardFreeExt (andFun n) x =
      if ∃ i, x i = .false then .false
      else if ∃ i, x i = .unknown then .unknown
      else .true := by
  by_cases hf : ∃ i, x i = .false
  · simp only [hf, ↓reduceIte]
    rw [hazardFreeExt_eq_false_iff]
    intro y hy
    obtain ⟨i, hi⟩ := hf
    have hyi : y i = false := mem_resolutions_iff.mp hy i false hi
    simp only [andFun_apply, decide_eq_false_iff_not, not_forall]
    exact ⟨i, by simp [hyi]⟩
  · simp only [hf, ↓reduceIte]
    by_cases hu : ∃ i, x i = .unknown
    · simp only [hu, ↓reduceIte]
      rw [hazardFreeExt_eq_unknown_iff]
      obtain ⟨i₀, hi₀⟩ := hu
      constructor
      · refine ⟨fun i => if x i = .unknown then false else (x i).toOption.getD false,
          mem_resolutions_iff.mpr fun i b hi => ?_, ?_⟩
        · cases b <;> simp [hi]
        · simp only [andFun_apply, decide_eq_false_iff_not, not_forall]
          exact ⟨i₀, by simp [hi₀]⟩
      · refine ⟨fun _ => true, mem_resolutions_iff.mpr fun i b hi => ?_, by simp [andFun_apply]⟩
        cases b with
        | true => rfl
        | false => exact absurd ⟨i, hi⟩ hf
    · simp only [hu, ↓reduceIte]
      rw [hazardFreeExt_eq_true_iff]
      intro y hy
      simp only [andFun_apply, decide_eq_true_eq]
      intro i
      cases hxi : x i with
      | true => exact mem_resolutions_iff.mp hy i true hxi
      | false => exact absurd ⟨i, hxi⟩ hf
      | unknown => exact absurd ⟨i, hxi⟩ hu

/-- Map a ternary tree to a binary tree on `{1, u}` (`false ↦ .unknown`, `true ↦ .true`). -/
private def toT1u {n : ℕ} : TernaryTree (Fin n) K3 → Cslib.DecisionTree (Fin n) K3
  | .leaf v => .leaf v
  | .node i _ tu t1 => .node i (toT1u tu) (toT1u t1)

/-- **Theorem 1.6 (`thm:andsize`) of `arXiv:2507.00148`**: `size_u(AND_n) = 2^(n+1) - 1`. -/
theorem thm_andsize (n : ℕ) : TernaryTree.uSize (andFun n) = 2 ^ (n + 1) - 1 := by
  refine le_antisymm ?_ ?_
  · have hcomp : (andTree n false).Computes (hazardFreeExt (andFun n)) := fun x => by
      rw [eval_andTree, hazardFreeExt_andFun]; simp
    exact (TernaryTree.uSize_le_leafCount hcomp).trans_eq (leafCount_andTree n false)
  · -- Lower bound: delete all `.false` edges to get a binary tree `T_{1u}` on `{1, u}^n`.
    obtain ⟨t, ht, hcard⟩ := TernaryTree.exists_computes_leafCount_eq_uSize (andFun n)
    have heval1u : ∀ (s : TernaryTree (Fin n) K3) (y : Cslib.BitString n),
        (toT1u s).eval y = s.eval (fun i => if y i then .true else .unknown) := by
      intro s
      induction s with
      | leaf => intro _; rfl
      | node i _ tu t1 _ ihu ih1 =>
        intro y
        cases hy : y i <;> simp [toT1u, TernaryTree.eval_node, hy, ihu, ih1]
    have hleaf_ge : ∀ (s : TernaryTree (Fin n) K3),
        (toT1u s).leafCount + (toT1u s).nodeCount ≤ s.leafCount := by
      intro s
      induction s with
      | leaf => simp [toT1u, Cslib.DecisionTree.leafCount]
      | node _ t0 _ _ _ ihu ih1 =>
        have ht0 := t0.leafCount_pos
        simp only [toT1u, Cslib.DecisionTree.leafCount, Cslib.DecisionTree.nodeCount_node,
          TernaryTree.leafCount_node]
        omega
    -- Every `y : BitString n` must query all `n` variables in `toT1u t`!
    have hall_q : ∀ y : Cslib.BitString n, (toT1u t).queries y = Finset.univ := by
      intro y
      ext i
      simp only [Finset.mem_univ, iff_true]
      by_contra hnot
      -- Flipping coordinate `i` of `fun j => if y j then .true else .unknown` to `.false`
      -- changes `f̃` to `.false`, whereas `f̃` on `{1, u}^n` is `.true` or `.unknown`.
      let x : K3String n := fun j => if y j then .true else .unknown
      have hsame_t : ∀ (s : TernaryTree (Fin n) K3) (y : Cslib.BitString n),
          i ∉ (toT1u s).queries y →
            s.eval (Function.update (fun j => if y j then .true else .unknown) i .false) =
              s.eval (fun j => if y j then .true else .unknown) := by
        intro s
        induction s with
        | leaf => intro _ _; rfl
        | node k _ tu t1 _ ihu ih1 =>
          intro y hnotk
          simp only [toT1u, Cslib.DecisionTree.queries_node, Finset.mem_insert, not_or] at hnotk
          have hki : k ≠ i := fun h => hnotk.1 h.symm
          simp only [TernaryTree.eval_node, Function.update_of_ne hki]
          cases hyk : y k <;> simp only [hyk, Bool.cond_false, Bool.cond_true] at hnotk ⊢
          · exact ihu y hnotk.2
          · exact ih1 y hnotk.2
      have heq := hsame_t t y hnot
      rw [ht, ht, hazardFreeExt_andFun, hazardFreeExt_andFun] at heq
      have hf1 : ∃ j, Function.update x i .false j = .false := ⟨i, by simp⟩
      have hf2 : ¬ ∃ j, x j = .false := by
        rintro ⟨j, hj⟩; simp only [x] at hj; split_ifs at hj
      have htrue : (if ∃ j, Function.update x i .false j = .false then
            Cslib.Logic.Kleene.Value.false
          else if ∃ j, Function.update x i .false j = .unknown then .unknown else .true) =
          .false := by
        split_ifs; rfl
      have hne_f : (if ∃ j, x j = .false then Cslib.Logic.Kleene.Value.false
          else if ∃ j, x j = .unknown then .unknown else .true) ≠ .false := by
        split_ifs <;> decide
      rw [htrue] at heq
      exact hne_f heq.symm
    -- Therefore `toT1u t` has at least `2^n` distinct paths, hence `leafCount ≥ 2^n`.
    have hpath_inj : Function.Injective (toT1u t).path := by
      intro y₁ y₂ hpath
      have hsame : ∀ (s : Cslib.DecisionTree (Fin n) K3) (a b : Cslib.BitString n),
          s.path a = s.path b → ∀ i ∈ s.queries a, a i = b i := by
        intro s
        induction s with
        | leaf => intro _ _ _ _ hi; simp at hi
        | node i l r ihl ihr =>
          intro a b hp j hj
          simp only [Cslib.DecisionTree.path, List.cons.injEq] at hp
          simp only [Cslib.DecisionTree.queries_node, Finset.mem_insert] at hj
          rcases hj with rfl | hj
          · exact hp.1
          · cases ha : a i <;> simp only [ha, ← hp.1] at hp hj
            · exact ihl a b hp.2 j hj
            · exact ihr a b hp.2 j hj
      funext i
      exact hsame (toT1u t) y₁ y₂ hpath i (by rw [hall_q y₁]; exact Finset.mem_univ i)
    have hcard_path : ∀ (s : Cslib.DecisionTree (Fin n) K3) (S : Finset (Cslib.BitString n)),
        (S.image s.path).card ≤ s.leafCount := by
      intro s
      induction s with
      | leaf =>
        intro S
        refine (Finset.card_le_card fun p hp => ?_).trans (Finset.card_singleton []).le
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hp; exact Finset.mem_singleton_self _
      | node i l r ihl ihr =>
        intro S
        let S0 := S.filter fun x => x i = false
        let S1 := S.filter fun x => x i = true
        have hsub : S.image (Cslib.DecisionTree.node i l r).path ⊆
            (S0.image l.path).image (false :: ·) ∪ (S1.image r.path).image (true :: ·) := by
          intro p hp
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
          cases hxi : x i
          · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨l.path x,
              Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxi⟩, rfl⟩,
              by simp [Cslib.DecisionTree.path, hxi]⟩)
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r.path x,
              Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxi⟩, rfl⟩,
              by simp [Cslib.DecisionTree.path, hxi]⟩)
        calc
          (S.image _).card ≤ _ := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          _ ≤ (S0.image l.path).card + (S1.image r.path).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ ≤ l.leafCount + r.leafCount := Nat.add_le_add (ihl S0) (ihr S1)
    have h2n : 2 ^ n ≤ (toT1u t).leafCount := by
      have hc : (Finset.univ : Finset (Cslib.BitString n)).card = 2 ^ n := by
        simp [Fintype.card_bool, Fintype.card_fin]
      rw [← hc, ← Finset.card_image_of_injective _ hpath_inj]
      exact hcard_path (toT1u t) Finset.univ
    have hrel := hleaf_ge t
    have hnode := (toT1u t).leafCount_eq_nodeCount_add_one
    have h2n1 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    omega

/-- Helper Boolean tree of size `n + 1` for `AND_n`. -/
private def mkAndBool : (m : ℕ) → Cslib.DecisionTree (Fin m) Bool
  | 0 => .leaf true
  | m + 1 => .node 0 (.leaf false) ((mkAndBool m).mapQueries Fin.succ)

/-- Tightness of the upper bound in Theorem 1.7: `size(AND_n) = n + 1` and
`size_u(AND_n) = 2^size(AND_n) - 1`. -/
theorem andFun_dtSize_tight (n : ℕ) :
    TernaryTree.dtSize (andFun n) = n + 1 ∧
      TernaryTree.uSize (andFun n) = 2 ^ (TernaryTree.dtSize (andFun n)) - 1 := by
  have hdt : TernaryTree.dtSize (andFun n) = n + 1 := by
    refine le_antisymm ?_ ?_
    · -- Construct the `(n + 1)`-leaf Boolean tree for `AND_n`.
      have hleaf : ∀ m, (mkAndBool m).leafCount = m + 1 := by
        intro m; induction m with
        | zero => rfl
        | succ m ih =>
          simp only [mkAndBool, Cslib.DecisionTree.leafCount,
            Cslib.DecisionTree.leafCount_mapQueries, ih]
          omega
      have heval : ∀ m (x : Cslib.BitString m), (mkAndBool m).eval x = andFun m x := by
        intro m; induction m with
        | zero => intro x; simp [mkAndBool, andFun_apply]
        | succ m ih =>
          intro x
          simp only [mkAndBool, Cslib.DecisionTree.eval_node, Cslib.DecisionTree.eval_mapQueries]
          cases hx0 : x 0 with
          | false =>
            have : ¬ ∀ i : Fin (m + 1), x i = true := fun h => by
              have := h 0; rw [hx0] at this; cases this
            simp [andFun_apply, this]
          | true =>
            rw [ih (x ∘ Fin.succ)]
            have hiff : (∀ i : Fin (m + 1), x i = true) ↔ ∀ i : Fin m, x i.succ = true := by
              constructor
              · intro h i; exact h i.succ
              · intro h i; refine Fin.cases hx0 (fun k => h k) i
            simp [andFun_apply, hiff]
      exact (TernaryTree.dtSize_le_leafCount (heval n)).trans_eq (hleaf n)
    · -- Lower bound: `size_u(AND_n) ≤ 2^size(AND_n) - 1` and `size_u(AND_n) = 2^(n+1) - 1`!
      have h2 := (thm_dttoudt (andFun n)).2
      rw [thm_andsize n] at h2
      have hpos : 1 ≤ 2 ^ (TernaryTree.dtSize (andFun n)) := Nat.one_le_pow _ _ (by decide)
      have hpow : 2 ^ (n + 1) ≤ 2 ^ (TernaryTree.dtSize (andFun n)) := by omega
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  exact ⟨hdt, by rw [thm_andsize n, hdt]⟩

/-- Helper Boolean tree of size `2^m` for `PARITY_m` (with accumulator `acc`). -/
private def mkParBool : (m : ℕ) → Bool → Cslib.DecisionTree (Fin m) Bool
  | 0, acc => .leaf acc
  | m + 1, acc =>
    .node 0 ((mkParBool m acc).mapQueries Fin.succ)
      ((mkParBool m (!acc)).mapQueries Fin.succ)

/-- Helper ternary tree of size `2 * 2^m - 1` for `PARITY_m` (with accumulator `acc`). -/
private def mkParU : (m : ℕ) → Bool → TernaryTree (Fin m) K3
  | 0, acc => .leaf (.ofBool acc)
  | m + 1, acc =>
    .node 0 ((mkParU m acc).mapQueries Fin.succ) (.leaf .unknown)
      ((mkParU m (!acc)).mapQueries Fin.succ)

/-- Tightness of the lower bound in Theorem 1.7: `size(PARITY_n) = 2^n` and
`size_u(PARITY_n) = 2 * size(PARITY_n) - 1`. -/
theorem parityFun_uSize_tight (n : ℕ) :
    TernaryTree.dtSize (parityFun n) = 2 ^ n ∧
      TernaryTree.uSize (parityFun n) = 2 * TernaryTree.dtSize (parityFun n) - 1 := by
  -- Construct a Boolean tree of size `2^n` and a ternary tree of size `2 * 2^n - 1` for `PARITY_n`.
  have hleafB : ∀ m acc, (mkParBool m acc).leafCount = 2 ^ m := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro acc
      simp only [mkParBool, Cslib.DecisionTree.leafCount, Cslib.DecisionTree.leafCount_mapQueries,
        ih, pow_succ]
      ring
  have hleafU : ∀ m acc, (mkParU m acc).leafCount = 2 * 2 ^ m - 1 := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro acc
      simp only [mkParU, TernaryTree.leafCount_node, TernaryTree.leafCount_leaf,
        TernaryTree.leafCount_mapQueries, ih]
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
      have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
  have hevalB : ∀ m acc (x : Cslib.BitString m),
      (mkParBool m acc).eval x = (parityFun m x ^^ acc) := by
    intro m; induction m with
    | zero =>
      intro acc x
      simp [mkParBool, parityFun_apply]
    | succ m ih =>
      intro acc x
      simp only [mkParBool, Cslib.DecisionTree.eval_node, Cslib.DecisionTree.eval_mapQueries]
      have hcard : (Finset.univ.filter fun i : Fin (m + 1) => x i = true).card =
          (if x 0 = true then 1 else 0) +
            (Finset.univ.filter fun i : Fin m => x i.succ = true).card := by
        rw [Fin.card_filter_univ_succ]
        split_ifs <;> omega
      cases hx0 : x 0 with
      | false =>
        rw [ih acc (x ∘ Fin.succ)]
        simp [parityFun_apply, hcard, hx0]
      | true =>
        rw [ih (!acc) (x ∘ Fin.succ)]
        simp only [parityFun_apply, hcard, hx0, ↓reduceIte, Function.comp_apply]
        cases hmod : (Finset.univ.filter fun i : Fin m => x i.succ = true).card % 2 with
        | zero =>
          have : (1 + (Finset.univ.filter fun i : Fin m => x i.succ = true).card) % 2 = 1 := by
            omega
          rw [this]; cases acc <;> rfl
        | succ r =>
          have hr : r = 0 := by omega
          subst hr
          have : (1 + (Finset.univ.filter fun i : Fin m => x i.succ = true).card) % 2 = 0 := by
            omega
          rw [this]; cases acc <;> rfl
  have hevalU : ∀ m acc (x : K3String m),
      (mkParU m acc).eval x =
        if ∃ i, x i = .unknown then .unknown
        else .ofBool (parityFun m (fun i => (x i).toOption.getD false) ^^ acc) := by
    intro m; induction m with
    | zero =>
      intro acc x
      simp [mkParU, parityFun_apply]
    | succ m ih =>
      intro acc x
      simp only [mkParU, TernaryTree.eval_leaf, TernaryTree.eval_node, TernaryTree.eval_mapQueries]
      cases hx0 : x 0 with
      | unknown =>
        have : ∃ i : Fin (m + 1), x i = .unknown := ⟨0, hx0⟩
        simp [this]
      | false =>
        rw [ih acc (x ∘ Fin.succ)]
        have hiff : (∃ i : Fin (m + 1), x i = .unknown) ↔ ∃ i : Fin m, x i.succ = .unknown := by
          constructor
          · rintro ⟨j, hj⟩
            refine Fin.cases ?_ (fun k hk => ⟨k, hk⟩) j hj
            intro h; rw [hx0] at h; exact absurd h (by decide)
          · rintro ⟨i, hi⟩; exact ⟨i.succ, hi⟩
        have hcard : (Finset.univ.filter fun i : Fin (m + 1) =>
            (x i).toOption.getD false = true).card =
            (Finset.univ.filter fun i : Fin m => (x i.succ).toOption.getD false = true).card := by
          rw [Fin.card_filter_univ_succ]; simp [hx0]
        simp [hiff, parityFun_apply, hcard]
      | true =>
        rw [ih (!acc) (x ∘ Fin.succ)]
        have hiff : (∃ i : Fin (m + 1), x i = .unknown) ↔ ∃ i : Fin m, x i.succ = .unknown := by
          constructor
          · rintro ⟨j, hj⟩
            refine Fin.cases ?_ (fun k hk => ⟨k, hk⟩) j hj
            intro h; rw [hx0] at h; exact absurd h (by decide)
          · rintro ⟨i, hi⟩; exact ⟨i.succ, hi⟩
        have hcard : (Finset.univ.filter fun i : Fin (m + 1) =>
            (x i).toOption.getD false = true).card =
            1 + (Finset.univ.filter fun i : Fin m =>
              (x i.succ).toOption.getD false = true).card := by
          rw [Fin.card_filter_univ_succ]; simp [hx0, Nat.add_comm]
        simp only [hiff, Function.comp_apply]
        split_ifs with hu
        · rfl
        · simp only [parityFun_apply, hcard]
          cases hmod : (Finset.univ.filter fun i : Fin m =>
              (x i.succ).toOption.getD false = true).card % 2 with
          | zero =>
            have h1 : (1 + (Finset.univ.filter fun i : Fin m =>
                (x i.succ).toOption.getD false = true).card) % 2 = 1 := by omega
            rw [h1]; cases acc <;> rfl
          | succ r =>
            have hr : r = 0 := by omega
            subst hr
            have h0 : (1 + (Finset.univ.filter fun i : Fin m =>
                (x i.succ).toOption.getD false = true).card) % 2 = 0 := by omega
            rw [h0]; cases acc <;> rfl
  -- Every Boolean tree for `PARITY_n` has at least `2^n` leaves (every input must query all `n`
  -- variables, so all `2^n` inputs have distinct paths!).
  have hdt_ge : 2 ^ n ≤ TernaryTree.dtSize (parityFun n) := by
    obtain ⟨t, ht, hcard⟩ := TernaryTree.exists_computes_leafCount_eq_dtSize (parityFun n)
    have hall : ∀ y : Cslib.BitString n, t.queries y = Finset.univ := by
      intro y
      ext i
      simp only [Finset.mem_univ, iff_true]
      by_contra hnot
      have heq := t.eval_eq_of_forall_mem_queries (x := y) (y := Function.update y i (!y i))
        (fun j hj => by
          have hji : j ≠ i := fun h => hnot (h ▸ hj)
          exact Function.update_of_ne hji _ _)
      rw [ht, ht] at heq
      -- Flipping one bit changes `parityFun n`.
      have hflip : parityFun n (Function.update y i (!y i)) ≠ parityFun n y := by
        simp only [parityFun_apply]
        have hc1 : (Finset.univ.filter fun j => Function.update y i (!y i) j = true).card =
            if y i = true then (Finset.univ.filter fun j => y j = true).card - 1
            else (Finset.univ.filter fun j => y j = true).card + 1 := by
          cases hyi : y i with
          | true =>
            simp only [↓reduceIte, Bool.not_true]
            have hset : (Finset.univ.filter fun j => Function.update y i false j = true) =
                (Finset.univ.filter fun j => y j = true).erase i := by
              ext j; by_cases hji : j = i <;> simp [hji, hyi]
            have him : i ∈ Finset.univ.filter fun j => y j = true :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyi⟩
            rw [hset, Finset.card_erase_of_mem him]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
            have hset : (Finset.univ.filter fun j => Function.update y i true j = true) =
                insert i (Finset.univ.filter fun j => y j = true) := by
              ext j; by_cases hji : j = i <;> simp [hji, hyi]
            have hni : i ∉ Finset.univ.filter fun j => y j = true := by simp [hyi]
            rw [hset, Finset.card_insert_of_notMem hni]
        have hpos : y i = true → 1 ≤ (Finset.univ.filter fun j => y j = true).card := fun hyi =>
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyi⟩⟩
        rw [hc1]
        cases hyi : y i with
        | true =>
          have hp := hpos hyi
          simp only [↓reduceIte]
          intro heq
          have h1 : ((Finset.univ.filter fun j => y j = true).card - 1) % 2 = 1 ↔
              (Finset.univ.filter fun j => y j = true).card % 2 = 1 := by
            simpa [beq_iff_eq] using congrArg (· = true) heq
          omega
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          intro heq
          have h1 : ((Finset.univ.filter fun j => y j = true).card + 1) % 2 = 1 ↔
              (Finset.univ.filter fun j => y j = true).card % 2 = 1 := by
            simpa [beq_iff_eq] using congrArg (· = true) heq
          omega
      exact hflip heq
    have hpath_inj : Function.Injective t.path := by
      intro y₁ y₂ hp
      have hsame : ∀ (s : Cslib.DecisionTree (Fin n) Bool) (a b : Cslib.BitString n),
          s.path a = s.path b → ∀ i ∈ s.queries a, a i = b i := by
        intro s; induction s with
        | leaf => intro _ _ _ _ hi; simp at hi
        | node i l r ihl ihr =>
          intro a b hp j hj
          simp only [Cslib.DecisionTree.path, List.cons.injEq] at hp
          simp only [Cslib.DecisionTree.queries_node, Finset.mem_insert] at hj
          rcases hj with rfl | hj
          · exact hp.1
          · cases ha : a i <;> simp only [ha, ← hp.1] at hp hj
            · exact ihl a b hp.2 j hj
            · exact ihr a b hp.2 j hj
      funext i
      exact hsame t y₁ y₂ hp i (by rw [hall y₁]; exact Finset.mem_univ i)
    have hcard_p : ∀ (s : Cslib.DecisionTree (Fin n) Bool) (S : Finset (Cslib.BitString n)),
        (S.image s.path).card ≤ s.leafCount := by
      intro s; induction s with
      | leaf =>
        intro S
        refine (Finset.card_le_card fun p hp => ?_).trans (Finset.card_singleton []).le
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hp; exact Finset.mem_singleton_self _
      | node i l r ihl ihr =>
        intro S
        let S0 := S.filter fun x => x i = false
        let S1 := S.filter fun x => x i = true
        have hsub : S.image (Cslib.DecisionTree.node i l r).path ⊆
            (S0.image l.path).image (false :: ·) ∪ (S1.image r.path).image (true :: ·) := by
          intro p hp
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
          cases hxi : x i
          · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨l.path x,
              Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxi⟩, rfl⟩,
              by simp [Cslib.DecisionTree.path, hxi]⟩)
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r.path x,
              Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxi⟩, rfl⟩,
              by simp [Cslib.DecisionTree.path, hxi]⟩)
        calc
          (S.image _).card ≤ _ := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          _ ≤ (S0.image l.path).card + (S1.image r.path).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ ≤ l.leafCount + r.leafCount := Nat.add_le_add (ihl S0) (ihr S1)
    rw [← hcard]
    have hc : (Finset.univ : Finset (Cslib.BitString n)).card = 2 ^ n := by
      simp [Fintype.card_bool, Fintype.card_fin]
    rw [← hc, ← Finset.card_image_of_injective _ hpath_inj]
    exact hcard_p t Finset.univ
  have hdt_le : TernaryTree.dtSize (parityFun n) ≤ 2 ^ n :=
    (TernaryTree.dtSize_le_leafCount (fun x => by simpa using hevalB n false x)).trans_eq
      (hleafB n false)
  have hdt_eq : TernaryTree.dtSize (parityFun n) = 2 ^ n := le_antisymm hdt_le hdt_ge
  have hu_le : TernaryTree.uSize (parityFun n) ≤ 2 * 2 ^ n - 1 := by
    refine (TernaryTree.uSize_le_leafCount (t := mkParU n false) fun x => ?_).trans_eq
      (hleafU n false)
    rw [hevalU n false x]
    by_cases hu : ∃ i, x i = .unknown
    · simp only [hu, ↓reduceIte]
      symm
      rw [hazardFreeExt_eq_unknown_iff]
      obtain ⟨i₀, hi₀⟩ := hu
      let y0 : Cslib.BitString n := fun i => (x i).toOption.getD false
      let y1 : Cslib.BitString n := Function.update y0 i₀ (!y0 i₀)
      have hy0 : y0 ∈ resolutions x := mem_resolutions_iff.mpr fun i b hb => by
        cases b <;> simp [y0, hb]
      have hy1 : y1 ∈ resolutions x := mem_resolutions_iff.mpr fun i b hb => by
        by_cases hji : i = i₀
        · subst hji; rw [hi₀] at hb; exact absurd hb (Cslib.Logic.Kleene.Value.unknown_ne_ofBool b)
        · simp only [y1, Function.update_of_ne hji]; exact mem_resolutions_iff.mp hy0 i b hb
      have hflip : parityFun n y1 ≠ parityFun n y0 := by
        simp only [parityFun_apply, y1]
        have hc1 : (Finset.univ.filter fun j => Function.update y0 i₀ (!y0 i₀) j = true).card =
            if y0 i₀ = true then (Finset.univ.filter fun j => y0 j = true).card - 1
            else (Finset.univ.filter fun j => y0 j = true).card + 1 := by
          cases hyi : y0 i₀ with
          | true =>
            simp only [↓reduceIte, Bool.not_true]
            have hset : (Finset.univ.filter fun j => Function.update y0 i₀ false j = true) =
                (Finset.univ.filter fun j => y0 j = true).erase i₀ := by
              ext j; by_cases hji : j = i₀ <;> simp [hji, hyi]
            have him : i₀ ∈ Finset.univ.filter fun j => y0 j = true :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyi⟩
            rw [hset, Finset.card_erase_of_mem him]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
            have hset : (Finset.univ.filter fun j => Function.update y0 i₀ true j = true) =
                insert i₀ (Finset.univ.filter fun j => y0 j = true) := by
              ext j; by_cases hji : j = i₀ <;> simp [hji, hyi]
            have hni : i₀ ∉ Finset.univ.filter fun j => y0 j = true := by simp [hyi]
            rw [hset, Finset.card_insert_of_notMem hni]
        have hpos : y0 i₀ = true → 1 ≤ (Finset.univ.filter fun j => y0 j = true).card := fun hyi =>
          Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyi⟩⟩
        rw [hc1]
        cases hyi : y0 i₀ with
        | true =>
          have hp := hpos hyi
          simp only [↓reduceIte]
          intro heq
          have h1 : ((Finset.univ.filter fun j => y0 j = true).card - 1) % 2 = 1 ↔
              (Finset.univ.filter fun j => y0 j = true).card % 2 = 1 := by
            simpa [beq_iff_eq] using congrArg (· = true) heq
          omega
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          intro heq
          have h1 : ((Finset.univ.filter fun j => y0 j = true).card + 1) % 2 = 1 ↔
              (Finset.univ.filter fun j => y0 j = true).card % 2 = 1 := by
            simpa [beq_iff_eq] using congrArg (· = true) heq
          omega
      cases hfy0 : parityFun n y0 with
      | false =>
        exact ⟨⟨y0, hy0, hfy0⟩,
          ⟨y1, hy1, Bool.eq_true_of_not_eq_false fun h => hflip (h.trans hfy0.symm)⟩⟩
      | true =>
        exact ⟨⟨y1, hy1, Bool.eq_false_of_not_eq_true fun h => hflip (h.trans hfy0.symm)⟩,
          ⟨y0, hy0, hfy0⟩⟩
    · simp only [hu, ↓reduceIte, Bool.xor_false]
      symm
      rw [hazardFreeExt_eq_ofBool_iff]
      intro y hy
      have heq : y = fun i => (x i).toOption.getD false := by
        funext i
        cases hxi : x i with
        | unknown => exact absurd ⟨i, hxi⟩ hu
        | false => exact mem_resolutions_iff.mp hy i false hxi
        | true => exact mem_resolutions_iff.mp hy i true hxi
      rw [heq]
  exact ⟨hdt_eq, le_antisymm (hdt_eq ▸ hu_le) (thm_dttoudt (parityFun n)).1⟩


end Papers.arxiv_2507_00148
