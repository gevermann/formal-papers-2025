module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepu Benson, Balagopal Komarath, Nikhil
   Mande, Sai Soumya Nalli, Jayalal Sarma, and Karteek Sreenivasaiah, "Sensitivity and Query
   Complexity Under Uncertainty", lipics-mfcs-2025-17, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2025.17. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2025_17.TreeSize

/-!
# General Decision Tree Size Bounds and Limited Uncertainty (Theorems 10 and 12)

Formalization of the general tree-size and limited-uncertainty results in Section 5 of the paper:
- **Theorem 10** (`theorem_10_treeSizeU_bounds`, `theorem_10_tightness`): for every Boolean
  function `f`, `2 · size(f) - 1 ≤ size_u(f) ≤ 2^(size(f)) - 1`, with tightness witnesses
  `parityFun n` (lower bound) and `andFun n` (upper bound).
- **Line-160 witness** (`line_160_witness`): for `0 < k`, `thresholdTwoK k` on `3 k` bits has
  `size_u(thresholdTwoK k) ≥ C(3 k, k) · C(2 k, k)`.
- **Theorem 12** (`theorem_12_limited_uncertainty` and `theorem_12_k0_counterexample`):
  on inputs with at most `k` unknown bits, `D_{u, ≤ k}(f) ≤ 2^k · D(f)`,
  `size_{u, ≤ k}(f) ≤ size(f)^(2^(k + 1) - 1)` for all `k ≥ 1`, and
  `size_{u, ≤ 0}(f) ≤ 2 · size(f) - 1` (with `idBit1` witnessing that ternary leaf count at
  `k = 0` is `3 > 2 = 2^(2^1 - 1)`).
-/

namespace Papers.lipics_mfcs_2025_17

open Cslib Cslib.Logic.Kleene

public section

/-! ### Theorem 10: General Bounds `2 size(f) - 1 ≤ size_u(f) ≤ 2^(size(f)) - 1` and Tightness -/

/-- Product construction combining two ternary trees via `combineU`: replaces each `.false`/`.true`
leaf of `t₀` with a copy of `t₁` mapped through `combineU`, keeping `.unknown` leaves as `.unknown`.
-/
@[expose] def prodHF {ι : Type*} :
    TernaryTree ι Value → TernaryTree ι Value → TernaryTree ι Value
  | .leaf .unknown, _ => .leaf .unknown
  | .leaf v, t₁ => t₁.map (combineU v)
  | .node i a₀ a₁ aᵤ, t₁ => .node i (prodHF a₀ t₁) (prodHF a₁ t₁) (prodHF aᵤ t₁)

theorem eval_prodHF {ι : Type*} (t₀ t₁ : TernaryTree ι Value) (x : ι → Value) :
    (prodHF t₀ t₁).eval x = combineU (t₀.eval x) (t₁.eval x) := by
  induction t₀ with
  | leaf v =>
    cases v <;> simp [prodHF, TernaryTree.eval_map]
  | node i a₀ a₁ aᵤ ih₀ ih₁ ihᵤ =>
    cases hx : x i <;> simp [prodHF, TernaryTree.eval_node, hx, ih₀, ih₁, ihᵤ]

theorem leafCount_prodHF_le {ι : Type*} (t₀ t₁ : TernaryTree ι Value) :
    (prodHF t₀ t₁).leafCount ≤ t₀.leafCount * t₁.leafCount := by
  induction t₀ with
  | leaf v =>
    cases v with
    | «false» => simp [prodHF]
    | «true» => simp [prodHF]
    | unknown =>
      simp only [prodHF, TernaryTree.leafCount_leaf, one_mul]
      exact t₁.leafCount_pos
  | node i a₀ a₁ aᵤ ih₀ ih₁ ihᵤ =>
    simp only [prodHF, TernaryTree.leafCount_node, Nat.add_mul]
    omega

theorem depth_prodHF_le {ι : Type*} (t₀ t₁ : TernaryTree ι Value) :
    (prodHF t₀ t₁).depth ≤ t₀.depth + t₁.depth := by
  induction t₀ with
  | leaf v =>
    cases v <;> simp [prodHF, TernaryTree.depth_leaf]
  | node i a₀ a₁ aᵤ ih₀ ih₁ ihᵤ =>
    simp only [prodHF, TernaryTree.depth_node]
    omega

/-- Prune redundant repeated variable queries from a Boolean decision tree without increasing
depth or leaf count. -/
@[expose] def pruneDT {ι : Type*} [DecidableEq ι] (a : ι → Option Bool) :
    DecisionTree ι Bool → DecisionTree ι Bool
  | .leaf b => .leaf b
  | .node i t₀ t₁ =>
    match a i with
    | some false => pruneDT a t₀
    | some true => pruneDT a t₁
    | none =>
      .node i (pruneDT (Function.update a i (some false)) t₀)
        (pruneDT (Function.update a i (some true)) t₁)

private theorem eval_pruneDT {ι : Type*} [DecidableEq ι] (a : ι → Option Bool)
    (t : DecisionTree ι Bool) (z : ι → Bool) (ha : ∀ i b, a i = some b → z i = b) :
    (pruneDT a t).eval z = t.eval z := by
  induction t generalizing a with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    dsimp only [pruneDT]
    cases hai : a i with
    | some b =>
      have hzi : z i = b := ha i b hai
      cases b <;> simp [DecisionTree.eval, hzi, ih₀ a ha, ih₁ a ha]
    | none =>
      cases hzi : z i with
      | «false» =>
        simp only [DecisionTree.eval, hzi, Bool.cond_false]
        refine ih₀ _ fun j b hj => ?_
        by_cases hji : j = i
        · subst hji; simp at hj; rw [hzi]; exact hj.symm
        · rw [Function.update_of_ne hji] at hj; exact ha j b hj
      | «true» =>
        simp only [DecisionTree.eval, hzi, Bool.cond_true]
        refine ih₁ _ fun j b hj => ?_
        by_cases hji : j = i
        · subst hji; simp at hj; rw [hzi]; exact hj.symm
        · rw [Function.update_of_ne hji] at hj; exact ha j b hj

private theorem leafCount_pruneDT_le {ι : Type*} [DecidableEq ι] (a : ι → Option Bool)
    (t : DecisionTree ι Bool) : (pruneDT a t).leafCount ≤ t.leafCount := by
  induction t generalizing a with
  | leaf _ => exact le_rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    dsimp only [pruneDT]
    cases a i with
    | some b =>
      cases b
      · exact (ih₀ a).trans (by simp [DecisionTree.leafCount])
      · exact (ih₁ a).trans (by simp [DecisionTree.leafCount])
    | none =>
      simp only [DecisionTree.leafCount]
      exact Nat.add_le_add (ih₀ _) (ih₁ _)

private theorem depth_pruneDT_le {ι : Type*} [DecidableEq ι] (a : ι → Option Bool)
    (t : DecisionTree ι Bool) : (pruneDT a t).depth ≤ t.depth := by
  induction t generalizing a with
  | leaf _ => exact le_rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    dsimp only [pruneDT]
    cases a i with
    | some b =>
      cases b
      · exact (ih₀ a).trans (by simp [DecisionTree.depth]; omega)
      · exact (ih₁ a).trans (by simp [DecisionTree.depth]; omega)
    | none =>
      simp only [DecisionTree.depth]
      have h0 := ih₀ (Function.update a i (some false))
      have h1 := ih₁ (Function.update a i (some true))
      omega

private def NoRepeat {ι : Type*} [DecidableEq ι] (S : Finset ι) : DecisionTree ι Bool → Prop
  | .leaf _ => True
  | .node i t₀ t₁ => i ∉ S ∧ NoRepeat (insert i S) t₀ ∧ NoRepeat (insert i S) t₁

private theorem noRepeat_pruneDT {ι : Type*} [DecidableEq ι] (a : ι → Option Bool)
    (S : Finset ι) (hS : ∀ i ∈ S, a i ≠ none) (t : DecisionTree ι Bool) :
    NoRepeat S (pruneDT a t) := by
  induction t generalizing a S with
  | leaf _ => trivial
  | node i t₀ t₁ ih₀ ih₁ =>
    dsimp only [pruneDT]
    cases hai : a i with
    | some b =>
      cases b
      · exact ih₀ a S hS
      · exact ih₁ a S hS
    | none =>
      refine ⟨fun hiS => hS i hiS hai, ?_, ?_⟩
      · refine ih₀ _ _ fun j hj => ?_
        rcases Finset.mem_insert.mp hj with rfl | hjS
        · simp
        · by_cases hji : j = i
          · subst hji; simp
          · rw [Function.update_of_ne hji]; exact hS j hjS
      · refine ih₁ _ _ fun j hj => ?_
        rcases Finset.mem_insert.mp hj with rfl | hjS
        · simp
        · by_cases hji : j = i
          · subst hji; simp
          · rw [Function.update_of_ne hji]; exact hS j hjS

private theorem noRepeat_mono {ι : Type*} [DecidableEq ι] {S₁ S₂ : Finset ι} (h : S₁ ⊆ S₂)
    {t : DecisionTree ι Bool} (ht : NoRepeat S₂ t) : NoRepeat S₁ t := by
  induction t generalizing S₁ S₂ with
  | leaf _ => trivial
  | node i t₀ t₁ ih₀ ih₁ =>
    exact ⟨fun hi => ht.1 (h hi), ih₀ (Finset.insert_subset_insert i h) ht.2.1,
      ih₁ (Finset.insert_subset_insert i h) ht.2.2⟩

/-- Product-based hazard-free conversion of a Boolean decision tree into a ternary decision tree
(Theorem 10). -/
@[expose] def toHF {ι : Type*} : DecisionTree ι Bool → TernaryTree ι Value
  | .leaf b => .leaf (Value.ofBool b)
  | .node i t₀ t₁ => .node i (toHF t₀) (toHF t₁) (prodHF (toHF t₀) (toHF t₁))

theorem leafCount_toHF_le {ι : Type*} (t : DecisionTree ι Bool) :
    (toHF t).leafCount ≤ 2 ^ t.leafCount - 1 := by
  induction t with
  | leaf b => simp [toHF, DecisionTree.leafCount]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [toHF, TernaryTree.leafCount_node, DecisionTree.leafCount]
    have hprod := leafCount_prodHF_le (toHF t₀) (toHF t₁)
    have h0 : (toHF t₀).leafCount + 1 ≤ 2 ^ t₀.leafCount := by
      have := Nat.one_le_two_pow (n := t₀.leafCount); omega
    have h1 : (toHF t₁).leafCount + 1 ≤ 2 ^ t₁.leafCount := by
      have := Nat.one_le_two_pow (n := t₁.leafCount); omega
    have hmul : ((toHF t₀).leafCount + 1) * ((toHF t₁).leafCount + 1) ≤
        2 ^ (t₀.leafCount + t₁.leafCount) := by
      rw [Nat.pow_add]
      exact Nat.mul_le_mul h0 h1
    have hsum : (toHF t₀).leafCount + (toHF t₁).leafCount +
        (prodHF (toHF t₀) (toHF t₁)).leafCount + 1 ≤
        ((toHF t₀).leafCount + 1) * ((toHF t₁).leafCount + 1) := by
      nlinarith
    have hpow : 1 ≤ 2 ^ (t₀.leafCount + t₁.leafCount) := Nat.one_le_two_pow
    omega

private theorem eval_toHF_eq_of_noRepeat {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (t : DecisionTree ι Bool) (hnr : NoRepeat S t) (x : ι → Value) (i : ι) (hi : i ∈ S)
    (v : Value) : (toHF t).eval (Function.update x i v) = (toHF t).eval x := by
  induction t generalizing S with
  | leaf b => rfl
  | node j t₀ t₁ ih₀ ih₁ =>
    have hji : j ≠ i := fun h => hnr.1 (h ▸ hi)
    simp only [toHF, TernaryTree.eval_node, Function.update_of_ne hji]
    have hi' : i ∈ insert j S := Finset.mem_insert_of_mem hi
    cases x j with
    | «false» => exact ih₀ (insert j S) hnr.2.1 hi'
    | «true» => exact ih₁ (insert j S) hnr.2.2 hi'
    | unknown =>
      rw [eval_prodHF, eval_prodHF, ih₀ (insert j S) hnr.2.1 hi', ih₁ (insert j S) hnr.2.2 hi']

private theorem eval_toHF_computes {ι : Type*} [DecidableEq ι] (t : DecisionTree ι Bool)
    (hnr : NoRepeat ∅ t) (x : ι → Value) :
    (toHF t).eval x = hfExt t.eval x := by
  induction t generalizing x with
  | leaf b =>
    symm
    exact hfExt_eq_ofBool_iff.mpr fun _ _ => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    have hnr0 : NoRepeat ∅ t₀ := noRepeat_mono (Finset.empty_subset _) hnr.2.1
    have hnr1 : NoRepeat ∅ t₁ := noRepeat_mono (Finset.empty_subset _) hnr.2.2
    have hhf0 : ∀ z : ι → Value, z i = .false →
        hfExt (DecisionTree.node i t₀ t₁).eval z = hfExt t₀.eval z := by
      intro z hz
      have hres : ∀ y ∈ resolutions z, (DecisionTree.node i t₀ t₁).eval y = t₀.eval y := by
        intro y hy
        rw [mem_resolutions_iff] at hy
        simp [DecisionTree.eval, hy i false hz]
      cases h : hfExt t₀.eval z with
      | «false» =>
        rw [hfExt_eq_false_iff] at h ⊢
        intro y hy; rw [hres y hy]; exact h y hy
      | «true» =>
        rw [hfExt_eq_true_iff] at h ⊢
        intro y hy; rw [hres y hy]; exact h y hy
      | unknown =>
        rw [hfExt_eq_unknown_iff] at h ⊢
        rcases h with ⟨⟨y₀, hy₀, h₀⟩, ⟨y₁, hy₁, h₁⟩⟩
        exact ⟨⟨y₀, hy₀, (hres y₀ hy₀).trans h₀⟩, ⟨y₁, hy₁, (hres y₁ hy₁).trans h₁⟩⟩
    have hhf1 : ∀ z : ι → Value, z i = .true →
        hfExt (DecisionTree.node i t₀ t₁).eval z = hfExt t₁.eval z := by
      intro z hz
      have hres : ∀ y ∈ resolutions z, (DecisionTree.node i t₀ t₁).eval y = t₁.eval y := by
        intro y hy
        rw [mem_resolutions_iff] at hy
        simp [DecisionTree.eval, hy i true hz]
      cases h : hfExt t₁.eval z with
      | «false» =>
        rw [hfExt_eq_false_iff] at h ⊢
        intro y hy; rw [hres y hy]; exact h y hy
      | «true» =>
        rw [hfExt_eq_true_iff] at h ⊢
        intro y hy; rw [hres y hy]; exact h y hy
      | unknown =>
        rw [hfExt_eq_unknown_iff] at h ⊢
        rcases h with ⟨⟨y₀, hy₀, h₀⟩, ⟨y₁, hy₁, h₁⟩⟩
        exact ⟨⟨y₀, hy₀, (hres y₀ hy₀).trans h₀⟩, ⟨y₁, hy₁, (hres y₁ hy₁).trans h₁⟩⟩
    cases hxi : x i with
    | «false» =>
      simp only [toHF, TernaryTree.eval_node, hxi, ih₀ hnr0]
      exact (hhf0 x hxi).symm
    | «true» =>
      simp only [toHF, TernaryTree.eval_node, hxi, ih₁ hnr1]
      exact (hhf1 x hxi).symm
    | unknown =>
      simp only [toHF, TernaryTree.eval_node, hxi, eval_prodHF]
      have hupd : Function.update x i .unknown = x := by
        funext j; by_cases hji : j = i <;> simp [hji, hxi]
      rw [← hupd, hfExt_update_unknown, hupd,
        hhf0 _ (Function.update_self i .false x), hhf1 _ (Function.update_self i .true x),
        ← ih₀ hnr0, ← ih₁ hnr1,
        eval_toHF_eq_of_noRepeat {i} t₀ hnr.2.1 x i (Finset.mem_singleton_self i) .false,
        eval_toHF_eq_of_noRepeat {i} t₁ hnr.2.2 x i (Finset.mem_singleton_self i) .true]

/-- Project a `Value`-valued ternary tree to a Boolean decision tree by dropping `.unknown`
branches and mapping `.true ↦ true` and `.false`/`.unknown ↦ false`. -/
private def toBinaryBool {ι : Type*} : TernaryTree ι Value → DecisionTree ι Bool
  | .leaf .true => .leaf true
  | .leaf _ => .leaf false
  | .node i t₀ t₁ _ => .node i (toBinaryBool t₀) (toBinaryBool t₁)

private theorem eval_toBinaryBool {ι : Type*} (t : TernaryTree ι Value) (x : ι → Bool) :
    (toBinaryBool t).eval x = decide (t.eval (Value.ofBool ∘ x) = .true) := by
  induction t with
  | leaf v => cases v <;> rfl
  | node i t₀ t₁ _ ih₀ ih₁ =>
    cases hx : x i <;> simp [toBinaryBool, TernaryTree.eval_node, hx, ih₀, ih₁]

private theorem two_mul_toBinaryBool_sub_one_le_leafCount {ι : Type*} (t : TernaryTree ι Value) :
    2 * (toBinaryBool t).leafCount - 1 ≤ t.leafCount := by
  induction t with
  | leaf v => cases v <;> simp [toBinaryBool, DecisionTree.leafCount]
  | node i t₀ t₁ tᵤ ih₀ ih₁ _ =>
    simp only [toBinaryBool, DecisionTree.leafCount, TernaryTree.leafCount_node]
    have h0 := (toBinaryBool t₀).leafCount_pos
    have h1 := (toBinaryBool t₁).leafCount_pos
    have hu := tᵤ.leafCount_pos
    omega

/-- The `n`-bit parity function `PARITY_n`. -/
@[expose] def parityFun (n : ℕ) (x : BitString n) : Bool :=
  decide (BitString.weight x % 2 = 1)

private def parityBoolTree : (n : ℕ) → Bool → DecisionTree (Fin n) Bool
  | 0, acc => .leaf acc
  | n + 1, acc =>
    .node 0 (mapVarDT Fin.succ (parityBoolTree n acc))
      (mapVarDT Fin.succ (parityBoolTree n (!acc)))

private def parityTernaryTree : (n : ℕ) → Bool → TernaryTree (Fin n) Value
  | 0, acc => .leaf (Value.ofBool acc)
  | n + 1, acc =>
    .node 0 (mapVarTT Fin.succ (parityTernaryTree n acc))
      (mapVarTT Fin.succ (parityTernaryTree n (!acc)))
      (.leaf .unknown)

private theorem weight_succ_split {n : ℕ} (x : BitString (n + 1)) :
    BitString.weight x =
      (if x 0 = true then 1 else 0) + BitString.weight (fun j : Fin n => x j.succ) := by
  simp only [BitString.weight]
  by_cases h0 : x 0 = true
  · have heq : (Finset.univ.filter fun i : Fin (n + 1) => x i = true) =
        insert 0 ((Finset.univ.filter fun j : Fin n => x j.succ = true).image Fin.succ) := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [h0]
      · simp [Fin.succ_ne_zero]
    rw [heq, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (Fin.succ_injective n)]
    simp only [h0, ite_true]
    omega
  · have heq : (Finset.univ.filter fun i : Fin (n + 1) => x i = true) =
        (Finset.univ.filter fun j : Fin n => x j.succ = true).image Fin.succ := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [h0]
      · simp
    rw [heq, Finset.card_image_of_injective _ (Fin.succ_injective n)]
    simp [h0]

private theorem eval_parityBoolTree (n : ℕ) (acc : Bool) (x : BitString n) :
    (parityBoolTree n acc).eval x = xor acc (parityFun n x) := by
  induction n generalizing acc with
  | zero =>
    have hw : BitString.weight x = 0 := by simp [BitString.weight]
    simp [parityBoolTree, parityFun, hw]
  | succ n ih =>
    simp only [parityBoolTree, DecisionTree.eval]
    have hw := weight_succ_split x
    cases hx0 : x 0 with
    | «false» =>
      simp only [Bool.cond_false]
      rw [eval_mapVarDT, ih]
      change xor acc (parityFun n (fun j : Fin n => x j.succ)) = _
      simp only [parityFun, hw, hx0, Bool.false_eq_true, ite_false, zero_add]
    | «true» =>
      simp only [Bool.cond_true]
      rw [eval_mapVarDT, ih]
      change xor (!acc) (parityFun n (fun j : Fin n => x j.succ)) = _
      simp only [parityFun, hw, hx0, ite_true]
      set m := BitString.weight fun j : Fin n => x j.succ
      rcases Nat.mod_two_eq_zero_or_one m with hm | hm
      · have h1 : (1 + m) % 2 = 1 := by omega
        cases acc <;> simp [hm, h1]
      · have h1 : (1 + m) % 2 = 0 := by omega
        cases acc <;> simp [hm, h1]

private theorem leafCount_parityBoolTree (n : ℕ) (acc : Bool) :
    (parityBoolTree n acc).leafCount = 2 ^ n := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    simp only [parityBoolTree, DecisionTree.leafCount, leafCount_mapVarDT, ih, Nat.pow_succ]
    omega

private theorem eval_parityTernaryTree (n : ℕ) (acc : Bool) (x : Fin n → Value) :
    (parityTernaryTree n acc).eval x = hfExt (fun y => xor acc (parityFun n y)) x := by
  induction n generalizing acc with
  | zero =>
    symm
    refine hfExt_eq_ofBool_iff.mpr fun y _ => ?_
    have hw : BitString.weight y = 0 := by simp [BitString.weight]
    simp [parityFun, hw]
  | succ n ih =>
    simp only [parityTernaryTree, TernaryTree.eval_node]
    cases hx0 : x 0 with
    | «false» =>
      dsimp only
      rw [eval_mapVarTT, ih]
      change hfExt (fun y => xor acc (parityFun n y)) (fun j : Fin n => x j.succ) = _
      have hres_iff : ∀ y : BitString (n + 1),
          y ∈ resolutions x ↔
            (y 0 = false ∧ (fun j : Fin n => y j.succ) ∈ resolutions fun j => x j.succ) := by
        intro y
        simp only [mem_resolutions_iff]
        constructor
        · intro hy
          exact ⟨hy 0 false hx0, fun j b hj => hy j.succ b hj⟩
        · rintro ⟨h0, hs⟩ i b hi
          refine Fin.cases ?_ (fun j hj => hs j b hj) i hi
          rw [hx0]; intro h; cases b <;> first | exact h0 | exact absurd h (by decide)
      have hfun : ∀ y : BitString (n + 1), y 0 = false →
          xor acc (parityFun (n + 1) y) = xor acc (parityFun n fun j => y j.succ) := fun y h0 => by
        simp [parityFun, weight_succ_split y, h0]
      cases h : hfExt (fun y => xor acc (parityFun n y)) (fun j => x j.succ) with
      | «false» =>
        symm
        rw [hfExt_eq_false_iff] at h ⊢
        intro y hy
        obtain ⟨h0, hs⟩ := (hres_iff y).mp hy
        rw [hfun y h0]; exact h _ hs
      | «true» =>
        symm
        rw [hfExt_eq_true_iff] at h ⊢
        intro y hy
        obtain ⟨h0, hs⟩ := (hres_iff y).mp hy
        rw [hfun y h0]; exact h _ hs
      | unknown =>
        symm
        rw [hfExt_eq_unknown_iff] at h ⊢
        rcases h with ⟨⟨y₀, hy₀, h₀⟩, ⟨y₁, hy₁, h₁⟩⟩
        refine ⟨⟨Fin.cons false y₀, (hres_iff _).mpr ⟨rfl, hy₀⟩, ?_⟩,
          ⟨Fin.cons false y₁, (hres_iff _).mpr ⟨rfl, hy₁⟩, ?_⟩⟩
        · rw [hfun _ rfl]; exact h₀
        · rw [hfun _ rfl]; exact h₁
    | «true» =>
      dsimp only
      rw [eval_mapVarTT, ih]
      change hfExt (fun y => xor (!acc) (parityFun n y)) (fun j : Fin n => x j.succ) = _
      have hres_iff : ∀ y : BitString (n + 1),
          y ∈ resolutions x ↔
            (y 0 = true ∧ (fun j : Fin n => y j.succ) ∈ resolutions fun j => x j.succ) := by
        intro y
        simp only [mem_resolutions_iff]
        constructor
        · intro hy
          exact ⟨hy 0 true hx0, fun j b hj => hy j.succ b hj⟩
        · rintro ⟨h0, hs⟩ i b hi
          refine Fin.cases ?_ (fun j hj => hs j b hj) i hi
          rw [hx0]; intro h; cases b <;> first | exact h0 | exact absurd h (by decide)
      have hfun : ∀ y : BitString (n + 1), y 0 = true →
          xor acc (parityFun (n + 1) y) = xor (!acc) (parityFun n fun j => y j.succ) :=
            fun y h0 => by
        simp only [parityFun, weight_succ_split y, h0, ite_true]
        set m := BitString.weight fun j : Fin n => y j.succ
        rcases Nat.mod_two_eq_zero_or_one m with hm | hm
        · have h1 : (1 + m) % 2 = 1 := by omega
          cases acc <;> simp [hm, h1]
        · have h1 : (1 + m) % 2 = 0 := by omega
          cases acc <;> simp [hm, h1]
      cases h : hfExt (fun y => xor (!acc) (parityFun n y)) (fun j => x j.succ) with
      | «false» =>
        symm
        rw [hfExt_eq_false_iff] at h ⊢
        intro y hy
        obtain ⟨h0, hs⟩ := (hres_iff y).mp hy
        rw [hfun y h0]; exact h _ hs
      | «true» =>
        symm
        rw [hfExt_eq_true_iff] at h ⊢
        intro y hy
        obtain ⟨h0, hs⟩ := (hres_iff y).mp hy
        rw [hfun y h0]; exact h _ hs
      | unknown =>
        symm
        rw [hfExt_eq_unknown_iff] at h ⊢
        rcases h with ⟨⟨y₀, hy₀, h₀⟩, ⟨y₁, hy₁, h₁⟩⟩
        refine ⟨⟨Fin.cons true y₀, (hres_iff _).mpr ⟨rfl, hy₀⟩, ?_⟩,
          ⟨Fin.cons true y₁, (hres_iff _).mpr ⟨rfl, hy₁⟩, ?_⟩⟩
        · rw [hfun _ rfl]; exact h₀
        · rw [hfun _ rfl]; exact h₁
    | unknown =>
      dsimp only
      rw [TernaryTree.eval_leaf]
      symm
      rw [hfExt_eq_unknown_iff]
      let x' : Fin n → Value := fun j => x j.succ
      let y₀ : BitString (n + 1) := Fin.cons false (resolveWith false x')
      let y₁ : BitString (n + 1) := Fin.cons true (resolveWith false x')
      have hy₀ : y₀ ∈ resolutions x := by
        rw [mem_resolutions_iff]
        intro i b hi
        refine Fin.cases ?_ (fun j hj => ?_) i hi
        · rw [hx0]; cases b <;> intro h <;> exact absurd h (by decide)
        · exact resolveWith_mem_resolutions false x' j b hj
      have hy₁ : y₁ ∈ resolutions x := by
        rw [mem_resolutions_iff]
        intro i b hi
        refine Fin.cases ?_ (fun j hj => ?_) i hi
        · rw [hx0]; cases b <;> intro h <;> exact absurd h (by decide)
        · exact resolveWith_mem_resolutions false x' j b hj
      have hdiff : xor acc (parityFun (n + 1) y₀) ≠ xor acc (parityFun (n + 1) y₁) := by
        have hw0 : BitString.weight y₀ = BitString.weight (resolveWith false x') := by
          simp [weight_succ_split, y₀]
        have hw1 : BitString.weight y₁ = 1 + BitString.weight (resolveWith false x') := by
          simp [weight_succ_split, y₁]
        simp only [parityFun, hw0, hw1]
        set m := BitString.weight (resolveWith false x')
        rcases Nat.mod_two_eq_zero_or_one m with hm | hm
        · have h1 : (1 + m) % 2 = 1 := by omega
          cases acc <;> simp [hm, h1]
        · have h1 : (1 + m) % 2 = 0 := by omega
          cases acc <;> simp [hm, h1]
      cases hb : xor acc (parityFun (n + 1) y₀)
      · have h1 : xor acc (parityFun (n + 1) y₁) = true := by
          cases hb1 : xor acc (parityFun (n + 1) y₁)
          · exact absurd (hb.trans hb1.symm) hdiff
          · rfl
        exact ⟨⟨y₀, hy₀, hb⟩, ⟨y₁, hy₁, h1⟩⟩
      · have h1 : xor acc (parityFun (n + 1) y₁) = false := by
          cases hb1 : xor acc (parityFun (n + 1) y₁)
          · rfl
          · exact absurd (hb.trans hb1.symm) hdiff
        exact ⟨⟨y₁, hy₁, h1⟩, ⟨y₀, hy₀, hb⟩⟩

private theorem leafCount_parityTernaryTree (n : ℕ) (acc : Bool) :
    (parityTernaryTree n acc).leafCount = 2 ^ (n + 1) - 1 := by
  induction n generalizing acc with
  | zero => simp [parityTernaryTree]
  | succ n ih =>
    simp only [parityTernaryTree, TernaryTree.leafCount_node, TernaryTree.leafCount_leaf,
      leafCount_mapVarTT, ih]
    have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
    rw [Nat.pow_succ]
    omega

private theorem leafCount_ge_two_pow_of_xor_parity {n : ℕ} (acc : Bool)
    (t : DecisionTree (Fin n) Bool) (ht : t.Computes fun x => xor acc (parityFun n x)) :
    2 ^ n ≤ t.leafCount := by
  classical
  have hpath : ∀ (s : DecisionTree (Fin n) Bool) (S : Finset (BitString n)),
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ q, s.eval (Function.update x q (!x q)) ≠ s.eval x ∧ x q ≠ y q) →
      S.card ≤ s.leafCount := by
    intro s
    induction s with
    | leaf b =>
      intro S hS
      by_cases hne : S.Nonempty
      · obtain ⟨x, hx⟩ := hne
        have hsub : S ⊆ {x} := fun y hy => by
          rw [Finset.mem_singleton]
          by_contra hxy
          obtain ⟨q, hq, _⟩ := hS y hy x hx hxy
          exact hq rfl
        exact (Finset.card_le_card hsub).trans (Finset.card_singleton x).le
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _
    | node i l r ihl ihr =>
      intro S hS
      let S₀ := S.filter fun x => x i = false
      let S₁ := S.filter fun x => x i = true
      have hcov : S ⊆ S₀ ∪ S₁ := fun x hx => by cases hxi : x i <;> simp [S₀, S₁, hx, hxi]
      have hl : S₀.card ≤ l.leafCount := ihl S₀ fun x hx y hy hxy => by
        obtain ⟨q, hq, hneq⟩ := hS x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy
        have hxi : x i = false := (Finset.mem_filter.mp hx).2
        have hyi : y i = false := (Finset.mem_filter.mp hy).2
        have hqi : q ≠ i := fun h => hneq (by rw [h, hxi, hyi])
        refine ⟨q, ?_, hneq⟩
        have hupd : Function.update x q (!x q) i = false := by
          rw [Function.update_of_ne (Ne.symm hqi), hxi]
        simpa [DecisionTree.eval, hxi, hupd] using hq
      have hr : S₁.card ≤ r.leafCount := ihr S₁ fun x hx y hy hxy => by
        obtain ⟨q, hq, hneq⟩ := hS x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy
        have hxi : x i = true := (Finset.mem_filter.mp hx).2
        have hyi : y i = true := (Finset.mem_filter.mp hy).2
        have hqi : q ≠ i := fun h => hneq (by rw [h, hxi, hyi])
        refine ⟨q, ?_, hneq⟩
        have hupd : Function.update x q (!x q) i = true := by
          rw [Function.update_of_ne (Ne.symm hqi), hxi]
        simpa [DecisionTree.eval, hxi, hupd] using hq
      have hcard := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
      simp only [DecisionTree.leafCount]
      omega
  have hflip : ∀ (x : BitString n) (q : Fin n),
      xor acc (parityFun n (Function.update x q (!x q))) ≠ xor acc (parityFun n x) := by
    intro x q
    have hw : BitString.weight (Function.update x q (!x q)) + (if x q = true then 1 else 0) =
        BitString.weight x + (if x q = true then 0 else 1) := by
      simp only [BitString.weight]
      cases hxq : x q with
      | «false» =>
        have heq : (Finset.univ.filter fun i => Function.update x q (!false) i = true) =
            insert q (Finset.univ.filter fun i => x i = true) := by
          ext i
          by_cases h : i = q
          · subst h; simp
          · simp [h]
        have hnot : q ∉ Finset.univ.filter fun i => x i = true := by simp [hxq]
        rw [heq, Finset.card_insert_of_notMem hnot]
        simp
      | «true» =>
        have heq : (Finset.univ.filter fun i => x i = true) =
            insert q (Finset.univ.filter fun i => Function.update x q (!true) i = true) := by
          ext i
          by_cases h : i = q
          · subst h; simp [hxq]
          · simp [h]
        have hnot : q ∉ Finset.univ.filter fun i => Function.update x q (!true) i = true := by
          simp
        rw [heq, Finset.card_insert_of_notMem hnot]
        simp
    simp only [parityFun]
    set a := BitString.weight (Function.update x q (!x q))
    set b := BitString.weight x
    have hpar : a % 2 ≠ b % 2 := by
      cases hxq : x q <;> simp [hxq] at hw <;> omega
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      try omega
    · cases acc <;> simp [ha, hb]
    · cases acc <;> simp [ha, hb]
  have h := hpath t Finset.univ fun x _ y _ hxy => by
    obtain ⟨q, hq⟩ : ∃ q, x q ≠ y q := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    exact ⟨q, by rw [ht, ht]; exact hflip x q, hq⟩
  simpa [BitString] using h

theorem treeSize_parityFun (n : ℕ) : treeSize (parityFun n) = 2 ^ n := by
  apply le_antisymm
  · exact (treeSize_le_leafCount fun x => by
      simpa using eval_parityBoolTree n false x).trans (leafCount_parityBoolTree n false).le
  · rw [le_treeSize_iff]
    intro t ht
    exact leafCount_ge_two_pow_of_xor_parity false t fun x => by simpa using ht x

theorem treeSizeU_parityFun (n : ℕ) : treeSizeU (parityFun n) = 2 ^ (n + 1) - 1 := by
  apply le_antisymm
  · exact (treeSizeU_le_leafCount fun x => by
      simpa using eval_parityTernaryTree n false x).trans (leafCount_parityTernaryTree n false).le
  · rw [le_treeSizeU_iff]
    intro t ht
    have hbin : (toBinaryBool t).Computes (parityFun n) := fun x => by
      rw [eval_toBinaryBool, ht (Value.ofBool ∘ x), hfExt_ofBool]
      cases parityFun n x <;> rfl
    have h1 : 2 ^ n ≤ (toBinaryBool t).leafCount :=
      (treeSize_parityFun n).symm ▸ treeSize_le_leafCount hbin
    have h2 := two_mul_toBinaryBool_sub_one_le_leafCount t
    rw [Nat.pow_succ']
    omega

/-- **Theorem 10**: For every Boolean function `f` on a finite domain,
`2 · size(f) - 1 ≤ size_u(f) ≤ 2^(size(f)) - 1`. Both bounds are tight: `PARITY_n` achieves the
lower bound (`2 · 2^n - 1 = 2^(n + 1) - 1`) and `AND_n` achieves the upper bound
(`2^(n + 1) - 1`). -/
theorem theorem_10_treeSizeU_bounds {ι : Type*} [Finite ι] (f : (ι → Bool) → Bool) :
    2 * treeSize f - 1 ≤ treeSizeU f ∧ treeSizeU f ≤ 2 ^ treeSize f - 1 := by
  classical
  constructor
  · rw [le_treeSizeU_iff]
    intro t ht
    have hbin : (toBinaryBool t).Computes f := fun x => by
      rw [eval_toBinaryBool, ht (Value.ofBool ∘ x), hfExt_ofBool]
      cases f x <;> rfl
    have hsz : treeSize f ≤ (toBinaryBool t).leafCount := treeSize_le_leafCount hbin
    have h2 := two_mul_toBinaryBool_sub_one_le_leafCount t
    omega
  · obtain ⟨t, ht, hsz⟩ := exists_computes_leafCount_eq_treeSize f
    let tp := pruneDT (fun _ => none) t
    have htp_comp : tp.Computes f := fun x => by
      rw [eval_pruneDT (fun _ => none) t x (fun _ _ h => by simp at h), ht x]
    have htp_nr : NoRepeat ∅ tp := noRepeat_pruneDT (fun _ => none) ∅ (by simp) t
    have htp_sz : tp.leafCount ≤ treeSize f := hsz ▸ leafCount_pruneDT_le (fun _ => none) t
    have hu_comp : (toHF tp).Computes (hfExt f) := fun x => by
      rw [eval_toHF_computes tp htp_nr x]
      have heq : tp.eval = f := funext htp_comp
      rw [heq]
    calc
      treeSizeU f ≤ (toHF tp).leafCount := treeSizeU_le_leafCount hu_comp
      _ ≤ 2 ^ tp.leafCount - 1 := leafCount_toHF_le tp
      _ ≤ 2 ^ treeSize f - 1 := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) htp_sz) 1

theorem theorem_10_tightness (n : ℕ) :
    treeSizeU (parityFun n) = 2 * treeSize (parityFun n) - 1 ∧
      treeSizeU (andFun n) = 2 ^ treeSize (andFun n) - 1 := by
  rw [treeSizeU_parityFun, treeSize_parityFun, (theorem_9_treeSizeU_andFun n).1,
    (theorem_9_treeSizeU_andFun n).2, Nat.pow_succ']
  exact ⟨rfl, rfl⟩

/-! ### Line-160 Witness: Lower Bound `C(3k, k) · C(2k, k) ≤ size_u(Th_{2k}^{3k})` -/

/-- Threshold function `Th_{2k}^{3k}` on `3 k` bits: `true` iff weight is at least `2 k`. -/
@[expose] def thresholdTwoK (k : ℕ) (x : BitString (3 * k)) : Bool :=
  decide (2 * k ≤ BitString.weight x)

/-- **Line-160 witness**: For every `k > 0`, `size_u(thresholdTwoK k) ≥ C(3 k, k) · C(2 k, k)` via
the fooling set of all inputs having exactly `k` zeros, `k` ones, and `k` unknowns. -/
theorem line_160_witness {k : ℕ} (hk : 0 < k) :
    (3 * k).choose k * (2 * k).choose k ≤ treeSizeU (thresholdTwoK k) := by
  classical
  rw [le_treeSizeU_iff]
  intro t ht
  let S : Finset (Fin (3 * k) → Value) :=
    Finset.univ.filter fun x =>
      (Finset.univ.filter fun i => x i = .true).card = k ∧
        (Finset.univ.filter fun i => x i = .unknown).card = k
  let P := (Finset.univ : Finset (Fin (3 * k))).powersetCard k |>.sigma fun A =>
    (Finset.univ \ A).powersetCard k
  have hPcard : P.card = (3 * k).choose k * (2 * k).choose k := by
    rw [Finset.card_sigma]
    have hinner : ∀ A ∈ (Finset.univ : Finset (Fin (3 * k))).powersetCard k,
        ((Finset.univ \ A).powersetCard k).card = (2 * k).choose k := fun A hA => by
      have hAc : A.card = k := (Finset.mem_powersetCard.mp hA).2
      rw [Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Fintype.card_fin]
      have hsub : 3 * k - k = 2 * k := by omega
      rw [hAc, hsub]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  let mkX : (Σ _ : Finset (Fin (3 * k)), Finset (Fin (3 * k))) → (Fin (3 * k) → Value) :=
    fun ⟨A, B⟩ i => if i ∈ A then .true else if i ∈ B then .unknown else .false
  have hPtoS : P.image mkX = S := by
    ext x
    simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨A, B⟩, hAB, rfl⟩
      simp only [P, Finset.mem_sigma, Finset.mem_powersetCard] at hAB
      rcases hAB with ⟨⟨_, hAc⟩, ⟨hBsub, hBc⟩⟩
      have hdisj : ∀ i ∈ B, i ∉ A := fun i hi => (Finset.mem_sdiff.mp (hBsub hi)).2
      have hT : (Finset.univ.filter fun i => mkX ⟨A, B⟩ i = .true) = A := by
        ext i; dsimp only [mkX]
        by_cases hiA : i ∈ A
        · simp [hiA]
        · by_cases hiB : i ∈ B <;> simp [hiA, hiB]
      have hU : (Finset.univ.filter fun i => mkX ⟨A, B⟩ i = .unknown) = B := by
        ext i; dsimp only [mkX]
        by_cases hiB : i ∈ B
        · simp [hiB, hdisj i hiB]
        · by_cases hiA : i ∈ A <;> simp [hiA, hiB]
      rw [hT, hU]
      exact ⟨hAc, hBc⟩
    · rintro ⟨hT, hU⟩
      let A := Finset.univ.filter fun i => x i = .true
      let B := Finset.univ.filter fun i => x i = .unknown
      refine ⟨⟨A, B⟩, ?_, ?_⟩
      · simp only [P, Finset.mem_sigma, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ _, hT⟩, ⟨fun i hi => ?_, hU⟩⟩
        rw [Finset.mem_sdiff]
        have hxi : x i = .unknown := (Finset.mem_filter.mp hi).2
        refine ⟨Finset.mem_univ _, fun hiA => ?_⟩
        have hxt : x i = .true := (Finset.mem_filter.mp hiA).2
        rw [hxi] at hxt; exact absurd hxt (by decide)
      · funext i
        dsimp only [mkX, A, B]
        cases hxi : x i <;> simp [hxi]
  have hmkX_inj : Set.InjOn mkX P := by
    intro ⟨A₁, B₁⟩ h₁ ⟨A₂, B₂⟩ h₂ heq
    rw [Finset.mem_coe] at h₁ h₂
    simp only [P, Finset.mem_sigma, Finset.mem_powersetCard] at h₁ h₂
    have hdisj₁ : ∀ i ∈ B₁, i ∉ A₁ := fun i hi => (Finset.mem_sdiff.mp (h₁.2.1 hi)).2
    have hdisj₂ : ∀ i ∈ B₂, i ∉ A₂ := fun i hi => (Finset.mem_sdiff.mp (h₂.2.1 hi)).2
    have hA : A₁ = A₂ := by
      ext i
      have hi := congrFun heq i
      dsimp only [mkX] at hi
      by_cases h1 : i ∈ A₁ <;> by_cases h2 : i ∈ A₂ <;> simp [h1, h2] at hi ⊢
      · by_cases hB : i ∈ B₂ <;> simp [hB] at hi
      · by_cases hB : i ∈ B₁ <;> simp [hB] at hi
    have hB : B₁ = B₂ := by
      ext i
      have hi := congrFun heq i
      dsimp only [mkX] at hi
      by_cases h1 : i ∈ B₁ <;> by_cases h2 : i ∈ B₂
      · simp [h1, h2]
      · have h1A : i ∉ A₁ := hdisj₁ i h1
        have h2A : i ∉ A₂ := hA ▸ h1A
        simp [h1A, h2A, h1, h2] at hi
      · have h2A : i ∉ A₂ := hdisj₂ i h2
        have h1A : i ∉ A₁ := hA.symm ▸ h2A
        simp [h1A, h2A, h1, h2] at hi
      · simp [h1, h2]
    exact Sigma.ext hA (heq_of_eq hB)
  have hScard : S.card = (3 * k).choose k * (2 * k).choose k := by
    rw [← hPtoS, Finset.card_image_of_injOn hmkX_inj, hPcard]
  have hresT_weight : ∀ x : Fin (3 * k) → Value,
      BitString.weight (resolveWith true x) =
        (Finset.univ.filter fun i => x i = .true).card +
          (Finset.univ.filter fun i => x i = .unknown).card := fun x => by
    simp only [BitString.weight]
    have hdisj : Disjoint (Finset.univ.filter fun i => x i = .true)
        (Finset.univ.filter fun i => x i = .unknown) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide)
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    cases hxi : x i <;> simp [hxi]
  have hresF_weight : ∀ x : Fin (3 * k) → Value,
      BitString.weight (resolveWith false x) =
        (Finset.univ.filter fun i => x i = .true).card := fun x => by
    simp only [BitString.weight]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases hxi : x i <;> simp [hxi]
  have hhfS : ∀ x ∈ S, hfExt (thresholdTwoK k) x = .unknown := by
    intro x hx
    obtain ⟨hT, hU⟩ := (Finset.mem_filter.mp hx).2
    rw [hfExt_eq_unknown_iff]
    refine ⟨⟨resolveWith false x, resolveWith_mem_resolutions false x, ?_⟩,
      ⟨resolveWith true x, resolveWith_mem_resolutions true x, ?_⟩⟩
    · simp only [thresholdTwoK, hresF_weight, hT, decide_eq_false_iff_not]; omega
    · simp only [thresholdTwoK, hresT_weight, hT, hU, decide_eq_true_eq]; omega
  have hmem_queries : ∀ x ∈ S, ∀ i, x i ≠ .false → i ∈ t.queries x := by
    intro x hx i hne
    obtain ⟨hT, hU⟩ := (Finset.mem_filter.mp hx).2
    apply mem_queries_of_eval_update_ne t x i .false
    rw [ht, ht, hhfS x hx]
    have hupd_f : hfExt (thresholdTwoK k) (Function.update x i .false) = .false := by
      rw [hfExt_eq_false_iff]
      intro y hy
      have hle : BitString.weight y ≤
        BitString.weight (resolveWith true (Function.update x i .false)) := by
        simp only [BitString.weight]
        refine Finset.card_le_card fun j hj => ?_
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [mem_resolutions_iff] at hy
        cases hxj : Function.update x i .false j with
        | «false» =>
          have := hy j false hxj
          rw [hj.2] at this; exact absurd this (by decide)
        | «true» => exact resolveWith_apply_true true _ hxj
        | unknown => exact resolveWith_apply_unknown true _ hxj
      have hw_upd : BitString.weight (resolveWith true (Function.update x i .false)) =
        2 * k - 1 := by
        rw [hresT_weight]
        cases hxi : x i with
        | «false» => exact absurd hxi hne
        | «true» =>
          have hT' : (Finset.univ.filter fun j => Function.update x i .false j = .true) =
              (Finset.univ.filter fun j => x j = .true).erase i := by
            ext j; by_cases hji : j = i <;> simp [hji, Function.update_of_ne]
          have hU' : (Finset.univ.filter fun j => Function.update x i .false j = .unknown) =
              Finset.univ.filter fun j => x j = .unknown := by
            ext j; by_cases hji : j = i <;> simp [hji, hxi, Function.update_of_ne]
          rw [hT', hU', Finset.card_erase_of_mem (by simp [hxi]), hT, hU]
          omega
        | unknown =>
          have hT' : (Finset.univ.filter fun j => Function.update x i .false j = .true) =
              Finset.univ.filter fun j => x j = .true := by
            ext j; by_cases hji : j = i <;> simp [hji, hxi, Function.update_of_ne]
          have hU' : (Finset.univ.filter fun j => Function.update x i .false j = .unknown) =
              (Finset.univ.filter fun j => x j = .unknown).erase i := by
            ext j; by_cases hji : j = i <;> simp [hji, Function.update_of_ne]
          rw [hT', hU', Finset.card_erase_of_mem (by simp [hxi]), hT, hU]
          omega
      simp only [thresholdTwoK, decide_eq_false_iff_not]
      omega
    rw [hupd_f]; decide
  have hinjS : Set.InjOn t.path S := by
    intro x hx y hy hpath
    funext i
    by_cases hxf : x i = .false
    · by_cases hyf : y i = .false
      · exact hxf.trans hyf.symm
      · have hq := hmem_queries y hy i hyf
        exact (eq_of_mem_queries_of_path_eq t hpath.symm hq).symm
    · have hq := hmem_queries x hx i hxf
      exact eq_of_mem_queries_of_path_eq t hpath hq
  calc
    (3 * k).choose k * (2 * k).choose k = S.card := hScard.symm
    _ ≤ t.leafCount := t.card_le_leafCount_of_injOn_path hinjS

/-! ### Theorem 12: Gradual Blow-Up Under Limited Uncertainty (`≤ k` Unknowns) -/

/-- Promise ternary decision tree size `size_{u, ≤ k}(f)` on inputs with at most `k` unknown bits.
-/
noncomputable def treeSizeUOn {ι : Type*} [Fintype ι] (k : ℕ) (f : (ι → Bool) → Bool) : ℕ :=
  sInf {s | ∃ t : TernaryTree ι Value,
    t.ComputesOn {x | numUnknown x ≤ k} (hfExt f) ∧ t.leafCount ≤ s}

theorem treeSizeUOn_le_leafCount {ι : Type*} [Fintype ι] {k : ℕ} {f : (ι → Bool) → Bool}
    {t : TernaryTree ι Value} (ht : t.ComputesOn {x | numUnknown x ≤ k} (hfExt f)) :
    treeSizeUOn k f ≤ t.leafCount :=
  Nat.sInf_le ⟨t, ht, le_rfl⟩

theorem le_treeSizeUOn_iff {ι : Type*} [Fintype ι] {k : ℕ} {f : (ι → Bool) → Bool} {s : ℕ} :
    s ≤ treeSizeUOn k f ↔ ∀ t : TernaryTree ι Value,
      t.ComputesOn {x | numUnknown x ≤ k} (hfExt f) → s ≤ t.leafCount := by
  classical
  obtain ⟨t₀, ht₀, _⟩ := TernaryTree.exists_computes (hfExt f)
  constructor
  · intro hs t ht
    exact hs.trans (treeSizeUOn_le_leafCount ht)
  · intro hall
    refine le_csInf ⟨t₀.leafCount, t₀, fun x _ => ht₀ x, le_rfl⟩ ?_
    rintro m ⟨t, ht, htm⟩
    exact (hall t ht).trans htm

/-- Limited-uncertainty product construction (Theorem 12): converts a Boolean decision tree `t`
into a ternary decision tree computing `hfExt t.eval` on inputs with at most `k` unknown bits. -/
@[expose] def limitedHF {ι : Type*} : ℕ → DecisionTree ι Bool → TernaryTree ι Value
  | _, .leaf b => .leaf (Value.ofBool b)
  | 0, .node i t₀ t₁ => .node i (limitedHF 0 t₀) (limitedHF 0 t₁) (.leaf .unknown)
  | k + 1, .node i t₀ t₁ =>
    .node i (limitedHF (k + 1) t₀) (limitedHF (k + 1) t₁)
      (prodHF (limitedHF k t₀) (limitedHF k t₁))

private theorem depth_limitedHF_le {ι : Type*} (k : ℕ) (t : DecisionTree ι Bool) :
    (limitedHF k t).depth ≤ 2 ^ k * t.depth := by
  induction k generalizing t with
  | zero =>
    induction t with
    | leaf b => simp [limitedHF, DecisionTree.depth]
    | node i t₀ t₁ ih₀ ih₁ =>
      simp only [limitedHF, TernaryTree.depth_node, TernaryTree.depth_leaf, DecisionTree.depth,
        pow_zero, one_mul] at ih₀ ih₁ ⊢
      omega
  | succ k ihk =>
    induction t with
    | leaf b => simp [limitedHF, DecisionTree.depth]
    | node i t₀ t₁ ih₀ ih₁ =>
      simp only [limitedHF, TernaryTree.depth_node, DecisionTree.depth]
      have hp := depth_prodHF_le (limitedHF k t₀) (limitedHF k t₁)
      have h0 := ihk t₀
      have h1 := ihk t₁
      have hpow : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      have hmax0 : 2 ^ (k + 1) * t₀.depth ≤ 2 ^ (k + 1) * max t₀.depth t₁.depth :=
        Nat.mul_le_mul_left _ (le_max_left _ _)
      have hmax1 : 2 ^ (k + 1) * t₁.depth ≤ 2 ^ (k + 1) * max t₀.depth t₁.depth :=
        Nat.mul_le_mul_left _ (le_max_right _ _)
      have hsum : 2 ^ k * t₀.depth + 2 ^ k * t₁.depth ≤ 2 ^ (k + 1) * max t₀.depth t₁.depth := by
        calc
          2 ^ k * t₀.depth + 2 ^ k * t₁.depth ≤
              2 ^ k * max t₀.depth t₁.depth + 2 ^ k * max t₀.depth t₁.depth :=
            Nat.add_le_add (Nat.mul_le_mul_left _ (le_max_left _ _))
              (Nat.mul_le_mul_left _ (le_max_right _ _))
          _ = 2 ^ (k + 1) * max t₀.depth t₁.depth := by rw [Nat.pow_succ']; ring
      rw [Nat.mul_add, mul_one]
      omega

private theorem leafCount_limitedHF_zero {ι : Type*} (t : DecisionTree ι Bool) :
    (limitedHF 0 t).leafCount = 2 * t.leafCount - 1 := by
  induction t with
  | leaf b => simp [limitedHF, DecisionTree.leafCount]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [limitedHF, TernaryTree.leafCount_node, TernaryTree.leafCount_leaf,
      DecisionTree.leafCount, ih₀, ih₁]
    have h0 := t₀.leafCount_pos
    have h1 := t₁.leafCount_pos
    omega

private theorem add_pow_ge_add_pow (a b e : ℕ) (he : 1 ≤ e) : a ^ e + b ^ e ≤ (a + b) ^ e := by
  induction e with
  | zero => omega
  | succ e ih =>
    rcases Nat.eq_zero_or_pos e with rfl | hpos
    · simp
    · have ih' := ih hpos
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
      have h1 : a ^ e * a + b ^ e * b ≤ (a ^ e + b ^ e) * (a + b) := by
        rw [add_mul, mul_add, mul_add]; omega
      exact h1.trans (Nat.mul_le_mul_right (a + b) ih')

private theorem leafCount_limitedHF_succ_le {ι : Type*} (k : ℕ) (t : DecisionTree ι Bool) :
    (limitedHF (k + 1) t).leafCount ≤ t.leafCount ^ (2 ^ (k + 2) - 1) := by
  induction k generalizing t with
  | zero =>
    change (limitedHF (0 + 1) t).leafCount ≤ t.leafCount ^ 3
    induction t with
    | leaf b => simp [limitedHF, DecisionTree.leafCount]
    | node i t₀ t₁ ih₀ ih₁ =>
      simp only [limitedHF, TernaryTree.leafCount_node, DecisionTree.leafCount]
      have hprod := leafCount_prodHF_le (limitedHF 0 t₀) (limitedHF 0 t₁)
      rw [leafCount_limitedHF_zero, leafCount_limitedHF_zero] at hprod
      have h0 : 1 ≤ t₀.leafCount := t₀.leafCount_pos
      have h1 : 1 ≤ t₁.leafCount := t₁.leafCount_pos
      set a := t₀.leafCount
      set b := t₁.leafCount
      have hlin : (2 * a - 1) * (2 * b - 1) ≤ 3 * a ^ 2 * b + 3 * a * b ^ 2 := by
        have ha : 2 * a - 1 ≤ 2 * a := Nat.sub_le _ _
        have hb : 2 * b - 1 ≤ 2 * b := Nat.sub_le _ _
        have hmul : (2 * a - 1) * (2 * b - 1) ≤ 4 * a * b := by
          calc
            (2 * a - 1) * (2 * b - 1) ≤ (2 * a) * (2 * b) := Nat.mul_le_mul ha hb
            _ = 4 * a * b := by ring
        nlinarith
      have hexp : (a + b) ^ 3 = a ^ 3 + b ^ 3 + (3 * a ^ 2 * b + 3 * a * b ^ 2) := by ring
      omega
  | succ k ihk =>
    set e := 2 ^ (k + 2) - 1
    have he1 : 1 ≤ e := by
      have : 4 ≤ 2 ^ (k + 2) := by
        calc
          4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have he_next : 2 ^ (k + 3) - 1 = 2 * e + 1 := by
      have hpow : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := Nat.pow_succ'
      have hpos : 1 ≤ 2 ^ (k + 2) := Nat.one_le_two_pow
      omega
    rw [he_next]
    induction t with
    | leaf b => simp [limitedHF, DecisionTree.leafCount]
    | node i t₀ t₁ ih₀ ih₁ =>
      simp only [limitedHF, TernaryTree.leafCount_node, DecisionTree.leafCount] at ih₀ ih₁ ⊢
      have hprod := leafCount_prodHF_le (limitedHF (k + 1) t₀) (limitedHF (k + 1) t₁)
      have h0 := ihk t₀
      have h1 := ihk t₁
      set a := t₀.leafCount
      set b := t₁.leafCount
      have hmul : (limitedHF (k + 1) t₀).leafCount * (limitedHF (k + 1) t₁).leafCount ≤
          a ^ e * b ^ e := Nat.mul_le_mul h0 h1
      have hpow_le : a ^ e + b ^ e ≤ (a + b) ^ e := add_pow_ge_add_pow a b e he1
      have hsq : (a ^ e + b ^ e) ^ 2 ≤ ((a + b) ^ e) ^ 2 := Nat.pow_le_pow_left hpow_le 2
      have hstep : (a + b) * (a ^ e + b ^ e) ^ 2 ≤ (a + b) ^ (2 * e + 1) := by
        have hrew : (a + b) ^ (2 * e + 1) = (a + b) * ((a + b) ^ e) ^ 2 := by
          rw [Nat.pow_succ', Nat.mul_comm 2 e, Nat.pow_mul]
        rw [hrew]
        exact Nat.mul_le_mul_left (a + b) hsq
      have hexp : (a + b) * (a ^ e + b ^ e) ^ 2 =
          a ^ (2 * e + 1) + b ^ (2 * e + 1) +
            (a * b ^ (2 * e) + b * a ^ (2 * e) + 2 * (a + b) * (a ^ e * b ^ e)) := by
        have h2a : a * (a ^ e) ^ 2 = a ^ (2 * e + 1) := by
          rw [← Nat.pow_mul, Nat.mul_comm e 2, ← Nat.pow_succ']
        have h2b : b * (b ^ e) ^ 2 = b ^ (2 * e + 1) := by
          rw [← Nat.pow_mul, Nat.mul_comm e 2, ← Nat.pow_succ']
        have ha2e : (a ^ e) ^ 2 = a ^ (2 * e) := by rw [← Nat.pow_mul, Nat.mul_comm e 2]
        have hb2e : (b ^ e) ^ 2 = b ^ (2 * e) := by rw [← Nat.pow_mul, Nat.mul_comm e 2]
        nlinarith
      have ha1 : 1 ≤ a := t₀.leafCount_pos
      have hb1 : 1 ≤ b := t₁.leafCount_pos
      have hmid : a ^ e * b ^ e ≤ 2 * (a + b) * (a ^ e * b ^ e) := by nlinarith
      omega

private theorem eval_limitedHF_eq_of_noRepeat {ι : Type*} [DecidableEq ι] (k : ℕ) (S : Finset ι)
    (t : DecisionTree ι Bool) (hnr : NoRepeat S t) (x : ι → Value) (i : ι) (hi : i ∈ S)
    (v : Value) : (limitedHF k t).eval (Function.update x i v) = (limitedHF k t).eval x := by
  induction k generalizing t S with
  | zero =>
    induction t generalizing S with
    | leaf b => rfl
    | node j t₀ t₁ ih₀ ih₁ =>
      have hji : j ≠ i := fun h => hnr.1 (h ▸ hi)
      simp only [limitedHF, TernaryTree.eval_node, Function.update_of_ne hji]
      have hi' : i ∈ insert j S := Finset.mem_insert_of_mem hi
      cases x j with
      | «false» => exact ih₀ (insert j S) hnr.2.1 hi'
      | «true» => exact ih₁ (insert j S) hnr.2.2 hi'
      | unknown => rfl
  | succ k ihk =>
    induction t generalizing S with
    | leaf b => rfl
    | node j t₀ t₁ ih₀ ih₁ =>
      have hji : j ≠ i := fun h => hnr.1 (h ▸ hi)
      simp only [limitedHF, TernaryTree.eval_node, Function.update_of_ne hji]
      have hi' : i ∈ insert j S := Finset.mem_insert_of_mem hi
      cases x j with
      | «false» => exact ih₀ (insert j S) hnr.2.1 hi'
      | «true» => exact ih₁ (insert j S) hnr.2.2 hi'
      | unknown =>
        rw [eval_prodHF, eval_prodHF, ihk (insert j S) t₀ hnr.2.1 hi',
          ihk (insert j S) t₁ hnr.2.2 hi']

private theorem numUnknown_update_of_unknown {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → Value) (i : ι) (hxi : x i = .unknown) (b : Bool) :
    numUnknown (Function.update x i (Value.ofBool b)) + 1 = numUnknown x := by
  simp only [numUnknown_eq_card]
  have hfilt : (Finset.univ.filter fun j => Function.update x i (Value.ofBool b) j = .unknown) =
      (Finset.univ.filter fun j => x j = .unknown).erase i := by
    ext j
    by_cases hji : j = i
    · subst hji
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        not_true_eq_false, false_and, iff_false]
      rw [Function.update_self]
      cases b <;> decide
    · simp [hji]
  have hmem : i ∈ Finset.univ.filter fun j => x j = .unknown := by simp [hxi]
  rw [hfilt, Finset.card_erase_add_one hmem]

private theorem eval_limitedHF_computesOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (t : DecisionTree ι Bool) (hnr : NoRepeat ∅ t) (x : ι → Value)
    (hx : numUnknown x ≤ k) :
    (limitedHF k t).eval x = hfExt t.eval x := by
  induction k generalizing t x with
  | zero =>
    have h0 : ∀ i, x i ≠ .unknown := fun i hxi => by
      have hpos : 0 < numUnknown x := by
        rw [numUnknown_eq_card]
        exact Finset.card_pos.mpr ⟨i, by simp [hxi]⟩
      omega
    induction t with
    | leaf b =>
      symm
      exact hfExt_eq_ofBool_iff.mpr fun _ _ => rfl
    | node i t₀ t₁ ih₀ ih₁ =>
      have hnr0 : NoRepeat ∅ t₀ := noRepeat_mono (Finset.empty_subset _) hnr.2.1
      have hnr1 : NoRepeat ∅ t₁ := noRepeat_mono (Finset.empty_subset _) hnr.2.2
      cases hxi : x i with
      | «false» =>
        simp only [limitedHF, TernaryTree.eval_node, hxi, ih₀ hnr0]
        have hres : ∀ y ∈ resolutions x, (DecisionTree.node i t₀ t₁).eval y = t₀.eval y := by
          intro y hy; rw [mem_resolutions_iff] at hy; simp [DecisionTree.eval, hy i false hxi]
        cases h : hfExt t₀.eval x with
        | «false» =>
          symm; rw [hfExt_eq_false_iff]; rw [hfExt_eq_false_iff] at h
          intro y hy; rw [hres y hy]; exact h y hy
        | «true» =>
          symm; rw [hfExt_eq_true_iff]; rw [hfExt_eq_true_iff] at h
          intro y hy; rw [hres y hy]; exact h y hy
        | unknown =>
          symm; rw [hfExt_eq_unknown_iff]; rw [hfExt_eq_unknown_iff] at h
          rcases h with ⟨⟨y₀, hy₀, h₀⟩, ⟨y₁, hy₁, h₁⟩⟩
          exact ⟨⟨y₀, hy₀, (hres y₀ hy₀).trans h₀⟩, ⟨y₁, hy₁, (hres y₁ hy₁).trans h₁⟩⟩
      | «true» =>
        simp only [limitedHF, TernaryTree.eval_node, hxi, ih₁ hnr1]
        have hres : ∀ y ∈ resolutions x, (DecisionTree.node i t₀ t₁).eval y = t₁.eval y := by
          intro y hy; rw [mem_resolutions_iff] at hy; simp [DecisionTree.eval, hy i true hxi]
        cases h : hfExt t₁.eval x with
        | «false» =>
          symm; rw [hfExt_eq_false_iff]; rw [hfExt_eq_false_iff] at h
          intro y hy; rw [hres y hy]; exact h y hy
        | «true» =>
          symm; rw [hfExt_eq_true_iff]; rw [hfExt_eq_true_iff] at h
          intro y hy; rw [hres y hy]; exact h y hy
        | unknown =>
          symm; rw [hfExt_eq_unknown_iff]; rw [hfExt_eq_unknown_iff] at h
          rcases h with ⟨⟨y₀, hy₀, h₀⟩, ⟨y₁, hy₁, h₁⟩⟩
          exact ⟨⟨y₀, hy₀, (hres y₀ hy₀).trans h₀⟩, ⟨y₁, hy₁, (hres y₁ hy₁).trans h₁⟩⟩
      | unknown => exact absurd hxi (h0 i)
  | succ k ihk =>
    induction t generalizing x with
    | leaf b =>
      symm
      exact hfExt_eq_ofBool_iff.mpr fun _ _ => rfl
    | node i t₀ t₁ ih₀ ih₁ =>
      have hnr0 : NoRepeat ∅ t₀ := noRepeat_mono (Finset.empty_subset _) hnr.2.1
      have hnr1 : NoRepeat ∅ t₁ := noRepeat_mono (Finset.empty_subset _) hnr.2.2
      have hhf0 : ∀ z : ι → Value, z i = .false →
          hfExt (DecisionTree.node i t₀ t₁).eval z = hfExt t₀.eval z := by
        intro z hz
        have hres : ∀ y ∈ resolutions z, (DecisionTree.node i t₀ t₁).eval y = t₀.eval y := by
          intro y hy; rw [mem_resolutions_iff] at hy; simp [DecisionTree.eval, hy i false hz]
        cases h : hfExt t₀.eval z with
        | «false» =>
          rw [hfExt_eq_false_iff] at h ⊢; intro y hy; rw [hres y hy]; exact h y hy
        | «true» =>
          rw [hfExt_eq_true_iff] at h ⊢; intro y hy; rw [hres y hy]; exact h y hy
        | unknown =>
          rw [hfExt_eq_unknown_iff] at h ⊢
          rcases h with ⟨⟨y₀, hy₀, h₀⟩, ⟨y₁, hy₁, h₁⟩⟩
          exact ⟨⟨y₀, hy₀, (hres y₀ hy₀).trans h₀⟩, ⟨y₁, hy₁, (hres y₁ hy₁).trans h₁⟩⟩
      have hhf1 : ∀ z : ι → Value, z i = .true →
          hfExt (DecisionTree.node i t₀ t₁).eval z = hfExt t₁.eval z := by
        intro z hz
        have hres : ∀ y ∈ resolutions z, (DecisionTree.node i t₀ t₁).eval y = t₁.eval y := by
          intro y hy; rw [mem_resolutions_iff] at hy; simp [DecisionTree.eval, hy i true hz]
        cases h : hfExt t₁.eval z with
        | «false» =>
          rw [hfExt_eq_false_iff] at h ⊢; intro y hy; rw [hres y hy]; exact h y hy
        | «true» =>
          rw [hfExt_eq_true_iff] at h ⊢; intro y hy; rw [hres y hy]; exact h y hy
        | unknown =>
          rw [hfExt_eq_unknown_iff] at h ⊢
          rcases h with ⟨⟨y₀, hy₀, h₀⟩, ⟨y₁, hy₁, h₁⟩⟩
          exact ⟨⟨y₀, hy₀, (hres y₀ hy₀).trans h₀⟩, ⟨y₁, hy₁, (hres y₁ hy₁).trans h₁⟩⟩
      cases hxi : x i with
      | «false» =>
        simp only [limitedHF, TernaryTree.eval_node, hxi, ih₀ hnr0 x hx]
        exact (hhf0 x hxi).symm
      | «true» =>
        simp only [limitedHF, TernaryTree.eval_node, hxi, ih₁ hnr1 x hx]
        exact (hhf1 x hxi).symm
      | unknown =>
        simp only [limitedHF, TernaryTree.eval_node, hxi, eval_prodHF]
        have hupd : Function.update x i .unknown = x := by
          funext j; by_cases hji : j = i <;> simp [hji, hxi]
        have hu0 : numUnknown (Function.update x i .false) ≤ k := by
          have h := numUnknown_update_of_unknown x i hxi false
          change numUnknown (Function.update x i .false) + 1 = numUnknown x at h
          omega
        have hu1 : numUnknown (Function.update x i .true) ≤ k := by
          have h := numUnknown_update_of_unknown x i hxi true
          change numUnknown (Function.update x i .true) + 1 = numUnknown x at h
          omega
        rw [← hupd, hfExt_update_unknown, hupd,
          hhf0 _ (Function.update_self i .false x), hhf1 _ (Function.update_self i .true x),
          ← ihk t₀ hnr0 _ hu0, ← ihk t₁ hnr1 _ hu1,
          eval_limitedHF_eq_of_noRepeat k {i} t₀ hnr.2.1 x i (Finset.mem_singleton_self i) .false,
          eval_limitedHF_eq_of_noRepeat k {i} t₁ hnr.2.2 x i (Finset.mem_singleton_self i) .true]

/-- **Theorem 12**: On inputs with at most `k` unknown bits:
1. `D_{u, ≤ k}(f) ≤ 2^k · D(f)` for every `k : ℕ`;
2. `size_{u, ≤ k}(f) ≤ size(f)^(2^(k + 1) - 1)` for every `k ≥ 1`;
3. `size_{u, ≤ 0}(f) ≤ 2 · size(f) - 1` at `k = 0`. -/
theorem theorem_12_limited_uncertainty {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool) :
    (∀ k : ℕ, complexityUOn k f ≤ 2 ^ k * DecisionTree.complexity f) ∧
      (∀ k : ℕ, 1 ≤ k → treeSizeUOn k f ≤ treeSize f ^ (2 ^ (k + 1) - 1)) ∧
      treeSizeUOn 0 f ≤ 2 * treeSize f - 1 := by
  classical
  refine ⟨fun k => ?_, fun k hk => ?_, ?_⟩
  · obtain ⟨t, ht, hd⟩ := DecisionTree.exists_computes_depth_eq_complexity f
    let tp := pruneDT (fun _ => none) t
    have htp_comp : tp.Computes f := fun x => by
      rw [eval_pruneDT (fun _ => none) t x (fun _ _ h => by simp at h), ht x]
    have htp_nr : NoRepeat ∅ tp := noRepeat_pruneDT (fun _ => none) ∅ (by simp) t
    have hcomp : (limitedHF k tp).ComputesOn {x | numUnknown x ≤ k} (hfExt f) := fun x hx => by
      rw [eval_limitedHF_computesOn k tp htp_nr x hx]
      have heq : tp.eval = f := funext htp_comp
      rw [heq]
    calc
      complexityUOn k f ≤ (limitedHF k tp).depth := complexityUOn_le_depth hcomp
      _ ≤ 2 ^ k * tp.depth := depth_limitedHF_le k tp
      _ ≤ 2 ^ k * DecisionTree.complexity f :=
        Nat.mul_le_mul_left _ (hd ▸ depth_pruneDT_le (fun _ => none) t)
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    obtain ⟨t, ht, hs⟩ := exists_computes_leafCount_eq_treeSize f
    let tp := pruneDT (fun _ => none) t
    have htp_comp : tp.Computes f := fun x => by
      rw [eval_pruneDT (fun _ => none) t x (fun _ _ h => by simp at h), ht x]
    have htp_nr : NoRepeat ∅ tp := noRepeat_pruneDT (fun _ => none) ∅ (by simp) t
    have hcomp : (limitedHF (k' + 1) tp).ComputesOn {x | numUnknown x ≤ k' + 1} (hfExt f) :=
      fun x hx => by
        rw [eval_limitedHF_computesOn (k' + 1) tp htp_nr x hx]
        have heq : tp.eval = f := funext htp_comp
        rw [heq]
    calc
      treeSizeUOn (k' + 1) f ≤ (limitedHF (k' + 1) tp).leafCount := treeSizeUOn_le_leafCount hcomp
      _ ≤ tp.leafCount ^ (2 ^ (k' + 2) - 1) := leafCount_limitedHF_succ_le k' tp
      _ ≤ treeSize f ^ (2 ^ (k' + 2) - 1) :=
        Nat.pow_le_pow_left (hs ▸ leafCount_pruneDT_le (fun _ => none) t) _
  · obtain ⟨t, ht, hs⟩ := exists_computes_leafCount_eq_treeSize f
    let tp := pruneDT (fun _ => none) t
    have htp_comp : tp.Computes f := fun x => by
      rw [eval_pruneDT (fun _ => none) t x (fun _ _ h => by simp at h), ht x]
    have htp_nr : NoRepeat ∅ tp := noRepeat_pruneDT (fun _ => none) ∅ (by simp) t
    have hcomp : (limitedHF 0 tp).ComputesOn {x | numUnknown x ≤ 0} (hfExt f) := fun x hx => by
      rw [eval_limitedHF_computesOn 0 tp htp_nr x hx]
      have heq : tp.eval = f := funext htp_comp
      rw [heq]
    calc
      treeSizeUOn 0 f ≤ (limitedHF 0 tp).leafCount := treeSizeUOn_le_leafCount hcomp
      _ = 2 * tp.leafCount - 1 := leafCount_limitedHF_zero tp
      _ ≤ 2 * treeSize f - 1 := by
        have hle : tp.leafCount ≤ treeSize f := hs ▸ leafCount_pruneDT_le (fun _ => none) t
        omega

/-- 1-bit identity function witnessing the `k = 0` ternary-vs-binary leaf-count discrepancy in
Theorem 12. -/
@[expose] def idBit1 (x : BitString 1) : Bool := x 0

/-- **Theorem 12 `k = 0` counterexample**: For `idBit1`, Boolean `size(idBit1) = 2`, whereas every
ternary decision tree computing `hfExt idBit1` on `0`-unknown inputs has at least `3` leaves
(`size_{u, ≤ 0}(idBit1) = 3 > 2 = size(idBit1)^(2^1 - 1)`), because every internal ternary node has
three children (including the unreachable `.unknown` branch). -/
theorem theorem_12_k0_counterexample :
    treeSize idBit1 = 2 ∧ treeSizeUOn 0 idBit1 = 3 ∧
      treeSize idBit1 ^ (2 ^ (0 + 1) - 1) < treeSizeUOn 0 idBit1 := by
  have hbin : treeSize idBit1 = 2 := by
    have heq : idBit1 = andFun 1 := funext fun x => by
      simp only [idBit1, andFun_apply]
      cases hx : x 0 with
      | «false» =>
        symm
        rw [decide_eq_false_iff_not]
        intro h; have := h 0; rw [hx] at this; exact absurd this (by decide)
      | «true» =>
        symm
        rw [decide_eq_true_eq]
        intro i; rw [Fin.eq_zero i]; exact hx
    rw [heq, treeSize_andFun]
  have hter : treeSizeUOn 0 idBit1 = 3 := by
    apply le_antisymm
    · have h := (theorem_12_limited_uncertainty idBit1).2.2
      rw [hbin] at h
      exact h
    · rw [le_treeSizeUOn_iff]
      intro t ht
      cases t with
      | leaf v =>
        exfalso
        have h0 := ht (fun _ => .false) (by simp [numUnknown_eq_card])
        have h1 := ht (fun _ => .true) (by simp [numUnknown_eq_card])
        have hf0 : hfExt idBit1 (fun _ => .false) = .false := by
          rw [hfExt_eq_false_iff]
          intro y hy; rw [mem_resolutions_iff] at hy; exact hy 0 false rfl
        have ht1 : hfExt idBit1 (fun _ => .true) = .true := by
          rw [hfExt_eq_true_iff]
          intro y hy; rw [mem_resolutions_iff] at hy; exact hy 0 true rfl
        simp only [TernaryTree.eval_leaf] at h0 h1
        rw [hf0] at h0; rw [ht1] at h1
        exact absurd (h0.symm.trans h1) (by decide)
      | node i t₀ t₁ tᵤ =>
        simp only [TernaryTree.leafCount_node]
        have := t₀.leafCount_pos
        have := t₁.leafCount_pos
        have := tᵤ.leafCount_pos
        omega
  refine ⟨hbin, hter, ?_⟩
  rw [hbin, hter]
  decide

end

end Papers.lipics_mfcs_2025_17
