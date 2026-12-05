module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Fischer, Marvin Künnemann, Mirza
   Redžić, Julian Stieß, "The Role of Regularity in (Hyper-)Clique Detection and Implications
   for Optimizing Boolean CSPs", arXiv:2505.17314, https://arxiv.org/abs/2505.17314, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2025.78. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17314.CSPWrap

import CslibFrontier.Computability.WordRAM.CountingLoop
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Foundations for Theorem 4.3(1, 3) and `Ω(n^4)` Set-Instance Lower Bound

Provides shared flat-encoding pointer lemmas (`constraintPtr`), degree-`≤ 1` affine decomposition,
greedy top-`k` optimality, and the unconditional `Ω(n^4)` Word-RAM lower bound on duplicate-free
set instances when `familyMaxArity F > k` (`not_maxCSPSetAtRate_xor4_lt_four`, `article.tex:481`)
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset PaperLib PaperLib.BooleanFunction

/-! ### 1. Shared `ExecWithin` Branch Helpers and `encodeCSPInstance` Pointer Lemmas -/

/-- `ExecWithin` positive-branch combinator. -/
theorem alg_branch_pos {R w n1 : ℕ} {cond : Cond R} {c1 c2 : Code .standard R}
    {x y : Data R} (hc : cond.Holds x) (he : ExecWithin w c1 x y n1) :
    ExecWithin w (.branch cond c1 c2) x y (n1 + 2) := by
  obtain ⟨m, hm, e⟩ := he
  exact ⟨m + 1, by omega, .branch_pos hc e⟩

/-- `ExecWithin` negative-branch combinator. -/
theorem alg_branch_neg {R w n2 : ℕ} {cond : Cond R} {c1 c2 : Code .standard R}
    {x y : Data R} (hc : ¬cond.Holds x) (he : ExecWithin w c2 x y n2) :
    ExecWithin w (.branch cond c1 c2) x y (n2 + 2) := by
  obtain ⟨m, hm, e⟩ := he
  exact ⟨m + 2, by omega, .branch_neg hc e⟩

/-- Unindexed counting-loop wrapper around `ExecWithin.loop_count`. -/
theorem alg_loop_count1 {R w N T : ℕ} {index limit : Fin R}
    {body : Code .standard R} (P : Data R → Prop)
    (hlimit : ∀ s, P s → s.regs limit = N)
    (hstep : ∀ s, P s → s.regs index < s.regs limit →
      ∃ t, ExecWithin w body s t T ∧ P t ∧ t.regs index = s.regs index + 1)
    {x : Data R} (hle : x.regs index ≤ N) (hx : P x) :
    ∃ y, ExecWithin w (.loop (.lt index limit) body) x y
      ((N - x.regs index) * (T + 2) + 2) ∧ P y ∧ y.regs limit ≤ y.regs index := by
  obtain ⟨y, ey, ⟨hyP, _⟩, hy_idx⟩ :=
    ExecWithin.loop_count (fun q s ↦ P s ∧ s.regs index = q)
      (fun s hs ↦ hlimit s hs.1)
      (fun s hs hlt ↦ by
        rw [← hlimit s hs.1] at hlt
        obtain ⟨t, ht, hPt, hidx⟩ := hstep s hs.1 hlt
        exact ⟨t, ht, ⟨hPt, hidx⟩, hidx⟩)
      hle ⟨hx, rfl⟩
  exact ⟨y, ey, hyP, by rw [hlimit y hyP, hy_idx]⟩

/-- Memory address of the `q`-th constraint header (`c_q.predIdx.val`) in
`Data.init (encodeCSPInstance Φ)`. -/
@[expose] def constraintPtr {F : ConstraintFamily} (Φ : CSPInstance F) (q : ℕ) : ℕ :=
  3 + ((Φ.constraints.take q).map fun c ↦ 1 + (F[c.predIdx]).arity).sum

/-- `constraintPtr Φ 0 = 3`. -/
@[simp] theorem constraintPtr_zero {F : ConstraintFamily} (Φ : CSPInstance F) :
    constraintPtr Φ 0 = 3 := rfl

/-- Step recurrence `constraintPtr Φ (q + 1) = constraintPtr Φ q + 1 + (F[c_q.predIdx]).arity`. -/
theorem constraintPtr_succ {F : ConstraintFamily} (Φ : CSPInstance F) {q : ℕ}
    (hq : q < Φ.constraints.length) :
    constraintPtr Φ (q + 1) =
      constraintPtr Φ q + 1 + (F[(Φ.constraints[q]'hq).predIdx]).arity := by
  unfold constraintPtr
  rw [List.take_succ_eq_append_getElem hq, List.map_append, List.sum_append, List.map_singleton,
    List.sum_singleton]
  omega

/-- At `q = Φ.constraints.length`, `constraintPtr Φ m = (encodeCSPInstance Φ).length + 1`. -/
theorem constraintPtr_length {F : ConstraintFamily} (Φ : CSPInstance F) :
    constraintPtr Φ Φ.constraints.length = (encodeCSPInstance Φ).length + 1 := by
  unfold constraintPtr; rw [encodeCSPInstance_eq]
  rw [List.take_length, List.length_append, List.length_cons, List.length_cons, List.length_nil,
    List.length_flatMap]
  have hmap : (Φ.constraints.map fun c ↦
      (c.predIdx.val :: List.ofFn (fun j : Fin (F[c.predIdx].arity) ↦ (c.vars j).val)).length) =
      (Φ.constraints.map fun c ↦ 1 + (F[c.predIdx]).arity) := by
    refine List.map_congr_left fun c _ ↦ ?_
    simp [Nat.add_comm]
  rw [hmap]
  omega

/-- Upper bound `constraintPtr Φ q ≤ (encodeCSPInstance Φ).length + 1`. -/
theorem constraintPtr_le_length {F : ConstraintFamily} (Φ : CSPInstance F) {q : ℕ}
    (_hq : q ≤ Φ.constraints.length) :
    constraintPtr Φ q ≤ (encodeCSPInstance Φ).length + 1 := by
  rw [← constraintPtr_length Φ]
  unfold constraintPtr
  have hsplit : Φ.constraints =
      Φ.constraints.take q ++ Φ.constraints.drop q := (List.take_append_drop q _).symm
  conv_rhs => rw [List.take_length, hsplit, List.map_append, List.sum_append]
  omega

/-- Exact memory reads at `constraintPtr Φ q` (`predIdx`) and `constraintPtr Φ q + 1 + j`
(`(c.vars j).val`) in `Data.init (encodeCSPInstance Φ)`. -/
theorem init_mem_constraintPtr {F : ConstraintFamily} {R : ℕ} (Φ : CSPInstance F)
    {q : ℕ} (hq : q < Φ.constraints.length) :
    let c := Φ.constraints[q]'hq
    (Data.init (encodeCSPInstance Φ) : Data R).mem (constraintPtr Φ q) = c.predIdx.val ∧
    ∀ j : Fin (F[c.predIdx].arity),
      (Data.init (encodeCSPInstance Φ) : Data R).mem (constraintPtr Φ q + 1 + j.val) =
        (c.vars j).val := by
  intro c
  let off := ((Φ.constraints.take q).map fun d ↦ 1 + (F[d.predIdx]).arity).sum
  have hsplit : Φ.constraints =
      Φ.constraints.take q ++ c :: Φ.constraints.drop (q + 1) := by
    conv_lhs => rw [← List.take_append_drop q Φ.constraints]
    rw [List.drop_eq_getElem_cons hq]
  have htake_len : ((Φ.constraints.take q).flatMap fun d ↦
      d.predIdx.val :: List.ofFn (fun i : Fin (F[d.predIdx].arity) ↦ (d.vars i).val)).length =
      off := by
    dsimp only [off]
    rw [List.length_flatMap]
    refine congrArg List.sum (List.map_congr_left fun d _ ↦ ?_)
    simp [Nat.add_comm]
  have hhead_len : (c.predIdx.val ::
      List.ofFn (fun i : Fin (F[c.predIdx].arity) ↦ (c.vars i).val)).length =
      1 + (F[c.predIdx]).arity := by
    simp [Nat.add_comm]
  refine ⟨?_, fun j ↦ ?_⟩
  · rw [show constraintPtr Φ q = (2 + off) + 1 by unfold constraintPtr; dsimp only [off]; omega]
    rw [Data.init_mem_succ, List.getD_eq_getElem?_getD]
    rw [encodeCSPInstance_eq]
    rw [List.getElem?_append_right (by simp)]
    simp only [List.length_cons, List.length_nil, show 2 + off - 2 = off from by omega]
    conv_lhs => rw [hsplit]
    rw [List.flatMap_append, List.flatMap_cons,
      List.getElem?_append_right (by rw [htake_len]), htake_len, Nat.sub_self]
    simp
  · rw [show constraintPtr Φ q + 1 + j.val = (2 + off + 1 + j.val) + 1 by
      unfold constraintPtr; dsimp only [off]; omega]
    rw [Data.init_mem_succ, List.getD_eq_getElem?_getD]
    rw [encodeCSPInstance_eq]
    rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_cons, List.length_nil,
      show 2 + off + 1 + j.val - 2 = off + (1 + j.val) from by omega]
    conv_lhs => rw [hsplit]
    rw [List.flatMap_append, List.flatMap_cons,
      List.getElem?_append_right (by rw [htake_len]; omega), htake_len,
      show off + (1 + j.val) - off = 1 + j.val from by omega,
      List.getElem?_append_left (by rw [hhead_len]; have := j.isLt; omega)]
    rw [Nat.add_comm 1 j.val, List.getElem?_cons_succ, List.getElem?_ofFn, dite_eq_left j.isLt,
      Option.getD_some]

/-- Bijection between `weightKAssignments n k` and `(Finset.univ : Finset (Fin n)).powersetCard k`.
-/
theorem maxCSPVal_eq_sup_powersetCard {F : ConstraintFamily} (k : ℕ) (Φ : CSPInstance F) :
    maxCSPVal k Φ =
      ((Finset.univ : Finset (Fin Φ.n)).powersetCard k).sup
        (fun S ↦ Φ.eval (fun u ↦ decide (u ∈ S))) := by
  rw [maxCSPVal_eq_sup]
  refine le_antisymm (Finset.sup_le fun a ha ↦ ?_) (Finset.sup_le fun S hS ↦ ?_)
  · have hwt : IsWeightK k a := mem_weightKAssignments.mp ha
    let S : Finset (Fin Φ.n) := Finset.univ.filter fun u ↦ a u = true
    have hS : S ∈ (Finset.univ : Finset (Fin Φ.n)).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hwt⟩
    have ha_eq : (fun u ↦ decide (u ∈ S)) = a := by
      funext u; simp [S]
    rw [← ha_eq]
    exact Finset.le_sup (f := fun T ↦ Φ.eval (fun u ↦ decide (u ∈ T))) hS
  · have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    let a : Fin Φ.n → Bool := fun u ↦ decide (u ∈ S)
    have hwt : IsWeightK k a := by
      change #(Finset.univ.filter fun u : Fin Φ.n ↦ decide (u ∈ S) = true) = k
      have hEq : (Finset.univ.filter fun u : Fin Φ.n ↦ decide (u ∈ S) = true) = S := by
        ext u; simp
      rw [hEq, hcard]
    exact Finset.le_sup (f := Φ.eval) (mem_weightKAssignments.mpr hwt)

/-! ### 2. Degree-`≤ 1` Linear Decomposition and Greedy Top-`k` Optimality -/

/-- Exact singleton characteristic coefficient formula:
`charPolyCoeff φ {j} = boolToInt (φ (fun i ↦ decide (i = j))) - boolToInt (φ (fun _ ↦ false))`. -/
theorem charPolyCoeff_singleton {r : ℕ} (φ : (Fin r → Bool) → Bool) (j : Fin r) :
    charPolyCoeff φ {j} =
      boolToInt (φ (fun i ↦ decide (i = j))) - boolToInt (φ (fun _ ↦ false)) := by
  have hpow : ({j} : Finset (Fin r)).powerset = {∅, {j}} := by
    ext T
    simp [Finset.subset_singleton_iff]
  rw [charPolyCoeff_eq_sum, hpow, Finset.sum_pair (Finset.singleton_ne_empty j).symm]
  simp only [Finset.card_singleton, Finset.card_empty, Nat.sub_zero, pow_one, neg_one_mul,
    Nat.sub_self, pow_zero, one_mul, Finset.notMem_empty, decide_false, Finset.mem_singleton]
  ring

/-- Singleton characteristic coefficients lie in `[-1, 1]`. -/
theorem charPolyCoeff_singleton_bounds {r : ℕ} (φ : (Fin r → Bool) → Bool) (j : Fin r) :
    -1 ≤ charPolyCoeff φ {j} ∧ charPolyCoeff φ {j} ≤ 1 := by
  rw [charPolyCoeff_singleton]
  have h1 := boolToInt_nonneg (φ (fun i ↦ decide (i = j)))
  have h2 := boolToInt_le_one (φ (fun i ↦ decide (i = j)))
  have h3 := boolToInt_nonneg (φ (fun _ ↦ false))
  have h4 := boolToInt_le_one (φ (fun _ ↦ false))
  omega

/-- Every Boolean function `φ : (Fin r → Bool) → Bool` with `charDeg φ ≤ 1` evaluates to the affine
form `charPolyCoeff φ ∅ + ∑ j : Fin r, charPolyCoeff φ {j} * boolToInt (x j)`. -/
theorem boolToInt_eq_linear_of_charDeg_le_one {r : ℕ} {φ : (Fin r → Bool) → Bool}
    (hdeg : charDeg φ ≤ 1) (x : Fin r → Bool) :
    boolToInt (φ x) =
      charPolyCoeff φ ∅ + ∑ j : Fin r, charPolyCoeff φ {j} * boolToInt (x j) := by
  rw [← eval_charPoly φ x, charPoly_eq_sum, map_sum]
  let small : Finset (Finset (Fin r)) :=
    insert ∅ ((Finset.univ : Finset (Fin r)).image fun j ↦ ({j} : Finset (Fin r)))
  have hsub_zero : ∀ S : Finset (Fin r), S ∉ small →
      MvPolynomial.eval (fun i ↦ boolToInt (x i))
        (MvPolynomial.C (charPolyCoeff φ S) * ∏ i ∈ S, MvPolynomial.X i) = 0 := by
    intro S hS
    have hcard2 : 2 ≤ S.card := by
      by_cases h0 : S.card = 0
      · exfalso; exact hS (Finset.mem_insert.mpr (Or.inl (Finset.card_eq_zero.mp h0)))
      · by_cases h1 : S.card = 1
        · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h1
          exact absurd (Finset.mem_insert.mpr
            (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ j)))) hS
        · omega
    have hc0 : charPolyCoeff φ S = 0 := by
      by_contra hne
      have hle : S.card ≤ charDeg φ := by
        rw [charDeg_eq_sup]
        exact Finset.le_sup_of_le (Finset.mem_univ S) (by simp [hne])
      omega
    simp [hc0]
  rw [← Finset.sum_subset (Finset.subset_univ small) (fun S _ hS ↦ hsub_zero S hS)]
  have hnotMem : (∅ : Finset (Fin r)) ∉
      (Finset.univ : Finset (Fin r)).image fun j ↦ ({j} : Finset (Fin r)) := by
    intro hm
    obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hm
    exact Finset.singleton_ne_empty j hEq
  rw [Finset.sum_insert hnotMem,
    Finset.sum_image (fun a _ b _ hEq ↦ Finset.singleton_injective hEq)]
  simp

/-- Compile-time lookup for `(F[p]).arity` (`0` out of range). -/
@[expose] def deg1ArityFn (F : ConstraintFamily) (p : ℕ) : ℕ :=
  if hp : p < F.length then (F[p]).arity else 0

/-- Expansion of `deg1ArityFn F p`. -/
theorem deg1ArityFn_eq (F : ConstraintFamily) (p : ℕ) :
    deg1ArityFn F p = if hp : p < F.length then (F[p]).arity else 0 := rfl

/-- `deg1ArityFn F p` equals `(F[p]).arity` when `p < F.length`. -/
theorem deg1ArityFn_of_lt (F : ConstraintFamily) {p : ℕ} (hp : p < F.length) :
    deg1ArityFn F p = (F[p]).arity := dite_eq_left hp

/-- `deg1ArityFn F p ≤ familyMaxArity F` for every `p : ℕ`. -/
theorem deg1ArityFn_le (F : ConstraintFamily) (p : ℕ) :
    deg1ArityFn F p ≤ familyMaxArity F := by
  dsimp only [deg1ArityFn]
  split_ifs with hp
  · exact arity_get_le_familyMaxArity F ⟨p, hp⟩
  · exact Nat.zero_le _

/-- Compile-time lookup for `boolToInt ((F[p]).pred (fun _ ↦ false)) ∈ {0, 1}`. -/
@[expose] def deg1ConstFn (F : ConstraintFamily) (p : ℕ) : ℕ :=
  if hp : p < F.length then
    if (F[p]).pred (fun _ ↦ false) then 1 else 0
  else 0

/-- `deg1ConstFn F p ≤ 1` for every `p : ℕ`. -/
theorem deg1ConstFn_le_one (F : ConstraintFamily) (p : ℕ) : deg1ConstFn F p ≤ 1 := by
  dsimp only [deg1ConstFn]; split_ifs <;> omega

/-- Compile-time lookup for the positive part of `charPolyCoeff (F[p]).pred {j}` (`∈ {0, 1}`). -/
@[expose] def deg1PosFn (F : ConstraintFamily) (t p : ℕ) : ℕ :=
  if hp : p < F.length then
    if ht : t < (F[p]).arity then
      (max (charPolyCoeff (F[p]).pred {⟨t, ht⟩}) 0).toNat
    else 0
  else 0

/-- Expansion of `deg1PosFn F t p`. -/
theorem deg1PosFn_eq (F : ConstraintFamily) (t p : ℕ) :
    deg1PosFn F t p =
      if hp : p < F.length then
        if ht : t < (F[p]).arity then
          (max (charPolyCoeff (F[p]).pred {⟨t, ht⟩}) 0).toNat
        else 0
      else 0 := rfl

/-- Compile-time lookup for the negative part of `charPolyCoeff (F[p]).pred {j}` (`∈ {0, 1}`). -/
@[expose] def deg1NegFn (F : ConstraintFamily) (t p : ℕ) : ℕ :=
  if hp : p < F.length then
    if ht : t < (F[p]).arity then
      (max (-charPolyCoeff (F[p]).pred {⟨t, ht⟩}) 0).toNat
    else 0
  else 0

/-- Expansion of `deg1NegFn F t p`. -/
theorem deg1NegFn_eq (F : ConstraintFamily) (t p : ℕ) :
    deg1NegFn F t p =
      if hp : p < F.length then
        if ht : t < (F[p]).arity then
          (max (-charPolyCoeff (F[p]).pred {⟨t, ht⟩}) 0).toNat
        else 0
      else 0 := rfl

/-- Bounds and signed difference for `deg1PosFn` and `deg1NegFn`. -/
theorem deg1PosNeg_bounds_and_diff (F : ConstraintFamily) (p : Fin F.length)
    (j : Fin (F[p].arity)) :
    deg1PosFn F j.val p.val ≤ 1 ∧
    deg1NegFn F j.val p.val ≤ 1 ∧
    (deg1PosFn F j.val p.val : ℤ) - (deg1NegFn F j.val p.val : ℤ) =
      charPolyCoeff (F[p]).pred {j} := by
  rcases p with ⟨pv, hp⟩
  rcases j with ⟨jv, hj⟩
  have hj' : jv < (F[pv]).arity := hj
  have hb := charPolyCoeff_singleton_bounds (F[pv]).pred ⟨jv, hj'⟩
  simp only [deg1PosFn, deg1NegFn, hp, hj', ↓reduceDIte]
  change (max (charPolyCoeff (F[pv]).pred {⟨jv, hj'⟩}) 0).toNat ≤ 1 ∧
    (max (-charPolyCoeff (F[pv]).pred {⟨jv, hj'⟩}) 0).toNat ≤ 1 ∧
    ((max (charPolyCoeff (F[pv]).pred {⟨jv, hj'⟩}) 0).toNat : ℤ) -
      ((max (-charPolyCoeff (F[pv]).pred {⟨jv, hj'⟩}) 0).toNat : ℤ) =
      charPolyCoeff (F[pv]).pred {⟨jv, hj'⟩}
  rcases (by omega : charPolyCoeff (F[pv]).pred {⟨jv, hj'⟩} = -1 ∨
      charPolyCoeff (F[pv]).pred {⟨jv, hj'⟩} = 0 ∨
      charPolyCoeff (F[pv]).pred {⟨jv, hj'⟩} = 1) with hv | hv | hv <;>
    (rw [hv]; decide)

/-- Constant-term sum over a list of constraints. -/
@[expose] def deg1ConstAcc {F : ConstraintFamily} {n : ℕ} (cs : List (CSPConstraint F n)) : ℕ :=
  (cs.map fun c ↦ deg1ConstFn F c.predIdx.val).sum

/-- `deg1ConstAcc [] = 0`. -/
@[simp] theorem deg1ConstAcc_nil {F : ConstraintFamily} {n : ℕ} :
    deg1ConstAcc (F := F) (n := n) [] = 0 := rfl

/-- `deg1ConstAcc (c :: cs) = deg1ConstFn F c.predIdx.val + deg1ConstAcc cs`. -/
@[simp] theorem deg1ConstAcc_cons {F : ConstraintFamily} {n : ℕ}
    (c : CSPConstraint F n) (cs : List (CSPConstraint F n)) :
    deg1ConstAcc (c :: cs) = deg1ConstFn F c.predIdx.val + deg1ConstAcc cs := rfl

/-- `deg1ConstAcc` is additive over list concatenation. -/
@[simp] theorem deg1ConstAcc_append {F : ConstraintFamily} {n : ℕ}
    (cs₁ cs₂ : List (CSPConstraint F n)) :
    deg1ConstAcc (cs₁ ++ cs₂) = deg1ConstAcc cs₁ + deg1ConstAcc cs₂ := by
  simp [deg1ConstAcc]

/-- For `k = 0`, `maxCSPVal 0 Φ = deg1ConstAcc Φ.constraints` for **any** `F : ConstraintFamily`. -/
theorem maxCSPVal_zero_eq_deg1ConstAcc {F : ConstraintFamily} (Φ : CSPInstance F) :
    maxCSPVal 0 Φ = deg1ConstAcc Φ.constraints := by
  rw [maxCSPVal_eq_sup_powersetCard, Finset.powersetCard_zero, Finset.sup_singleton]
  have hcast : (Φ.eval (fun _ ↦ false) : ℤ) = (deg1ConstAcc Φ.constraints : ℤ) := by
    rw [CSPInstance.eval_cast_eq_sum]
    dsimp only [deg1ConstAcc]
    rw [Nat.cast_list_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun c _ ↦ ?_)
    have hp := c.predIdx.isLt
    dsimp only [Function.comp_apply, deg1ConstFn]
    simp only [hp, ↓reduceDIte]
    have hfn : ((fun _ : Fin Φ.n ↦ false) ∘ c.vars) = fun _ ↦ false := rfl
    rw [hfn]
    cases (F[c.predIdx]).pred (fun _ ↦ false) <;> rfl
  have hdec : (fun u : Fin Φ.n ↦ decide (u ∈ (∅ : Finset (Fin Φ.n)))) = fun _ ↦ false := by
    funext u; simp
  rw [hdec]
  exact_mod_cast hcast

/-- Positive linear-coefficient accumulator for variable index `u` across argument positions
`0 .. tLim - 1` of a single constraint `c`. -/
@[expose] def deg1PosArgSum {F : ConstraintFamily} {n : ℕ} (c : CSPConstraint F n)
    (tLim u : ℕ) : ℕ :=
  ∑ t ∈ Finset.range tLim,
    if ht : t < (F[c.predIdx]).arity then
      if (c.vars ⟨t, ht⟩).val = u then deg1PosFn F t c.predIdx.val else 0
    else 0

/-- `deg1PosArgSum c 0 u = 0`. -/
@[simp] theorem deg1PosArgSum_zero {F : ConstraintFamily} {n : ℕ} (c : CSPConstraint F n) (u : ℕ) :
    deg1PosArgSum c 0 u = 0 := by simp [deg1PosArgSum]

/-- Step recurrence for `deg1PosArgSum c (t + 1) u`. -/
theorem deg1PosArgSum_succ {F : ConstraintFamily} {n : ℕ} (c : CSPConstraint F n) (t u : ℕ) :
    deg1PosArgSum c (t + 1) u =
      deg1PosArgSum c t u +
        if ht : t < (F[c.predIdx]).arity then
          if (c.vars ⟨t, ht⟩).val = u then deg1PosFn F t c.predIdx.val else 0
        else 0 := by
  simp [deg1PosArgSum, Finset.sum_range_succ]

/-- Negative linear-coefficient accumulator for variable index `u` across argument positions
`0 .. tLim - 1` of a single constraint `c`. -/
@[expose] def deg1NegArgSum {F : ConstraintFamily} {n : ℕ} (c : CSPConstraint F n)
    (tLim u : ℕ) : ℕ :=
  ∑ t ∈ Finset.range tLim,
    if ht : t < (F[c.predIdx]).arity then
      if (c.vars ⟨t, ht⟩).val = u then deg1NegFn F t c.predIdx.val else 0
    else 0

/-- `deg1NegArgSum c 0 u = 0`. -/
@[simp] theorem deg1NegArgSum_zero {F : ConstraintFamily} {n : ℕ} (c : CSPConstraint F n) (u : ℕ) :
    deg1NegArgSum c 0 u = 0 := by simp [deg1NegArgSum]

/-- Step recurrence for `deg1NegArgSum c (t + 1) u`. -/
theorem deg1NegArgSum_succ {F : ConstraintFamily} {n : ℕ} (c : CSPConstraint F n) (t u : ℕ) :
    deg1NegArgSum c (t + 1) u =
      deg1NegArgSum c t u +
        if ht : t < (F[c.predIdx]).arity then
          if (c.vars ⟨t, ht⟩).val = u then deg1NegFn F t c.predIdx.val else 0
        else 0 := by
  simp [deg1NegArgSum, Finset.sum_range_succ]

/-- Positive linear-coefficient accumulator across `cs`. -/
@[expose] def deg1PosAcc {F : ConstraintFamily} {n : ℕ} (cs : List (CSPConstraint F n))
    (u : ℕ) : ℕ :=
  (cs.map fun c ↦ deg1PosArgSum c (familyMaxArity F) u).sum

/-- `deg1PosAcc [] u = 0`. -/
@[simp] theorem deg1PosAcc_nil {F : ConstraintFamily} {n : ℕ} (u : ℕ) :
    deg1PosAcc (F := F) (n := n) [] u = 0 := rfl

/-- `deg1PosAcc` is additive over list concatenation. -/
@[simp] theorem deg1PosAcc_append {F : ConstraintFamily} {n : ℕ}
    (cs₁ cs₂ : List (CSPConstraint F n)) (u : ℕ) :
    deg1PosAcc (cs₁ ++ cs₂) u = deg1PosAcc cs₁ u + deg1PosAcc cs₂ u := by
  simp [deg1PosAcc]

/-- `deg1PosAcc [c] u = deg1PosArgSum c (familyMaxArity F) u`. -/
@[simp] theorem deg1PosAcc_singleton {F : ConstraintFamily} {n : ℕ}
    (c : CSPConstraint F n) (u : ℕ) :
    deg1PosAcc [c] u = deg1PosArgSum c (familyMaxArity F) u := by
  simp [deg1PosAcc]

/-- Negative linear-coefficient accumulator across `cs`. -/
@[expose] def deg1NegAcc {F : ConstraintFamily} {n : ℕ} (cs : List (CSPConstraint F n))
    (u : ℕ) : ℕ :=
  (cs.map fun c ↦ deg1NegArgSum c (familyMaxArity F) u).sum

/-- `deg1NegAcc [] u = 0`. -/
@[simp] theorem deg1NegAcc_nil {F : ConstraintFamily} {n : ℕ} (u : ℕ) :
    deg1NegAcc (F := F) (n := n) [] u = 0 := rfl

/-- `deg1NegAcc` is additive over list concatenation. -/
@[simp] theorem deg1NegAcc_append {F : ConstraintFamily} {n : ℕ}
    (cs₁ cs₂ : List (CSPConstraint F n)) (u : ℕ) :
    deg1NegAcc (cs₁ ++ cs₂) u = deg1NegAcc cs₁ u + deg1NegAcc cs₂ u := by
  simp [deg1NegAcc]

/-- `deg1NegAcc [c] u = deg1NegArgSum c (familyMaxArity F) u`. -/
@[simp] theorem deg1NegAcc_singleton {F : ConstraintFamily} {n : ℕ}
    (c : CSPConstraint F n) (u : ℕ) :
    deg1NegAcc [c] u = deg1NegArgSum c (familyMaxArity F) u := by
  simp [deg1NegAcc]

/-- Single-constraint upper bound on `deg1PosArgSum` and `deg1NegArgSum`. -/
theorem deg1PosNegArgSum_le {F : ConstraintFamily} {n : ℕ} (c : CSPConstraint F n)
    (tLim u : ℕ) :
    deg1PosArgSum c tLim u ≤ tLim ∧ deg1NegArgSum c tLim u ≤ tLim := by
  induction tLim with
  | zero => simp [deg1PosArgSum, deg1NegArgSum]
  | succ t' ih =>
    have hp_step : deg1PosArgSum c (t' + 1) u = deg1PosArgSum c t' u +
        (if ht : t' < (F[c.predIdx]).arity then
          if (c.vars ⟨t', ht⟩).val = u then deg1PosFn F t' c.predIdx.val else 0 else 0) :=
      Finset.sum_range_succ _ t'
    have hn_step : deg1NegArgSum c (t' + 1) u = deg1NegArgSum c t' u +
        (if ht : t' < (F[c.predIdx]).arity then
          if (c.vars ⟨t', ht⟩).val = u then deg1NegFn F t' c.predIdx.val else 0 else 0) :=
      Finset.sum_range_succ _ t'
    rw [hp_step, hn_step]
    by_cases ht : t' < (F[c.predIdx]).arity
    · have hb := deg1PosNeg_bounds_and_diff F c.predIdx ⟨t', ht⟩
      dsimp only at hb
      simp only [ht, ↓reduceDIte]
      by_cases hv : (c.vars ⟨t', ht⟩).val = u <;> simp only [hv, ↓reduceIte] <;> omega
    · simp only [ht, ↓reduceDIte]; omega

/-- Constraint-list upper bound on `deg1PosAcc` and `deg1NegAcc`. -/
theorem deg1PosNegAcc_le {F : ConstraintFamily} {n : ℕ} (cs : List (CSPConstraint F n))
    (u : ℕ) :
    deg1PosAcc cs u ≤ familyMaxArity F * cs.length ∧
    deg1NegAcc cs u ≤ familyMaxArity F * cs.length := by
  induction cs with
  | nil => simp [deg1PosAcc, deg1NegAcc]
  | cons c cs ih =>
    simp only [deg1PosAcc, deg1NegAcc, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have hb := deg1PosNegArgSum_le c (familyMaxArity F) u
    refine ⟨?_, ?_⟩ <;> nlinarith

/-- Shifted nonnegative variable score `M_shift + pos[u] - neg[u]` (`M_shift = R_max * m`). -/
@[expose] def deg1VarScore {F : ConstraintFamily} (Φ : CSPInstance F) (u : Fin Φ.n) : ℕ :=
  (familyMaxArity F * Φ.constraints.length + deg1PosAcc Φ.constraints u.val) -
    deg1NegAcc Φ.constraints u.val

/-- Arithmetic formula for `deg1VarScore Φ u`. -/
theorem deg1VarScore_eq {F : ConstraintFamily} (Φ : CSPInstance F) (u : Fin Φ.n) :
    deg1VarScore Φ u =
      (familyMaxArity F * Φ.constraints.length + deg1PosAcc Φ.constraints u.val) -
        deg1NegAcc Φ.constraints u.val := rfl

/-- Upper bound `deg1VarScore Φ u ≤ 2 * familyMaxArity F * Φ.constraints.length`. -/
theorem deg1VarScore_le {F : ConstraintFamily} (Φ : CSPInstance F) (u : Fin Φ.n) :
    deg1VarScore Φ u ≤ 2 * familyMaxArity F * Φ.constraints.length := by
  have hb := deg1PosNegAcc_le Φ.constraints u.val
  have h2 : 2 * familyMaxArity F * Φ.constraints.length =
      familyMaxArity F * Φ.constraints.length + familyMaxArity F * Φ.constraints.length := by ring
  dsimp only [deg1VarScore]
  omega

/-- Exact evaluation formula for degree-`≤ 1` CSP instances in terms of `deg1VarScore`. -/
theorem eval_eq_deg1Score_sum {F : ConstraintFamily} (hdeg : familyDegree F ≤ 1)
    (Φ : CSPInstance F) (S : Finset (Fin Φ.n)) :
    let a : Fin Φ.n → Bool := fun u ↦ decide (u ∈ S)
    let M_shift := familyMaxArity F * Φ.constraints.length
    S.card * M_shift ≤ deg1ConstAcc Φ.constraints + ∑ u ∈ S, deg1VarScore Φ u ∧
    Φ.eval a = (deg1ConstAcc Φ.constraints + ∑ u ∈ S, deg1VarScore Φ u) - S.card * M_shift := by
  intro a M_shift
  have harg_diff : ∀ c : CSPConstraint F Φ.n,
      ∑ u ∈ S, ((deg1PosArgSum c (familyMaxArity F) u.val : ℤ) -
        (deg1NegArgSum c (familyMaxArity F) u.val : ℤ)) =
      ∑ j : Fin (F[c.predIdx].arity),
        charPolyCoeff (F[c.predIdx]).pred {j} * boolToInt (a (c.vars j)) := by
    intro c
    have har := arity_get_le_familyMaxArity F c.predIdx
    have htrim : ∀ (tLim : ℕ), (F[c.predIdx]).arity ≤ tLim → ∀ u : Fin Φ.n,
        deg1PosArgSum c tLim u.val = deg1PosArgSum c (F[c.predIdx]).arity u.val ∧
        deg1NegArgSum c tLim u.val = deg1NegArgSum c (F[c.predIdx]).arity u.val := by
      intro tLim hle u
      induction tLim with
      | zero =>
        have h0 : (F[c.predIdx]).arity = 0 := by omega
        rw [h0]; exact ⟨rfl, rfl⟩
      | succ t ih =>
        by_cases ht : (F[c.predIdx]).arity ≤ t
        · have hnot : ¬(t < (F[c.predIdx]).arity) := by omega
          simp only [deg1PosArgSum, deg1NegArgSum, Finset.sum_range_succ, hnot, ↓reduceDIte,
            Nat.add_zero]
          exact ih ht
        · have heq : t + 1 = (F[c.predIdx]).arity := by omega
          rw [heq]; exact ⟨rfl, rfl⟩
    have hper_u : ∀ u : Fin Φ.n,
        (deg1PosArgSum c (familyMaxArity F) u.val : ℤ) -
          (deg1NegArgSum c (familyMaxArity F) u.val : ℤ) =
        ∑ j : Fin (F[c.predIdx].arity),
          if c.vars j = u then charPolyCoeff (F[c.predIdx]).pred {j} else 0 := by
      intro u
      obtain ⟨hp_eq, hn_eq⟩ := htrim (familyMaxArity F) har u
      rw [hp_eq, hn_eq]
      dsimp only [deg1PosArgSum, deg1NegArgSum]
      conv_rhs => rw [Finset.sum_fin_eq_sum_range]
      rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t ht_mem ↦ ?_
      have ht : t < (F[c.predIdx]).arity := Finset.mem_range.mp ht_mem
      simp only [ht, ↓reduceDIte]
      by_cases hvu : c.vars ⟨t, ht⟩ = u
      · rw [ite_eq_left hvu, ite_eq_left (congrArg Fin.val hvu),
          ite_eq_left (congrArg Fin.val hvu)]
        exact (deg1PosNeg_bounds_and_diff F c.predIdx ⟨t, ht⟩).2.2
      · have hne_val : (c.vars ⟨t, ht⟩).val ≠ u.val := fun h ↦ hvu (Fin.ext h)
        simp [hvu, hne_val]
    simp_rw [hper_u]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hmem : c.vars j ∈ S
    · rw [Finset.sum_eq_single (c.vars j)
        (fun u _ hu ↦ ite_eq_right hu.symm)
        (fun hnot ↦ absurd hmem hnot)]
      simp [a, hmem]
    · rw [Finset.sum_eq_zero (fun u hu ↦ ite_eq_right fun hEq : c.vars j =
      u ↦ hmem (hEq.symm ▸ hu))]
      simp [a, hmem]
  have hlist_sum : (Φ.eval a : ℤ) =
      (deg1ConstAcc Φ.constraints : ℤ) +
      ∑ u ∈ S, ((deg1PosAcc Φ.constraints u.val : ℤ) -
        (deg1NegAcc Φ.constraints u.val : ℤ)) := by
    rw [CSPInstance.eval_cast_eq_sum]
    have hcon_sum : ∀ cs : List (CSPConstraint F Φ.n),
        (cs.map fun c ↦ boolToInt ((F[c.predIdx]).pred (a ∘ c.vars))).sum =
        (deg1ConstAcc cs : ℤ) +
        ∑ u ∈ S, ((deg1PosAcc cs u.val : ℤ) - (deg1NegAcc cs u.val : ℤ)) := by
      intro cs
      induction cs with
      | nil => simp [deg1ConstAcc, deg1PosAcc, deg1NegAcc]
      | cons c cs ih =>
        rw [List.map_cons, List.sum_cons, ih]
        have hc_deg : charDeg (F[c.predIdx]).pred ≤ 1 :=
          (charDeg_get_le_familyDegree F c.predIdx).trans hdeg
        rw [boolToInt_eq_linear_of_charDeg_le_one hc_deg (a ∘ c.vars)]
        have hc0 : (deg1ConstFn F c.predIdx.val : ℤ) =
            charPolyCoeff (F[c.predIdx]).pred ∅ := by
          have hp := c.predIdx.isLt
          dsimp only [deg1ConstFn]
          simp only [hp, ↓reduceDIte, charPolyCoeff_empty]
          cases (F[c.predIdx]).pred (fun _ ↦ false) <;> rfl
        have hacc_cons :
            ∑ u ∈ S, ((deg1PosAcc (c :: cs) u.val : ℤ) - (deg1NegAcc (c :: cs) u.val : ℤ)) =
            (∑ u ∈ S, ((deg1PosArgSum c (familyMaxArity F) u.val : ℤ) -
              (deg1NegArgSum c (familyMaxArity F) u.val : ℤ))) +
            ∑ u ∈ S, ((deg1PosAcc cs u.val : ℤ) - (deg1NegAcc cs u.val : ℤ)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp only [deg1PosAcc, deg1NegAcc, List.map_cons, List.sum_cons, Nat.cast_add]
          ring
        rw [hacc_cons, harg_diff c]
        simp only [deg1ConstAcc, List.map_cons, List.sum_cons, Nat.cast_add, hc0,
          Function.comp_apply]
        ring
    exact hcon_sum Φ.constraints
  have hscore_cast :
      ∑ u ∈ S, (deg1VarScore Φ u : ℤ) =
      ((S.card * M_shift : ℕ) : ℤ) +
      ∑ u ∈ S, ((deg1PosAcc Φ.constraints u.val : ℤ) -
        (deg1NegAcc Φ.constraints u.val : ℤ)) := by
    have hper : ∀ u ∈ S, (deg1VarScore Φ u : ℤ) =
        (M_shift : ℤ) + ((deg1PosAcc Φ.constraints u.val : ℤ) -
          (deg1NegAcc Φ.constraints u.val : ℤ)) := fun u _ ↦ by
      have hle := (deg1PosNegAcc_le Φ.constraints u.val).2
      dsimp only [deg1VarScore, M_shift] at hle ⊢
      omega
    rw [Finset.sum_congr rfl hper, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Nat.cast_mul]
  have heq_int : (Φ.eval a : ℤ) + ((S.card * M_shift : ℕ) : ℤ) =
      (deg1ConstAcc Φ.constraints : ℤ) + ∑ u ∈ S, (deg1VarScore Φ u : ℤ) := by
    linarith
  have heq_nat : Φ.eval a + S.card * M_shift =
      deg1ConstAcc Φ.constraints + ∑ u ∈ S, deg1VarScore Φ u := by
    exact_mod_cast heq_int
  omega

/-- Greedy top-`k` optimality: if every element in `picked` has score at least every element outside
`picked`, then `picked` maximizes `∑ u ∈ S, score u` among all subsets `S` of size `picked.card`. -/
theorem sum_le_of_forall_picked_ge {α : Type*} (score : α → ℕ)
    {picked S : Finset α} (hcard : S.card = picked.card)
    (hdom : ∀ u ∈ picked, ∀ v ∉ picked, score v ≤ score u) :
    ∑ u ∈ S, score u ≤ ∑ u ∈ picked, score u := by
  classical
  have hcard_sdiff : (S \ picked).card = (picked \ S).card := by
    have h1 := Finset.card_inter_add_card_sdiff S picked
    have h2 := Finset.card_inter_add_card_sdiff picked S
    rw [Finset.inter_comm] at h2
    omega
  have hU1 : S ∩ picked ∪ S \ picked = S := by
    ext u; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hU2 : picked ∩ S ∪ picked \ S = picked := by
    ext u; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hS_split : ∑ u ∈ S, score u = ∑ u ∈ S ∩ picked, score u + ∑ u ∈ S \ picked, score u := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S picked).symm, hU1]
  have hP_split : ∑ u ∈ picked, score u =
      ∑ u ∈ S ∩ picked, score u + ∑ u ∈ picked \ S, score u := by
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter picked S).symm, hU2]
  rw [hS_split, hP_split]
  refine Nat.add_le_add_left ?_ _
  by_cases hne : (S \ picked).Nonempty
  · obtain ⟨v₀, hv₀, hv₀_max⟩ := Finset.exists_mem_eq_sup (S \ picked) hne score
    have hv₀_not : v₀ ∉ picked := (Finset.mem_sdiff.mp hv₀).2
    calc ∑ v ∈ S \ picked, score v
        ≤ ∑ _v ∈ S \ picked, score v₀ :=
          Finset.sum_le_sum fun v hv ↦ hv₀_max ▸ Finset.le_sup (f := score) hv
      _ = (S \ picked).card * score v₀ := by simp
      _ = (picked \ S).card * score v₀ := by rw [hcard_sdiff]
      _ = ∑ _u ∈ picked \ S, score v₀ := by simp
      _ ≤ ∑ u ∈ picked \ S, score u :=
          Finset.sum_le_sum fun u hu ↦ hdom u (Finset.mem_sdiff.mp hu).1 v₀ hv₀_not
  · have hemp1 : S \ picked = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hemp2 : picked \ S = ∅ :=
      Finset.card_eq_zero.mp (by rw [← hcard_sdiff, hemp1, Finset.card_empty])
    simp [hemp1, hemp2]

/-! ### 3. Unconditional `Ω(n^4)` Set-Instance Disproof for `familyMaxArity F > k` (`xor4Family`) -/

/-- Two-predicate arity-4 degree-4 constraint family `[XOR_4, !XOR_4]`. -/
@[expose] def xor4Family : ConstraintFamily :=
  [ConstraintPred.mk 4 xor4, (ConstraintPred.mk 4 xor4).neg]

/-- `familyDegree xor4Family = 4` and `familyMaxArity xor4Family = 4`. -/
theorem familyDegree_and_arity_xor4Family :
    familyDegree xor4Family = 4 ∧ familyMaxArity xor4Family = 4 := by
  have h4 := xor4_charDeg_four_and_no_pure_threeVarId.1
  have hneg : charDeg (ConstraintPred.mk 4 xor4).neg.pred = 4 :=
    (charDeg_not xor4).trans h4
  refine ⟨?_, rfl⟩
  simp [xor4Family, h4, hneg]

/-- Equivariance helper: any two subsets `S₁, S₂ : Finset (Fin n)` of equal cardinality are related
by a permutation `π : Fin n ≃ Fin n` satisfying `∀ u, π u ∈ S₂ ↔ u ∈ S₁`. -/
theorem exists_perm_map_finset_of_card_eq {n : ℕ} {S₁ S₂ : Finset (Fin n)}
    (hcard : S₁.card = S₂.card) :
    ∃ π : Fin n ≃ Fin n, ∀ u : Fin n, π u ∈ S₂ ↔ u ∈ S₁ := by
  classical
  have hcard1 : Fintype.card {u : Fin n // u ∈ S₁} = Fintype.card {u : Fin n // u ∈ S₂} := by
    simp [Fintype.card_coe, hcard]
  have hcard2 : Fintype.card {u : Fin n // u ∉ S₁} = Fintype.card {u : Fin n // u ∉ S₂} := by
    have h1 := Fintype.card_subtype_compl (· ∈ S₁)
    have h2 := Fintype.card_subtype_compl (· ∈ S₂)
    simp only [Fintype.card_fin] at h1 h2
    rw [h1, h2, hcard1]
  let eS := Fintype.equivOfCardEq hcard1
  let eC := Fintype.equivOfCardEq hcard2
  let π : Fin n ≃ Fin n :=
    (Equiv.sumCompl (· ∈ S₁)).symm.trans ((eS.sumCongr eC).trans (Equiv.sumCompl (· ∈ S₂)))
  refine ⟨π, fun u ↦ ?_⟩
  by_cases hu : u ∈ S₁
  · have hsym : (Equiv.sumCompl (· ∈ S₁)).symm u = Sum.inl ⟨u, hu⟩ :=
      (Equiv.sumCompl (· ∈ S₁)).symm_apply_eq.mpr rfl
    dsimp only [π, Equiv.trans_apply]
    rw [hsym]
    simp [(eS ⟨u, hu⟩).2, hu]
  · have hsym : (Equiv.sumCompl (· ∈ S₁)).symm u = Sum.inr ⟨u, hu⟩ :=
      (Equiv.sumCompl (· ∈ S₁)).symm_apply_eq.mpr rfl
    dsimp only [π, Equiv.trans_apply]
    rw [hsym]
    simp [(eC ⟨u, hu⟩).2, hu]

/-- Sorted 4-tuple of vertices of a 4-subset `e : Finset (Fin n)`. -/
@[expose] def quadSortedVars {n : ℕ} (e : Finset (Fin n)) (he : e.card = 4) : Fin 4 → Fin n :=
  fun j ↦ (e.sort (· ≤ ·))[j.val]'(by rw [Finset.length_sort, he]; exact j.isLt)

private lemma image_quadSortedVars {n : ℕ} (e : Finset (Fin n)) (he : e.card = 4) :
    (Finset.univ : Finset (Fin 4)).image (quadSortedVars e he) = e := by
  ext u
  simp only [Finset.mem_image, Finset.mem_univ, true_and, quadSortedVars]
  rw [← Finset.mem_sort (r := (· ≤ ·)), List.mem_iff_getElem]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.val, by rw [Finset.length_sort, he]; exact j.isLt, hj⟩,
    fun ⟨i, hi, hEq⟩ ↦ ⟨⟨i, by rw [Finset.length_sort, he] at hi; exact hi⟩, hEq⟩⟩

private lemma injective_quadSortedVars {n : ℕ} (e : Finset (Fin n)) (he : e.card = 4) :
    Function.Injective (quadSortedVars e he) := by
  have hcard : ((Finset.univ : Finset (Fin 4)).image (quadSortedVars e he)).card =
      (Finset.univ : Finset (Fin 4)).card := by
    rw [image_quadSortedVars, he]; rfl
  have hinjOn := Finset.card_image_iff.mp hcard
  exact fun j₁ j₂ hEq ↦ hinjOn (Finset.mem_univ j₁) (Finset.mem_univ j₂) hEq

private lemma xor4_eq_true_iff_odd (x : Fin 4 → Bool) :
    xor4 x = true ↔ (#(Finset.univ.filter fun j : Fin 4 ↦ x j = true)) % 2 = 1 := by
  revert x; decide

private lemma large_nat_sub3_pow4_gt {γ : ℝ} (h0 : 0 ≤ γ) (hγ : γ < 4) (C : ℕ) :
    ∃ n : ℕ, 5 ≤ n ∧ (C : ℝ) * (n : ℝ) ^ γ < ((n.choose 4 : ℕ) : ℝ) := by
  have hgap : 0 < 4 - γ := by linarith
  -- Note `(n - 3)^4 / 24 ≤ n.choose 4` for `4 ≤ n`, and for `n ≥ 6`, `n / 2 ≤ n - 3`, so
  -- `n^4 / 384 ≤ (n - 3)^4 / 24 ≤ n.choose 4`:
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (((384 * (C + 1) : ℕ) : ℝ) ^ (1 / (4 - γ)))
  let n := max N₀ 6
  refine ⟨n, by dsimp [n]; omega, ?_⟩
  have hn6 : 6 ≤ n := le_max_right N₀ 6
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_gt : ((384 * (C + 1) : ℕ) : ℝ) ^ (1 / (4 - γ)) < (n : ℝ) :=
    lt_of_lt_of_le hN₀ (by exact_mod_cast le_max_left N₀ 6)
  have hpow_gt : ((384 * (C + 1) : ℕ) : ℝ) < (n : ℝ) ^ (4 - γ) := by
    have h1 := Real.rpow_lt_rpow (by positivity) hn_gt hgap
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hgap.ne', Real.rpow_one] at h1
  have hrpow_sub : (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ (4 - γ) * (n : ℝ) ^ γ := by
    rw [← Real.rpow_add hn_pos]; ring_nf
  have hγ_pos : (0 : ℝ) < (n : ℝ) ^ γ := Real.rpow_pos_of_pos hn_pos γ
  have h384_lt : 384 * ((C : ℝ) * (n : ℝ) ^ γ) < (n : ℝ) ^ 4 := by
    have h4_eq : (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ 4 := Real.rpow_natCast (n : ℝ) 4
    rw [← h4_eq, hrpow_sub]
    have hC_lt : 384 * (C : ℝ) < ((384 * (C + 1) : ℕ) : ℝ) := by push_cast; linarith
    nlinarith
  have hchoose_id : 24 * n.choose 4 = n * (n - 1) * (n - 2) * (n - 3) := by
    have h1 := Nat.descFactorial_eq_factorial_mul_choose n 4
    have hdf : n.descFactorial 4 = n * (n - 1) * (n - 2) * (n - 3) := by
      simp [Nat.descFactorial_succ]
      ring
    have hf4 : Nat.factorial 4 = 24 := rfl
    rw [hdf, hf4] at h1
    linarith
  have hn4_le : n ^ 4 ≤ 16 * (24 * n.choose 4) := by
    rw [hchoose_id]
    have hsub1 : n ≤ 2 * (n - 3) := by omega
    have hsub2 : n ≤ 2 * (n - 2) := by omega
    have hsub3 : n ≤ 2 * (n - 1) := by omega
    calc n ^ 4 = n * n * n * n := by ring
      _ ≤ n * (2 * (n - 1)) * (2 * (n - 2)) * (2 * (n - 3)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hsub3) hsub2) hsub1
      _ ≤ 16 * (n * (n - 1) * (n - 2) * (n - 3)) := by ring_nf; omega
  have hreal_ch : (n : ℝ) ^ 4 ≤ 384 * ((n.choose 4 : ℕ) : ℝ) := by
    have hc : ((n ^ 4 : ℕ) : ℝ) ≤ ((16 * (24 * n.choose 4) : ℕ) : ℝ) := by exact_mod_cast hn4_le
    push_cast at hc
    linarith
  have _ := h0
  linarith

/-- Unconditional `Ω(n^4)` set-instance disproof for Theorem 4.3(3) when `familyMaxArity F > k`
(`article.tex:481`): although `3 ≤ familyDegree xor4Family`, `maxCSP_3(xor4Family)` cannot be solved
on duplicate-free set instances (`CSPSetInstance xor4Family`) in `O(n^γ)` Word-RAM time for any
`γ < 4` — in particular not at `γ = k = 3`. -/
theorem not_maxCSPSetAtRate_xor4_lt_four {γ : ℝ} (hγ : γ < 4) :
    ¬ MaxCSPSetAtRate xor4Family 3 γ := by
  classical
  intro h_orig
  let γ' := max γ 0
  have h0 : 0 ≤ γ' := le_max_right γ 0
  have hlt4 : γ' < 4 := max_lt hγ (by norm_num)
  have hsolv : MaxCSPSetAtRate xor4Family 3 γ' := h_orig.mono (le_max_left γ 0)
  obtain ⟨kW, R, p, time, K, _, _, hp_comp, hb⟩ := hsolv
  obtain ⟨n, hn5, hn_gt⟩ := large_nat_sub3_pow4_gt h0 hlt4 K
  have hn1 : 1 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  let quads : List (Finset (Fin n)) := ((Finset.univ : Finset (Fin n)).powersetCard 4).toList
  have hq_len : quads.length = n.choose 4 := by
    simp [quads]
  have hq_pos : 0 < quads.length := by rw [hq_len]; exact Nat.choose_pos (by omega)
  have hq_nd : quads.Nodup := Finset.nodup_toList _
  let eOf (q : Fin quads.length) : Finset (Fin n) := quads[q.val]
  have heOf_mem (q : Fin quads.length) :
      eOf q ∈ (Finset.univ : Finset (Fin n)).powersetCard 4 :=
    Finset.mem_toList.mp (List.getElem_mem _)
  have heOf_card (q : Fin quads.length) : (eOf q).card = 4 :=
    (Finset.mem_powersetCard.mp (heOf_mem q)).2
  have heOf_inj : Function.Injective eOf := fun q₁ q₂ hEq ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hq_nd).mp hEq)
  let baseCs : List (CSPConstraint xor4Family n) :=
    List.ofFn fun q : Fin quads.length ↦
      { predIdx := ⟨0, by decide⟩, vars := quadSortedVars (eOf q) (heOf_card q) }
  have hbase_nd : baseCs.Nodup := by
    refine List.nodup_ofFn.mpr fun q₁ q₂ hEq ↦ heOf_inj ?_
    have hv : quadSortedVars (eOf q₁) (heOf_card q₁) = quadSortedVars (eOf q₂) (heOf_card q₂) :=
      eq_of_heq (CSPConstraint.mk.inj hEq).2
    rw [← image_quadSortedVars (eOf q₁) (heOf_card q₁),
      ← image_quadSortedVars (eOf q₂) (heOf_card q₂), hv]
  let xBase : CSPSetInstance xor4Family := ⟨⟨n, baseCs⟩, hbase_nd⟩
  let flipCs (q : Fin quads.length) : List (CSPConstraint xor4Family n) :=
    List.ofFn fun i : Fin quads.length ↦
      if i = q then
        { predIdx := ⟨1, by decide⟩, vars := quadSortedVars (eOf i) (heOf_card i) }
      else
        { predIdx := ⟨0, by decide⟩, vars := quadSortedVars (eOf i) (heOf_card i) }
  have hflip_nd (q : Fin quads.length) : (flipCs q).Nodup := by
    refine List.nodup_ofFn.mpr fun i₁ i₂ hEq ↦ heOf_inj ?_
    by_cases h1 : i₁ = q <;> by_cases h2 : i₂ = q
    · rw [h1, h2]
    · exfalso
      simp only [h1, h2, ↓reduceIte] at hEq
      have hp := congrArg CSPConstraint.predIdx hEq
      simp at hp
    · exfalso
      simp only [h1, h2, ↓reduceIte] at hEq
      have hp := congrArg CSPConstraint.predIdx hEq
      simp at hp
    · simp only [h1, h2, ↓reduceIte] at hEq
      have hv : quadSortedVars (eOf i₁) (heOf_card i₁) =
          quadSortedVars (eOf i₂) (heOf_card i₂) := eq_of_heq (CSPConstraint.mk.inj hEq).2
      rw [← image_quadSortedVars (eOf i₁) (heOf_card i₁),
        ← image_quadSortedVars (eOf i₂) (heOf_card i₂), hv]
  let xFlip (q : Fin quads.length) : CSPSetInstance xor4Family := ⟨⟨n, flipCs q⟩, hflip_nd q⟩
  -- Symmetry of `xBase.inst.eval` across all weight-3 assignments:
  have hpred_odd : ∀ (q : Fin quads.length) (a : Fin n → Bool),
      xor4 (a ∘ quadSortedVars (eOf q) (heOf_card q)) = true ↔
        #((eOf q) ∩ Finset.univ.filter (fun u ↦ a u = true)) % 2 = 1 := by
    intro q a
    rw [xor4_eq_true_iff_odd]
    have hcard_eq : #(Finset.univ.filter
        fun j : Fin 4 ↦ a (quadSortedVars (eOf q) (heOf_card q) j) = true) =
        #((eOf q) ∩ Finset.univ.filter (fun u ↦ a u = true)) := by
      refine Finset.card_bij (fun j _ ↦ quadSortedVars (eOf q) (heOf_card q) j)
        (fun j hj ↦ ?_) (fun j₁ _ j₂ _ hEq ↦ injective_quadSortedVars _ _ hEq) (fun u hu ↦ ?_)
      · have hja := (Finset.mem_filter.mp hj).2
        have hm : quadSortedVars (eOf q) (heOf_card q) j ∈
            (Finset.univ : Finset (Fin 4)).image (quadSortedVars (eOf q) (heOf_card q)) :=
          Finset.mem_image_of_mem _ (Finset.mem_univ j)
        have hmem_e : quadSortedVars (eOf q) (heOf_card q) j ∈ eOf q := by
          rwa [image_quadSortedVars (eOf q) (heOf_card q)] at hm
        exact Finset.mem_inter.mpr ⟨hmem_e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hja⟩⟩
      · obtain ⟨hu_e, hu_a⟩ := Finset.mem_inter.mp hu
        have hu_img : u ∈
            (Finset.univ : Finset (Fin 4)).image (quadSortedVars (eOf q) (heOf_card q)) := by
          rwa [image_quadSortedVars (eOf q) (heOf_card q)]
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu_img
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hu_a).2⟩, rfl⟩
    dsimp only [Function.comp_apply]
    rw [hcard_eq]
  have heval_base_cast : ∀ a : Fin n → Bool,
      (xBase.inst.eval a : ℤ) =
        ∑ e ∈ (Finset.univ : Finset (Fin n)).powersetCard 4,
          if #(e ∩ Finset.univ.filter (fun u ↦ a u = true)) % 2 = 1 then (1 : ℤ) else 0 := by
    intro a
    rw [CSPInstance.eval_cast_eq_sum]
    dsimp only [xBase, baseCs]
    rw [List.map_ofFn, Fin.sum_ofFn]
    refine Finset.sum_bij (fun q _ ↦ eOf q)
      (fun q _ ↦ heOf_mem q)
      (fun q₁ _ q₂ _ hEq ↦ heOf_inj hEq)
      (fun e he ↦ ?_)
      (fun q _ ↦ ?_)
    · have hm : e ∈ quads := Finset.mem_toList.mpr he
      obtain ⟨idx, hidx, hEq⟩ := List.mem_iff_getElem.mp hm
      exact ⟨⟨idx, hidx⟩, Finset.mem_univ _, hEq⟩
    · change boolToInt (xor4 (a ∘ quadSortedVars (eOf q) (heOf_card q))) = _
      by_cases hodd : #((eOf q) ∩ Finset.univ.filter (fun u ↦ a u = true)) % 2 = 1
      · rw [(hpred_odd q a).mpr hodd, ite_eq_left hodd]; rfl
      · rw [Bool.eq_false_iff.mpr (mt (hpred_odd q a).mp hodd), ite_eq_right hodd]; rfl
  have heval_base_const : ∀ a₁ a₂ : Fin n → Bool,
      IsWeightK 3 a₁ → IsWeightK 3 a₂ → xBase.inst.eval a₁ = xBase.inst.eval a₂ := by
    intro a₁ a₂ ha₁ ha₂
    let S₁ := Finset.univ.filter (fun u ↦ a₁ u = true)
    let S₂ := Finset.univ.filter (fun u ↦ a₂ u = true)
    have hcard : S₁.card = S₂.card := ha₁.trans ha₂.symm
    obtain ⟨π, hπ⟩ := exists_perm_map_finset_of_card_eq hcard
    suffices h : (xBase.inst.eval a₁ : ℤ) = (xBase.inst.eval a₂ : ℤ) by exact_mod_cast h
    rw [heval_base_cast a₁, heval_base_cast a₂]
    refine Finset.sum_bij (fun e _ ↦ e.map π.toEmbedding)
      (fun e he ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.card_map _).trans (Finset.mem_powersetCard.mp he).2⟩)
      (fun e₁ _ e₂ _ hEq ↦ by
        ext u
        simpa using congrArg (π u ∈ ·) hEq)
      (fun e' he' ↦ ⟨e'.map π.symm.toEmbedding,
        Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, (Finset.card_map _).trans (Finset.mem_powersetCard.mp he').2⟩,
        by ext v; simp⟩)
      (fun e _ ↦ ?_)
    have hinter : #((e.map π.toEmbedding) ∩ S₂) = #(e ∩ S₁) := by
      have hmap_eq : (e.map π.toEmbedding) ∩ S₂ = (e ∩ S₁).map π.toEmbedding := by
        ext v
        simp only [Finset.mem_inter, Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨⟨u, hue, rfl⟩, hv2⟩
          exact ⟨u, ⟨hue, (hπ u).mp hv2⟩, rfl⟩
        · rintro ⟨u, ⟨hue, hu1⟩, rfl⟩
          exact ⟨⟨u, hue, rfl⟩, (hπ u).mpr hu1⟩
      rw [hmap_eq, Finset.card_map]
    rw [hinter]
  obtain ⟨⟨a₀, ha₀_wt, ha₀_max⟩, _⟩ := exists_attains_maxCSPVal_and_minCSPVal xBase.inst hn3
  let V_base := maxCSPVal 3 xBase.inst
  have hall_base : ∀ a : Fin n → Bool, IsWeightK 3 a → xBase.inst.eval a = V_base :=
    fun a ha ↦ (heval_base_const a a₀ ha ha₀_wt).trans ha₀_max
  -- Single-flip increase `maxCSPVal 3 (xFlip q).inst > V_base` for every `q`:
  have hflip_gt : ∀ q : Fin quads.length, V_base < maxCSPVal 3 (xFlip q).inst := fun q ↦ by
    have hcompl_pos : 0 < (Finset.univ \ eOf q).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        heOf_card q]
      omega
    obtain ⟨wOut, hwOut⟩ := Finset.card_pos.mp hcompl_pos
    have hw_not : wOut ∉ eOf q := (Finset.mem_sdiff.mp hwOut).2
    let u₀ := quadSortedVars (eOf q) (heOf_card q) 0
    let u₁ := quadSortedVars (eOf q) (heOf_card q) 1
    have hu₀_in : u₀ ∈ eOf q := by
      rw [← image_quadSortedVars (eOf q) (heOf_card q)]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ 0)
    have hu₁_in : u₁ ∈ eOf q := by
      rw [← image_quadSortedVars (eOf q) (heOf_card q)]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ 1)
    have hu01_ne : u₀ ≠ u₁ := fun h ↦ by
      have := injective_quadSortedVars (eOf q) (heOf_card q) h
      exact absurd this (by decide)
    have hu0w_ne : u₀ ≠ wOut := fun h ↦ hw_not (h ▸ hu₀_in)
    have hu1w_ne : u₁ ≠ wOut := fun h ↦ hw_not (h ▸ hu₁_in)
    let Sq : Finset (Fin n) := {u₀, u₁, wOut}
    have hSq_card : Sq.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hu01_ne, hu0w_ne]),
        Finset.card_pair hu1w_ne]
    let aq : Fin n → Bool := fun v ↦ decide (v ∈ Sq)
    have haq_wt : IsWeightK 3 aq := by
      change #(Finset.univ.filter fun v : Fin n ↦ decide (v ∈ Sq) = true) = 3
      have hEq : (Finset.univ.filter fun v : Fin n ↦ decide (v ∈ Sq) = true) = Sq := by
        ext v; simp
      rw [hEq, hSq_card]
    have hinter_eq : (eOf q) ∩ Finset.univ.filter (fun v ↦ aq v = true) = {u₀, u₁} := by
      ext v
      simp only [aq, Sq, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hve, rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hve hw_not
      · rintro (rfl | rfl)
        · exact ⟨hu₀_in, Or.inl rfl⟩
        · exact ⟨hu₁_in, Or.inr (Or.inl rfl)⟩
    have hxor_false : xor4 (aq ∘ quadSortedVars (eOf q) (heOf_card q)) = false := by
      refine Bool.eq_false_iff.mpr (mt (hpred_odd q aq).mp ?_)
      rw [hinter_eq, Finset.card_pair hu01_ne]
      decide
    have hdiff_one : ((xFlip q).inst.eval aq : ℤ) - (xBase.inst.eval aq : ℤ) = 1 := by
      rw [CSPInstance.eval_cast_eq_sum, CSPInstance.eval_cast_eq_sum]
      dsimp only [xFlip, xBase, flipCs, baseCs]
      rw [List.map_ofFn, List.map_ofFn, Fin.sum_ofFn, Fin.sum_ofFn, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single q
        (fun i _ hiq ↦ by dsimp only [Function.comp_apply]; rw [ite_eq_right hiq, sub_self])
        (fun hnot ↦ absurd (Finset.mem_univ q) hnot)]
      dsimp only [Function.comp_apply]
      rw [ite_eq_left rfl]
      change boolToInt (!xor4 (aq ∘ quadSortedVars (eOf q) (heOf_card q))) -
          boolToInt (xor4 (aq ∘ quadSortedVars (eOf q) (heOf_card q))) = 1
      rw [hxor_false]
      rfl
    have hev_aq : (xFlip q).inst.eval aq = V_base + 1 := by
      have hb_aq := hall_base aq haq_wt
      omega
    have hle_max := (minCSPVal_le_eval_and_eval_le_maxCSPVal (xFlip q).inst haq_wt).2
    omega
  -- Encoding agreement outside singleton block `{2 + 5 * q.val}`:
  have henc_len : (encodeCSPInstance xBase.inst).length = 2 + 5 * quads.length ∧
      ∀ q : Fin quads.length,
        (encodeCSPInstance (xFlip q).inst).length = 2 + 5 * quads.length ∧
        ∀ idx < 2 + 5 * quads.length, idx ≠ 2 + 5 * q.val →
          (encodeCSPInstance (xFlip q).inst).getD idx 0 =
            (encodeCSPInstance xBase.inst).getD idx 0 := by
    have hchunk_len : ∀ (cs : List (CSPConstraint xor4Family n)),
        (cs.flatMap fun c ↦
          c.predIdx.val :: List.ofFn (fun j : Fin ((xor4Family[c.predIdx]).arity) ↦
            (c.vars j).val)).length = 5 * cs.length := fun cs ↦ by
      have h5 : ∀ c : CSPConstraint xor4Family n,
          (c.predIdx.val :: List.ofFn (fun j : Fin ((xor4Family[c.predIdx]).arity) ↦
            (c.vars j).val)).length = 5 := fun c ↦ by
        rcases c with ⟨pIdx, _⟩
        fin_cases pIdx <;> rfl
      rw [List.length_flatMap, List.map_congr_left (g := fun _ ↦ 5) (fun c _ ↦ h5 c),
        List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_comm]
    have hbase_l : (encodeCSPInstance xBase.inst).length = 2 + 5 * quads.length := by
      dsimp only [xBase, baseCs]; rw [encodeCSPInstance_eq]
      rw [List.length_append, hchunk_len]; simp
    refine ⟨hbase_l, fun q ↦ ⟨by
        dsimp only [xFlip, flipCs]; rw [encodeCSPInstance_eq]
        rw [List.length_append, hchunk_len]; simp,
      fun idx hidx hne ↦ ?_⟩⟩
    have har4 : ∀ pIdx : Fin xor4Family.length, (xor4Family[pIdx]).arity = 4 := fun pIdx ↦ by
      fin_cases pIdx <;> rfl
    let cVar4 (c : CSPConstraint xor4Family n) (j4 : Fin 4) : Fin n :=
      c.vars (Fin.cast (har4 c.predIdx).symm j4)
    have hget_word : ∀ (cs : List (CSPConstraint xor4Family n))
        (hcs : cs.length = quads.length)
        (t : ℕ) (_ht : t < 2 + 5 * cs.length),
          (encodeCSPInstance ⟨n, cs⟩).getD t 0 =
            if ht0 : t = 0 then n
            else if ht1 : t = 1 then quads.length
            else
              let i := (t - 2) / 5
              let rem := (t - 2) % 5
              let c := cs[i]'(by dsimp only [i]; exact Nat.div_lt_of_lt_mul (by omega))
              if h0 : rem = 0 then c.predIdx.val
              else (cVar4 c ⟨rem - 1, by
                dsimp only [rem] at h0 ⊢
                have hr5 := Nat.mod_lt (t - 2) (by decide : 0 < 5)
                omega⟩).val := by
      intro cs hcs t ht
      by_cases ht0 : t = 0
      · subst ht0; simp [encodeCSPInstance_eq]
      · by_cases ht1 : t = 1
        · subst ht1; simp [encodeCSPInstance_eq, hcs]
        · have ht2 : 2 ≤ t := by omega
          let i := (t - 2) / 5
          let rem := (t - 2) % 5
          have hi_lt : i < cs.length := by
            dsimp only [i]; exact Nat.div_lt_of_lt_mul (by omega)
          have hrem_lt : rem < 5 := Nat.mod_lt _ (by decide)
          have hsplit : cs = cs.take i ++ (cs[i]'hi_lt) :: cs.drop (i + 1) := by
            conv_lhs => rw [← List.take_append_drop i cs]
            rw [List.drop_eq_getElem_cons hi_lt]
          have htake_l : ((cs.take i).flatMap fun c ↦
              c.predIdx.val :: List.ofFn (fun j : Fin ((xor4Family[c.predIdx]).arity) ↦
                (c.vars j).val)).length = 5 * i := by
            rw [hchunk_len, List.length_take, Nat.min_eq_left hi_lt.le]
          have hhead_l : ((cs[i]'hi_lt).predIdx.val ::
              List.ofFn (fun j : Fin ((xor4Family[(cs[i]'hi_lt).predIdx]).arity) ↦
                ((cs[i]'hi_lt).vars j).val)).length = 5 := by
            rw [List.length_cons, List.length_ofFn, har4 (cs[i]'hi_lt).predIdx]
          rw [List.getD_eq_getElem?_getD]
          rw [encodeCSPInstance_eq]
          rw [List.getElem?_append_right (by simp; omega)]
          simp only [List.length_cons, List.length_nil]
          conv_lhs => rw [hsplit]
          have hsub_eq : t - 2 = 5 * i + rem := (Nat.div_add_mod (t - 2) 5).symm
          rw [List.flatMap_append, List.flatMap_cons,
            List.getElem?_append_right (by rw [htake_l]; omega), htake_l,
            show t - 2 - 5 * i = rem from by omega,
            List.getElem?_append_left (by rw [hhead_l]; exact hrem_lt)]
          by_cases hr0 : rem = 0
          · simp only [ht0, ht1, ↓reduceDIte]
            rw [dite_eq_left hr0, hr0]
            rfl
          · obtain ⟨r', hr'⟩ : ∃ r', rem = r' + 1 := ⟨rem - 1, by omega⟩
            simp only [ht0, ht1, ↓reduceDIte]
            rw [dite_eq_right hr0]
            change ((cs[i]'hi_lt).predIdx.val :: List.ofFn _)[rem]?.getD 0 = _
            have hr'_ar : r' < (xor4Family[(cs[i]'hi_lt).predIdx]).arity := by
              rw [har4]; omega
            rw [hr', List.getElem?_cons_succ, List.getElem?_ofFn, dite_eq_left hr'_ar,
              Option.getD_some]
            dsimp only [cVar4]
            have hidx_eq : (⟨r', hr'_ar⟩ : Fin ((xor4Family[(cs[i]'hi_lt).predIdx]).arity)) =
                Fin.cast (har4 (cs[i]'hi_lt).predIdx).symm ⟨rem - 1, by
                  dsimp only [rem] at hr0 ⊢
                  have hr5 := Nat.mod_lt (t - 2) (by decide : 0 < 5)
                  omega⟩ := Fin.ext (by dsimp only [Fin.val_cast]; omega)
            rw [hidx_eq]
    rw [hget_word (flipCs q) (List.length_ofFn) idx (by rw [List.length_ofFn]; exact hidx),
      hget_word baseCs (List.length_ofFn) idx (by rw [List.length_ofFn]; exact hidx)]
    by_cases h0 : idx = 0
    · simp [h0]
    · by_cases h1 : idx = 1
      · simp [h1]
      · simp only [h0, h1, ↓reduceDIte]
        have hi_lt_q : (idx - 2) / 5 < quads.length := Nat.div_lt_of_lt_mul (by omega)
        let i : Fin quads.length := ⟨(idx - 2) / 5, hi_lt_q⟩
        have hget_fl : (flipCs q)[(idx - 2) / 5]'(by rw [List.length_ofFn]; exact hi_lt_q) =
            (if i = q then
              { predIdx := ⟨1, by decide⟩, vars := quadSortedVars (eOf i) (heOf_card i) }
            else
              { predIdx := ⟨0, by decide⟩, vars := quadSortedVars (eOf i) (heOf_card i) }) := by
          simp [flipCs, i]
        have hget_bs : baseCs[(idx - 2) / 5]'(by rw [List.length_ofFn]; exact hi_lt_q) =
            { predIdx := ⟨0, by decide⟩, vars := quadSortedVars (eOf i) (heOf_card i) } := by
          simp [baseCs, i]
        by_cases hr0 : (idx - 2) % 5 = 0
        · have hi_ne : i ≠ q := fun hEq ↦ hne (by
            have hdiv := Nat.div_add_mod (idx - 2) 5
            have hi_val : (idx - 2) / 5 = q.val := congrArg Fin.val hEq
            omega)
          rw [dite_eq_left hr0, dite_eq_left hr0, hget_fl, hget_bs, ite_eq_right hi_ne]
        · rw [dite_eq_right hr0, dite_eq_right hr0]
          let j4 : Fin 4 := ⟨(idx - 2) % 5 - 1, by
            have := Nat.mod_lt (idx - 2) (by decide : 0 < 5); omega⟩
          change (cVar4 ((flipCs q)[(idx - 2) / 5]'_) j4).val =
            (cVar4 (baseCs[(idx - 2) / 5]'_) j4).val
          rw [hget_fl, hget_bs]
          by_cases hiq : i = q
          · rw [ite_eq_left hiq]; rfl
          · rw [ite_eq_right hiq]
  -- Run `p` on `xBase` and apply `executes_eq_of_disjoint_blocks`:
  let w := logWidth (max kW 3) xBase.inst.scale
  have hw_allow : logWidth kW xBase.inst.scale ≤ w := logWidth_mono (le_max_left _ _) le_rfl
  have hw_fit3 : logWidth 3 xBase.inst.scale ≤ w := logWidth_mono (le_max_right _ _) le_rfl
  obtain ⟨n₀, hexec₀, hn₀_le⟩ :=
    hp_comp xBase w hw_allow ((inputFits_encodeCSPInstance xBase.inst).mono hw_fit3)
  have htime₀ := hb xBase w hn1 hw_allow
  have hn₀_le_M : n₀ ≤ quads.length := by
    have h1 : (n₀ : ℝ) ≤ (time xBase w : ℝ) := by exact_mod_cast hn₀_le
    have h2 : (n₀ : ℝ) < ((quads.length : ℕ) : ℝ) := by
      rw [hq_len]
      exact (h1.trans htime₀).trans_lt hn_gt
    exact le_of_lt (by exact_mod_cast h2)
  obtain ⟨q₀, hq₀⟩ := executes_eq_of_disjoint_blocks hexec₀ hn₀_le_M
    (fun q : Fin quads.length ↦ ({2 + 5 * q.val} : Finset ℕ))
    (fun q₁ q₂ hne ↦ Finset.disjoint_singleton.mpr fun hEq ↦ hne (Fin.ext (by omega)))
    (fun q idx hidx ↦ by
      rw [Finset.mem_singleton.mp hidx, henc_len.1]
      have := q.isLt; omega)
  have hsame_exec : Executes w p (.init (encodeCSPInstance (xFlip q₀).inst)) V_base n₀ :=
    hq₀ (encodeCSPInstance (xFlip q₀).inst)
      ((henc_len.2 q₀).1.trans henc_len.1.symm)
      (fun idx hidx hnot ↦ (henc_len.2 q₀).2 idx (henc_len.1 ▸ hidx)
        (fun hEq ↦ hnot (Finset.mem_singleton.mpr hEq)))
  have hsc_flip : (xFlip q₀).inst.scale = xBase.inst.scale := by
    simp [CSPInstance.scale_eq, xFlip, xBase, flipCs, baseCs]
  obtain ⟨n₁, hexec₁, _⟩ := hp_comp (xFlip q₀) w (by dsimp only; rw [hsc_flip]; exact hw_allow)
    ((inputFits_encodeCSPInstance (xFlip q₀).inst).mono (by rw [hsc_flip]; exact hw_fit3))
  obtain ⟨_, _, h1, h1_halt, rfl⟩ := hsame_exec
  obtain ⟨_, _, h2, h2_halt, rfl⟩ := hexec₁
  have hval_eq := (runs_halt_unique h1 h1_halt h2 h2_halt).2.1
  exact absurd hval_eq (ne_of_lt (hflip_gt q₀))

/-- Dual unconditional `Ω(n^4)` set-instance disproof for `minCSP_3(negConstraintFamily xor4Family)`
when `familyMaxArity F > k` (`article.tex:481`). -/
theorem not_minCSPSetAtRate_neg_xor4_lt_four {γ : ℝ} (hγ : γ < 4) :
    ¬ MinCSPSetAtRate (negConstraintFamily xor4Family) 3 γ := by
  intro h
  let γ' := max γ 0
  have hmin' : MinCSPSetAtRate (negConstraintFamily xor4Family) 3 γ' :=
    h.mono (le_max_left γ 0)
  have hmax' : MaxCSPSetAtRate xor4Family 3 γ' :=
    (maxCSPSetAtRate_iff_minCSPSetAtRate_neg (le_max_right γ 0)).mpr hmin'
  exact not_maxCSPSetAtRate_xor4_lt_four (max_lt hγ (by norm_num)) hmax'

/-! ### 5. `O(m + 1)` Word-RAM Solver for Weight `k = 0` (`zeroWeightMaxCSPCode`) -/

private lemma fin18_ne_z {a b : ℕ} {ha : a < 18} {hb : b < 18} (h : a ≠ b) :
    (⟨a, ha⟩ : Fin 18) ≠ ⟨b, hb⟩ :=
  fun e ↦ h (congrArg Fin.val e)

/-- `O(m + 1)` program accumulating `deg1ConstAcc Φ.constraints = maxCSPVal 0 Φ` in register `4`
for an arbitrary `F : ConstraintFamily`. -/
def zeroWeightMaxCSPCode (F : ConstraintFamily) : Code .standard 18 :=
  let body : Code .standard 18 :=
    .seq (.op (.load 9 3)) <|
    .seq (finLookupCode 9 12 15 (deg1ConstFn F) F.length) <|
    .seq (.op (.bin .add 4 4 12)) <|
    .seq (finLookupCode 9 10 15 (deg1ArityFn F) F.length) <|
    .seq (.op (.bin .add 3 3 16)) <|
    .seq (.op (.bin .add 3 3 10)) <|
    .op (.bin .add 2 2 16)
  .seq (.op (.const 16 1)) <|
  .seq (.op (.const 15 2)) <|
  .seq (.op (.load 1 15)) <|
  .seq (.op (.const 2 0)) <|
  .seq (.op (.const 3 3)) <|
  .seq (.op (.const 4 0)) <|
  .loop (.lt 2 1) body

private lemma exec_zeroWeightMaxCSPCode {F : ConstraintFamily} {w : ℕ} (Φ : CSPInstance F)
    (hfit : Fits w (4 * (familyMaxArity F + 2) * (Φ.scale + 2))) :
    ∃ y : Data 18,
      ExecWithin w (zeroWeightMaxCSPCode F) (.init (encodeCSPInstance Φ)) y
        ((8 * F.length + 12) * (Φ.constraints.length + 1) + 10) ∧
      y.regs 4 = maxCSPVal 0 Φ := by
  let inp := encodeCSPInstance Φ
  let m := Φ.constraints.length
  let R_max := familyMaxArity F
  have hlen_le : inp.length ≤ 2 + (R_max + 1) * m := length_encodeCSPInstance_le Φ
  have hsc_ge : Φ.n + m + F.length + R_max + 3 ≤ Φ.scale := le_rfl
  have hb_fits : ∀ v ≤ 4 * (R_max + 2) * (Φ.scale + 2), Fits w v := fun _ hv ↦ hfit.of_le hv
  have hrm_le : (R_max + 1) * m ≤ (R_max + 2) * (Φ.scale + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hlin_top : inp.length + Φ.n + m + F.length + R_max + 10 ≤
      4 * (R_max + 2) * (Φ.scale + 2) := by
    dsimp only [R_max, m] at hlen_le hsc_ge ⊢
    nlinarith
  let x0 : Data 18 := .init inp
  have hx0_m2 : x0.mem 2 = m := init_mem_encodeCSPInstance_two Φ
  let s0 := (((((x0.set 16 1).set 15 2).set 1 m).set 2 0).set 3 3).set 4 0
  have eSetup : ∀ {tail : Code .standard 18} {z : Data 18} {tm : ℕ},
      ExecWithin w tail s0 z tm →
      ExecWithin w
        (.seq (.op (.const 16 1)) <|
         .seq (.op (.const 15 2)) <|
         .seq (.op (.load 1 15)) <|
         .seq (.op (.const 2 0)) <|
         .seq (.op (.const 3 3)) <|
         .seq (.op (.const 4 0)) tail) x0 z (6 + tm) := by
    intro tail z tm etail
    let a1 := x0.set 16 1
    let a2 := a1.set 15 2
    let a3 := a2.set 1 m
    let a4 := a3.set 2 0
    let a5 := a4.set 3 3
    have c1 : ExecWithin (B := .standard) w (.op (.const 16 1)) x0 a1 1 :=
      ExecWithin.const (hb_fits 1 (by omega))
    have c2 : ExecWithin (B := .standard) w (.op (.const 15 2)) a1 a2 1 :=
      ExecWithin.const (hb_fits 2 (by omega))
    have c3 : ExecWithin (B := .standard) w (.op (.load 1 15)) a2 a3 1 := by
      have hm : a2.mem (a2.regs 15) = m := by simp [a2, a1, hx0_m2]
      rw [show a3 = a2.set 1 (a2.mem (a2.regs 15)) by rw [hm]]; exact ExecWithin.load
    have c4 : ExecWithin (B := .standard) w (.op (.const 2 0)) a3 a4 1 :=
      ExecWithin.const (fits_zero w)
    have c5 : ExecWithin (B := .standard) w (.op (.const 3 3)) a4 a5 1 :=
      ExecWithin.const (hb_fits 3 (by omega))
    have c6 : ExecWithin (B := .standard) w (.op (.const 4 0)) a5 s0 1 :=
      ExecWithin.const (fits_zero w)
    exact (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6.seq etail)))))).mono (by omega)
  let P (s : Data 18) : Prop :=
    let q := s.regs 2
    q ≤ m ∧ s.mem = x0.mem ∧ s.regs 1 = m ∧ s.regs 3 = constraintPtr Φ q ∧
    s.regs 4 = deg1ConstAcc (Φ.constraints.take q) ∧ s.regs 16 = 1
  have hP_init : P s0 :=
    ⟨Nat.zero_le m, rfl, rfl, rfl, by simp [s0, deg1ConstAcc], rfl⟩
  have hP_step : ∀ s, P s → s.regs 2 < s.regs 1 →
      ∃ t, ExecWithin w
        (.seq (.op (.load 9 3)) <|
         .seq (finLookupCode 9 12 15 (deg1ConstFn F) F.length) <|
         .seq (.op (.bin .add 4 4 12)) <|
         .seq (finLookupCode 9 10 15 (deg1ArityFn F) F.length) <|
         .seq (.op (.bin .add 3 3 16)) <|
         .seq (.op (.bin .add 3 3 10)) <|
         .op (.bin .add 2 2 16))
        s t (8 * F.length + 10) ∧ P t ∧ t.regs 2 = s.regs 2 + 1 := by
    intro s ⟨_, hs_mem, hs_m, hs_ptr, hs_c, hs_one⟩ hlt_q
    let q := s.regs 2
    have hq : q < m := by rwa [hs_m] at hlt_q
    let c := Φ.constraints[q]'hq
    let s1 := s.set 9 c.predIdx.val
    have es1 : ExecWithin (B := .standard) w (.op (.load 9 3)) s s1 1 := by
      have hm : s.mem (s.regs 3) = c.predIdx.val := by
        rw [hs_mem, hs_ptr]; exact (init_mem_constraintPtr Φ hq).1
      rw [show s1 = s.set 9 (s.mem (s.regs 3)) by rw [hm]]; exact ExecWithin.load
    obtain ⟨s2, es2, hs2_mem, hs2_val, hs2_f⟩ :=
      exec_finLookupCode (w := w) (9 : Fin 18) 12 15 (deg1ConstFn F) F.length s1
        (by decide) (by decide) (by decide)
        (by simp [s1, c.predIdx.isLt])
        (hb_fits F.length (by omega))
        (fun j _ ↦ hb_fits _ (by
          have hj1 : deg1ConstFn F j ≤ 1 := by dsimp only [deg1ConstFn]; split_ifs <;> omega
          omega))
    have hs1_p : s1.regs 9 = c.predIdx.val := by simp [s1]
    rw [hs1_p] at hs2_val
    have hc_le : deg1ConstAcc (Φ.constraints.take q) + deg1ConstFn F c.predIdx.val ≤ m := by
      have h1 : ∀ cs : List (CSPConstraint F Φ.n), deg1ConstAcc cs ≤ cs.length := fun cs ↦ by
        induction cs with
        | nil => simp [deg1ConstAcc]
        | cons d ds ih =>
          change deg1ConstFn F d.predIdx.val + deg1ConstAcc ds ≤ ds.length + 1
          have hd_le : deg1ConstFn F d.predIdx.val ≤ 1 := by
            dsimp only [deg1ConstFn]; split_ifs <;> omega
          omega
      have h2 := h1 (Φ.constraints.take q)
      rw [List.length_take, Nat.min_eq_left hq.le] at h2
      have h3 : deg1ConstFn F c.predIdx.val ≤ 1 := by
        dsimp only [deg1ConstFn]; split_ifs <;> omega
      omega
    let s3 := s2.set 4 (deg1ConstAcc (Φ.constraints.take q) + deg1ConstFn F c.predIdx.val)
    have es3 : ExecWithin w (.op (.bin .add 4 4 12)) s2 s3 1 := by
      have hev : BinOp.add.eval (s2.regs 4) (s2.regs 12) =
          deg1ConstAcc (Φ.constraints.take q) + deg1ConstFn F c.predIdx.val := by
        rw [hs2_f 4 (by decide) (by decide), hs2_val]
        have hs1_4 : s1.regs 4 = s.regs 4 := by
          dsimp only [s1, Data.set_regs]; rw [Function.update_of_ne (by decide)]
        rw [hs1_4, hs_c]; rfl
      have hf : Fits w (BinOp.add.eval (s2.regs 4) (s2.regs 12)) := by
        rw [hev]; exact hb_fits _ (by omega)
      simpa only [s3, hev] using (ExecWithin.bin hf : ExecWithin w _ s2 _ 1)
    have hs3_p : s3.regs 9 = c.predIdx.val := by
      dsimp only [s3, Data.set_regs]
      rw [Function.update_of_ne (by decide), hs2_f 9 (by decide) (by decide), hs1_p]
    obtain ⟨s4, es4, hs4_mem, hs4_ar, hs4_f⟩ :=
      exec_finLookupCode (w := w) (9 : Fin 18) 10 15 (deg1ArityFn F) F.length s3
        (by decide) (by decide) (by decide)
        (by rw [hs3_p]; exact c.predIdx.isLt)
        (hb_fits F.length (by omega))
        (fun j _ ↦ by
          have hja : deg1ArityFn F j ≤ R_max := by
            dsimp only [deg1ArityFn, R_max]
            by_cases hj : j < F.length
            · simp only [hj, ↓reduceDIte]
              exact arity_get_le_familyMaxArity F ⟨j, hj⟩
            · simp [hj]
          exact hb_fits _ (by omega))
    have har_eq : deg1ArityFn F c.predIdx.val = (F[c.predIdx]).arity := by
      simp [deg1ArityFn, c.predIdx.isLt]
    rw [hs3_p, har_eq] at hs4_ar
    have hkeep : ∀ r : Fin 18, r.val ∉ ({4, 9, 10, 12, 15} : Finset ℕ) → s4.regs r = s.regs r :=
      fun r hr ↦ by
        rw [hs4_f r (fun e ↦ hr (by subst e; decide)) (fun e ↦ hr (by subst e; decide))]
        simp only [s3, Data.set_regs,
          Function.update_of_ne (fun e : r = 4 ↦ hr (by subst e; decide))]
        rw [hs2_f r (fun e ↦ hr (by subst e; decide)) (fun e ↦ hr (by subst e; decide))]
        simp [s1, Function.update_of_ne (fun e : r = 9 ↦ hr (by subst e; decide))]
    let s5 := s4.set 3 (constraintPtr Φ q + 1)
    let s6 := s5.set 3 (constraintPtr Φ (q + 1))
    let t := s6.set 2 (q + 1)
    have hptr_next_le : constraintPtr Φ (q + 1) ≤ inp.length + 1 :=
      constraintPtr_le_length Φ (Nat.succ_le_of_lt hq)
    have hptr_cur_le : constraintPtr Φ q + 1 ≤ constraintPtr Φ (q + 1) := by
      rw [constraintPtr_succ Φ hq]; omega
    have es5 : ExecWithin w (.op (.bin .add 3 3 16)) s4 s5 1 := by
      have hev : BinOp.add.eval (s4.regs 3) (s4.regs 16) = constraintPtr Φ q + 1 := by
        rw [hkeep 3 (by decide), hkeep 16 (by decide), hs_ptr, hs_one]; rfl
      have hf : Fits w (BinOp.add.eval (s4.regs 3) (s4.regs 16)) := by
        rw [hev]; exact hb_fits _ (by omega)
      simpa only [s5, hev] using (ExecWithin.bin hf : ExecWithin w _ s4 _ 1)
    have es6 : ExecWithin w (.op (.bin .add 3 3 10)) s5 s6 1 := by
      have hev : BinOp.add.eval (s5.regs 3) (s5.regs 10) = constraintPtr Φ (q + 1) := by
        have hs5_3 : s5.regs 3 = constraintPtr Φ q + 1 := by simp [s5]
        have hs5_10 : s5.regs 10 = (F[c.predIdx]).arity := by
          dsimp only [s5, Data.set_regs]; rw [Function.update_of_ne (by decide), hs4_ar]
        rw [hs5_3, hs5_10, constraintPtr_succ Φ hq]; rfl
      have hf : Fits w (BinOp.add.eval (s5.regs 3) (s5.regs 10)) := by
        rw [hev]; exact hb_fits _ (by omega)
      simpa only [s6, hev] using (ExecWithin.bin hf : ExecWithin w _ s5 _ 1)
    have et : ExecWithin w (.op (.bin .add 2 2 16)) s6 t 1 := by
      have hev : BinOp.add.eval (s6.regs 2) (s6.regs 16) = q + 1 := by
        have hs6_2 : s6.regs 2 = q := by
          dsimp only [s6, s5, Data.set_regs]
          rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            hkeep 2 (by decide)]
        have hs6_16 : s6.regs 16 = 1 := by
          dsimp only [s6, s5, Data.set_regs]
          rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            hkeep 16 (by decide), hs_one]
        rw [hs6_2, hs6_16]; rfl
      have hf : Fits w (BinOp.add.eval (s6.regs 2) (s6.regs 16)) := by
        rw [hev]; exact hb_fits _ (by omega)
      simpa only [t, hev] using (ExecWithin.bin hf : ExecWithin w _ s6 _ 1)
    have htake_succ : Φ.constraints.take (q + 1) = Φ.constraints.take q ++ [c] :=
      List.take_succ_eq_append_getElem hq
    refine ⟨t, (es1.seq (es2.seq (es3.seq (es4.seq (es5.seq (es6.seq et)))))).mono (by omega),
      ⟨Nat.succ_le_of_lt hq, by simp [t, s6, s5, hs4_mem, s3, hs2_mem, s1, hs_mem],
        by
          dsimp only [t, s6, s5, Data.set_regs]
          rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), hkeep 1 (by decide), hs_m],
        by
          dsimp only [t, s6, Data.set_regs]
          rw [Function.update_of_ne (by decide), Function.update_self, Function.update_self],
        by
          simp only [t, s6, s5, Data.set_regs,
            Function.update_of_ne (by decide : (4 : Fin 18) ≠ 2),
            Function.update_of_ne (by decide : (4 : Fin 18) ≠ 3)]
          rw [hs4_f 4 (by decide) (by decide)]
          simp [s3, htake_succ, deg1ConstAcc],
        by
          dsimp only [t, s6, s5, Data.set_regs]
          rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), hkeep 16 (by decide), hs_one]⟩,
      by simp [t, q]⟩
  obtain ⟨y, ey, hy_P, hy_ge⟩ := alg_loop_count1 P (fun s hs ↦ hs.2.2.1) hP_step
    (Nat.zero_le m) hP_init
  have hy_q : y.regs 2 = m := le_antisymm hy_P.1 (by rwa [hy_P.2.2.1] at hy_ge)
  have hs0_2 : s0.regs 2 = 0 := by simp [s0]
  refine ⟨y, (eSetup ey).mono (by rw [hs0_2, Nat.sub_zero]; dsimp only [m]; nlinarith), ?_⟩
  rw [hy_P.2.2.2.2.1, hy_q, List.take_length, maxCSPVal_zero_eq_deg1ConstAcc]

/-- For weight `k = 0`, `MaxCSPInLinearPlusRate F 0 0` holds for every
`F : ConstraintFamily`. -/
theorem maxCSPInLinearPlusRate_zero (F : ConstraintFamily) :
    MaxCSPInLinearPlusRate F 0 0 := by
  let C_mult := 4 * (familyMaxArity F + 2) * 3
  let kW := Nat.log 2 (C_mult + 1) + 2
  let C_step := 8 * F.length + 12
  let timeFn (Φ : CSPInstance F) (_w : ℕ) : ℕ := C_step * (Φ.constraints.length + 1) + 10
  refine ⟨kW, 18, (zeroWeightMaxCSPCode F).program 4, fun Φ w ↦ timeFn Φ w + 1, C_step + 12,
    by dsimp [kW]; omega, by dsimp [C_step]; omega,
    Code.computesInTime_program _ 4 fun Φ w hw _ ↦ ?_,
    fun Φ w _ _ ↦ ?_⟩
  · have hfit_mult : Fits w (C_mult * Φ.scale ^ 1) :=
      fits_const_mul_pow_of_logWidth (by have := Φ.three_le_scale; omega) hw
    have hfit : Fits w (4 * (familyMaxArity F + 2) * (Φ.scale + 2)) :=
      hfit_mult.of_le (by
        have : 3 ≤ Φ.scale := Φ.three_le_scale
        dsimp [C_mult]; rw [pow_one]; nlinarith)
    exact exec_zeroWeightMaxCSPCode Φ hfit
  · rw [Real.rpow_zero]
    have hnat : C_step * (Φ.constraints.length + 1) + 10 + 1 ≤
        (C_step + 12) * (Φ.constraints.length + 1) := by nlinarith
    have hc : ((C_step * (Φ.constraints.length + 1) + 10 + 1 : ℕ) : ℝ) ≤
        (((C_step + 12) * (Φ.constraints.length + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    dsimp only [timeFn]
    push_cast at hc ⊢
    linarith

end Papers.arxiv_2505_17314

end


