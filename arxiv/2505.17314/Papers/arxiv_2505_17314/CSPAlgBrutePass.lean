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

public import Papers.arxiv_2505_17314.CSPAlgBruteSort

import CslibFrontier.Computability.WordRAM.CountingLoop
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Aggregation Pass-1 and Pass-2 Subroutines for Theorem 4.3(3)

Provides the monomial-aggregation evaluation identity `eval_eq_bruteCell_powerset_sum` and the
structured `Cslib.WordRAM` Pass-1 (`brutePredDispatchCode`, `exec_brutePredDispatchCode`) and
Pass-2 (`bruteMaskSumCode`, `exec_bruteMaskSumCode`, `maskRange_sum_eq_powerset_sum`) building
blocks for Theorem 4.3(3), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset PaperLib PaperLib.BooleanFunction

/-! ### 1. Degree-`≤ k` Monomial Aggregation Identities -/

/-- Positive part `(max (charPolyCoeff (F[p]).pred A) 0).toNat` of a characteristic coefficient. -/
@[expose] def brutePosCoeff (F : ConstraintFamily) (p : Fin F.length)
    (A : Finset (Fin (F[p].arity))) : ℕ :=
  (max (charPolyCoeff (F[p]).pred A) 0).toNat

/-- Negative part `(max (-charPolyCoeff (F[p]).pred A) 0).toNat` of a characteristic coefficient. -/
@[expose] def bruteNegCoeff (F : ConstraintFamily) (p : Fin F.length)
    (A : Finset (Fin (F[p].arity))) : ℕ :=
  (max (-charPolyCoeff (F[p]).pred A) 0).toNat

/-- Coefficient bounds and signed difference for `brutePosCoeff` and `bruteNegCoeff`. -/
theorem brutePosNegCoeff_bounds_and_diff (F : ConstraintFamily) (p : Fin F.length)
    (A : Finset (Fin (F[p].arity))) :
    brutePosCoeff F p A ≤ 2 ^ familyMaxArity F ∧
    bruteNegCoeff F p A ≤ 2 ^ familyMaxArity F ∧
    (brutePosCoeff F p A : ℤ) - (bruteNegCoeff F p A : ℤ) = charPolyCoeff (F[p]).pred A := by
  have habs := abs_charPolyCoeff_le_two_pow_charDeg (F[p]).pred A
  have hdeg_le : charDeg (F[p]).pred ≤ familyMaxArity F :=
    (charDeg_le_card (F[p]).pred).trans (by
      simpa [Fintype.card_fin] using arity_get_le_familyMaxArity F p)
  have hpow_le : (2 : ℤ) ^ charDeg (F[p]).pred ≤ (2 : ℤ) ^ familyMaxArity F := by
    exact_mod_cast Nat.pow_le_pow_right (by decide) hdeg_le
  have hle_z : |charPolyCoeff (F[p]).pred A| ≤ ((2 ^ familyMaxArity F : ℕ) : ℤ) := by
    simpa using habs.trans hpow_le
  have hbounds := abs_le.mp hle_z
  dsimp only [brutePosCoeff, bruteNegCoeff]
  omega

/-- Positive monomial-table contribution of a single constraint `c` at address `addr` across a list
of subsets `As`. -/
@[expose] def brutePosSubList {F : ConstraintFamily} {n : ℕ} (k : ℕ)
    (c : CSPConstraint F n) (As : List (Finset (Fin (F[c.predIdx].arity)))) (addr : ℕ) : ℕ :=
  (As.map fun A ↦
    if (A.image c.vars).card ≤ k ∧ canonSubsetAddr k (A.image c.vars) = addr then
      brutePosCoeff F c.predIdx A
    else 0).sum

/-- List-sum expansion of `brutePosSubList`. -/
theorem brutePosSubList_eq_sum {F : ConstraintFamily} {n : ℕ} (k : ℕ)
    (c : CSPConstraint F n) (As : List (Finset (Fin (F[c.predIdx].arity)))) (addr : ℕ) :
    brutePosSubList k c As addr =
      (As.map fun A ↦
        if (A.image c.vars).card ≤ k ∧ canonSubsetAddr k (A.image c.vars) = addr then
          brutePosCoeff F c.predIdx A
        else 0).sum := rfl

/-- Negative monomial-table contribution of a single constraint `c` at address `addr` across `As`.
-/
@[expose] def bruteNegSubList {F : ConstraintFamily} {n : ℕ} (k : ℕ)
    (c : CSPConstraint F n) (As : List (Finset (Fin (F[c.predIdx].arity)))) (addr : ℕ) : ℕ :=
  (As.map fun A ↦
    if (A.image c.vars).card ≤ k ∧ canonSubsetAddr k (A.image c.vars) = addr then
      bruteNegCoeff F c.predIdx A
    else 0).sum

/-- List-sum expansion of `bruteNegSubList`. -/
theorem bruteNegSubList_eq_sum {F : ConstraintFamily} {n : ℕ} (k : ℕ)
    (c : CSPConstraint F n) (As : List (Finset (Fin (F[c.predIdx].arity)))) (addr : ℕ) :
    bruteNegSubList k c As addr =
      (As.map fun A ↦
        if (A.image c.vars).card ≤ k ∧ canonSubsetAddr k (A.image c.vars) = addr then
          bruteNegCoeff F c.predIdx A
        else 0).sum := rfl

/-- Canonical list of all subsets `A : Finset (Fin r)` ordered by bitmask `0 .. 2^r - 1`. -/
@[expose] def allSubsetsList (r : ℕ) : List (Finset (Fin r)) :=
  (List.range (2 ^ r)).map fun m ↦
    Finset.univ.filter fun j : Fin r ↦ (m / 2 ^ j.val) % 2 = 1

/-- `allSubsetsList r` has length `2 ^ r`. -/
@[simp] theorem length_allSubsetsList (r : ℕ) : (allSubsetsList r).length = 2 ^ r := by
  simp [allSubsetsList]

/-- `allSubsetsList r` is duplicate-free and contains every `A : Finset (Fin r)`. -/
theorem allSubsetsList_nodup_and_complete (r : ℕ) :
    (allSubsetsList r).Nodup ∧ ∀ A : Finset (Fin r), A ∈ allSubsetsList r := by
  have hbits : ∀ (s a b : ℕ), a < 2 ^ s → b < 2 ^ s →
      (∀ t < s, ((a / 2 ^ t) % 2 = 1 ↔ (b / 2 ^ t) % 2 = 1)) → a = b := by
    intro s
    induction s with
    | zero => intro a b ha hb _; omega
    | succ s ih =>
      intro a b ha hb h
      have h0 := h 0 (Nat.zero_lt_succ s)
      have hm_a := Nat.mod_lt a (by decide : 0 < 2)
      have hm_b := Nat.mod_lt b (by decide : 0 < 2)
      have hmod : a % 2 = b % 2 := by
        simp only [pow_zero, Nat.div_one] at h0
        omega
      have ha_d : a / 2 < 2 ^ s := Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using ha)
      have hb_d : b / 2 < 2 ^ s := Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using hb)
      have hdiv : a / 2 = b / 2 := ih (a / 2) (b / 2) ha_d hb_d fun t ht ↦ by
        have ht1 := h (t + 1) (Nat.succ_lt_succ ht)
        simpa [pow_succ', Nat.div_div_eq_div_mul] using ht1
      have hda := Nat.div_add_mod a 2
      have hdb := Nat.div_add_mod b 2
      omega
  have hnd : (allSubsetsList r).Nodup := by
    dsimp only [allSubsetsList]
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hEq
    refine hbits r a b (List.mem_range.mp ha) (List.mem_range.mp hb) fun t ht ↦ ?_
    simpa using congrArg ((⟨t, ht⟩ : Fin r) ∈ ·) hEq
  refine ⟨hnd, ?_⟩
  have hcard_toFinset : (allSubsetsList r).toFinset.card = 2 ^ r := by
    rw [List.toFinset_card_of_nodup hnd]; simp [allSubsetsList]
  have heq_univ : (allSubsetsList r).toFinset = (Finset.univ : Finset (Finset (Fin r))) :=
    Finset.eq_univ_of_card _ (by simp [hcard_toFinset])
  intro A
  exact List.mem_toFinset.mp (heq_univ ▸ Finset.mem_univ A)

/-- Positive aggregated table cell across a constraint list `cs`. -/
@[expose] def brutePosCell {F : ConstraintFamily} {n : ℕ} (k : ℕ)
    (cs : List (CSPConstraint F n)) (addr : ℕ) : ℕ :=
  (cs.map fun c ↦ brutePosSubList k c (allSubsetsList (F[c.predIdx]).arity) addr).sum

/-- `brutePosCell k [] addr = 0`. -/
@[simp] theorem brutePosCell_nil {F : ConstraintFamily} {n : ℕ} (k addr : ℕ) :
    brutePosCell (F := F) (n := n) k [] addr = 0 := rfl

/-- `brutePosCell` splits across `c :: cs`. -/
@[simp] theorem brutePosCell_cons {F : ConstraintFamily} {n : ℕ} (k : ℕ)
    (c : CSPConstraint F n) (cs : List (CSPConstraint F n)) (addr : ℕ) :
    brutePosCell k (c :: cs) addr =
      brutePosSubList k c (allSubsetsList (F[c.predIdx]).arity) addr +
        brutePosCell k cs addr := rfl

/-- `brutePosCell` is additive over list concatenation. -/
@[simp] theorem brutePosCell_append {F : ConstraintFamily} {n : ℕ} (k : ℕ)
    (cs₁ cs₂ : List (CSPConstraint F n)) (addr : ℕ) :
    brutePosCell k (cs₁ ++ cs₂) addr = brutePosCell k cs₁ addr + brutePosCell k cs₂ addr := by
  simp [brutePosCell]

/-- List-sum expansion of `brutePosCell`. -/
theorem brutePosCell_eq_sum {F : ConstraintFamily} {n : ℕ} (k : ℕ)
    (cs : List (CSPConstraint F n)) (addr : ℕ) :
    brutePosCell k cs addr =
      (cs.map fun c ↦ brutePosSubList k c (allSubsetsList (F[c.predIdx]).arity) addr).sum := rfl

/-- Negative aggregated table cell across a constraint list `cs`. -/
@[expose] def bruteNegCell {F : ConstraintFamily} {n : ℕ} (k : ℕ)
    (cs : List (CSPConstraint F n)) (addr : ℕ) : ℕ :=
  (cs.map fun c ↦ bruteNegSubList k c (allSubsetsList (F[c.predIdx]).arity) addr).sum

/-- `bruteNegCell k [] addr = 0`. -/
@[simp] theorem bruteNegCell_nil {F : ConstraintFamily} {n : ℕ} (k addr : ℕ) :
    bruteNegCell (F := F) (n := n) k [] addr = 0 := rfl

/-- `bruteNegCell` splits across `c :: cs`. -/
@[simp] theorem bruteNegCell_cons {F : ConstraintFamily} {n : ℕ} (k : ℕ)
    (c : CSPConstraint F n) (cs : List (CSPConstraint F n)) (addr : ℕ) :
    bruteNegCell k (c :: cs) addr =
      bruteNegSubList k c (allSubsetsList (F[c.predIdx]).arity) addr +
        bruteNegCell k cs addr := rfl

/-- `bruteNegCell` is additive over list concatenation. -/
@[simp] theorem bruteNegCell_append {F : ConstraintFamily} {n : ℕ} (k : ℕ)
    (cs₁ cs₂ : List (CSPConstraint F n)) (addr : ℕ) :
    bruteNegCell k (cs₁ ++ cs₂) addr = bruteNegCell k cs₁ addr + bruteNegCell k cs₂ addr := by
  simp [bruteNegCell]

/-- List-sum expansion of `bruteNegCell`. -/
theorem bruteNegCell_eq_sum {F : ConstraintFamily} {n : ℕ} (k : ℕ)
    (cs : List (CSPConstraint F n)) (addr : ℕ) :
    bruteNegCell k cs addr =
      (cs.map fun c ↦ bruteNegSubList k c (allSubsetsList (F[c.predIdx]).arity) addr).sum := rfl

/-- Upper bound on `brutePosSubList` and `bruteNegSubList`. -/
theorem brutePosNegSubList_le {F : ConstraintFamily} {n : ℕ} (k : ℕ)
    (c : CSPConstraint F n) (As : List (Finset (Fin (F[c.predIdx].arity)))) (addr : ℕ) :
    brutePosSubList k c As addr ≤ As.length * 2 ^ familyMaxArity F ∧
    bruteNegSubList k c As addr ≤ As.length * 2 ^ familyMaxArity F := by
  induction As with
  | nil => simp [brutePosSubList, bruteNegSubList]
  | cons A As ih =>
    simp only [brutePosSubList, bruteNegSubList, List.map_cons, List.sum_cons,
      List.length_cons, Nat.succ_mul] at ih ⊢
    have hb := brutePosNegCoeff_bounds_and_diff F c.predIdx A
    refine ⟨?_, ?_⟩ <;> (split_ifs <;> omega)

/-- Upper bound `4 ^ familyMaxArity F * cs.length` on `brutePosCell` and `bruteNegCell`. -/
theorem brutePosNegCell_le {F : ConstraintFamily} {n : ℕ} (k : ℕ)
    (cs : List (CSPConstraint F n)) (addr : ℕ) :
    brutePosCell k cs addr ≤ 4 ^ familyMaxArity F * cs.length ∧
    bruteNegCell k cs addr ≤ 4 ^ familyMaxArity F * cs.length := by
  have h4 : 2 ^ familyMaxArity F * 2 ^ familyMaxArity F = 4 ^ familyMaxArity F := by
    rw [← Nat.mul_pow]
  induction cs with
  | nil => simp [brutePosCell, bruteNegCell]
  | cons c cs ih =>
    simp only [brutePosCell, bruteNegCell, List.map_cons, List.sum_cons, List.length_cons,
      Nat.mul_succ] at ih ⊢
    have hb := brutePosNegSubList_le k c (allSubsetsList (F[c.predIdx]).arity) addr
    have hlen : (allSubsetsList (F[c.predIdx]).arity).length ≤ 2 ^ familyMaxArity F := by
      simp only [allSubsetsList, List.length_map, List.length_range]
      exact Nat.pow_le_pow_right (by decide) (arity_get_le_familyMaxArity F c.predIdx)
    have hmul : (allSubsetsList (F[c.predIdx]).arity).length * 2 ^ familyMaxArity F ≤
        4 ^ familyMaxArity F := by
      rw [← h4]; exact Nat.mul_le_mul_right _ hlen
    refine ⟨?_, ?_⟩ <;> omega

/-- Key polynomial-aggregation evaluation theorem: for any `S : Finset (Fin Φ.n)` with `S.card = k`,
summing `brutePosCell - bruteNegCell` over `U ∈ S.powerset` recovers `Φ.eval (decide (· ∈ S))`. -/
theorem eval_eq_bruteCell_powerset_sum {F : ConstraintFamily} {k : ℕ} (Φ : CSPInstance F)
    {S : Finset (Fin Φ.n)} (hS : S.card = k) :
    let posSum := ∑ U ∈ S.powerset, brutePosCell k Φ.constraints (canonSubsetAddr k U)
    let negSum := ∑ U ∈ S.powerset, bruteNegCell k Φ.constraints (canonSubsetAddr k U)
    negSum ≤ posSum ∧ posSum - negSum = Φ.eval (fun u ↦ decide (u ∈ S)) := by
  intro posSum negSum
  let a : Fin Φ.n → Bool := fun u ↦ decide (u ∈ S)
  have hper_c : ∀ c : CSPConstraint F Φ.n,
      ∑ U ∈ S.powerset,
        ((brutePosSubList k c (allSubsetsList (F[c.predIdx]).arity) (canonSubsetAddr k U) : ℤ) -
         (bruteNegSubList k c (allSubsetsList (F[c.predIdx]).arity) (canonSubsetAddr k U) : ℤ)) =
      boolToInt ((F[c.predIdx]).pred (a ∘ c.vars)) := by
    intro c
    obtain ⟨hnd_A, hcomp_A⟩ := allSubsetsList_nodup_and_complete (F[c.predIdx]).arity
    have htoFinset_A : (allSubsetsList (F[c.predIdx]).arity).toFinset = Finset.univ :=
      Finset.eq_univ_of_forall fun A ↦ List.mem_toFinset.mpr (hcomp_A A)
    have hlist_to_finset : ∀ U : Finset (Fin Φ.n),
        (brutePosSubList k c (allSubsetsList (F[c.predIdx]).arity) (canonSubsetAddr k U) : ℤ) -
        (bruteNegSubList k c (allSubsetsList (F[c.predIdx]).arity) (canonSubsetAddr k U) : ℤ) =
        ∑ A : Finset (Fin (F[c.predIdx]).arity),
          if (A.image c.vars).card ≤ k ∧ canonSubsetAddr k (A.image c.vars) = canonSubsetAddr k U
          then charPolyCoeff (F[c.predIdx]).pred A else 0 := by
      intro U
      dsimp only [brutePosSubList, bruteNegSubList]
      rw [Nat.cast_list_sum, Nat.cast_list_sum, List.map_map, List.map_map,
        ← List.sum_toFinset _ hnd_A, ← List.sum_toFinset _ hnd_A, htoFinset_A,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      dsimp only [Function.comp_apply]
      by_cases hcond :
          (A.image c.vars).card ≤ k ∧ canonSubsetAddr k (A.image c.vars) = canonSubsetAddr k U
      · simp only [hcond, and_self, ↓reduceIte]
        exact (brutePosNegCoeff_bounds_and_diff F c.predIdx A).2.2
      · simp [hcond]
    simp_rw [hlist_to_finset]
    rw [Finset.sum_comm, ← eval_charPoly (F[c.predIdx]).pred (a ∘ c.vars), charPoly_eq_sum,
      map_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    simp only [map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X, Function.comp_apply]
    by_cases hsub : A.image c.vars ⊆ S
    · have hU_mem : A.image c.vars ∈ S.powerset := Finset.mem_powerset.mpr hsub
      have hU_card : (A.image c.vars).card ≤ k := (Finset.card_le_card hsub).trans_eq hS
      rw [Finset.sum_eq_single (A.image c.vars)
        (fun U hU hne ↦ ite_eq_right fun h ↦
          hne (canonSubsetAddr_injective ((Finset.card_le_card (Finset.mem_powerset.mp hU)).trans_eq
            hS) hU_card h.2.symm))
        (fun hnot ↦ absurd hU_mem hnot)]
      simp only [hU_card, true_and, ↓reduceIte]
      have hprod1 : (∏ j ∈ A, boolToInt (a (c.vars j))) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          have : c.vars j ∈ S := hsub (Finset.mem_image_of_mem c.vars hj)
          simp [a, this]
      rw [hprod1, mul_one]
    · obtain ⟨u, hu_img, hu_notS⟩ := Finset.not_subset.mp hsub
      obtain ⟨j₀, hj₀A, rfl⟩ := Finset.mem_image.mp hu_img
      have hprod0 : (∏ j ∈ A, boolToInt (a (c.vars j))) = 0 :=
        Finset.prod_eq_zero hj₀A (by simp [a, hu_notS])
      rw [hprod0, mul_zero]
      refine Finset.sum_eq_zero fun U hU ↦ ite_eq_right fun ⟨hcardA, hEqAddr⟩ ↦ ?_
      have hEqSet := canonSubsetAddr_injective hcardA
        ((Finset.card_le_card (Finset.mem_powerset.mp hU)).trans_eq hS) hEqAddr
      exact hu_notS (Finset.mem_powerset.mp hU (hEqSet ▸ Finset.mem_image_of_mem c.vars hj₀A))
  have hdiff_eval : (posSum : ℤ) - (negSum : ℤ) = (Φ.eval a : ℤ) := by
    rw [CSPInstance.eval_cast_eq_sum]
    dsimp only [posSum, negSum]
    rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    have hcon : ∀ cs : List (CSPConstraint F Φ.n),
        ∑ U ∈ S.powerset,
          ((brutePosCell k cs (canonSubsetAddr k U) : ℤ) -
           (bruteNegCell k cs (canonSubsetAddr k U) : ℤ)) =
        (cs.map fun c ↦ boolToInt ((F[c.predIdx]).pred (a ∘ c.vars))).sum := by
      intro cs
      induction cs with
      | nil => simp [brutePosCell, bruteNegCell]
      | cons c cs ih =>
        rw [List.map_cons, List.sum_cons, ← ih, ← hper_c c, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        simp only [brutePosCell, bruteNegCell, List.map_cons, List.sum_cons, Nat.cast_add]
        ring
    exact hcon Φ.constraints
  dsimp only [a] at hdiff_eval
  omega

/-! ### 2. `Code .standard` Pass-1 and Pass-2 Subroutines and Certificates -/

private lemma finR_ne {R a b : ℕ} {ha : a < R} {hb : b < R} (h : a ≠ b) :
    (⟨a, ha⟩ : Fin R) ≠ ⟨b, hb⟩ :=
  fun e ↦ h (congrArg Fin.val e)

private lemma upd_ne {R : ℕ} (rA rB : Fin R) (h : rA.val ≠ rB.val) (f : Fin R → ℕ) (v : ℕ) :
    Function.update f rB v rA = f rA :=
  Function.update_of_ne (fun e ↦ h (congrArg Fin.val e)) v f

/-- Load `[c.vars j : j ∈ A.sort (· ≤ ·)]` padded with `rN` (`n`) into `wReg 0 .. wReg (W - 1)`. -/
def loadSubsetVarsCode {R W r : ℕ} (rPtr rN rAddr rTmp : Fin R) (wReg : Fin W → Fin R)
    (A : Finset (Fin r)) : ℕ → Code .standard R
  | 0 => .op (.copy rTmp rTmp)
  | s + 1 =>
    if hs : s < W then
      let L := A.sort (· ≤ ·)
      let stepS : Code .standard R :=
        if hL : s < L.length then
          .seq (.op (.const rTmp (1 + (L[s]'hL).val))) <|
          .seq (.op (.bin .add rAddr rPtr rTmp)) <|
          .op (.load (wReg ⟨s, hs⟩) rAddr)
        else
          .op (.copy (wReg ⟨s, hs⟩) rN)
      .seq (loadSubsetVarsCode rPtr rN rAddr rTmp wReg A s) stepS
    else
      loadSubsetVarsCode rPtr rN rAddr rTmp wReg A s

/-- Unrolled Pass-1 accumulation over a list of subsets `As` for fixed predicate `p : Fin F.length`.
-/
def bruteSubListCode {F : ConstraintFamily} (k : ℕ) (p : Fin F.length) :
    List (Finset (Fin (F[p].arity))) → Code .standard (18 + k + max (familyMaxArity F) k)
  | [] => .op (.copy 15 15)
  | A :: As =>
    let W := max (familyMaxArity F) k
    let R := 18 + k + W
    let rN : Fin R := ⟨0, by omega⟩
    let rPtr : Fin R := ⟨3, by omega⟩
    let rB : Fin R := ⟨4, by omega⟩
    let rBasePos : Fin R := ⟨5, by omega⟩
    let rBaseNeg : Fin R := ⟨6, by omega⟩
    let rCode : Fin R := ⟨11, by omega⟩
    let rVal : Fin R := ⟨12, by omega⟩
    let rAddr : Fin R := ⟨13, by omega⟩
    let rCur : Fin R := ⟨14, by omega⟩
    let rTmp : Fin R := ⟨15, by omega⟩
    let wReg (i : Fin W) : Fin R := ⟨18 + k + i.val, by omega⟩
    let kReg (i : Fin k) : Fin R := ⟨18 + k + i.val, by omega⟩
    let vp := brutePosCoeff F p A
    let vn := bruteNegCoeff F p A
    let doUpdate : Code .standard R :=
      .seq (padHornerCode rCode rB kReg) <|
      .seq (.op (.const rVal vp)) <|
      .seq (.op (.bin .add rAddr rBasePos rCode)) <|
      .seq (.op (.load rCur rAddr)) <|
      .seq (.op (.bin .add rCur rCur rVal)) <|
      .seq (.op (.store rAddr rCur)) <|
      .seq (.op (.const rVal vn)) <|
      .seq (.op (.bin .add rAddr rBaseNeg rCode)) <|
      .seq (.op (.load rCur rAddr)) <|
      .seq (.op (.bin .add rCur rCur rVal)) <|
      .op (.store rAddr rCur)
    let guardedUpdate : Code .standard R :=
      if hkW : k < W then
        .branch (.eq (wReg ⟨k, hkW⟩) rN) doUpdate (.op (.copy rTmp rTmp))
      else
        doUpdate
    .seq (bruteSubListCode k p As) <|
    .seq (loadSubsetVarsCode rPtr rN rAddr rTmp wReg A W) <|
    .seq (canonizeRegsCode wReg rN rTmp) <|
    guardedUpdate

/-- Compile-time dispatch over `pIdx < pLim ≤ F.length` running `bruteSubListCode` on `F[pIdx]`. -/
def brutePredDispatchCode (F : ConstraintFamily) (k : ℕ) :
    (pLim : ℕ) → pLim ≤ F.length → Code .standard (18 + k + max (familyMaxArity F) k)
  | 0, _ => .op (.copy ⟨15, by omega⟩ ⟨15, by omega⟩)
  | pIdx + 1, hp =>
    let R := 18 + k + max (familyMaxArity F) k
    let rP : Fin R := ⟨7, by omega⟩
    let rTmp : Fin R := ⟨15, by omega⟩
    let pFin : Fin F.length := ⟨pIdx, hp⟩
    .seq (.op (.const rTmp pIdx)) <|
    .branch (.eq rP rTmp)
      (bruteSubListCode k pFin (allSubsetsList (F[pFin]).arity))
      (brutePredDispatchCode F k pIdx (Nat.le_of_succ_le hp))

/-- Load `wReg 0 .. wReg (k - 1)` from `uReg 0 .. uReg (k - 1)` masked by `mask : ℕ` (with `rN` for
0-bits). -/
def loadMaskedURegsCode {R k : ℕ} (rN rTmp : Fin R) (uReg wReg : Fin k → Fin R) (mask : ℕ) :
    ℕ → Code .standard R
  | 0 => .op (.copy rTmp rTmp)
  | s + 1 =>
    if hs : s < k then
      let stepS : Code .standard R :=
        if (mask / 2 ^ s) % 2 = 1 then
          .op (.copy (wReg ⟨s, hs⟩) (uReg ⟨s, hs⟩))
        else
          .op (.copy (wReg ⟨s, hs⟩) rN)
      .seq (loadMaskedURegsCode rN rTmp uReg wReg mask s) stepS
    else
      loadMaskedURegsCode rN rTmp uReg wReg mask s

/-- Unrolled Pass-2 subset sum over `masks : List ℕ` (`0 .. 2^k - 1`) accumulating `posArr` into
`rPosSum = 7` and `negArr` into `rNegSum = 8`. -/
def bruteMaskSumCode (F : ConstraintFamily) (k : ℕ) :
    List ℕ → Code .standard (18 + k + max (familyMaxArity F) k)
  | [] => .op (.copy ⟨15, by omega⟩ ⟨15, by omega⟩)
  | msk :: mks =>
    let W := max (familyMaxArity F) k
    let R := 18 + k + W
    let rN : Fin R := ⟨0, by omega⟩
    let rB : Fin R := ⟨4, by omega⟩
    let rBasePos : Fin R := ⟨5, by omega⟩
    let rBaseNeg : Fin R := ⟨6, by omega⟩
    let rPosSum : Fin R := ⟨7, by omega⟩
    let rNegSum : Fin R := ⟨8, by omega⟩
    let rCode : Fin R := ⟨11, by omega⟩
    let rVal : Fin R := ⟨12, by omega⟩
    let rAddr : Fin R := ⟨13, by omega⟩
    let rTmp : Fin R := ⟨15, by omega⟩
    let uReg (i : Fin k) : Fin R := ⟨18 + i.val, by omega⟩
    let kReg (i : Fin k) : Fin R := ⟨18 + k + i.val, by omega⟩
    .seq (bruteMaskSumCode F k mks) <|
    .seq (loadMaskedURegsCode rN rTmp uReg kReg msk k) <|
    .seq (canonizeRegsCode kReg rN rTmp) <|
    .seq (padHornerCode rCode rB kReg) <|
    .seq (.op (.bin .add rAddr rBasePos rCode)) <|
    .seq (.op (.load rVal rAddr)) <|
    .seq (.op (.bin .add rPosSum rPosSum rVal)) <|
    .seq (.op (.bin .add rAddr rBaseNeg rCode)) <|
    .seq (.op (.load rVal rAddr)) <|
    .op (.bin .add rNegSum rNegSum rVal)

private lemma canonPadTuple_card_le_iff {n k W : ℕ} {U : Finset (Fin n)} (hkW : k < W) :
    canonPadTuple W U ⟨k, hkW⟩ = n ↔ U.card ≤ k := by
  rw [canonPadTuple_eq]; dsimp only
  let S := U.sort (· ≤ ·)
  have hlen : ((U.sort (· ≤ ·)).map Fin.val).length = U.card := by simp [Finset.length_sort]
  rw [List.getD_eq_getElem?_getD]
  by_cases hle : U.card ≤ k
  · rw [List.getElem?_eq_none (by omega), Option.getD_none]
    exact ⟨fun _ ↦ hle, fun _ ↦ rfl⟩
  · have hlt : k < ((U.sort (· ≤ ·)).map Fin.val).length := by omega
    rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_map]
    exact ⟨fun hEq ↦ absurd hEq
      (Nat.ne_of_lt (S[k]'(by simpa [S, Finset.length_sort] using hlt)).isLt),
      fun h ↦ absurd h hle⟩

private lemma exec_loadSubsetVarsCode {k W r w n : ℕ} (hrW : r ≤ W)
    (A : Finset (Fin r)) (vars : Fin r → Fin n) (x : Data (18 + k + W))
    (hr_n : x.regs ⟨0, by omega⟩ = n)
    (hmem : ∀ j : Fin r, x.mem (x.regs ⟨3, by omega⟩ + 1 + j.val) = (vars j).val)
    (hfit : Fits w (x.regs ⟨3, by omega⟩ + 1 + r)) :
    let R := 18 + k + W
    let wReg (i : Fin W) : Fin R := ⟨18 + k + i.val, by omega⟩
    ∃ y : Data R,
      ExecWithin w
        (loadSubsetVarsCode ⟨3, by omega⟩ ⟨0, by omega⟩ ⟨13, by omega⟩ ⟨15, by omega⟩ wReg A W)
        x y (3 * W + 1) ∧
      y.mem = x.mem ∧
      (∀ a : Fin W, y.regs (wReg a) ≤ n) ∧
      (∀ u : Fin n, u ∈ A.image vars ↔ ∃ a : Fin W, y.regs (wReg a) = u.val) ∧
      ∀ reg : Fin R, reg.val < 18 + k → reg.val ≠ 13 → reg.val ≠ 15 → y.regs reg = x.regs reg := by
  intro R wReg
  let rN : Fin R := ⟨0, by omega⟩
  let rPtr : Fin R := ⟨3, by omega⟩
  let rAddr : Fin R := ⟨13, by omega⟩
  let rTmp : Fin R := ⟨15, by omega⟩
  let L := A.sort (· ≤ ·)
  let valAt (s : ℕ) : ℕ :=
    if hL : s < L.length then (vars (L[s]'hL)).val else n
  have hrec : ∀ s ≤ W,
      ∃ y : Data R,
        ExecWithin w (loadSubsetVarsCode rPtr rN rAddr rTmp wReg A s) x y (3 * s + 1) ∧
        y.mem = x.mem ∧
        (∀ a : Fin W, a.val < s → y.regs (wReg a) = valAt a.val) ∧
        ∀ reg : Fin R, reg.val ≠ 13 → reg.val ≠ 15 →
          (reg.val < 18 + k ∨ 18 + k + s ≤ reg.val) → y.regs reg = x.regs reg := by
    intro s
    induction s with
    | zero =>
      intro _
      let y := x.set rTmp (x.regs rTmp)
      exact ⟨y, ExecWithin.copy, rfl, fun _ ha ↦ absurd ha (Nat.not_lt_zero _),
        fun reg _ h15 _ ↦ by
          have hne : reg ≠ rTmp := fun e ↦ h15 (congrArg Fin.val e)
          simp [y, Function.update_of_ne hne]⟩
    | succ s ih =>
      intro hs_le
      have hs : s < W := Nat.lt_of_succ_le hs_le
      simp only [loadSubsetVarsCode, hs, ↓reduceDIte]
      obtain ⟨z, ez, hz_mem, hz_w, hz_f⟩ := ih (Nat.le_of_lt hs)
      have hz_ptr : z.regs rPtr = x.regs rPtr :=
        hz_f rPtr (by simp [rPtr]) (by simp [rPtr]) (Or.inl (by dsimp [rPtr]; omega))
      have hz_n : z.regs rN = n :=
        (hz_f rN (by simp [rN]) (by simp [rN]) (Or.inl (by dsimp [rN]; omega))).trans hr_n
      by_cases hL : s < (A.sort (· ≤ ·)).length
      · simp only [hL, ↓reduceDIte]
        let j := L[s]'hL
        let z1 := z.set rTmp (1 + j.val)
        let z2 := z1.set rAddr (x.regs rPtr + (1 + j.val))
        let y := z2.set (wReg ⟨s, hs⟩) ((vars j).val)
        have c1 : ExecWithin (B := .standard) w (.op (.const rTmp (1 + j.val))) z z1 1 :=
          ExecWithin.const (hfit.of_le (by have := j.isLt; omega))
        have c2 : ExecWithin w (.op (.bin .add rAddr rPtr rTmp)) z1 z2 1 := by
          have hev : BinOp.add.eval (z1.regs rPtr) (z1.regs rTmp) = x.regs rPtr + (1 + j.val) := by
            simp [z1, upd_ne rPtr rTmp (by simp [rPtr, rTmp]), hz_ptr, BinOp.eval]
          have hf : Fits w (BinOp.add.eval (z1.regs rPtr) (z1.regs rTmp)) := by
            rw [hev]; exact hfit.of_le (by have := j.isLt; dsimp [rPtr]; omega)
          simpa only [z2, hev] using (ExecWithin.bin hf : ExecWithin w _ z1 _ 1)
        have c3 : ExecWithin (B := .standard) w (.op (.load (wReg ⟨s, hs⟩) rAddr)) z2 y 1 := by
          have hm : z2.mem (z2.regs rAddr) = (vars j).val := by
            simp only [z2, z1, Data.set_mem, Data.set_regs, Function.update_self, hz_mem]
            rw [show x.regs rPtr + (1 + j.val) = x.regs ⟨3, by omega⟩ + 1 + j.val from by
              dsimp [rPtr]; omega]
            exact hmem j
          rw [show y = z2.set (wReg ⟨s, hs⟩) (z2.mem (z2.regs rAddr)) by rw [hm]]
          exact ExecWithin.load
        refine ⟨y, (ez.seq (c1.seq (c2.seq c3))).mono (by omega), hz_mem, fun a ha ↦ ?_,
          fun reg h13 h15 hrg ↦ ?_⟩
        · by_cases has : a.val = s
          · have ha_eq : a = ⟨s, hs⟩ := Fin.ext has
            subst ha_eq
            simp only [y, Data.set_regs, Function.update_self]
            dsimp only [valAt]
            rw [dite_eq_left hL]
          · have hlt : a.val < s := by omega
            simp [y, z2, z1, upd_ne (wReg a) (wReg ⟨s, hs⟩) (by dsimp [wReg]; omega),
              upd_ne (wReg a) rAddr (by dsimp [wReg, rAddr]; omega),
              upd_ne (wReg a) rTmp (by dsimp [wReg, rTmp]; omega), hz_w a hlt]
        · have hne_ws : reg ≠ wReg ⟨s, hs⟩ := fun e ↦ by
            have hv := congrArg Fin.val e; dsimp [wReg] at hv; omega
          have hne_ad : reg ≠ rAddr := fun e ↦ h13 (congrArg Fin.val e)
          have hne_tm : reg ≠ rTmp := fun e ↦ h15 (congrArg Fin.val e)
          simp [y, z2, z1, Function.update_of_ne hne_ws, Function.update_of_ne hne_ad,
            Function.update_of_ne hne_tm,
            hz_f reg h13 h15 (hrg.imp id fun h ↦ by omega)]
      · simp only [hL, ↓reduceDIte]
        let y := z.set (wReg ⟨s, hs⟩) n
        have cy : ExecWithin (B := .standard) w (.op (.copy (wReg ⟨s, hs⟩) rN)) z y 1 := by
          rw [show y = z.set (wReg ⟨s, hs⟩) (z.regs rN) by rw [hz_n]]; exact ExecWithin.copy
        refine ⟨y, (ez.seq cy).mono (by omega), hz_mem, fun a ha ↦ ?_, fun reg h13 h15 hrg ↦ ?_⟩
        · by_cases has : a.val = s
          · have ha_eq : a = ⟨s, hs⟩ := Fin.ext has
            subst ha_eq
            simp only [y, Data.set_regs, Function.update_self]
            dsimp only [valAt]
            rw [dite_eq_right hL]
          · simp [y, upd_ne (wReg a) (wReg ⟨s, hs⟩) (by dsimp [wReg]; omega), hz_w a (by omega)]
        · have hne_ws : reg ≠ wReg ⟨s, hs⟩ := fun e ↦ by
            have hv := congrArg Fin.val e; dsimp [wReg] at hv; omega
          simp [y, Function.update_of_ne hne_ws,
            hz_f reg h13 h15 (hrg.imp id fun h ↦ by omega)]
  obtain ⟨y, ey, hy_mem, hy_w, hy_f⟩ := hrec W le_rfl
  have hL_le : L.length ≤ W := by
    have h1 : L.length = A.card := Finset.length_sort (· ≤ ·)
    have h2 : A.card ≤ r := by simpa using A.card_le_univ
    omega
  refine ⟨y, ey, hy_mem, fun a ↦ ?_, fun u ↦ ?_,
    fun reg hlt h13 h15 ↦ hy_f reg h13 h15 (Or.inl hlt)⟩
  · rw [hy_w a a.isLt]; dsimp only [valAt]
    split_ifs with hL
    · exact Nat.le_of_lt (vars (L[a.val]'hL)).isLt
    · exact le_rfl
  · constructor
    · intro hu
      obtain ⟨j, hjA, rfl⟩ := Finset.mem_image.mp hu
      have hjL : j ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hjA
      obtain ⟨idx, hidx, hEq⟩ := List.mem_iff_getElem.mp hjL
      have hidxW : idx < W := lt_of_lt_of_le hidx hL_le
      refine ⟨⟨idx, hidxW⟩, ?_⟩
      rw [hy_w ⟨idx, hidxW⟩ hidxW]
      simp [valAt, hidx, hEq]
    · rintro ⟨a, ha⟩
      rw [hy_w a a.isLt] at ha
      dsimp only [valAt] at ha
      by_cases hL : a.val < L.length
      · simp only [hL, ↓reduceDIte] at ha
        have hv_eq : vars (L[a.val]'hL) = u := Fin.ext ha
        rw [← hv_eq]
        exact Finset.mem_image_of_mem vars ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))
      · simp only [hL, ↓reduceDIte] at ha
        exact absurd ha (Nat.ne_of_lt u.isLt).symm

private lemma exec_bruteSubListCode {F : ConstraintFamily} {k w n : ℕ}
    (c : CSPConstraint F n) (As : List (Finset (Fin (F[c.predIdx]).arity)))
    (basePos baseNeg maxCell : ℕ)
    (hsep : basePos + (n + 1) ^ k ≤ baseNeg)
    (x : Data (18 + k + max (familyMaxArity F) k))
    (hptr_lt : x.regs ⟨3, by omega⟩ + 1 + (F[c.predIdx]).arity ≤ basePos)
    (hfit : Fits w (baseNeg + (n + 1) ^ k + maxCell + 2 ^ familyMaxArity F +
      max (familyMaxArity F) k + 10))
    (hr_n : x.regs ⟨0, by omega⟩ = n)
    (hr_b : x.regs ⟨4, by omega⟩ = n + 1)
    (hr_bp : x.regs ⟨5, by omega⟩ = basePos)
    (hr_bn : x.regs ⟨6, by omega⟩ = baseNeg)
    (hvars : ∀ j : Fin (F[c.predIdx]).arity,
      x.mem (x.regs ⟨3, by omega⟩ + 1 + j.val) = (c.vars j).val)
    (hpos_le : ∀ addr < (n + 1) ^ k,
      x.mem (basePos + addr) + As.length * 2 ^ familyMaxArity F ≤ maxCell)
    (hneg_le : ∀ addr < (n + 1) ^ k,
      x.mem (baseNeg + addr) + As.length * 2 ^ familyMaxArity F ≤ maxCell) :
    let W := max (familyMaxArity F) k
    let R := 18 + k + W
    let T_sub := 2 * (W * (5 * W + 1) + 1) + 6 * W + 2 * k + 20
    ∃ y : Data R,
      ExecWithin w (bruteSubListCode k c.predIdx As) x y (As.length * T_sub + 1) ∧
      (∀ addr < (n + 1) ^ k,
        y.mem (basePos + addr) = x.mem (basePos + addr) + brutePosSubList k c As addr) ∧
      (∀ addr < (n + 1) ^ k,
        y.mem (baseNeg + addr) = x.mem (baseNeg + addr) + bruteNegSubList k c As addr) ∧
      (∀ a, ¬(basePos ≤ a ∧ a < basePos + (n + 1) ^ k) →
        ¬(baseNeg ≤ a ∧ a < baseNeg + (n + 1) ^ k) → y.mem a = x.mem a) ∧
      ∀ reg : Fin R, reg.val < 18 + k → reg.val ∉ ({11, 12, 13, 14, 15} : Finset ℕ) →
        y.regs reg = x.regs reg := by
  extract_lets W R T_sub
  have hb_fits : ∀ v ≤ baseNeg + (n + 1) ^ k + maxCell + 2 ^ familyMaxArity F + W + 10,
      Fits w v := fun _ hv ↦ hfit.of_le hv
  have harW : (F[c.predIdx]).arity ≤ W :=
    (arity_get_le_familyMaxArity F c.predIdx).trans (le_max_left _ _)
  have h2pow_pos : 0 < 2 ^ familyMaxArity F := Nat.pow_pos (by decide)
  induction As with
  | nil =>
    let rTmp : Fin R := 15
    let y := x.set rTmp (x.regs rTmp)
    refine ⟨y, (ExecWithin.copy (B := .standard) : ExecWithin w _ x y 1).mono
        (Nat.le_add_left 1 ([].length * T_sub)),
      fun addr _ ↦ by simp [y, brutePosSubList],
      fun addr _ ↦ by simp [y, bruteNegSubList],
      fun _ _ _ ↦ rfl,
      fun reg _ hnot ↦ ?_⟩
    have hr15 : rTmp.val = 15 := Nat.mod_eq_of_lt (by dsimp only [R]; omega)
    have hne : reg ≠ rTmp := fun e ↦ hnot (by rw [e, hr15]; decide)
    simp [y, Function.update_of_ne hne]
  | cons A As ih =>
    simp only [List.length_cons] at hpos_le hneg_le ⊢
    obtain ⟨z1, ez1, hz1_pos, hz1_neg, hz1_out, hz1_f⟩ := ih
      (fun addr ha ↦ by
        have h1 := hpos_le addr ha; rw [Nat.add_mul, Nat.one_mul] at h1; omega)
      (fun addr ha ↦ by
        have h1 := hneg_le addr ha; rw [Nat.add_mul, Nat.one_mul] at h1; omega)
    let rN : Fin R := ⟨0, by dsimp only [R]; omega⟩
    let rPtr : Fin R := ⟨3, by dsimp only [R]; omega⟩
    let rB : Fin R := ⟨4, by dsimp only [R]; omega⟩
    let rBasePos : Fin R := ⟨5, by dsimp only [R]; omega⟩
    let rBaseNeg : Fin R := ⟨6, by dsimp only [R]; omega⟩
    let rCode : Fin R := ⟨11, by dsimp only [R]; omega⟩
    let rVal : Fin R := ⟨12, by dsimp only [R]; omega⟩
    let rAddr : Fin R := ⟨13, by dsimp only [R]; omega⟩
    let rCur : Fin R := ⟨14, by dsimp only [R]; omega⟩
    let rTmp : Fin R := ⟨15, by dsimp only [R]; omega⟩
    let wReg (i : Fin W) : Fin R := ⟨18 + k + i.val, by dsimp only [R]; omega⟩
    let kReg (i : Fin k) : Fin R := ⟨18 + k + i.val, by dsimp only [R, W]; omega⟩
    have hz1_n : z1.regs rN = n := (hz1_f rN (by dsimp [rN]; omega) (by simp [rN])).trans hr_n
    have hz1_ptr : z1.regs rPtr = x.regs ⟨3, by omega⟩ :=
      hz1_f rPtr (by dsimp [rPtr]; omega) (by simp [rPtr])
    have hz1_vars : ∀ j : Fin (F[c.predIdx]).arity,
        z1.mem (z1.regs rPtr + 1 + j.val) = (c.vars j).val := fun j ↦ by
      rw [hz1_ptr]
      have hlt_bp : x.regs ⟨3, by omega⟩ + 1 + j.val < basePos := by have := j.isLt; omega
      rw [hz1_out _ (by omega) (by omega)]
      exact hvars j
    obtain ⟨z2, ez2, hz2_mem, hz2_le, hz2_set, hz2_f⟩ :=
      exec_loadSubsetVarsCode (k := k) (W := W) (w := w) harW A c.vars z1 hz1_n hz1_vars
        (hb_fits _ (by change z1.regs rPtr + 1 + _ ≤ _; rw [hz1_ptr]; omega))
    have hz2_n : z2.regs rN = n :=
      (hz2_f rN (by dsimp [rN]; omega) (by simp [rN]) (by simp [rN])).trans hz1_n
    have hU_le_W : (A.image c.vars).card ≤ W :=
      Finset.card_image_le.trans
        (((Finset.card_le_univ A).trans_eq (Fintype.card_fin _)).trans harW)
    obtain ⟨z3, ez3, hz3_mem, hz3_w, hz3_f⟩ :=
      exec_canonizeRegsCode (w := w) wReg rN rTmp
        (fun a b h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp [wReg] at hv; omega))
        (fun a ↦ finR_ne (by dsimp [wReg, rN]; omega))
        (fun a ↦ finR_ne (by dsimp [wReg, rTmp]; omega))
        (finR_ne (by decide))
        (A.image c.vars) hU_le_W z2 hz2_n hz2_le hz2_set
    have hz3_mem_z1 : z3.mem = z1.mem := hz3_mem.trans hz2_mem
    have hz3_low : ∀ reg : Fin R, reg.val < 18 + k → reg.val ≠ 13 → reg.val ≠ 15 →
        z3.regs reg = z1.regs reg := fun reg hlt h13 h15 ↦
      (hz3_f reg (fun e ↦ h15 (congrArg Fin.val e))
        (fun a e ↦ by have hv := congrArg Fin.val e; dsimp [wReg] at hv; omega)).trans
        (hz2_f reg hlt h13 h15)
    have hz3_n : z3.regs rN = n :=
      (hz3_low rN (by dsimp [rN]; omega) (by simp [rN]) (by simp [rN])).trans hz1_n
    have hz3_b : z3.regs rB = n + 1 :=
      (hz3_low rB (by dsimp [rB]; omega) (by simp [rB]) (by simp [rB])).trans
        ((hz1_f rB (by dsimp [rB]; omega) (by simp [rB])).trans hr_b)
    have hz3_bp : z3.regs rBasePos = basePos :=
      (hz3_low rBasePos (by dsimp [rBasePos]; omega) (by simp [rBasePos])
        (by simp [rBasePos])).trans
        ((hz1_f rBasePos (by dsimp [rBasePos]; omega) (by simp [rBasePos])).trans hr_bp)
    have hz3_bn : z3.regs rBaseNeg = baseNeg :=
      (hz3_low rBaseNeg (by dsimp [rBaseNeg]; omega) (by simp [rBaseNeg])
        (by simp [rBaseNeg])).trans
        ((hz1_f rBaseNeg (by dsimp [rBaseNeg]; omega) (by simp [rBaseNeg])).trans hr_bn)
    let vp := brutePosCoeff F c.predIdx A
    let vn := bruteNegCoeff F c.predIdx A
    let doUpdate : Code .standard R :=
      .seq (padHornerCode rCode rB kReg) <|
      .seq (.op (.const rVal vp)) <|
      .seq (.op (.bin .add rAddr rBasePos rCode)) <|
      .seq (.op (.load rCur rAddr)) <|
      .seq (.op (.bin .add rCur rCur rVal)) <|
      .seq (.op (.store rAddr rCur)) <|
      .seq (.op (.const rVal vn)) <|
      .seq (.op (.bin .add rAddr rBaseNeg rCode)) <|
      .seq (.op (.load rCur rAddr)) <|
      .seq (.op (.bin .add rCur rCur rVal)) <|
      .op (.store rAddr rCur)
    let guardedUpdate : Code .standard R :=
      if hkW : k < W then
        .branch (.eq (wReg ⟨k, hkW⟩) rN) doUpdate (.op (.copy rTmp rTmp))
      else
        doUpdate
    by_cases hcard : (A.image c.vars).card ≤ k
    · have hkW_le : k ≤ W := le_max_right _ _
      have hz3_kReg : ∀ i : Fin k, z3.regs (kReg i) = canonPadTuple k (A.image c.vars) i :=
        fun i ↦ hz3_w ⟨i.val, lt_of_lt_of_le i.isLt hkW_le⟩
      have hpow_le : (n + 1) ^ k ≤ baseNeg + (n + 1) ^ k := Nat.le_add_left _ _
      obtain ⟨u0, eu0, hu0_mem, hu0_code, hu0_f⟩ :=
        exec_padHornerCode (w := w) rCode rB (finR_ne (by decide)) kReg
          (fun i ↦ finR_ne (by dsimp [rCode, kReg]; omega)) z3
          (by rw [hz3_b]; omega)
          (fun i ↦ by
            rw [hz3_kReg i, hz3_b]
            exact Nat.lt_succ_of_le (And.left (isCanonPadTuple_canonPadTuple hcard) i))
          (hb_fits _ (by rw [hz3_b]; omega))
      let code := canonSubsetAddr k (A.image c.vars)
      have hu0_code_eq : u0.regs rCode = code := by
        rw [hu0_code, hz3_b]
        exact congrArg (padBaseCode (n + 1)) (funext hz3_kReg)
      have hcode_lt : code < (n + 1) ^ k := canonSubsetAddr_lt_pow hcard
      have hvp_le := (brutePosNegCoeff_bounds_and_diff F c.predIdx A).1
      have hvn_le := (brutePosNegCoeff_bounds_and_diff F c.predIdx A).2.1
      have hpos_sub_le := (brutePosNegSubList_le k c As code).1
      have hneg_sub_le := (brutePosNegSubList_le k c As code).2
      have hcur_pos : z1.mem (basePos + code) = x.mem (basePos + code) +
          brutePosSubList k c As code := hz1_pos code hcode_lt
      have hcur_neg : z1.mem (baseNeg + code) = x.mem (baseNeg + code) +
          bruteNegSubList k c As code := hz1_neg code hcode_lt
      have hmax_pos : z1.mem (basePos + code) + vp ≤ maxCell := by
        have hp := hpos_le code hcode_lt
        rw [Nat.add_mul, Nat.one_mul] at hp; dsimp only [vp]; omega
      have hmax_neg : z1.mem (baseNeg + code) + vn ≤ maxCell := by
        have hn := hneg_le code hcode_lt
        rw [Nat.add_mul, Nat.one_mul] at hn; dsimp only [vn]; omega
      let u1 := u0.set rVal vp
      let u2 := u1.set rAddr (basePos + code)
      let u3 := u2.set rCur (z1.mem (basePos + code))
      let u4 := u3.set rCur (z1.mem (basePos + code) + vp)
      let u5 := u4.write (basePos + code) (z1.mem (basePos + code) + vp)
      let u6 := u5.set rVal vn
      let u7 := u6.set rAddr (baseNeg + code)
      let u8 := u7.set rCur (z1.mem (baseNeg + code))
      let u9 := u8.set rCur (z1.mem (baseNeg + code) + vn)
      let y := u9.write (baseNeg + code) (z1.mem (baseNeg + code) + vn)
      have hu0_bp : u0.regs rBasePos = basePos :=
        (hu0_f rBasePos (finR_ne (by decide))).trans hz3_bp
      have hu0_bn : u0.regs rBaseNeg = baseNeg :=
        (hu0_f rBaseNeg (finR_ne (by decide))).trans hz3_bn
      have c1 : ExecWithin (B := .standard) w (.op (.const rVal vp)) u0 u1 1 :=
        ExecWithin.const (hb_fits vp (by dsimp only [vp]; omega))
      have c2 : ExecWithin w (.op (.bin .add rAddr rBasePos rCode)) u1 u2 1 := by
        have hev : BinOp.add.eval (u1.regs rBasePos) (u1.regs rCode) = basePos + code := by
          simp [u1, upd_ne rBasePos rVal (by simp [rBasePos, rVal]),
            upd_ne rCode rVal (by simp [rCode, rVal]), hu0_bp, hu0_code_eq, BinOp.eval]
        have hf : Fits w (BinOp.add.eval (u1.regs rBasePos) (u1.regs rCode)) := by
          rw [hev]; exact hb_fits _ (by omega)
        simpa only [u2, hev] using (ExecWithin.bin hf : ExecWithin w _ u1 _ 1)
      have c3 : ExecWithin (B := .standard) w (.op (.load rCur rAddr)) u2 u3 1 := by
        have hm : u2.mem (u2.regs rAddr) = z1.mem (basePos + code) := by
          simp [u2, u1, hu0_mem, hz3_mem_z1]
        rw [show u3 = u2.set rCur (u2.mem (u2.regs rAddr)) by rw [hm]]; exact ExecWithin.load
      have c4 : ExecWithin w (.op (.bin .add rCur rCur rVal)) u3 u4 1 := by
        have hev : BinOp.add.eval (u3.regs rCur) (u3.regs rVal) =
            z1.mem (basePos + code) + vp := by
          simp [u3, u2, u1, upd_ne rVal rCur (by simp [rVal, rCur]),
            upd_ne rVal rAddr (by simp [rVal, rAddr]), BinOp.eval]
        have hf : Fits w (BinOp.add.eval (u3.regs rCur) (u3.regs rVal)) := by
          rw [hev]; exact hb_fits _ (by omega)
        simpa only [u4, hev] using (ExecWithin.bin hf : ExecWithin w _ u3 _ 1)
      have c5 : ExecWithin (B := .standard) w (.op (.store rAddr rCur)) u4 u5 1 := by
        have ha : u4.regs rAddr = basePos + code := by
          simp [u4, u3, u2, upd_ne rAddr rCur (by simp [rAddr, rCur])]
        have hv : u4.regs rCur = z1.mem (basePos + code) + vp := by simp [u4]
        rw [show u5 = u4.write (u4.regs rAddr) (u4.regs rCur) by rw [ha, hv]]
        exact ExecWithin.store
      have c6 : ExecWithin (B := .standard) w (.op (.const rVal vn)) u5 u6 1 :=
        ExecWithin.const (hb_fits vn (by dsimp only [vn]; omega))
      have c7 : ExecWithin w (.op (.bin .add rAddr rBaseNeg rCode)) u6 u7 1 := by
        have hev : BinOp.add.eval (u6.regs rBaseNeg) (u6.regs rCode) = baseNeg + code := by
          simp [u6, u5, u4, u3, u2, u1,
            upd_ne rBaseNeg rVal (by simp [rBaseNeg, rVal]),
            upd_ne rBaseNeg rCur (by simp [rBaseNeg, rCur]),
            upd_ne rBaseNeg rAddr (by simp [rBaseNeg, rAddr]),
            upd_ne rCode rVal (by simp [rCode, rVal]),
            upd_ne rCode rCur (by simp [rCode, rCur]),
            upd_ne rCode rAddr (by simp [rCode, rAddr]),
            hu0_bn, hu0_code_eq, BinOp.eval]
        have hf : Fits w (BinOp.add.eval (u6.regs rBaseNeg) (u6.regs rCode)) := by
          rw [hev]; exact hb_fits _ (by omega)
        simpa only [u7, hev] using (ExecWithin.bin hf : ExecWithin w _ u6 _ 1)
      have c8 : ExecWithin (B := .standard) w (.op (.load rCur rAddr)) u7 u8 1 := by
        have hne_pn : baseNeg + code ≠ basePos + code := by omega
        have hm : u7.mem (u7.regs rAddr) = z1.mem (baseNeg + code) := by
          simp [u7, u6, u5, u4, u3, u2, u1, Data.write_mem, Function.update_of_ne hne_pn,
            hu0_mem, hz3_mem_z1]
        rw [show u8 = u7.set rCur (u7.mem (u7.regs rAddr)) by rw [hm]]; exact ExecWithin.load
      have c9 : ExecWithin w (.op (.bin .add rCur rCur rVal)) u8 u9 1 := by
        have hev : BinOp.add.eval (u8.regs rCur) (u8.regs rVal) =
            z1.mem (baseNeg + code) + vn := by
          simp [u8, u7, u6, upd_ne rVal rCur (by simp [rVal, rCur]),
            upd_ne rVal rAddr (by simp [rVal, rAddr]), BinOp.eval]
        have hf : Fits w (BinOp.add.eval (u8.regs rCur) (u8.regs rVal)) := by
          rw [hev]; exact hb_fits _ (by omega)
        simpa only [u9, hev] using (ExecWithin.bin hf : ExecWithin w _ u8 _ 1)
      have c10 : ExecWithin (B := .standard) w (.op (.store rAddr rCur)) u9 y 1 := by
        have ha : u9.regs rAddr = baseNeg + code := by
          simp [u9, u8, u7, upd_ne rAddr rCur (by simp [rAddr, rCur])]
        have hv : u9.regs rCur = z1.mem (baseNeg + code) + vn := by simp [u9]
        rw [show y = u9.write (u9.regs rAddr) (u9.regs rCur) by rw [ha, hv]]
        exact ExecWithin.store
      have eDo : ExecWithin w doUpdate z3 y (2 * k + 11) :=
        eu0.seq (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6.seq (c7.seq (c8.seq (c9.seq c10)))))))))
      have eGuard : ExecWithin w guardedUpdate z3 y (2 * k + 13) := by
        dsimp only [guardedUpdate]
        by_cases hkW : k < W
        · simp only [hkW, ↓reduceDIte]
          have hc : Cond.Holds (.eq (wReg ⟨k, hkW⟩) rN) z3 := by
            simp [Cond.holds_eq, hz3_w ⟨k, hkW⟩, hz3_n,
              (canonPadTuple_card_le_iff hkW).mpr hcard]
          exact (alg_branch_pos hc eDo).mono (by omega)
        · simp only [hkW, ↓reduceDIte]
          exact eDo.mono (by omega)
      change ∃ y_out : Data R,
        ExecWithin w
          (.seq (bruteSubListCode k c.predIdx As) <|
           .seq (loadSubsetVarsCode rPtr rN rAddr rTmp wReg A W) <|
           .seq (canonizeRegsCode wReg rN rTmp) guardedUpdate) x y_out _ ∧ _
      refine ⟨y, (ez1.seq (ez2.seq (ez3.seq eGuard))).mono
          (by dsimp only [T_sub] at *; rw [Nat.add_mul, Nat.one_mul]; omega),
        fun addr haddr ↦ ?_, fun addr haddr ↦ ?_, fun a hnp hnn ↦ ?_, fun reg hlt hnot ↦ ?_⟩
      · have hne_n : basePos + addr ≠ baseNeg + code := by omega
        dsimp only [brutePosSubList] at hcur_pos ⊢
        simp only [y, u9, u8, u7, u6, u5, u4, u3, u2, u1, Data.write_mem, Data.set_mem,
          Function.update_of_ne hne_n, hu0_mem, hz3_mem_z1, List.map_cons,
          List.sum_cons, hcard, true_and]
        by_cases hEq : code = addr
        · subst hEq
          rw [Function.update_self, ite_eq_left rfl, hcur_pos]
          dsimp only [vp]; omega
        · have hne_p : basePos + addr ≠ basePos + code := by omega
          have hne_c : ¬(canonSubsetAddr k (A.image c.vars) = addr) := hEq
          rw [Function.update_of_ne hne_p, ite_eq_right hne_c, Nat.zero_add]
          exact hz1_pos addr haddr
      · dsimp only [bruteNegSubList] at hcur_neg ⊢
        simp only [y, u9, u8, u7, u6, u5, u4, u3, u2, u1, Data.write_mem, Data.set_mem,
          hu0_mem, hz3_mem_z1, List.map_cons, List.sum_cons, hcard, true_and]
        by_cases hEq : code = addr
        · subst hEq
          rw [Function.update_self, ite_eq_left rfl, hcur_neg]
          dsimp only [vn]; omega
        · have hne_n : baseNeg + addr ≠ baseNeg + code := by omega
          have hne_p : baseNeg + addr ≠ basePos + code := by omega
          have hne_c : ¬(canonSubsetAddr k (A.image c.vars) = addr) := hEq
          rw [Function.update_of_ne hne_n, Function.update_of_ne hne_p, ite_eq_right hne_c,
            Nat.zero_add]
          exact hz1_neg addr haddr
      · have hne_n : a ≠ baseNeg + code := fun e ↦ hnn ⟨by omega, by omega⟩
        have hne_p : a ≠ basePos + code := fun e ↦ hnp ⟨by omega, by omega⟩
        simp [y, u9, u8, u7, u6, u5, u4, u3, u2, u1, Data.write_mem,
          Function.update_of_ne hne_n, Function.update_of_ne hne_p, hu0_mem, hz3_mem_z1,
          hz1_out a hnp hnn]
      · have hne11 : reg ≠ rCode := fun e ↦ hnot (by rw [e]; simp [rCode])
        have hne12 : reg ≠ rVal := fun e ↦ hnot (by rw [e]; simp [rVal])
        have hne13 : reg ≠ rAddr := fun e ↦ hnot (by rw [e]; simp [rAddr])
        have hne14 : reg ≠ rCur := fun e ↦ hnot (by rw [e]; simp [rCur])
        simp only [y, u9, u8, u7, u6, u5, u4, u3, u2, u1, Data.write_regs, Data.set_regs,
          Function.update_of_ne hne12, Function.update_of_ne hne13, Function.update_of_ne hne14]
        rw [hu0_f reg hne11,
          hz3_low reg hlt (fun e ↦ hnot (by rw [e]; decide)) (fun e ↦ hnot (by rw [e]; decide)),
          hz1_f reg hlt hnot]
    · have hkW : k < W := lt_of_lt_of_le (Nat.lt_of_not_le hcard) hU_le_W
      have hne_n_val : z3.regs (wReg ⟨k, hkW⟩) ≠ z3.regs rN := by
        rw [hz3_w ⟨k, hkW⟩, hz3_n]
        exact mt (canonPadTuple_card_le_iff hkW).mp hcard
      let y := z3.set rTmp (z3.regs rTmp)
      have eGuard : ExecWithin w guardedUpdate z3 y 3 := by
        dsimp only [guardedUpdate]
        simp only [hkW, ↓reduceDIte]
        have hc : ¬Cond.Holds (.eq (wReg ⟨k, hkW⟩) rN) z3 := hne_n_val
        exact (alg_branch_neg hc (ExecWithin.copy : ExecWithin w _ z3 y 1)).mono (by decide)
      change ∃ y_out : Data R,
        ExecWithin w
          (.seq (bruteSubListCode k c.predIdx As) <|
           .seq (loadSubsetVarsCode rPtr rN rAddr rTmp wReg A W) <|
           .seq (canonizeRegsCode wReg rN rTmp) guardedUpdate) x y_out _ ∧ _
      refine ⟨y, (ez1.seq (ez2.seq (ez3.seq eGuard))).mono
          (by dsimp only [T_sub] at *; rw [Nat.add_mul, Nat.one_mul]; omega),
        fun addr haddr ↦ by
          dsimp only [brutePosSubList]
          simp [y, hz3_mem_z1, hcard, hz1_pos addr haddr, brutePosSubList],
        fun addr haddr ↦ by
          dsimp only [bruteNegSubList]
          simp [y, hz3_mem_z1, hcard, hz1_neg addr haddr, bruteNegSubList],
        fun a hnp hnn ↦ by simp [y, hz3_mem_z1, hz1_out a hnp hnn],
        fun reg hlt hnot ↦ ?_⟩
      have hne15 : reg ≠ rTmp := fun e ↦ hnot (by rw [e]; simp [rTmp])
      simp only [y, Data.set_regs, Function.update_of_ne hne15]
      rw [hz3_low reg hlt (fun e ↦ hnot (by rw [e]; decide))
        (fun e ↦ hnot (by rw [e]; decide)),
        hz1_f reg hlt hnot]

/-- Execution certificate for `brutePredDispatchCode` in Pass 1. -/
theorem exec_brutePredDispatchCode {F : ConstraintFamily} {k w n : ℕ}
    (c : CSPConstraint F n) (basePos baseNeg maxCell : ℕ)
    (hsep : basePos + (n + 1) ^ k ≤ baseNeg)
    (pLim : ℕ) (hpLim : pLim ≤ F.length) (hc_lt : c.predIdx.val < pLim)
    (x : Data (18 + k + max (familyMaxArity F) k))
    (hptr_lt : x.regs ⟨3, by omega⟩ + 1 + (F[c.predIdx]).arity ≤ basePos)
    (hfit : Fits w (baseNeg + (n + 1) ^ k + maxCell + 2 ^ familyMaxArity F +
      max (familyMaxArity F) k + F.length + 10))
    (hr_n : x.regs ⟨0, by omega⟩ = n)
    (hr_b : x.regs ⟨4, by omega⟩ = n + 1)
    (hr_bp : x.regs ⟨5, by omega⟩ = basePos)
    (hr_bn : x.regs ⟨6, by omega⟩ = baseNeg)
    (hr_p : x.regs ⟨7, by omega⟩ = c.predIdx.val)
    (hvars : ∀ j : Fin (F[c.predIdx]).arity,
      x.mem (x.regs ⟨3, by omega⟩ + 1 + j.val) = (c.vars j).val)
    (hpos_le : ∀ addr < (n + 1) ^ k,
      x.mem (basePos + addr) + 4 ^ familyMaxArity F ≤ maxCell)
    (hneg_le : ∀ addr < (n + 1) ^ k,
      x.mem (baseNeg + addr) + 4 ^ familyMaxArity F ≤ maxCell) :
    let W := max (familyMaxArity F) k
    let R := 18 + k + W
    let T_sub := 2 * (W * (5 * W + 1) + 1) + 6 * W + 2 * k + 20
    let T_disp := 2 ^ familyMaxArity F * T_sub + 4 * pLim + 5
    ∃ y : Data R,
      ExecWithin w (brutePredDispatchCode F k pLim hpLim) x y T_disp ∧
      (∀ addr < (n + 1) ^ k,
        y.mem (basePos + addr) = x.mem (basePos + addr) +
          brutePosSubList k c (allSubsetsList (F[c.predIdx]).arity) addr) ∧
      (∀ addr < (n + 1) ^ k,
        y.mem (baseNeg + addr) = x.mem (baseNeg + addr) +
          bruteNegSubList k c (allSubsetsList (F[c.predIdx]).arity) addr) ∧
      (∀ a, ¬(basePos ≤ a ∧ a < basePos + (n + 1) ^ k) →
        ¬(baseNeg ≤ a ∧ a < baseNeg + (n + 1) ^ k) → y.mem a = x.mem a) ∧
      ∀ reg : Fin R, reg.val < 18 + k → reg.val ∉ ({11, 12, 13, 14, 15} : Finset ℕ) →
        y.regs reg = x.regs reg := by
  extract_lets W R T_sub
  induction pLim generalizing x with
  | zero => exact absurd hc_lt (Nat.not_lt_zero _)
  | succ pIdx ih =>
    let rP : Fin R := ⟨7, by dsimp only [R]; omega⟩
    let rTmp : Fin R := ⟨15, by dsimp only [R]; omega⟩
    let pFin : Fin F.length := ⟨pIdx, hpLim⟩
    let x1 := x.set rTmp pIdx
    have ex1 : ExecWithin (B := .standard) w (.op (.const rTmp pIdx)) x x1 1 :=
      ExecWithin.const (hfit.of_le ((Nat.le_of_lt hpLim).trans
        ((Nat.le_add_left F.length _).trans (Nat.le_add_right _ 10))))
    have hx1_low : ∀ reg : Fin R, reg.val ≠ 15 → x1.regs reg = x.regs reg := fun reg h15 ↦ by
      have hne : reg ≠ rTmp := fun e ↦ h15 (congrArg Fin.val e)
      simp [x1, Function.update_of_ne hne]
    by_cases hEq : c.predIdx.val = pIdx
    · have hp_eq : pFin = c.predIdx := Fin.ext hEq.symm
      have hc_br : Cond.Holds (.eq rP rTmp) x1 := by
        simp [Cond.holds_eq, x1, upd_ne rP rTmp (by simp [rP, rTmp]), rP, hr_p, hEq]
      have hlen_le : (allSubsetsList (F[c.predIdx]).arity).length ≤ 2 ^ familyMaxArity F := by
        simp only [allSubsetsList, List.length_map, List.length_range]
        exact Nat.pow_le_pow_right (by decide) (arity_get_le_familyMaxArity F c.predIdx)
      have hmul_4 : (allSubsetsList (F[c.predIdx]).arity).length * 2 ^ familyMaxArity F ≤
          4 ^ familyMaxArity F := by
        have h4 : 2 ^ familyMaxArity F * 2 ^ familyMaxArity F = 4 ^ familyMaxArity F := by
          rw [← Nat.mul_pow]
        rw [← h4]; exact Nat.mul_le_mul_right _ hlen_le
      obtain ⟨y, ey, hy_pos, hy_neg, hy_out, hy_f⟩ :=
        exec_bruteSubListCode c (allSubsetsList (F[c.predIdx]).arity) basePos baseNeg maxCell
          hsep x1
          (by rw [hx1_low ⟨3, by omega⟩ (by simp)]; exact hptr_lt)
          (hfit.of_le (by omega))
          ((hx1_low ⟨0, by omega⟩ (by simp)).trans hr_n)
          ((hx1_low ⟨4, by omega⟩ (by simp)).trans hr_b)
          ((hx1_low ⟨5, by omega⟩ (by simp)).trans hr_bp)
          ((hx1_low ⟨6, by omega⟩ (by simp)).trans hr_bn)
          (fun j ↦ by rw [hx1_low ⟨3, by omega⟩ (by simp)]; exact hvars j)
          (fun addr ha ↦ by have := hpos_le addr ha; simp only [x1, Data.set_mem]; omega)
          (fun addr ha ↦ by have := hneg_le addr ha; simp only [x1, Data.set_mem]; omega)
      have hsub_eq : ∀ q : Fin F.length, c.predIdx = q →
          ExecWithin w (bruteSubListCode k q (allSubsetsList (F[q]).arity)) x1 y
            ((allSubsetsList (F[q]).arity).length * T_sub + 1) ∧
          (allSubsetsList (F[q]).arity).length ≤ 2 ^ familyMaxArity F := by
        rintro q rfl; exact ⟨ey, hlen_le⟩
      obtain ⟨ey', hlen_p⟩ := hsub_eq pFin (Fin.ext hEq)
      have eBr := alg_branch_pos
        (c2 := brutePredDispatchCode F k pIdx (Nat.le_of_succ_le hpLim)) hc_br ey'
      have hstep_le : 1 + ((allSubsetsList (F[pFin]).arity).length * T_sub + 1 + 2) ≤
          2 ^ familyMaxArity F * T_sub + 4 * (pIdx + 1) + 5 := by
        have := Nat.mul_le_mul_right T_sub hlen_p
        omega
      refine ⟨y, (ex1.seq eBr).mono hstep_le, hy_pos, hy_neg, hy_out,
        fun reg hlt hnot ↦ (hy_f reg hlt hnot).trans
          (hx1_low reg (fun e ↦ hnot (by rw [e]; simp)))⟩
    · have hlt_p : c.predIdx.val < pIdx := by omega
      have hc_nbr : ¬Cond.Holds (.eq rP rTmp) x1 := by
        simp [Cond.holds_eq, x1, upd_ne rP rTmp (by simp [rP, rTmp]), rP, hr_p, hEq]
      obtain ⟨y, ey, hy_pos, hy_neg, hy_out, hy_f⟩ :=
        ih (Nat.le_of_succ_le hpLim) hlt_p x1
          (by rw [hx1_low ⟨3, by omega⟩ (by simp)]; exact hptr_lt)
          ((hx1_low ⟨0, by omega⟩ (by simp)).trans hr_n)
          ((hx1_low ⟨4, by omega⟩ (by simp)).trans hr_b)
          ((hx1_low ⟨5, by omega⟩ (by simp)).trans hr_bp)
          ((hx1_low ⟨6, by omega⟩ (by simp)).trans hr_bn)
          ((hx1_low ⟨7, by omega⟩ (by simp)).trans hr_p)
          (fun j ↦ by rw [hx1_low ⟨3, by omega⟩ (by simp)]; exact hvars j)
          hpos_le hneg_le
      have eBr := alg_branch_neg
        (c1 := bruteSubListCode k pFin (allSubsetsList (F[pFin]).arity)) hc_nbr ey
      refine ⟨y, (ex1.seq eBr).mono (by omega), hy_pos, hy_neg, hy_out,
        fun reg hlt hnot ↦ (hy_f reg hlt hnot).trans
          (hx1_low reg (fun e ↦ hnot (by rw [e]; simp)))⟩

private lemma exec_loadMaskedURegsCode {k W w n : ℕ} (hkW : k ≤ W)
    (uFin : Fin k → Fin n) (mask : ℕ) (x : Data (18 + k + W))
    (hr_n : x.regs ⟨0, by omega⟩ = n)
    (hu : ∀ i : Fin k, x.regs ⟨18 + i.val, by omega⟩ = (uFin i).val) :
    let R := 18 + k + W
    let uReg (i : Fin k) : Fin R := ⟨18 + i.val, by omega⟩
    let kReg (i : Fin k) : Fin R := ⟨18 + k + i.val, by omega⟩
    let maskSet : Finset (Fin n) :=
      (Finset.univ.filter fun i : Fin k ↦ (mask / 2 ^ i.val) % 2 = 1).image uFin
    ∃ y : Data R,
      ExecWithin w (loadMaskedURegsCode ⟨0, by omega⟩ ⟨15, by omega⟩ uReg kReg mask k)
        x y (2 * k + 1) ∧
      y.mem = x.mem ∧
      (∀ i : Fin k, y.regs (kReg i) ≤ n) ∧
      (∀ v : Fin n, v ∈ maskSet ↔ ∃ i : Fin k, y.regs (kReg i) = v.val) ∧
      ∀ reg : Fin R, reg.val < 18 + k → reg.val ≠ 15 → y.regs reg = x.regs reg := by
  intro R uReg kReg maskSet
  let rN : Fin R := ⟨0, by omega⟩
  let rTmp : Fin R := ⟨15, by omega⟩
  let valAt (i : Fin k) : ℕ := if (mask / 2 ^ i.val) % 2 = 1 then (uFin i).val else n
  have hrec : ∀ s ≤ k,
      ∃ y : Data R,
        ExecWithin w (loadMaskedURegsCode rN rTmp uReg kReg mask s) x y (2 * s + 1) ∧
        y.mem = x.mem ∧
        (∀ i : Fin k, i.val < s → y.regs (kReg i) = valAt i) ∧
        ∀ reg : Fin R, reg.val ≠ 15 →
          (reg.val < 18 + k ∨ 18 + k + s ≤ reg.val) → y.regs reg = x.regs reg := by
    intro s
    induction s with
    | zero =>
      intro _
      let y := x.set rTmp (x.regs rTmp)
      exact ⟨y, ExecWithin.copy, rfl, fun _ hi ↦ absurd hi (Nat.not_lt_zero _),
        fun reg h15 _ ↦ by
          have hne : reg ≠ rTmp := fun e ↦ h15 (congrArg Fin.val e)
          simp [y, Function.update_of_ne hne]⟩
    | succ s ih =>
      intro hs_le
      have hs : s < k := Nat.lt_of_succ_le hs_le
      simp only [loadMaskedURegsCode, hs, ↓reduceDIte]
      obtain ⟨z, ez, hz_mem, hz_k, hz_f⟩ := ih (Nat.le_of_lt hs)
      let sF : Fin k := ⟨s, hs⟩
      have hz_n : z.regs rN = n :=
        (hz_f rN (by simp [rN]) (Or.inl (by dsimp [rN]; omega))).trans hr_n
      have hz_u : z.regs (uReg sF) = (uFin sF).val :=
        (hz_f (uReg sF) (by dsimp [uReg]; omega) (Or.inl (by dsimp [uReg, sF]; omega))).trans
          (hu sF)
      by_cases hb : (mask / 2 ^ s) % 2 = 1
      · simp only [hb, ↓reduceIte]
        let y := z.set (kReg sF) ((uFin sF).val)
        have cy : ExecWithin (B := .standard) w (.op (.copy (kReg sF) (uReg sF))) z y 1 := by
          rw [show y = z.set (kReg sF) (z.regs (uReg sF)) by rw [hz_u]]; exact ExecWithin.copy
        refine ⟨y, (ez.seq cy).mono (by omega), hz_mem, fun i hi ↦ ?_, fun reg h15 hrg ↦ ?_⟩
        · by_cases his : i.val = s
          · have hi_eq : i = sF := Fin.ext his; subst hi_eq; simp [y, valAt, sF, hb]
          · have hne : kReg i ≠ kReg sF := finR_ne (by dsimp [kReg, sF]; omega)
            simp [y, Function.update_of_ne hne, hz_k i (by omega)]
        · have hne : reg ≠ kReg sF := fun e ↦ by
            have hv := congrArg Fin.val e; dsimp [kReg, sF] at hv; omega
          simp [y, Function.update_of_ne hne, hz_f reg h15 (hrg.imp id fun h ↦ by omega)]
      · simp only [hb, ↓reduceIte]
        let y := z.set (kReg sF) n
        have cy : ExecWithin (B := .standard) w (.op (.copy (kReg sF) rN)) z y 1 := by
          rw [show y = z.set (kReg sF) (z.regs rN) by rw [hz_n]]; exact ExecWithin.copy
        refine ⟨y, (ez.seq cy).mono (by omega), hz_mem, fun i hi ↦ ?_, fun reg h15 hrg ↦ ?_⟩
        · by_cases his : i.val = s
          · have hi_eq : i = sF := Fin.ext his; subst hi_eq; simp [y, valAt, sF, hb]
          · have hne : kReg i ≠ kReg sF := finR_ne (by dsimp [kReg, sF]; omega)
            simp [y, Function.update_of_ne hne, hz_k i (by omega)]
        · have hne : reg ≠ kReg sF := fun e ↦ by
            have hv := congrArg Fin.val e; dsimp [kReg, sF] at hv; omega
          simp [y, Function.update_of_ne hne, hz_f reg h15 (hrg.imp id fun h ↦ by omega)]
  obtain ⟨y, ey, hy_mem, hy_k, hy_f⟩ := hrec k le_rfl
  refine ⟨y, ey, hy_mem, fun i ↦ ?_, fun v ↦ ?_, fun reg hlt h15 ↦ hy_f reg h15 (Or.inl hlt)⟩
  · rw [hy_k i i.isLt]; dsimp only [valAt]
    split_ifs <;> [exact Nat.le_of_lt (uFin i).isLt; exact le_rfl]
  · constructor
    · intro hv
      obtain ⟨i, hi_f, rfl⟩ := Finset.mem_image.mp hv
      have hb : (mask / 2 ^ i.val) % 2 = 1 := (Finset.mem_filter.mp hi_f).2
      exact ⟨i, by rw [hy_k i i.isLt]; simp [valAt, hb]⟩
    · rintro ⟨i, hi⟩
      rw [hy_k i i.isLt] at hi; dsimp only [valAt] at hi
      by_cases hb : (mask / 2 ^ i.val) % 2 = 1
      · simp only [hb, ↓reduceIte] at hi
        have hv_eq : uFin i = v := Fin.ext hi
        rw [← hv_eq]
        exact Finset.mem_image_of_mem uFin (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hb⟩)
      · simp only [hb, ↓reduceIte] at hi
        exact absurd hi (Nat.ne_of_lt v.isLt).symm

/-- Execution certificate for `bruteMaskSumCode` in Pass 2. -/
theorem exec_bruteMaskSumCode {F : ConstraintFamily} {k w n : ℕ}
    (uFin : Fin k → Fin n) (posCell negCell : ℕ → ℕ)
    (basePos baseNeg maxCell maxSum : ℕ)
    (hsep : basePos + (n + 1) ^ k ≤ baseNeg)
    (hcell_le : ∀ addr < (n + 1) ^ k, posCell addr ≤ maxCell ∧ negCell addr ≤ maxCell)
    (mks : List ℕ)
    (x : Data (18 + k + max (familyMaxArity F) k))
    (hfit : Fits w (baseNeg + (n + 1) ^ k + maxSum + 10))
    (hr_n : x.regs ⟨0, by omega⟩ = n)
    (hr_b : x.regs ⟨4, by omega⟩ = n + 1)
    (hr_bp : x.regs ⟨5, by omega⟩ = basePos)
    (hr_bn : x.regs ⟨6, by omega⟩ = baseNeg)
    (hu : ∀ i : Fin k, x.regs ⟨18 + i.val, by omega⟩ = (uFin i).val)
    (hmem_pos : ∀ addr < (n + 1) ^ k, x.mem (basePos + addr) = posCell addr)
    (hmem_neg : ∀ addr < (n + 1) ^ k, x.mem (baseNeg + addr) = negCell addr)
    (hpos_sum_le : x.regs ⟨7, by omega⟩ + mks.length * maxCell ≤ maxSum)
    (hneg_sum_le : x.regs ⟨8, by omega⟩ + mks.length * maxCell ≤ maxSum) :
    let W := max (familyMaxArity F) k
    let R := 18 + k + W
    let T_mk := 2 * (k * (5 * k + 1) + 1) + 7 * k + 15
    let maskSet (msk : ℕ) : Finset (Fin n) :=
      (Finset.univ.filter fun i : Fin k ↦ (msk / 2 ^ i.val) % 2 = 1).image uFin
    ∃ y : Data R,
      ExecWithin w (bruteMaskSumCode F k mks) x y (mks.length * T_mk + 1) ∧
      y.mem = x.mem ∧
      y.regs ⟨7, by omega⟩ =
        x.regs ⟨7, by omega⟩ + (mks.map fun msk ↦ posCell (canonSubsetAddr k (maskSet msk))).sum ∧
      y.regs ⟨8, by omega⟩ =
        x.regs ⟨8, by omega⟩ + (mks.map fun msk ↦ negCell (canonSubsetAddr k (maskSet msk))).sum ∧
      ∀ reg : Fin R, reg.val < 18 + k → reg.val ∉ ({7, 8, 11, 12, 13, 15} : Finset ℕ) →
        y.regs reg = x.regs reg := by
  extract_lets W R T_mk maskSet
  have hb_fits : ∀ v ≤ baseNeg + (n + 1) ^ k + maxSum + 10, Fits w v := fun _ hv ↦ hfit.of_le hv
  have hcell_sum_le : ∀ (f : ℕ → ℕ), (∀ addr < (n + 1) ^ k, f addr ≤ maxCell) →
      ∀ (ms : List ℕ),
        (ms.map fun m ↦ f (canonSubsetAddr k (maskSet m))).sum ≤ ms.length * maxCell := by
    intro f hf ms
    induction ms with
    | nil => simp
    | cons m ms ihm =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hc_lt : canonSubsetAddr k (maskSet m) < (n + 1) ^ k :=
        canonSubsetAddr_lt_pow (Finset.card_image_le.trans
          ((Finset.card_le_univ (Finset.univ.filter fun i : Fin k ↦
            (m / 2 ^ i.val) % 2 = 1)).trans_eq (Fintype.card_fin k)))
      rw [Nat.add_comm (ms.length * maxCell) maxCell]
      exact Nat.add_le_add (hf _ hc_lt) ihm
  induction mks with
  | nil =>
    let rTmp : Fin R := ⟨15, by dsimp only [R]; omega⟩
    let y := x.set rTmp (x.regs rTmp)
    refine ⟨y, (ExecWithin.copy (B := .standard)).mono (by rw [List.length_nil, Nat.zero_mul]),
      rfl,
      by simp [y, upd_ne ⟨7, by dsimp only [R]; omega⟩ rTmp (by simp [rTmp])],
      by simp [y, upd_ne ⟨8, by dsimp only [R]; omega⟩ rTmp (by simp [rTmp])],
      fun reg _ hnot ↦ ?_⟩
    have hne : reg ≠ rTmp := fun e ↦ hnot (by rw [e]; simp [rTmp])
    simp [y, Function.update_of_ne hne]
  | cons msk mks ih =>
    simp only [List.length_cons] at hpos_sum_le hneg_sum_le ⊢
    obtain ⟨z1, ez1, hz1_mem, hz1_ps, hz1_ns, hz1_f⟩ := ih
      (by rw [Nat.add_mul, Nat.one_mul] at hpos_sum_le; omega)
      (by rw [Nat.add_mul, Nat.one_mul] at hneg_sum_le; omega)
    let rN : Fin R := ⟨0, by dsimp only [R]; omega⟩
    let rB : Fin R := ⟨4, by dsimp only [R]; omega⟩
    let rBasePos : Fin R := ⟨5, by dsimp only [R]; omega⟩
    let rBaseNeg : Fin R := ⟨6, by dsimp only [R]; omega⟩
    let rPosSum : Fin R := ⟨7, by dsimp only [R]; omega⟩
    let rNegSum : Fin R := ⟨8, by dsimp only [R]; omega⟩
    let rCode : Fin R := ⟨11, by dsimp only [R]; omega⟩
    let rVal : Fin R := ⟨12, by dsimp only [R]; omega⟩
    let rAddr : Fin R := ⟨13, by dsimp only [R]; omega⟩
    let rTmp : Fin R := ⟨15, by dsimp only [R]; omega⟩
    let kReg (i : Fin k) : Fin R := ⟨18 + k + i.val, by dsimp only [R, W]; omega⟩
    have hz1_n : z1.regs rN = n := (hz1_f rN (by dsimp [rN]; omega) (by simp [rN])).trans hr_n
    have hz1_u : ∀ i : Fin k, z1.regs ⟨18 + i.val, by dsimp only [R]; omega⟩ = (uFin i).val :=
      fun i ↦
        (hz1_f ⟨18 + i.val, by dsimp only [R]; omega⟩ (by dsimp only; omega)
          (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)).trans (hu i)
    obtain ⟨z2, ez2, hz2_mem, hz2_le, hz2_set, hz2_f⟩ :=
      exec_loadMaskedURegsCode (k := k) (W := W) (w := w) (le_max_right _ _) uFin msk z1 hz1_n hz1_u
    have hz2_n : z2.regs rN = n := (hz2_f rN (by dsimp [rN]; omega) (by simp [rN])).trans hz1_n
    have hU_card : (maskSet msk).card ≤ k :=
      Finset.card_image_le.trans
        ((Finset.card_le_univ (Finset.univ.filter fun i : Fin k ↦
          (msk / 2 ^ i.val) % 2 = 1)).trans_eq (Fintype.card_fin k))
    obtain ⟨z3, ez3, hz3_mem, hz3_k, hz3_f⟩ :=
      exec_canonizeRegsCode (w := w) kReg rN rTmp
        (fun a b h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp [kReg] at hv; omega))
        (fun a ↦ finR_ne (by dsimp [kReg, rN]; omega))
        (fun a ↦ finR_ne (by dsimp [kReg, rTmp]; omega))
        (finR_ne (by decide))
        (maskSet msk) hU_card z2 hz2_n hz2_le hz2_set
    have hz3_low : ∀ reg : Fin R, reg.val < 18 + k → reg.val ≠ 15 → z3.regs reg = z1.regs reg :=
      fun reg hlt h15 ↦
        (hz3_f reg (fun e ↦ h15 (congrArg Fin.val e))
          (fun a e ↦ by have hv := congrArg Fin.val e; dsimp [kReg] at hv; omega)).trans
          (hz2_f reg hlt h15)
    have hz3_b : z3.regs rB = n + 1 :=
      (hz3_low rB (by dsimp [rB]; omega) (by simp [rB])).trans
        ((hz1_f rB (by dsimp [rB]; omega) (by simp [rB])).trans hr_b)
    obtain ⟨z4, ez4, hz4_mem, hz4_code, hz4_f⟩ :=
      exec_padHornerCode (w := w) rCode rB (finR_ne (by decide)) kReg
        (fun i ↦ finR_ne (by dsimp [rCode, kReg]; omega)) z3
        (by rw [hz3_b]; omega)
        (fun i ↦ by
          rw [hz3_k i, hz3_b]
          exact Nat.lt_succ_of_le ((isCanonPadTuple_canonPadTuple hU_card).1 i))
        (hb_fits _ (by rw [hz3_b]; omega))
    let code := canonSubsetAddr k (maskSet msk)
    have hz4_code_eq : z4.regs rCode = code := by
      rw [hz4_code, hz3_b]
      exact congrArg (padBaseCode (n + 1)) (funext hz3_k)
    have hcode_lt : code < (n + 1) ^ k := canonSubsetAddr_lt_pow hU_card
    have hz4_mem_x : z4.mem = x.mem := hz4_mem.trans (hz3_mem.trans (hz2_mem.trans hz1_mem))
    have hz4_bp : z4.regs rBasePos = basePos :=
      (hz4_f rBasePos (finR_ne (by decide))).trans
        ((hz3_low rBasePos (by dsimp [rBasePos]; omega) (by simp [rBasePos])).trans
          ((hz1_f rBasePos (by dsimp [rBasePos]; omega) (by simp [rBasePos])).trans hr_bp))
    have hz4_bn : z4.regs rBaseNeg = baseNeg :=
      (hz4_f rBaseNeg (finR_ne (by decide))).trans
        ((hz3_low rBaseNeg (by dsimp [rBaseNeg]; omega) (by simp [rBaseNeg])).trans
          ((hz1_f rBaseNeg (by dsimp [rBaseNeg]; omega) (by simp [rBaseNeg])).trans hr_bn))
    have hz4_ps : z4.regs rPosSum = z1.regs rPosSum :=
      (hz4_f rPosSum (finR_ne (by decide))).trans
        (hz3_low rPosSum (by dsimp [rPosSum]; omega) (by simp [rPosSum]))
    have hz4_ns : z4.regs rNegSum = z1.regs rNegSum :=
      (hz4_f rNegSum (finR_ne (by decide))).trans
        (hz3_low rNegSum (by dsimp [rNegSum]; omega) (by simp [rNegSum]))
    have hsum_pos_le := hcell_sum_le posCell (fun addr h ↦ (hcell_le addr h).1) mks
    have hsum_neg_le := hcell_sum_le negCell (fun addr h ↦ (hcell_le addr h).2) mks
    let u1 := z4.set rAddr (basePos + code)
    let u2 := u1.set rVal (posCell code)
    let u3 := u2.set rPosSum (z1.regs rPosSum + posCell code)
    let u4 := u3.set rAddr (baseNeg + code)
    let u5 := u4.set rVal (negCell code)
    let y := u5.set rNegSum (z1.regs rNegSum + negCell code)
    have c1 : ExecWithin w (.op (.bin .add rAddr rBasePos rCode)) z4 u1 1 := by
      have hev : BinOp.add.eval (z4.regs rBasePos) (z4.regs rCode) = basePos + code := by
        simp [hz4_bp, hz4_code_eq, BinOp.eval]
      have hf : Fits w (BinOp.add.eval (z4.regs rBasePos) (z4.regs rCode)) := by
        rw [hev]; exact hb_fits _ (by omega)
      simpa only [u1, hev] using (ExecWithin.bin hf : ExecWithin w _ z4 _ 1)
    have c2 : ExecWithin (B := .standard) w (.op (.load rVal rAddr)) u1 u2 1 := by
      have hm : u1.mem (u1.regs rAddr) = posCell code := by
        simp [u1, hz4_mem_x, hmem_pos code hcode_lt]
      rw [show u2 = u1.set rVal (u1.mem (u1.regs rAddr)) by rw [hm]]; exact ExecWithin.load
    have c3 : ExecWithin w (.op (.bin .add rPosSum rPosSum rVal)) u2 u3 1 := by
      have hev : BinOp.add.eval (u2.regs rPosSum) (u2.regs rVal) =
          z1.regs rPosSum + posCell code := by
        simp [u2, u1, upd_ne rPosSum rVal (by simp [rPosSum, rVal]),
          upd_ne rPosSum rAddr (by simp [rPosSum, rAddr]), hz4_ps, BinOp.eval]
      have hf : Fits w (BinOp.add.eval (u2.regs rPosSum) (u2.regs rVal)) := by
        rw [hev]
        have hc := (hcell_le code hcode_lt).1
        rw [Nat.add_mul, Nat.one_mul] at hpos_sum_le
        exact hb_fits _ (by dsimp [rPosSum] at hz1_ps ⊢; omega)
      simpa only [u3, hev] using (ExecWithin.bin hf : ExecWithin w _ u2 _ 1)
    have c4 : ExecWithin w (.op (.bin .add rAddr rBaseNeg rCode)) u3 u4 1 := by
      have hev : BinOp.add.eval (u3.regs rBaseNeg) (u3.regs rCode) = baseNeg + code := by
        simp [u3, u2, u1, upd_ne rBaseNeg rPosSum (by simp [rBaseNeg, rPosSum]),
          upd_ne rBaseNeg rVal (by simp [rBaseNeg, rVal]),
          upd_ne rBaseNeg rAddr (by simp [rBaseNeg, rAddr]),
          upd_ne rCode rPosSum (by simp [rCode, rPosSum]),
          upd_ne rCode rVal (by simp [rCode, rVal]),
          upd_ne rCode rAddr (by simp [rCode, rAddr]),
          hz4_bn, hz4_code_eq, BinOp.eval]
      have hf : Fits w (BinOp.add.eval (u3.regs rBaseNeg) (u3.regs rCode)) := by
        rw [hev]; exact hb_fits _ (by omega)
      simpa only [u4, hev] using (ExecWithin.bin hf : ExecWithin w _ u3 _ 1)
    have c5 : ExecWithin (B := .standard) w (.op (.load rVal rAddr)) u4 u5 1 := by
      have hm : u4.mem (u4.regs rAddr) = negCell code := by
        simp [u4, u3, u2, u1, hz4_mem_x, hmem_neg code hcode_lt]
      rw [show u5 = u4.set rVal (u4.mem (u4.regs rAddr)) by rw [hm]]; exact ExecWithin.load
    have c6 : ExecWithin w (.op (.bin .add rNegSum rNegSum rVal)) u5 y 1 := by
      have hev : BinOp.add.eval (u5.regs rNegSum) (u5.regs rVal) =
          z1.regs rNegSum + negCell code := by
        simp [u5, u4, u3, u2, u1,
          upd_ne rNegSum rVal (by simp [rNegSum, rVal]),
          upd_ne rNegSum rAddr (by simp [rNegSum, rAddr]),
          upd_ne rNegSum rPosSum (by simp [rNegSum, rPosSum]), hz4_ns, BinOp.eval]
      have hf : Fits w (BinOp.add.eval (u5.regs rNegSum) (u5.regs rVal)) := by
        rw [hev]
        have hc := (hcell_le code hcode_lt).2
        rw [Nat.add_mul, Nat.one_mul] at hneg_sum_le
        exact hb_fits _ (by dsimp [rNegSum] at hz1_ns ⊢; omega)
      simpa only [y, hev] using (ExecWithin.bin hf : ExecWithin w _ u5 _ 1)
    have eTail := c1.seq (c2.seq (c3.seq (c4.seq (c5.seq c6))))
    refine ⟨y, (ez1.seq (ez2.seq (ez3.seq (ez4.seq eTail)))).mono
        (by dsimp only [T_mk]; rw [Nat.add_mul, Nat.one_mul]; omega),
      hz4_mem_x,
      by
        change y.regs rPosSum = _
        simp only [y, u5, u4, u3, Data.set_regs,
          upd_ne rPosSum rNegSum (by simp [rPosSum, rNegSum]),
          upd_ne rPosSum rVal (by simp [rPosSum, rVal]),
          upd_ne rPosSum rAddr (by simp [rPosSum, rAddr]),
          Function.update_self, List.map_cons, List.sum_cons]
        dsimp only [rPosSum, code] at hz1_ps ⊢
        omega,
      by
        change y.regs rNegSum = _
        simp only [y, Data.set_regs, Function.update_self, List.map_cons, List.sum_cons]
        dsimp only [rNegSum, code] at hz1_ns ⊢
        omega,
      fun reg hlt hnot ↦ ?_⟩
    have hne7 : reg ≠ rPosSum := fun e ↦ hnot (by rw [e]; simp [rPosSum])
    have hne8 : reg ≠ rNegSum := fun e ↦ hnot (by rw [e]; simp [rNegSum])
    have hne11 : reg ≠ rCode := fun e ↦ hnot (by rw [e]; simp [rCode])
    have hne12 : reg ≠ rVal := fun e ↦ hnot (by rw [e]; simp [rVal])
    have hne13 : reg ≠ rAddr := fun e ↦ hnot (by rw [e]; simp [rAddr])
    simp only [y, u5, u4, u3, u2, u1, Data.set_regs,
      Function.update_of_ne hne8, Function.update_of_ne hne12, Function.update_of_ne hne13,
      Function.update_of_ne hne7]
    rw [hz4_f reg hne11, hz3_low reg hlt (fun e ↦ hnot (by rw [e]; decide)),
      hz1_f reg hlt hnot]

/-- Bitmask-range sum over `0 .. 2^k - 1` equals `∑ U ∈ (univ.image uFin).powerset, f U` when
`uFin` is injective. -/
theorem maskRange_sum_eq_powerset_sum {k n : ℕ} (uFin : Fin k → Fin n)
    (hu_inj : Function.Injective uFin) (f : Finset (Fin n) → ℕ) :
    let S : Finset (Fin n) := Finset.univ.image uFin
    ((List.range (2 ^ k)).map fun msk ↦
      f ((Finset.univ.filter fun i : Fin k ↦ (msk / 2 ^ i.val) % 2 = 1).image uFin)).sum =
    ∑ U ∈ S.powerset, f U := by
  intro S
  obtain ⟨hnd_A, hcomp_A⟩ := allSubsetsList_nodup_and_complete k
  let L_pow : List (Finset (Fin n)) := (allSubsetsList k).map fun B ↦ B.image uFin
  have hnd_pow : L_pow.Nodup :=
    hnd_A.map (Finset.image_injective hu_inj)
  have htoFinset_pow : L_pow.toFinset = S.powerset := by
    ext U
    simp only [List.mem_toFinset, L_pow, List.mem_map, Finset.mem_powerset]
    constructor
    · rintro ⟨B, _, rfl⟩
      exact Finset.image_subset_image (Finset.subset_univ B)
    · intro hUS
      let B : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ uFin i ∈ U
      refine ⟨B, hcomp_A B, ?_⟩
      ext v
      simp only [B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hiU, hEq⟩ ↦ hEq ▸ hiU, fun hvU ↦ ?_⟩
      obtain ⟨i, _, hEq⟩ := Finset.mem_image.mp (hUS hvU)
      exact ⟨i, hEq ▸ hvU, hEq⟩
  have hmap_eq : ((List.range (2 ^ k)).map fun msk ↦
      f ((Finset.univ.filter fun i : Fin k ↦ (msk / 2 ^ i.val) % 2 = 1).image uFin)) =
      L_pow.map f := by
    simp [L_pow, allSubsetsList, List.map_map]
  rw [hmap_eq, ← List.sum_toFinset _ hnd_pow, htoFinset_pow]

end Papers.arxiv_2505_17314

end
