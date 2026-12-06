module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyam Tyagi, "Multiplicative Modular Nim
   (MuM)", arXiv:2507.08830 (v1), https://arxiv.org/abs/2507.08830. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_08830.SpragueGrundy

/-!
# Computable Evaluators, Counterexamples, and Tables for MuM (`p = 5`)

This module formalizes the computable `p = 5` evaluators, counterexamples to the unrepaired
statements of Section 4, non-vacuity witnesses, Figures 1–2, Example 4.4, and Appendix A.1
(Table 3) of Satyam Tyagi's *Multiplicative Modular Nim (MuM)* (`arXiv:2507.08830v1`) under
standard Lean axioms:

1. **Computable `p = 5` evaluators**:
   - `mexPNZList5`, `mexListAux`, `subMovesList5`, `isStrandedList5`, `fullMovesList5`,
     `compoundMovesList5`, `mumberList5Fuel`, `mumberCompoundList5Fuel`, `insertNat5`, `sortNat5`,
     `lookupMemo5`, `grundyCompoundMemo5Fuel`, and `small3Memo5`.
2. **Counterexamples and universal disproofs (Errata 3–4)**:
   - `erratum_one_two_two_mumber`, `erratum_one_three_three_mumber`,
     `erratum_one_three_four_options_exhaustive`, `erratum_prop_induction_counterexample`,
     `not_prop_induction_without_gt_p`, `erratum_compound_mumber_gt_p_counterexample`,
     `not_mumber_eq_prod_mod`, `not_mumberCompound_eq_prod_mod`,
     `not_mumberCompound_eq_prod_mod_of_gt`, `prop_induction_repaired_nonvacuity`.
   - Disjunctive sum and multiset union disproofs of Theorem 4.1(3):
     `erratum_disjunctive_sum_two_two`, `erratum_disjunctive_sum_two_three`,
     `erratum_mumberCompound_not_multiplicative_on_union`,
     `not_isPPosition_singleHeap_cartSum_iff_prod_mod_eq_one`.
3. **Figures 1–2, Example 4.4, and Appendix A.1 (`p = 5`)**:
   - `fig_losing_and_winning_transitions_p5`, `erratum_fig_two_two_six_mumber`.
   - `example_four_four_p5_values` and `example_four_four_translatedSub_all_seven_rows`.
   - `table3Rows`, `appendix_mex_table_p5`, `appendix_table3_single_heap_classes`, and
     `erratum_table3_three_three_six_grundy`.

## Source correspondence

- `myarticle.tex`:
  - Section 4, Theorem 4.1, Proposition 4.3, Figures 1–2,
    Example 4.4, and Appendix A.1.
-/

namespace Papers.arxiv_2507_08830

public section

/-! ### 1. Computable `p = 5` evaluators and soundness bridges -/

/-- Computable `mexPNZ 5` over `{1, 2, 3, 4}` on a list of residues. -/
def mexPNZList5 (S : List ℕ) : ℕ :=
  if !(S.contains 1) then 1
  else if !(S.contains 2) then 2
  else if !(S.contains 3) then 3
  else if !(S.contains 4) then 4
  else 0

/-- Fuel-bounded computable `mex` helper on lists of natural numbers. -/
def mexListAux (S : List ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, k => if S.contains k then mexListAux S fuel (k + 1) else k

/-- Computable legal subtraction move generator for `p = 5` on list representatives. -/
def subMovesList5 (L : List ℕ) : List (List ℕ) :=
  L.dedup.flatMap fun h ↦
    ([1, 2, 3, 4].filter fun r ↦ decide (r < h ∧ ¬ 5 ∣ (h - r))).map fun r ↦
      (h - r) :: L.erase h

/-- Computable stranded-position test for `p = 5` on list representatives. -/
def isStrandedList5 (L : List ℕ) : Bool :=
  decide (L.prod % 5 ≠ 1) &&
    L.all (fun h ↦ decide (h < 5)) &&
    (subMovesList5 L).all (fun L' ↦ decide (L'.prod % 5 ≠ 1))

/-- Computable move generator for `mumFullDigraph 5` on list representatives. -/
def fullMovesList5 (L : List ℕ) : List (List ℕ) :=
  if isStrandedList5 L then [L.prod] :: subMovesList5 L else subMovesList5 L

/-- Computable move generator for `mumCompoundDigraph 5` on list representatives. -/
def compoundMovesList5 (L : List ℕ) : List (List ℕ) :=
  let subs := subMovesList5 L
  if isStrandedList5 L then subs ++ subMovesList5 [L.prod] else subs

/-- Fuel-bounded computable `mumber 5` evaluator on list representatives. -/
def mumberList5Fuel : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | n + 1, L => mexPNZList5 ((fullMovesList5 L).map (mumberList5Fuel n))

/-- Fuel-bounded computable `mumberCompound 5` evaluator on list representatives. -/
def mumberCompoundList5Fuel : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | n + 1, L => mexPNZList5 ((compoundMovesList5 L).map (mumberCompoundList5Fuel n))

/-- Structural insertion helper for sorting small natural number lists in kernel reduction. -/
def insertNat5 (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat5 x ys

/-- Structural insertion sort on `List ℕ` for kernel-reducible memo lookup. -/
def sortNat5 : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertNat5 x (sortNat5 xs)

/-- Lookup helper for precomputed small-state Grundy values. -/
def lookupMemo5 : List (List ℕ × ℕ) → List ℕ → Option ℕ
  | [], _ => none
  | (k, v) :: rest, L => if k == L then some v else lookupMemo5 rest L

/-- Fuel-bounded computable classical `grundy` evaluator on `mumCompoundDigraph 5` with memo. -/
def grundyCompoundMemo5Fuel (memo : List (List ℕ × ℕ)) : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | n + 1, L =>
    if L.length == 1 then L.head! % 5 - 1
    else match lookupMemo5 memo (sortNat5 L) with
      | some g => g
      | none =>
        let moves := compoundMovesList5 L
        mexListAux (moves.map (grundyCompoundMemo5Fuel memo n)) (moves.length + 1) 0

private def mumberCompoundMemo5Fuel (memo : List (List ℕ × ℕ)) : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | n + 1, L =>
    if L.length == 1 then L.head! % 5
    else match lookupMemo5 memo (sortNat5 L) with
      | some m => m
      | none => mexPNZList5 ((compoundMovesList5 L).map (mumberCompoundMemo5Fuel memo n))

private lemma perm_insertNat5 (x : ℕ) (L : List ℕ) : (insertNat5 x L).Perm (x :: L) := by
  induction L with
  | nil => rfl
  | cons y ys ih =>
    rw [insertNat5]; split_ifs
    · rfl
    · exact (ih.cons y).trans (List.Perm.swap x y ys)

private lemma perm_sortNat5 (L : List ℕ) : (sortNat5 L).Perm L := by
  induction L with
  | nil => rfl
  | cons x xs ih => exact (perm_insertNat5 x (sortNat5 xs)).trans (ih.cons x)

private lemma mem_of_lookupMemo5_eq_some (memo : List (List ℕ × ℕ)) (L : List ℕ) (g : ℕ)
    (h : lookupMemo5 memo L = some g) : (L, g) ∈ memo := by
  induction memo with
  | nil => simp [lookupMemo5] at h
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩; rw [lookupMemo5] at h
    split_ifs at h with hk
    · cases h; rw [beq_iff_eq.mp hk]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

private lemma mexPNZList5_eq (S : List ℕ) :
    mexPNZList5 S = mexPNZ 5 S.toFinset := by
  rw [mexPNZList5]
  split_ifs with h1 h2 h3 h4
  · exact ((mexPNZ_eq_iff_of_mem_Ico (by decide)).mpr
      ⟨by simpa [List.mem_toFinset] using h1,
       fun b hb hlt ↦ by rw [Finset.mem_Ico] at hb; omega⟩).symm
  · refine ((mexPNZ_eq_iff_of_mem_Ico (by decide)).mpr
      ⟨by simpa [List.mem_toFinset] using h2, fun b hb hlt ↦ ?_⟩).symm
    rw [Finset.mem_Ico] at hb; obtain rfl : b = 1 := by omega
    simpa [List.mem_toFinset] using h1
  · refine ((mexPNZ_eq_iff_of_mem_Ico (by decide)).mpr
      ⟨by simpa [List.mem_toFinset] using h3, fun b hb hlt ↦ ?_⟩).symm
    rw [Finset.mem_Ico] at hb
    rcases (by omega : b = 1 ∨ b = 2) with rfl | rfl
    · simpa [List.mem_toFinset] using h1
    · simpa [List.mem_toFinset] using h2
  · refine ((mexPNZ_eq_iff_of_mem_Ico (by decide)).mpr
      ⟨by simpa [List.mem_toFinset] using h4, fun b hb hlt ↦ ?_⟩).symm
    rw [Finset.mem_Ico] at hb
    rcases (by omega : b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl
    · simpa [List.mem_toFinset] using h1
    · simpa [List.mem_toFinset] using h2
    · simpa [List.mem_toFinset] using h3
  · refine (mexPNZ_eq_iff.mpr (.inr ⟨rfl, fun b hb ↦ ?_⟩)).symm
    rw [Finset.mem_Ico] at hb; rw [List.mem_toFinset]
    rcases (by omega : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4) with rfl | rfl | rfl | rfl
    · simpa using h1
    · simpa using h2
    · simpa using h3
    · simpa using h4

private lemma mexListAux_eq (S : List ℕ) (fuel k : ℕ)
    (hlo : ∀ b < k, b ∈ S) (hhi : ∃ m < k + fuel, m ∉ S) :
    mexListAux S fuel k = S.toFinset.mex := by
  induction fuel generalizing k with
  | zero => obtain ⟨m, hm, hmS⟩ := hhi; exact absurd (hlo m (by omega)) hmS
  | succ n ih =>
    rw [mexListAux]; split_ifs with hmem
    · simp only [List.contains_eq_mem, decide_eq_true_eq] at hmem
      refine ih (k + 1) (fun b hb ↦ ?_) (by obtain ⟨m, hm, hmS⟩ := hhi; exact ⟨m, by omega, hmS⟩)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
      · exact hlo b hlt
      · exact hmem
    · simp only [List.contains_eq_mem, decide_eq_true_eq] at hmem
      exact (Finset.mex_eq_iff.mpr
        ⟨by rwa [List.mem_toFinset], fun b hb ↦ by rw [List.mem_toFinset]; exact hlo b hb⟩).symm

private lemma mexList_map_eq {α : Type*} (L : List α) (f : α → ℕ) :
    mexListAux (L.map f) (L.length + 1) 0 = (L.map f).toFinset.mex := by
  refine mexListAux_eq (L.map f) (L.length + 1) 0 (fun b hb ↦ absurd hb (Nat.not_lt_zero b))
    ⟨(L.map f).toFinset.mex, ?_, by rw [← List.mem_toFinset]; exact (L.map f).toFinset.mex_notMem⟩
  have h1 := (L.map f).toFinset.mex_le_card
  have h2 := List.toFinset_card_le (L.map f)
  rw [List.length_map] at h2; omega

private lemma mem_subMovesList5_iff (L L' : List ℕ) :
    L' ∈ subMovesList5 L ↔
      ∃ h ∈ L, ∃ r : ℕ, 1 ≤ r ∧ r < 5 ∧ r < h ∧ ¬ 5 ∣ (h - r) ∧ L' = (h - r) :: L.erase h := by
  simp only [subMovesList5, List.mem_flatMap, List.mem_dedup, List.mem_map, List.mem_filter,
    List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hh, r, ⟨hr, hrh, hndvd⟩, rfl⟩
    refine ⟨h, hh, r, ?_, ?_, hrh, hndvd, rfl⟩
    · rcases hr with rfl | rfl | rfl | rfl <;> decide
    · rcases hr with rfl | rfl | rfl | rfl <;> decide
  · rintro ⟨h, hh, r, hr1, hr5, hrh, hndvd, rfl⟩
    exact ⟨h, hh, r, ⟨by omega, hrh, hndvd⟩, rfl⟩

private lemma mumSubRel_of_mem_subMovesList5 {L L' : List ℕ} (hL' : L' ∈ subMovesList5 L) :
    MuMSubRel 5 (L : Multiset ℕ) (L' : Multiset ℕ) := by
  obtain ⟨h, hh, r, hr1, hr5, hrh, hndvd, rfl⟩ := (mem_subMovesList5_iff L L').mp hL'
  refine ⟨h, Multiset.mem_coe.mpr hh, r, hr1, hr5, hrh, hndvd, ?_⟩
  rw [← Multiset.cons_coe, Multiset.coe_erase]

private lemma exists_mem_subMovesList5_of_mumSubRel {L : List ℕ} {M : Multiset ℕ}
    (hrel : MuMSubRel 5 (L : Multiset ℕ) M) :
    ∃ L' ∈ subMovesList5 L, (L' : Multiset ℕ) = M := by
  rcases hrel with ⟨h, hh, r, hr1, hr5, hrh, hndvd, rfl⟩
  refine ⟨(h - r) :: L.erase h,
    (mem_subMovesList5_iff L _).mpr ⟨h, Multiset.mem_coe.mp hh, r, hr1, hr5, hrh, hndvd, rfl⟩,
    ?_⟩
  rw [← Multiset.cons_coe, Multiset.coe_erase]

private lemma prodZMod_five_eq_one_iff (H : MuMPos 5) : H.prodZMod = 1 ↔ H.1.prod % 5 = 1 := by
  rw [prodZMod_def]
  have h1 : (1 : ZMod 5) = ((1 : ℕ) : ZMod 5) := rfl
  rw [h1, ZMod.natCast_eq_natCast_iff']

private lemma isStrandedList5_eq_true_iff (H : MuMPos 5) (L : List ℕ)
    (hL : (L : Multiset ℕ) = H.1) :
    isStrandedList5 L = true ↔ IsStranded 5 H := by
  have hpL : L.prod = H.1.prod := by rw [← hL, Multiset.prod_coe]
  rw [isStranded_def]
  simp only [isStrandedList5, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, hpL]
  rw [and_assoc]; refine and_congr (not_congr (prodZMod_five_eq_one_iff H).symm) (and_congr ?_ ?_)
  · exact ⟨fun hlt h hh ↦ hlt h (Multiset.mem_coe.mp (hL ▸ hh)),
      fun hlt h hh ↦ hlt h (hL ▸ Multiset.mem_coe.mpr hh)⟩
  constructor
  · intro hsub H' hadj
    rw [mumSubDigraph_adj, ← hL] at hadj
    obtain ⟨L', hL', hLH'⟩ := exists_mem_subMovesList5_of_mumSubRel hadj
    have hp' : L'.prod = H'.1.prod := by rw [← hLH', Multiset.prod_coe]
    rw [ne_eq, prodZMod_five_eq_one_iff, ← hp']; exact hsub L' hL'
  · intro hsub L' hL'
    have hrel : MuMSubRel 5 H.1 (L' : Multiset ℕ) := hL ▸ mumSubRel_of_mem_subMovesList5 hL'
    let X' : MuMPos 5 := ⟨(L' : Multiset ℕ), H.2.of_mumSubRel hrel⟩
    have hp' : L'.prod = X'.1.prod := (Multiset.prod_coe L').symm
    rw [hp', ne_eq, ← prodZMod_five_eq_one_iff]; exact hsub X' hrel

private lemma mem_fullMovesList5_mp {H : MuMPos 5} {L L' : List ℕ}
    (hL : (L : Multiset ℕ) = H.1) (hL' : L' ∈ fullMovesList5 L) :
    ∃ H' : MuMPos 5, (mumFullDigraph 5).Adj H H' ∧ (L' : Multiset ℕ) = H'.1 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  rw [fullMovesList5] at hL'
  split_ifs at hL' with hstr
  · rw [isStrandedList5_eq_true_iff H L hL] at hstr
    rcases List.mem_cons.mp hL' with rfl | hsub
    · refine ⟨⟨{H.1.prod}, H.2.singleton_prod⟩, .inr ⟨hstr, rfl⟩, ?_⟩
      change ({L.prod} : Multiset ℕ) = {H.1.prod}; rw [← hL, Multiset.prod_coe]
    · have hrel : MuMSubRel 5 H.1 (L' : Multiset ℕ) := hL ▸ mumSubRel_of_mem_subMovesList5 hsub
      exact ⟨⟨(L' : Multiset ℕ), H.2.of_mumSubRel hrel⟩, .inl hrel, rfl⟩
  · have hrel : MuMSubRel 5 H.1 (L' : Multiset ℕ) := hL ▸ mumSubRel_of_mem_subMovesList5 hL'
    exact ⟨⟨(L' : Multiset ℕ), H.2.of_mumSubRel hrel⟩, .inl hrel, rfl⟩

private lemma mem_fullMovesList5_mpr {H H' : MuMPos 5} {L : List ℕ}
    (hL : (L : Multiset ℕ) = H.1) (hadj : (mumFullDigraph 5).Adj H H') :
    ∃ L' ∈ fullMovesList5 L, (L' : Multiset ℕ) = H'.1 := by
  rw [fullMovesList5]
  rcases hadj with hsub | ⟨hstr, hsing⟩
  · rw [mumSubDigraph_adj, ← hL] at hsub
    obtain ⟨L', hL', hLH'⟩ := exists_mem_subMovesList5_of_mumSubRel hsub
    split_ifs <;> [exact ⟨L', List.mem_cons_of_mem _ hL', hLH'⟩; exact ⟨L', hL', hLH'⟩]
  · have hstrB : isStrandedList5 L = true := (isStrandedList5_eq_true_iff H L hL).mpr hstr
    split_ifs; refine ⟨[L.prod], List.mem_cons_self, ?_⟩
    change ({L.prod} : Multiset ℕ) = H'.1; rw [hsing, ← hL, Multiset.prod_coe]

private lemma mem_compoundMovesList5_mp {H : MuMPos 5} {L L' : List ℕ}
    (hL : (L : Multiset ℕ) = H.1) (hL' : L' ∈ compoundMovesList5 L) :
    ∃ H' : MuMPos 5, (mumCompoundDigraph 5).Adj H H' ∧ (L' : Multiset ℕ) = H'.1 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  dsimp only [compoundMovesList5] at hL'
  split_ifs at hL' with hstr
  · rw [isStrandedList5_eq_true_iff H L hL] at hstr
    rcases List.mem_append.mp hL' with hsub | hsubc
    · have hrel : MuMSubRel 5 H.1 (L' : Multiset ℕ) := hL ▸ mumSubRel_of_mem_subMovesList5 hsub
      exact ⟨⟨(L' : Multiset ℕ), H.2.of_mumSubRel hrel⟩, .inl hrel, rfl⟩
    · let Hc : MuMPos 5 := ⟨{H.1.prod}, H.2.singleton_prod⟩
      have hHcL : (([L.prod] : List ℕ) : Multiset ℕ) = Hc.1 := by
        change ({L.prod} : Multiset ℕ) = {H.1.prod}; rw [← hL, Multiset.prod_coe]
      have hrelc : MuMSubRel 5 Hc.1 (L' : Multiset ℕ) :=
        hHcL ▸ mumSubRel_of_mem_subMovesList5 hsubc
      exact ⟨⟨(L' : Multiset ℕ), Hc.2.of_mumSubRel hrelc⟩, .inr ⟨hstr, Hc, rfl, hrelc⟩, rfl⟩
  · have hrel : MuMSubRel 5 H.1 (L' : Multiset ℕ) := hL ▸ mumSubRel_of_mem_subMovesList5 hL'
    exact ⟨⟨(L' : Multiset ℕ), H.2.of_mumSubRel hrel⟩, .inl hrel, rfl⟩

private lemma mem_compoundMovesList5_mpr {H H' : MuMPos 5} {L : List ℕ}
    (hL : (L : Multiset ℕ) = H.1) (hadj : (mumCompoundDigraph 5).Adj H H') :
    ∃ L' ∈ compoundMovesList5 L, (L' : Multiset ℕ) = H'.1 := by
  dsimp only [compoundMovesList5]
  rcases hadj with hsub | ⟨hstr, Hc, hHc, hadjc⟩
  · rw [mumSubDigraph_adj, ← hL] at hsub
    obtain ⟨L', hL', hLH'⟩ := exists_mem_subMovesList5_of_mumSubRel hsub
    split_ifs <;> [exact ⟨L', List.mem_append_left _ hL', hLH'⟩; exact ⟨L', hL', hLH'⟩]
  · have hstrB : isStrandedList5 L = true := (isStrandedList5_eq_true_iff H L hL).mpr hstr
    split_ifs
    have hHcL : (([L.prod] : List ℕ) : Multiset ℕ) = Hc.1 := by
      change ({L.prod} : Multiset ℕ) = Hc.1; rw [hHc, ← hL, Multiset.prod_coe]
    rw [mumSubDigraph_adj, ← hHcL] at hadjc
    obtain ⟨L', hL', hLH'⟩ := exists_mem_subMovesList5_of_mumSubRel hadjc
    exact ⟨L', List.mem_append_right _ hL', hLH'⟩

private lemma prod_le_four_pow_of_lt_five (M : Multiset ℕ) (hM : ∀ h ∈ M, h < 5) :
    M.prod ≤ 4 ^ M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact Nat.mul_le_mul (by have := hM a (Multiset.mem_cons_self a s); omega)
      (ih fun x hx ↦ hM x (Multiset.mem_cons_of_mem hx))

private lemma five_add_four_pow_le (k : ℕ) (hk : 2 ≤ k) : 5 + 4 ^ k ≤ 5 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m _ ih => rw [pow_succ', pow_succ']; omega

private lemma sum_pos_of_two_le_card {H : MuMPos 5} (h2 : 2 ≤ H.1.card) : 0 < H.1.sum := by
  obtain ⟨h, hh⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < H.1.card)
  have h1 := H.2.pos hh
  have hle := Multiset.single_le_sum (fun x _ ↦ Nat.zero_le x) h hh
  omega

private lemma five_pow_add_sum_lt_of_full {H H' : MuMPos 5}
    (hadj : (mumFullDigraph 5).Adj H H') :
    5 ^ H'.1.card + H'.1.sum < 5 ^ H.1.card + H.1.sum := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  rcases hadj with hsub | ⟨hstr, hsing⟩
  · rw [mumSubDigraph_card_eq hsub]; exact Nat.add_lt_add_left (mumSubDigraph_sum_lt hsub) _
  · have h2 : 2 ≤ H.1.card := two_le_card_of_isStranded hstr
    have hcard : H'.1.card = 1 := by rw [hsing, Multiset.card_singleton]
    have hsum : H'.1.sum ≤ 4 ^ H.1.card := by
      rw [hsing, Multiset.sum_singleton]; exact prod_le_four_pow_of_lt_five H.1 hstr.2.1
    have hpow := five_add_four_pow_le H.1.card h2
    have hpos := sum_pos_of_two_le_card h2
    rw [hcard, pow_one]; omega

private lemma five_pow_add_sum_lt_of_compound {H H' : MuMPos 5}
    (hadj : (mumCompoundDigraph 5).Adj H H') :
    5 ^ H'.1.card + H'.1.sum < 5 ^ H.1.card + H.1.sum := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  rcases hadj with hsub | ⟨hstr, Hc, hHc, hadjc⟩
  · rw [mumSubDigraph_card_eq hsub]; exact Nat.add_lt_add_left (mumSubDigraph_sum_lt hsub) _
  · have h2 : 2 ≤ H.1.card := two_le_card_of_isStranded hstr
    have hcard : H'.1.card = 1 := by rw [mumSubDigraph_card_eq hadjc, hHc, Multiset.card_singleton]
    have hsumlt : H'.1.sum < 4 ^ H.1.card := by
      have hltc := mumSubDigraph_sum_lt hadjc
      rw [hHc, Multiset.sum_singleton] at hltc
      exact lt_of_lt_of_le hltc (prod_le_four_pow_of_lt_five H.1 hstr.2.1)
    have hpow := five_add_four_pow_le H.1.card h2
    rw [hcard, pow_one]; omega

private lemma list_lt_of_measure {M M' : Multiset ℕ} {L L' : List ℕ} {k : ℕ}
    (hL : (L : Multiset ℕ) = M) (hL' : (L' : Multiset ℕ) = M')
    (hmeas : 5 ^ M'.card + M'.sum < 5 ^ M.card + M.sum)
    (hn : 5 ^ L.length + L.sum < k + 1) : 5 ^ L'.length + L'.sum < k := by
  rw [← hL, Multiset.coe_card, Multiset.sum_coe] at hmeas
  rw [← hL', Multiset.coe_card, Multiset.sum_coe] at hmeas
  omega

private theorem mumber_five_eq_fuel (H : MuMPos 5) (L : List ℕ) (hL : (L : Multiset ℕ) = H.1)
    (n : ℕ) (hn : 5 ^ L.length + L.sum < n) :
    @mumber 5 ⟨Nat.prime_five⟩ H = mumberList5Fuel n L := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  induction H using (mumFullDigraph_wellFounded_flip 5).induction generalizing L n with
  | h H ih =>
    cases n with
    | zero => exact absurd hn (Nat.not_lt_zero _)
    | succ k =>
      rw [mumberList5Fuel, mexPNZList5_eq]; refine mumber_eq_mexPNZ_of_eq fun b ↦ ?_
      rw [List.mem_toFinset, List.mem_map]
      exact ⟨fun ⟨L', hL', hEq⟩ ↦
          let ⟨H', hadj, hLH'⟩ := mem_fullMovesList5_mp hL hL'
          ⟨H', hadj, (ih H' hadj L' hLH' k
            (list_lt_of_measure hL hLH' (five_pow_add_sum_lt_of_full hadj) hn)).trans hEq⟩,
        fun ⟨H', hadj, hEq⟩ ↦
          let ⟨L', hL', hLH'⟩ := mem_fullMovesList5_mpr hL hadj
          ⟨L', hL', (ih H' hadj L' hLH' k
            (list_lt_of_measure hL hLH' (five_pow_add_sum_lt_of_full hadj) hn)).symm.trans hEq⟩⟩

private theorem mumberCompound_five_eq_fuel (H : MuMPos 5) (L : List ℕ)
    (hL : (L : Multiset ℕ) = H.1) (n : ℕ) (hn : 5 ^ L.length + L.sum < n) :
    @mumberCompound 5 ⟨Nat.prime_five⟩ H = mumberCompoundList5Fuel n L := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  induction H using (mumCompoundDigraph_wellFounded_flip 5).induction generalizing L n with
  | h H ih =>
    cases n with
    | zero => exact absurd hn (Nat.not_lt_zero _)
    | succ k =>
      rw [mumberCompoundList5Fuel, mexPNZList5_eq]; refine mumberCompound_eq_mexPNZ_of_eq fun b ↦ ?_
      rw [List.mem_toFinset, List.mem_map]
      exact ⟨fun ⟨L', hL', hEq⟩ ↦
          let ⟨H', hadj, hLH'⟩ := mem_compoundMovesList5_mp hL hL'
          ⟨H', hadj, (ih H' hadj L' hLH' k
            (list_lt_of_measure hL hLH' (five_pow_add_sum_lt_of_compound hadj) hn)).trans hEq⟩,
        fun ⟨H', hadj, hEq⟩ ↦
          let ⟨L', hL', hLH'⟩ := mem_compoundMovesList5_mpr hL hadj
          ⟨L', hL', (ih H' hadj L' hLH' k
            (list_lt_of_measure hL hLH' (five_pow_add_sum_lt_of_compound hadj) hn)).symm.trans
            hEq⟩⟩

private theorem mumberCompound_memo_five_eq_fuel (memo : List (List ℕ × ℕ))
    (hmemo : ∀ p ∈ memo, ∃ Hp : MuMPos 5, (p.1 : Multiset ℕ) = Hp.1 ∧
      @mumberCompound 5 ⟨Nat.prime_five⟩ Hp = p.2)
    (H : MuMPos 5) (L : List ℕ) (hL : (L : Multiset ℕ) = H.1)
    (n : ℕ) (hn : 5 ^ L.length + L.sum < n) :
    @mumberCompound 5 ⟨Nat.prime_five⟩ H = mumberCompoundMemo5Fuel memo n L := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  induction H using (mumCompoundDigraph_wellFounded_flip 5).induction generalizing L n with
  | h H ih =>
    cases n with
    | zero => exact absurd hn (Nat.not_lt_zero _)
    | succ k =>
      rw [mumberCompoundMemo5Fuel]
      split_ifs with hlen
      · rw [beq_iff_eq, List.length_eq_one_iff] at hlen
        obtain ⟨h, rfl⟩ := hlen
        have hh : h ∈ H.1 := hL ▸ Multiset.mem_singleton_self h
        let h₁ : SingleHeap 5 := ⟨h, H.2.pos hh, H.2.not_dvd hh⟩
        have hEq : H = h₁.toMuMPos := MuMPos.ext hL.symm
        rw [hEq, mumberCompound_singleHeap_eq]; rfl
      · cases hlook : lookupMemo5 memo (sortNat5 L) with
        | some m =>
          obtain ⟨Hp, hHp, hm⟩ := hmemo _ (mem_of_lookupMemo5_eq_some _ _ _ hlook)
          have hPerm : (sortNat5 L : Multiset ℕ) = (L : Multiset ℕ) :=
            Multiset.coe_eq_coe.mpr (perm_sortNat5 L)
          exact (MuMPos.ext (hL.symm.trans (hPerm.symm.trans hHp))) ▸ hm
        | none =>
          rw [mexPNZList5_eq]; refine mumberCompound_eq_mexPNZ_of_eq fun b ↦ ?_
          rw [List.mem_toFinset, List.mem_map]
          exact ⟨fun ⟨L', hL', hEq⟩ ↦
              let ⟨H', hadj, hLH'⟩ := mem_compoundMovesList5_mp hL hL'
              ⟨H', hadj, (ih H' hadj L' hLH' k
                (list_lt_of_measure hL hLH' (five_pow_add_sum_lt_of_compound hadj) hn)).trans hEq⟩,
            fun ⟨H', hadj, hEq⟩ ↦
              let ⟨L', hL', hLH'⟩ := mem_compoundMovesList5_mpr hL hadj
              ⟨L', hL', (ih H' hadj L' hLH' k
                (list_lt_of_measure hL hLH' (five_pow_add_sum_lt_of_compound hadj) hn)).symm.trans
                hEq⟩⟩

private theorem grundy_compound_five_eq_fuel (memo : List (List ℕ × ℕ))
    (hmemo : ∀ p ∈ memo, ∃ Hp : MuMPos 5, (p.1 : Multiset ℕ) = Hp.1 ∧
      (mumCompoundDigraph 5).grundy (@mumCompoundDigraph_wellFounded_flip 5 ⟨Nat.prime_five⟩)
        (mumCompoundDigraph_isOutLocallyFinite 5) Hp = p.2)
    (H : MuMPos 5) (L : List ℕ) (hL : (L : Multiset ℕ) = H.1)
    (n : ℕ) (hn : 5 ^ L.length + L.sum < n) :
    (mumCompoundDigraph 5).grundy (@mumCompoundDigraph_wellFounded_flip 5 ⟨Nat.prime_five⟩)
      (mumCompoundDigraph_isOutLocallyFinite 5) H = grundyCompoundMemo5Fuel memo n L := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  induction H using (mumCompoundDigraph_wellFounded_flip 5).induction generalizing L n with
  | h H ih =>
    cases n with
    | zero => exact absurd hn (Nat.not_lt_zero _)
    | succ k =>
      rw [grundyCompoundMemo5Fuel]
      split_ifs with hlen
      · rw [beq_iff_eq, List.length_eq_one_iff] at hlen
        obtain ⟨h, rfl⟩ := hlen
        have hh : h ∈ H.1 := hL ▸ Multiset.mem_singleton_self h
        let h₁ : SingleHeap 5 := ⟨h, H.2.pos hh, H.2.not_dvd hh⟩
        have hEq : H = h₁.toMuMPos := MuMPos.ext hL.symm
        rw [hEq, grundy_compound_singleton_eq]; rfl
      · cases hlook : lookupMemo5 memo (sortNat5 L) with
        | some g =>
          obtain ⟨Hp, hHp, hg⟩ := hmemo _ (mem_of_lookupMemo5_eq_some _ _ _ hlook)
          have hPerm : (sortNat5 L : Multiset ℕ) = (L : Multiset ℕ) :=
            Multiset.coe_eq_coe.mpr (perm_sortNat5 L)
          exact (MuMPos.ext (hL.symm.trans (hPerm.symm.trans hHp))) ▸ hg
        | none =>
          rw [mexList_map_eq, Digraph.grundy_def, Finset.mex_def, Nat.mex_def]
          congr 2; ext b
          simp only [Finset.mem_coe, Set.mem_image, Digraph.mem_outNeighborSet_iff,
            List.mem_toFinset, List.mem_map]
          constructor
          · rintro ⟨H', hadj, rfl⟩
            obtain ⟨L', hL', hLH'⟩ := mem_compoundMovesList5_mpr hL hadj
            exact ⟨L', hL', (ih H' hadj L' hLH' k
              (list_lt_of_measure hL hLH' (five_pow_add_sum_lt_of_compound hadj) hn)).symm⟩
          · rintro ⟨L', hL', rfl⟩
            obtain ⟨H', hadj, hLH'⟩ := mem_compoundMovesList5_mp hL hL'
            exact ⟨H', hadj, ih H' hadj L' hLH' k
              (list_lt_of_measure hL hLH' (five_pow_add_sum_lt_of_compound hadj) hn)⟩

private lemma isValidMuMPos_five_pair {a b : ℕ} (ha1 : 1 ≤ a) (hap : ¬ 5 ∣ a)
    (hb1 : 1 ≤ b) (hbp : ¬ 5 ∣ b) :
    IsValidMuMPos 5 {a, b} :=
  (isValidMuMPos_singleton.mpr ⟨hb1, hbp⟩).cons ha1 hap

private lemma isValidMuMPos_five_triple {a b c : ℕ} (ha1 : 1 ≤ a) (hap : ¬ 5 ∣ a)
    (hb1 : 1 ≤ b) (hbp : ¬ 5 ∣ b) (hc1 : 1 ≤ c) (hcp : ¬ 5 ∣ c) :
    IsValidMuMPos 5 {a, b, c} :=
  ((isValidMuMPos_singleton.mpr ⟨hc1, hcp⟩).cons hb1 hbp).cons ha1 hap

/-- Precomputed classical Grundy values for the 20 sorted 3-heap positions `≤ 4` in `MuM_5`. -/
def small3Memo5 : List (List ℕ × ℕ) :=
  [([1, 1, 1], 0), ([1, 1, 2], 1), ([1, 1, 3], 2), ([1, 2, 2], 3), ([1, 1, 4], 3),
   ([1, 2, 3], 0), ([2, 2, 2], 2), ([1, 2, 4], 2), ([1, 3, 3], 1), ([2, 2, 3], 1),
   ([1, 3, 4], 4), ([2, 2, 4], 0), ([2, 3, 3], 2), ([1, 4, 4], 0), ([2, 3, 4], 3),
   ([3, 3, 3], 4), ([2, 4, 4], 1), ([3, 3, 4], 0), ([3, 4, 4], 2), ([4, 4, 4], 3)]

private lemma small3Memo5_sound :
    ∀ p ∈ small3Memo5, ∃ Hp : MuMPos 5, (p.1 : Multiset ℕ) = Hp.1 ∧
      (mumCompoundDigraph 5).grundy (@mumCompoundDigraph_wellFounded_flip 5 ⟨Nat.prime_five⟩)
        (mumCompoundDigraph_isOutLocallyFinite 5) Hp = p.2 := by
  have hcheck : small3Memo5.all (fun p ↦
      decide (p.1.all (fun x ↦ decide (1 ≤ x ∧ ¬ 5 ∣ x)) &&
        (p.1.length ≤ 3 && p.1.sum ≤ 12) &&
        grundyCompoundMemo5Fuel [] 140 p.1 == p.2)) = true := by
    decide
  intro p hp
  rw [List.all_eq_true] at hcheck
  have hp' := hcheck p hp
  simp only [decide_eq_true_eq, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hp'
  rcases hp' with ⟨⟨hvalid, hlen, hsum⟩, hg⟩
  have hpos : IsValidMuMPos 5 (p.1 : Multiset ℕ) :=
    fun x hx ↦ hvalid x (Multiset.mem_coe.mp hx)
  let Hp : MuMPos 5 := ⟨(p.1 : Multiset ℕ), hpos⟩
  have hlt : 5 ^ p.1.length + p.1.sum < 140 := by
    have hpow : 5 ^ p.1.length ≤ 5 ^ 3 := Nat.pow_le_pow_right (by decide) hlen
    omega
  refine ⟨Hp, rfl, ?_⟩
  rw [grundy_compound_five_eq_fuel [] (fun _ h ↦ nomatch h) Hp p.1 rfl 140 hlt]
  exact hg

private def small3MumberMemo5 : List (List ℕ × ℕ) :=
  small3Memo5.map fun p ↦ (p.1, mumberCompoundMemo5Fuel [] 140 p.1)

private lemma small3MumberMemo5_sound :
    ∀ p ∈ small3MumberMemo5, ∃ Hp : MuMPos 5, (p.1 : Multiset ℕ) = Hp.1 ∧
      @mumberCompound 5 ⟨Nat.prime_five⟩ Hp = p.2 := by
  have hcheck : small3Memo5.all (fun p ↦
      decide (p.1.all (fun x ↦ decide (1 ≤ x ∧ ¬ 5 ∣ x)) &&
        (p.1.length ≤ 3 && p.1.sum ≤ 12))) = true := by
    decide
  intro p hp
  rw [small3MumberMemo5, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  rw [List.all_eq_true] at hcheck
  have hq' := hcheck q hq
  simp only [decide_eq_true_eq, Bool.and_eq_true, List.all_eq_true] at hq'
  rcases hq' with ⟨hvalid, hlen, hsum⟩
  have hpos : IsValidMuMPos 5 (q.1 : Multiset ℕ) :=
    fun x hx ↦ hvalid x (Multiset.mem_coe.mp hx)
  let Hq : MuMPos 5 := ⟨(q.1 : Multiset ℕ), hpos⟩
  have hlt : 5 ^ q.1.length + q.1.sum < 140 := by
    have hpow : 5 ^ q.1.length ≤ 5 ^ 3 := Nat.pow_le_pow_right (by decide) hlen
    omega
  exact ⟨Hq, rfl,
    mumberCompound_memo_five_eq_fuel [] (fun _ h ↦ nomatch h) Hq q.1 rfl 140 hlt⟩

/-! ### 2. Counterexamples and universal disproofs (Errata 3–4) -/

/-- **Erratum 3 (`{1, 2, 2}` Counterexample).** In `mumFullDigraph 5`, `{1, 2, 2}` has
`prod % 5 = 4`, yet `mumber 5 {1, 2, 2} = 1 ≠ 4`. -/
theorem erratum_one_two_two_mumber :
    ∃ H : MuMPos 5, H.1 = {1, 2, 2} ∧ H.1.prod % 5 = 4 ∧
      @mumber 5 ⟨Nat.prime_five⟩ H = 1 ∧ @mumber 5 ⟨Nat.prime_five⟩ H ≠ 4 := by
  let H : MuMPos 5 := ⟨{1, 2, 2}, by refine isValidMuMPos_five_triple ?_ ?_ ?_ ?_ ?_ ?_ <;> decide⟩
  have h1 : @mumber 5 ⟨Nat.prime_five⟩ H = 1 :=
    (mumber_five_eq_fuel H [1, 2, 2] rfl 200 (by decide)).trans (by decide)
  exact ⟨H, rfl, by decide, h1, by rw [h1]; decide⟩

/-- **Erratum 3 (`{1, 3, 3}` Counterexample).** For `p = 5`, `{1, 3, 3}` has `prod % 5 = 4`, yet
`mumber 5 {1, 3, 3} = 1 ≠ 4` and `mumberCompound 5 {1, 3, 3} = 2 ≠ 4`. -/
theorem erratum_one_three_three_mumber :
    ∃ H : MuMPos 5, H.1 = {1, 3, 3} ∧ H.1.prod % 5 = 4 ∧
      @mumber 5 ⟨Nat.prime_five⟩ H = 1 ∧ @mumber 5 ⟨Nat.prime_five⟩ H ≠ 4 ∧
      @mumberCompound 5 ⟨Nat.prime_five⟩ H = 2 ∧
      @mumberCompound 5 ⟨Nat.prime_five⟩ H ≠ 4 := by
  let H : MuMPos 5 := ⟨{1, 3, 3}, by refine isValidMuMPos_five_triple ?_ ?_ ?_ ?_ ?_ ?_ <;> decide⟩
  have h1 : @mumber 5 ⟨Nat.prime_five⟩ H = 1 :=
    (mumber_five_eq_fuel H [1, 3, 3] rfl 200 (by decide)).trans (by decide)
  have h2 : @mumberCompound 5 ⟨Nat.prime_five⟩ H = 2 :=
    (mumberCompound_five_eq_fuel H [1, 3, 3] rfl 200 (by decide)).trans (by decide)
  exact ⟨H, rfl, by decide, h1, by rw [h1]; decide, h2, by rw [h2]; decide⟩

/-- **Erratum 3 (`{1, 3, 4}` Exhaustive Options).** In `mumCompoundDigraph 5`, `{1, 3, 4}` has
`prod % 5 = 2`, yet its options attain every nonzero residue `b ∈ Finset.Ico 1 5`, leaving
`Finset.Ico 1 5 \ image = ∅` and `mumberCompound 5 {1, 3, 4} = 0` (while its classical Grundy
value is `4`). -/
theorem erratum_one_three_four_options_exhaustive :
    ∃ H : MuMPos 5, H.1 = {1, 3, 4} ∧ H.1.prod % 5 = 2 ∧
      (∀ b ∈ Finset.Ico 1 5,
        ∃ H' : MuMPos 5, (mumCompoundDigraph 5).Adj H H' ∧
          @mumberCompound 5 ⟨Nat.prime_five⟩ H' = b) ∧
      @mumberCompound 5 ⟨Nat.prime_five⟩ H = 0 ∧
      (mumCompoundDigraph 5).grundy (@mumCompoundDigraph_wellFounded_flip 5 ⟨Nat.prime_five⟩)
        (mumCompoundDigraph_isOutLocallyFinite 5) H = 4 := by
  let H : MuMPos 5 := ⟨{1, 3, 4}, by refine isValidMuMPos_five_triple ?_ ?_ ?_ ?_ ?_ ?_ <;> decide⟩
  have hL134 : (([1, 3, 4] : List ℕ) : Multiset ℕ) = H.1 := rfl
  have hcov : ([1, 2, 3, 4] : List ℕ).all (fun b ↦
      (compoundMovesList5 [1, 3, 4]).any fun L' ↦
        decide (mumberCompoundList5Fuel 199 L' = b)) = true := by
    decide
  refine ⟨H, rfl, by decide, fun b hb ↦ ?_,
    (mumberCompound_five_eq_fuel H [1, 3, 4] hL134 200 (by decide)).trans (by decide),
    (grundy_compound_five_eq_fuel [] (fun _ h ↦ nomatch h)
      H [1, 3, 4] hL134 200 (by decide)).trans (by decide)⟩
  rw [Finset.mem_Ico] at hb
  have hbmem : b ∈ ([1, 2, 3, 4] : List ℕ) := by
    rcases (by omega : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4) with rfl | rfl | rfl | rfl <;> decide
  rw [List.all_eq_true] at hcov
  obtain ⟨L', hL', hval⟩ := List.any_eq_true.mp (hcov b hbmem)
  rw [decide_eq_true_eq] at hval
  obtain ⟨H', hadj, hLH'⟩ := mem_compoundMovesList5_mp hL134 hL'
  exact ⟨H', hadj, (mumberCompound_five_eq_fuel H' L' hLH' 199
    (list_lt_of_measure hL134 hLH' (five_pow_add_sum_lt_of_compound hadj) (by decide))).trans hval⟩

/-- **Erratum 3 (Proposition 4.3 Counterexample without `∃ h ∈ H.1, p < h`).** For `p = 5`, the
position `H = {1, 3, 3}` has all heaps `< 5`, satisfies `mumberCompound 5 H' = H'.1.prod % 5` for
every option `H'` in `mumCompoundDigraph 5`, yet `mumberCompound 5 H = 2 ≠ 4 = H.1.prod % 5`. -/
theorem erratum_prop_induction_counterexample :
    ∃ H : MuMPos 5, H.1 = {1, 3, 3} ∧
      (∀ H', (mumCompoundDigraph 5).Adj H H' →
        @mumberCompound 5 ⟨Nat.prime_five⟩ H' = H'.1.prod % 5) ∧
      @mumberCompound 5 ⟨Nat.prime_five⟩ H ≠ H.1.prod % 5 := by
  let H : MuMPos 5 := ⟨{1, 3, 3}, by refine isValidMuMPos_five_triple ?_ ?_ ?_ ?_ ?_ ?_ <;> decide⟩
  have hL : (([1, 3, 3] : List ℕ) : Multiset ℕ) = H.1 := rfl
  have hopt : (compoundMovesList5 [1, 3, 3]).all (fun L' ↦
      decide (mumberCompoundList5Fuel 199 L' = L'.prod % 5)) = true := by
    decide
  have h2 : @mumberCompound 5 ⟨Nat.prime_five⟩ H = 2 :=
    (mumberCompound_five_eq_fuel H [1, 3, 3] hL 200 (by decide)).trans (by decide)
  refine ⟨H, rfl, fun H' hadj ↦ ?_, by rw [h2]; decide⟩
  obtain ⟨L', hL', hLH'⟩ := mem_compoundMovesList5_mpr hL hadj
  rw [List.all_eq_true] at hopt
  have hval := decide_eq_true_eq.mp (hopt L' hL')
  have hm := mumberCompound_five_eq_fuel H' L' hLH' 199
    (list_lt_of_measure hL hLH' (five_pow_add_sum_lt_of_compound hadj) (by decide))
  have hp : L'.prod = H'.1.prod := by rw [← hLH', Multiset.prod_coe]
  omega

/-- **Erratum 3 (Universal Disproof of Proposition 4.3 without `∃ h ∈ H.1, p < h`).** -/
theorem not_prop_induction_without_gt_p :
    ¬ ∀ (p : ℕ) [Fact p.Prime] (H : MuMPos p),
      (∀ H', (mumCompoundDigraph p).Adj H H' → mumberCompound p H' = H'.1.prod % p) →
        mumberCompound p H = H.1.prod % p := by
  intro h
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨H, _, hopt, hne⟩ := erratum_prop_induction_counterexample
  exact hne (h 5 H hopt)

/-- **Erratum 3 (`mumCompoundDigraph 5` Counterexamples with a Heap `> p`).** Even when `H` has a
heap strictly greater than `p = 5`, `mumberCompound 5 H = H.1.prod % 5` can fail because smaller
options fail the induction hypothesis: `{3, 3, 6}` has `prod % 5 = 4` yet `mumberCompound = 2`,
and `{3, 4, 6}` has `prod % 5 = 2` yet `mumberCompound = 0`. -/
theorem erratum_compound_mumber_gt_p_counterexample :
    ∃ H₁ H₂ : MuMPos 5,
      H₁.1 = {3, 3, 6} ∧ (∃ h ∈ H₁.1, 5 < h) ∧ H₁.1.prod % 5 = 4 ∧
      @mumberCompound 5 ⟨Nat.prime_five⟩ H₁ = 2 ∧
      @mumberCompound 5 ⟨Nat.prime_five⟩ H₁ ≠ 4 ∧
      H₂.1 = {3, 4, 6} ∧ (∃ h ∈ H₂.1, 5 < h) ∧ H₂.1.prod % 5 = 2 ∧
      @mumberCompound 5 ⟨Nat.prime_five⟩ H₂ = 0 ∧
      @mumberCompound 5 ⟨Nat.prime_five⟩ H₂ ≠ 2 := by
  let H₁ : MuMPos 5 := ⟨{3, 3, 6}, by refine isValidMuMPos_five_triple ?_ ?_ ?_ ?_ ?_ ?_ <;> decide⟩
  let H₂ : MuMPos 5 := ⟨{3, 4, 6}, by refine isValidMuMPos_five_triple ?_ ?_ ?_ ?_ ?_ ?_ <;> decide⟩
  have hm1 : @mumberCompound 5 ⟨Nat.prime_five⟩ H₁ = 2 :=
    (mumberCompound_memo_five_eq_fuel small3MumberMemo5 small3MumberMemo5_sound
      H₁ [3, 3, 6] rfl 150 (by decide)).trans
      (by decide : mumberCompoundMemo5Fuel small3MumberMemo5 150 [3, 3, 6] = 2)
  have hm2 : @mumberCompound 5 ⟨Nat.prime_five⟩ H₂ = 0 :=
    (mumberCompound_memo_five_eq_fuel small3MumberMemo5 small3MumberMemo5_sound
      H₂ [3, 4, 6] rfl 150 (by decide)).trans
      (by decide : mumberCompoundMemo5Fuel small3MumberMemo5 150 [3, 4, 6] = 0)
  have hgt1 : ∃ h ∈ H₁.1, 5 < h :=
    ⟨6, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self 6)),
      by decide⟩
  have hgt2 : ∃ h ∈ H₂.1, 5 < h :=
    ⟨6, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self 6)),
      by decide⟩
  exact ⟨H₁, H₂, rfl, hgt1, by decide, hm1, by rw [hm1]; decide,
    rfl, hgt2, by decide, hm2, by rw [hm2]; decide⟩

/-- **Erratum 3 (Universal Disproof of Theorem 4.1(1) for `mumber`).** -/
theorem not_mumber_eq_prod_mod :
    ¬ ∀ (p : ℕ) [Fact p.Prime] (H : MuMPos p), mumber p H = H.1.prod % p := by
  intro h
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨H, _, hprod, hm, hne⟩ := erratum_one_two_two_mumber
  exact hne ((h 5 H).trans hprod)

/-- **Erratum 3 (Universal Disproof of Theorem 4.1(1) for `mumberCompound`).** -/
theorem not_mumberCompound_eq_prod_mod :
    ¬ ∀ (p : ℕ) [Fact p.Prime] (H : MuMPos p), mumberCompound p H = H.1.prod % p := by
  intro h
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨H, _, hprod, _, _, hm, hne⟩ := erratum_one_three_three_mumber
  exact hne ((h 5 H).trans hprod)

/-- **Erratum 3 (Universal Disproof of Theorem 4.1(1) for `mumberCompound` even with
`∃ h ∈ H.1, p < h`).** -/
theorem not_mumberCompound_eq_prod_mod_of_gt :
    ¬ ∀ (p : ℕ) [Fact p.Prime] (H : MuMPos p),
      (∃ h ∈ H.1, p < h) → mumberCompound p H = H.1.prod % p := by
  intro h
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨H₁, _, _, hgt1, hprod1, _, hne1, _⟩ := erratum_compound_mumber_gt_p_counterexample
  exact hne1 ((h 5 H₁ hgt1).trans hprod1)

/-- **Non-Vacuity Witness for Repaired Proposition 4.3.** The 2-heap position `H = {1, 6}` in
`MuM_5` has `H.1.card = 2`, contains `6 > 5`, satisfies `mumber 5 H' = H'.1.prod % 5` on all
options in `mumFullDigraph 5` and `mumberCompound 5 H' = H'.1.prod % 5` on all options in
`mumCompoundDigraph 5`, and yields `mumber 5 H = 1` and `mumberCompound 5 H = 1`. -/
theorem prop_induction_repaired_nonvacuity :
    ∃ H : MuMPos 5, H.1 = {1, 6} ∧ H.1.card = 2 ∧ (∃ h ∈ H.1, 5 < h) ∧
      (∀ H', (mumFullDigraph 5).Adj H H' → @mumber 5 ⟨Nat.prime_five⟩ H' = H'.1.prod % 5) ∧
      (∀ H', (mumCompoundDigraph 5).Adj H H' →
        @mumberCompound 5 ⟨Nat.prime_five⟩ H' = H'.1.prod % 5) ∧
      @mumber 5 ⟨Nat.prime_five⟩ H = 1 ∧
      @mumberCompound 5 ⟨Nat.prime_five⟩ H = 1 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let H : MuMPos 5 :=
    ⟨{1, 6}, isValidMuMPos_five_pair (by decide) (by decide) (by decide) (by decide)⟩
  have hL : (([1, 6] : List ℕ) : Multiset ℕ) = H.1 := rfl
  have hgt : ∃ h ∈ H.1, 5 < h :=
    ⟨6, Multiset.mem_cons_of_mem (Multiset.mem_singleton_self 6), by decide⟩
  have hfull_check : (fullMovesList5 [1, 6]).all (fun L' ↦
      decide (mumberList5Fuel 35 L' = L'.prod % 5)) = true := by
    decide
  have hcomp_check : (compoundMovesList5 [1, 6]).all (fun L' ↦
      decide (mumberCompoundList5Fuel 35 L' = L'.prod % 5)) = true := by
    decide
  have hopt_full : ∀ H', (mumFullDigraph 5).Adj H H' →
      @mumber 5 ⟨Nat.prime_five⟩ H' = H'.1.prod % 5 := by
    intro H' hadj
    obtain ⟨L', hL', hLH'⟩ := mem_fullMovesList5_mpr hL hadj
    rw [List.all_eq_true] at hfull_check
    have hval := decide_eq_true_eq.mp (hfull_check L' hL')
    have hm := mumber_five_eq_fuel H' L' hLH' 35
      (list_lt_of_measure hL hLH' (five_pow_add_sum_lt_of_full hadj) (by decide))
    have hp : L'.prod = H'.1.prod := by rw [← hLH', Multiset.prod_coe]
    omega
  have hopt_comp : ∀ H', (mumCompoundDigraph 5).Adj H H' →
      @mumberCompound 5 ⟨Nat.prime_five⟩ H' = H'.1.prod % 5 := by
    intro H' hadj
    obtain ⟨L', hL', hLH'⟩ := mem_compoundMovesList5_mpr hL hadj
    rw [List.all_eq_true] at hcomp_check
    have hval := decide_eq_true_eq.mp (hcomp_check L' hL')
    have hm := mumberCompound_five_eq_fuel H' L' hLH' 35
      (list_lt_of_measure hL hLH' (five_pow_add_sum_lt_of_compound hadj) (by decide))
    have hp : L'.prod = H'.1.prod := by rw [← hLH', Multiset.prod_coe]
    omega
  refine ⟨H, rfl, by decide, hgt, hopt_full, hopt_comp, ?_, ?_⟩
  · exact (mumber_eq_prod_mod_of_gt 5 hgt hopt_full).trans (by decide)
  · exact (mumberCompound_eq_prod_mod_of_gt 5 hgt hopt_comp).trans (by decide)

/-- **Erratum 4 (Disjunctive Sum `(2, 2)` Counterexample).** In the disjunctive sum of two
single-heap `MuM_5` games, `(2, 2)` has `(2 * 2) % 5 = 4 ≠ 1`, yet its Grundy value is `0` and
it is a P-position. -/
theorem erratum_disjunctive_sum_two_two :
    ∃ h₂ : SingleHeap 5, h₂.1 = 2 ∧ (h₂.1 * h₂.1) % 5 = 4 ∧
      ((singleHeapMuMDigraph 5).cartSum (singleHeapMuMDigraph 5)).grundy
        (Digraph.cartSum_wellFounded_flip (singleHeapMuMDigraph_wellFounded_flip 5)
          (singleHeapMuMDigraph_wellFounded_flip 5))
        ((singleHeapMuMDigraph_isOutLocallyFinite 5).cartSum
          (singleHeapMuMDigraph_isOutLocallyFinite 5))
        (h₂, h₂) = 0 ∧
      ((singleHeapMuMDigraph 5).cartSum (singleHeapMuMDigraph 5)).IsPPosition
        (Digraph.cartSum_wellFounded_flip (singleHeapMuMDigraph_wellFounded_flip 5)
          (singleHeapMuMDigraph_wellFounded_flip 5))
        (h₂, h₂) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact ⟨⟨2, by decide, by decide⟩, rfl, by decide,
    by rw [grundy_singleHeap_cartSum]; decide,
    (isPPosition_singleHeap_cartSum_iff 5 ⟨2, by decide, by decide⟩ _).mpr rfl⟩

/-- **Erratum 4 (Disjunctive Sum `(2, 3)` Counterexample).** In the disjunctive sum of two
single-heap `MuM_5` games, `(2, 3)` has `(2 * 3) % 5 = 1`, yet its Grundy value is `3 ≠ 0`, it is
an N-position, and it moves to the P-position `(2, 2)`. -/
theorem erratum_disjunctive_sum_two_three :
    ∃ h₂ h₃ : SingleHeap 5, h₂.1 = 2 ∧ h₃.1 = 3 ∧ (h₂.1 * h₃.1) % 5 = 1 ∧
      ((singleHeapMuMDigraph 5).cartSum (singleHeapMuMDigraph 5)).grundy
        (Digraph.cartSum_wellFounded_flip (singleHeapMuMDigraph_wellFounded_flip 5)
          (singleHeapMuMDigraph_wellFounded_flip 5))
        ((singleHeapMuMDigraph_isOutLocallyFinite 5).cartSum
          (singleHeapMuMDigraph_isOutLocallyFinite 5))
        (h₂, h₃) = 3 ∧
      ((singleHeapMuMDigraph 5).cartSum (singleHeapMuMDigraph 5)).IsNPosition
        (Digraph.cartSum_wellFounded_flip (singleHeapMuMDigraph_wellFounded_flip 5)
          (singleHeapMuMDigraph_wellFounded_flip 5))
        (h₂, h₃) ∧
      ((singleHeapMuMDigraph 5).cartSum (singleHeapMuMDigraph 5)).Adj (h₂, h₃) (h₂, h₂) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  refine ⟨⟨2, by decide, by decide⟩, ⟨3, by decide, by decide⟩, rfl, rfl, by decide,
    by rw [grundy_singleHeap_cartSum]; decide, ?_,
    .inr ⟨rfl, ⟨1, by decide, by decide, by decide, rfl⟩⟩⟩
  rw [Digraph.isNPosition_iff_not_isPPosition, isPPosition_singleHeap_cartSum_iff]; decide

/-- **Erratum 4 (Non-Multiplicativity of `mumberCompound` under Multiset Union).** On `MuM_5`,
`H₁ = {1, 3}` has `mumberCompound = 3` and `H₂ = {3}` has `mumberCompound = 3`, yet their
multiset union `H₁ + H₂ = {1, 3, 3}` has `mumberCompound = 2 ≠ (3 * 3) % 5 = 4`. -/
theorem erratum_mumberCompound_not_multiplicative_on_union :
    ∃ H₁ H₂ H₁₂ : MuMPos 5,
      H₁.1 = {1, 3} ∧ H₂.1 = {3} ∧ H₁₂.1 = H₁.1 + H₂.1 ∧
      @mumberCompound 5 ⟨Nat.prime_five⟩ H₁ = 3 ∧
      @mumberCompound 5 ⟨Nat.prime_five⟩ H₂ = 3 ∧
      @mumberCompound 5 ⟨Nat.prime_five⟩ H₁₂ = 2 ∧
      @mumberCompound 5 ⟨Nat.prime_five⟩ H₁₂ ≠
        (@mumberCompound 5 ⟨Nat.prime_five⟩ H₁ * @mumberCompound 5 ⟨Nat.prime_five⟩ H₂) % 5 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let H₁ : MuMPos 5 :=
    ⟨{1, 3}, isValidMuMPos_five_pair (by decide) (by decide) (by decide) (by decide)⟩
  let h₃ : SingleHeap 5 := ⟨3, by decide, by decide⟩
  let H₂ : MuMPos 5 := h₃.toMuMPos
  let H₁₂ : MuMPos 5 :=
    ⟨H₁.1 + H₂.1, fun x hx ↦ (Multiset.mem_add.mp hx).elim (H₁.2 x) (H₂.2 x)⟩
  have hm1 : @mumberCompound 5 ⟨Nat.prime_five⟩ H₁ = 3 :=
    (mumberCompound_five_eq_fuel H₁ [1, 3] rfl 35 (by decide)).trans (by decide)
  have hm2 : @mumberCompound 5 ⟨Nat.prime_five⟩ H₂ = 3 :=
    (mumberCompound_singleHeap_eq 5 h₃).trans (by decide)
  have hL12 : (([1, 3, 3] : List ℕ) : Multiset ℕ) = H₁₂.1 := rfl
  have hm12 : @mumberCompound 5 ⟨Nat.prime_five⟩ H₁₂ = 2 :=
    (mumberCompound_five_eq_fuel H₁₂ [1, 3, 3] hL12 200 (by decide)).trans (by decide)
  refine ⟨H₁, H₂, H₁₂, rfl, rfl, rfl, hm1, hm2, hm12, ?_⟩
  rw [hm1, hm2, hm12]; decide

/-- **Erratum 4 (Universal Disproof of Multiplicative P-Position Rule on Disjunctive Sums).** -/
theorem not_isPPosition_singleHeap_cartSum_iff_prod_mod_eq_one :
    ¬ ∀ (p : ℕ) [Fact p.Prime] (h₁ h₂ : SingleHeap p),
      ((singleHeapMuMDigraph p).cartSum (singleHeapMuMDigraph p)).IsPPosition
        (Digraph.cartSum_wellFounded_flip (singleHeapMuMDigraph_wellFounded_flip p)
          (singleHeapMuMDigraph_wellFounded_flip p))
        (h₁, h₂) ↔ (h₁.1 * h₂.1) % p = 1 := by
  intro h
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨h₂, hh2, hprod, _, hP⟩ := erratum_disjunctive_sum_two_two
  have h1 : (h₂.1 * h₂.1) % 5 = 1 := (h 5 h₂ h₂).mp hP
  omega

/-! ### 3. Figures 1–2, Example 4.4, and Appendix A.1 (`p = 5`) -/

/-- **Figures 1 & 2 (`p = 5` Transition Graphs on `{a, b, 6}`).** For every 3-heap state
`{a, b, 6}` with `a, b ∈ {1, 2, 3, 4, 6}`, if `{a, b, 6}` is losing (`prodZMod = 1`) then it
has legal subtraction moves to every winning residue `r ∈ {2, 3, 4}`, and if it is winning
(`prodZMod ≠ 1`) then it has a legal subtraction move to residue `1`. -/
theorem fig_losing_and_winning_transitions_p5 :
    ∀ a ∈ ({1, 2, 3, 4, 6} : Finset ℕ), ∀ b ∈ ({1, 2, 3, 4, 6} : Finset ℕ),
      ∃ H : MuMPos 5, H.1 = {a, b, 6} ∧
        (H.prodZMod = 1 →
          ∀ r ∈ ({2, 3, 4} : Finset ℕ),
            ∃ H' : MuMPos 5, (mumSubDigraph 5).Adj H H' ∧ H'.1.prod % 5 = r) ∧
        (H.prodZMod ≠ 1 →
          ∃ H' : MuMPos 5, (mumSubDigraph 5).Adj H H' ∧ H'.1.prod % 5 = 1) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  intro a ha b hb
  have ha' : 1 ≤ a ∧ ¬ 5 ∣ a := by fin_cases ha <;> decide
  have hb' : 1 ≤ b ∧ ¬ 5 ∣ b := by fin_cases hb <;> decide
  let H : MuMPos 5 :=
    ⟨{a, b, 6}, isValidMuMPos_five_triple ha'.1 ha'.2 hb'.1 hb'.2 (by decide) (by decide)⟩
  have h6 : ∃ x ∈ H.1, 5 < x :=
    ⟨6, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self 6)),
      by decide⟩
  refine ⟨H, rfl, fun hP1 r hr ↦ ?_, fun hPn1 ↦ ?_⟩
  · have hmod1 : H.1.prod % 5 = 1 := (prodZMod_five_eq_one_iff H).mp hP1
    exact (mumSubDigraph_options_prod_mod 5 h6 r).mpr (by rw [hmod1]; fin_cases hr <;> decide)
  · obtain ⟨H', hadj, hP'⟩ := winning_to_losing hPn1 h6
    exact ⟨H', hadj, (prodZMod_five_eq_one_iff H').mp hP'⟩

/-- **Erratum 3 on Figures 1 & 2 (`{2, 2, 6}` and `{2, 3, 6}`).** Although Figures 1–2 label
`{2, 2, 6}` with `Mex = 3` and `{2, 3, 6}` with `Mex = 0` (matching classical Grundy values), in
`mumFullDigraph 5` the repaired mumber gives `mumber 5 {2, 2, 6} = 1 ≠ 4` and
`mumber 5 {2, 3, 6} = 4 ≠ 1`. -/
theorem erratum_fig_two_two_six_mumber :
    ∃ H₂₂₆ H₂₃₆ : MuMPos 5,
      H₂₂₆.1 = {2, 2, 6} ∧ H₂₃₆.1 = {2, 3, 6} ∧
      H₂₂₆.1.prod % 5 = 4 ∧ @mumber 5 ⟨Nat.prime_five⟩ H₂₂₆ = 1 ∧
      @mumber 5 ⟨Nat.prime_five⟩ H₂₂₆ ≠ 4 ∧
      H₂₃₆.1.prod % 5 = 1 ∧ @mumber 5 ⟨Nat.prime_five⟩ H₂₃₆ = 4 ∧
      @mumber 5 ⟨Nat.prime_five⟩ H₂₃₆ ≠ 1 := by
  let H₂₂₆ : MuMPos 5 :=
    ⟨{2, 2, 6}, by refine isValidMuMPos_five_triple ?_ ?_ ?_ ?_ ?_ ?_ <;> decide⟩
  let H₂₃₆ : MuMPos 5 :=
    ⟨{2, 3, 6}, by refine isValidMuMPos_five_triple ?_ ?_ ?_ ?_ ?_ ?_ <;> decide⟩
  exact ⟨H₂₂₆, H₂₃₆, rfl, rfl, by decide,
    (mumber_five_eq_fuel H₂₂₆ [2, 2, 6] rfl 200 (by decide)).trans (by decide),
    by rw [mumber_five_eq_fuel H₂₂₆ [2, 2, 6] rfl 200 (by decide)]; decide, by decide,
    (mumber_five_eq_fuel H₂₃₆ [2, 3, 6] rfl 200 (by decide)).trans (by decide),
    by rw [mumber_five_eq_fuel H₂₃₆ [2, 3, 6] rfl 200 (by decide)]; decide⟩

/-- **Example 4.4 (`p = 5` Single-Heap Grundy Values and Mumbers).** Verifies the single-heap
Grundy values `G(h) = h % 5 - 1` and mumbers `MM(h) = h % 5` for `h ∈ {1, 2, 3, 4, 6, 7}` (noting
`5 ∣ 5` excludes `h = 5` from valid `MuM_5` heaps). -/
theorem example_four_four_p5_values :
    5 ∣ 5 ∧
    ∃ h₁ h₂ h₃ h₄ h₆ h₇ : SingleHeap 5,
      h₁.1 = 1 ∧ h₂.1 = 2 ∧ h₃.1 = 3 ∧ h₄.1 = 4 ∧ h₆.1 = 6 ∧ h₇.1 = 7 ∧
      (singleHeapMuMDigraph 5).grundy (singleHeapMuMDigraph_wellFounded_flip 5)
        (singleHeapMuMDigraph_isOutLocallyFinite 5) h₁ = 0 ∧
      (singleHeapMuMDigraph 5).grundy (singleHeapMuMDigraph_wellFounded_flip 5)
        (singleHeapMuMDigraph_isOutLocallyFinite 5) h₂ = 1 ∧
      (singleHeapMuMDigraph 5).grundy (singleHeapMuMDigraph_wellFounded_flip 5)
        (singleHeapMuMDigraph_isOutLocallyFinite 5) h₃ = 2 ∧
      (singleHeapMuMDigraph 5).grundy (singleHeapMuMDigraph_wellFounded_flip 5)
        (singleHeapMuMDigraph_isOutLocallyFinite 5) h₄ = 3 ∧
      (singleHeapMuMDigraph 5).grundy (singleHeapMuMDigraph_wellFounded_flip 5)
        (singleHeapMuMDigraph_isOutLocallyFinite 5) h₆ = 0 ∧
      (singleHeapMuMDigraph 5).grundy (singleHeapMuMDigraph_wellFounded_flip 5)
        (singleHeapMuMDigraph_isOutLocallyFinite 5) h₇ = 1 ∧
      @mumber 5 ⟨Nat.prime_five⟩ h₁.toMuMPos = 1 ∧
      @mumber 5 ⟨Nat.prime_five⟩ h₂.toMuMPos = 2 ∧
      @mumber 5 ⟨Nat.prime_five⟩ h₃.toMuMPos = 3 ∧
      @mumber 5 ⟨Nat.prime_five⟩ h₄.toMuMPos = 4 ∧
      @mumber 5 ⟨Nat.prime_five⟩ h₆.toMuMPos = 1 ∧
      @mumber 5 ⟨Nat.prime_five⟩ h₇.toMuMPos = 2 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  refine ⟨dvd_refl 5, ⟨1, by decide, by decide⟩, ⟨2, by decide, by decide⟩,
    ⟨3, by decide, by decide⟩, ⟨4, by decide, by decide⟩, ⟨6, by decide, by decide⟩,
    ⟨7, by decide, by decide⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp only [grundy_singleHeap_eq, mumber_singleHeap_eq]; decide

/-- **Example 4.4 (`translatedSubDigraph 4` on `h = 1, ..., 7`).** Verifies that the translated
single-heap subtraction game `translatedSubDigraph 4` has Grundy value `(h - 1) % 5` equal to
`0, 1, 2, 3, 4, 0, 1` for `h = 1, 2, 3, 4, 5, 6, 7`. -/
theorem example_four_four_translatedSub_all_seven_rows :
    ∀ row ∈ ([(1, 0), (2, 1), (3, 2), (4, 3), (5, 4), (6, 0), (7, 1)] : List (ℕ × ℕ)),
      ∃ h : {x : ℕ // 1 ≤ x}, h.1 = row.1 ∧
        (translatedSubDigraph 4).grundy (translatedSubDigraph_wellFounded_flip 4)
          (translatedSubDigraph_isOutLocallyFinite 4) h = (h.1 - 1) % 5 ∧
        (translatedSubDigraph 4).grundy (translatedSubDigraph_wellFounded_flip 4)
          (translatedSubDigraph_isOutLocallyFinite 4) h = row.2 := by
  intro row hrow
  rcases List.mem_cons.mp hrow with rfl | hrow
  · exact ⟨⟨1, by decide⟩, rfl, grundy_translatedSubDigraph_eq 4 _,
      (grundy_translatedSubDigraph_eq 4 _).trans (by decide)⟩
  rcases List.mem_cons.mp hrow with rfl | hrow
  · exact ⟨⟨2, by decide⟩, rfl, grundy_translatedSubDigraph_eq 4 _,
      (grundy_translatedSubDigraph_eq 4 _).trans (by decide)⟩
  rcases List.mem_cons.mp hrow with rfl | hrow
  · exact ⟨⟨3, by decide⟩, rfl, grundy_translatedSubDigraph_eq 4 _,
      (grundy_translatedSubDigraph_eq 4 _).trans (by decide)⟩
  rcases List.mem_cons.mp hrow with rfl | hrow
  · exact ⟨⟨4, by decide⟩, rfl, grundy_translatedSubDigraph_eq 4 _,
      (grundy_translatedSubDigraph_eq 4 _).trans (by decide)⟩
  rcases List.mem_cons.mp hrow with rfl | hrow
  · exact ⟨⟨5, by decide⟩, rfl, grundy_translatedSubDigraph_eq 4 _,
      (grundy_translatedSubDigraph_eq 4 _).trans (by decide)⟩
  rcases List.mem_cons.mp hrow with rfl | hrow
  · exact ⟨⟨6, by decide⟩, rfl, grundy_translatedSubDigraph_eq 4 _,
      (grundy_translatedSubDigraph_eq 4 _).trans (by decide)⟩
  rcases List.mem_singleton.mp hrow with rfl
  exact ⟨⟨7, by decide⟩, rfl, grundy_translatedSubDigraph_eq 4 _,
    (grundy_translatedSubDigraph_eq 4 _).trans (by decide)⟩

/-- The 15 three-heap rows `(a, b, prod, prodMod5, G)` of Appendix A.1 (Table 3) with exact
recursive `mumCompoundDigraph 5` Grundy values (`{3, 3, 6}` has `1` instead of `3` and
`{3, 4, 6}` has `4` instead of `1` as printed in Table 3). -/
def table3Rows : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(1, 1, 6, 1, 0), (1, 2, 12, 2, 1), (1, 3, 18, 3, 2), (1, 4, 24, 4, 3), (1, 6, 36, 1, 0),
   (2, 2, 24, 4, 3), (2, 3, 36, 1, 0), (2, 4, 48, 3, 2), (2, 6, 72, 2, 1), (3, 3, 54, 4, 1),
   (3, 4, 72, 2, 4), (3, 6, 108, 3, 2), (4, 4, 96, 1, 0), (4, 6, 144, 4, 3), (6, 6, 216, 1, 0)]

/-- **Appendix A.1 (Table 3 Top 5 Single-Heap Residue-Class Rows, `p = 5`).** Verifies that for
every residue `r ∈ {1, 2, 3, 4}` and `k < 13`, `h = r + 5 * k` is a valid `SingleHeap 5` with
Grundy value `r - 1`, `mumber = r`, and `mumberCompound = r`, while for every `k < 12`,
`5 * (k + 1)` is divisible by `5` (excluded from `MuM_5`) yet has `translatedSubDigraph 4` Grundy
value `4`. -/
theorem appendix_table3_single_heap_classes :
    (∀ r ∈ ({1, 2, 3, 4} : Finset ℕ), ∀ k < 13,
      ∃ h : SingleHeap 5, h.1 = r + 5 * k ∧
        (singleHeapMuMDigraph 5).grundy (singleHeapMuMDigraph_wellFounded_flip 5)
          (singleHeapMuMDigraph_isOutLocallyFinite 5) h = r - 1 ∧
        @mumber 5 ⟨Nat.prime_five⟩ h.toMuMPos = r ∧
        @mumberCompound 5 ⟨Nat.prime_five⟩ h.toMuMPos = r) ∧
    (∀ k < 12,
      5 ∣ (5 * (k + 1)) ∧
      ∃ h : {x : ℕ // 1 ≤ x}, h.1 = 5 * (k + 1) ∧
        (translatedSubDigraph 4).grundy (translatedSubDigraph_wellFounded_flip 4)
          (translatedSubDigraph_isOutLocallyFinite 4) h = 4) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  refine ⟨fun r hr k _ ↦ ?_, fun k _ ↦ ?_⟩
  · have hr1 : 1 ≤ r := by fin_cases hr <;> decide
    have hr5 : r < 5 := by fin_cases hr <;> decide
    have hndvd : ¬ 5 ∣ (r + 5 * k) := by omega
    let h : SingleHeap 5 := ⟨r + 5 * k, by omega, hndvd⟩
    have hmod : h.1 % 5 = r := by
      change (r + 5 * k) % 5 = r
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr5]
    refine ⟨h, rfl, ?_, ?_, ?_⟩
    · rw [grundy_singleHeap_eq, hmod]
    · rw [mumber_singleHeap_eq, hmod]
    · rw [mumberCompound_singleHeap_eq, hmod]
  · refine ⟨⟨k + 1, rfl⟩, ⟨5 * (k + 1), by omega⟩, rfl, ?_⟩
    rw [grundy_translatedSubDigraph_eq]
    have hsub : 5 * (k + 1) - 1 = 4 + 5 * k := by omega
    rw [hsub, Nat.add_mul_mod_self_left]

/-- **Appendix A.1 (Table 3 Recursive Mex Verification, `p = 5`).** Verifies all 15 three-heap
rows `{a, b, 6}` of Table 3: heap product, product modulo `5`, and exact classical Grundy value in
`mumCompoundDigraph 5`. -/
theorem appendix_mex_table_p5 :
    ∀ row ∈ table3Rows,
      ∃ H : MuMPos 5, H.1 = {row.1, row.2.1, 6} ∧
        H.1.prod = row.2.2.1 ∧ H.1.prod % 5 = row.2.2.2.1 ∧
        (mumCompoundDigraph 5).grundy (@mumCompoundDigraph_wellFounded_flip 5 ⟨Nat.prime_five⟩)
          (mumCompoundDigraph_isOutLocallyFinite 5) H = row.2.2.2.2 := by
  have hcheck : table3Rows.all (fun row ↦
      decide (1 ≤ row.1 ∧ ¬ 5 ∣ row.1 ∧ 1 ≤ row.2.1 ∧ ¬ 5 ∣ row.2.1 ∧
        row.1 ≤ 6 ∧ row.2.1 ≤ 6 ∧
        ([row.1, row.2.1, 6] : List ℕ).prod = row.2.2.1 ∧
        ([row.1, row.2.1, 6] : List ℕ).prod % 5 = row.2.2.2.1 ∧
        grundyCompoundMemo5Fuel small3Memo5 150 [row.1, row.2.1, 6] = row.2.2.2.2)) = true := by
    decide
  intro row hrow; rw [List.all_eq_true] at hcheck
  have hrow' := hcheck row hrow; simp only [decide_eq_true_eq] at hrow'
  rcases hrow' with ⟨ha1, ha5, hb1, hb5, hle1, hle2, hprod, hmod, hg⟩
  let H : MuMPos 5 :=
    ⟨{row.1, row.2.1, 6}, isValidMuMPos_five_triple ha1 ha5 hb1 hb5 (by decide) (by decide)⟩
  have hlt : 5 ^ ([row.1, row.2.1, 6] : List ℕ).length + ([row.1, row.2.1, 6] : List ℕ).sum < 150 :=
    by change 5 ^ 3 + (row.1 + (row.2.1 + (6 + 0))) < 150; omega
  refine ⟨H, rfl, hprod, hmod, ?_⟩
  rw [grundy_compound_five_eq_fuel small3Memo5 small3Memo5_sound H [row.1, row.2.1, 6] rfl 150 hlt]
  exact hg

/-- **Erratum 5 (Appendix A.1 Table 3, Rows `{3, 3, 6}` and `{3, 4, 6}`).** In
`mumCompoundDigraph 5`, `{3, 3, 6}` (`prod = 54`, `prod % 5 = 4`) has classical Grundy value `1`
rather than `3` (because `{3, 3, 3}` consolidates to `{27}`, giving `G({3, 3, 3}) = 4`), and
consequently `{3, 4, 6}` (`prod = 72`, `prod % 5 = 2`) has classical Grundy value `4` rather
than `1`. -/
theorem erratum_table3_three_three_six_grundy :
    ∃ H₁ H₂ : MuMPos 5,
      H₁.1 = {3, 3, 6} ∧ H₁.1.prod = 54 ∧ H₁.1.prod % 5 = 4 ∧
      (mumCompoundDigraph 5).grundy (@mumCompoundDigraph_wellFounded_flip 5 ⟨Nat.prime_five⟩)
        (mumCompoundDigraph_isOutLocallyFinite 5) H₁ = 1 ∧
      (mumCompoundDigraph 5).grundy (@mumCompoundDigraph_wellFounded_flip 5 ⟨Nat.prime_five⟩)
        (mumCompoundDigraph_isOutLocallyFinite 5) H₁ ≠ 3 ∧
      H₂.1 = {3, 4, 6} ∧ H₂.1.prod = 72 ∧ H₂.1.prod % 5 = 2 ∧
      (mumCompoundDigraph 5).grundy (@mumCompoundDigraph_wellFounded_flip 5 ⟨Nat.prime_five⟩)
        (mumCompoundDigraph_isOutLocallyFinite 5) H₂ = 4 ∧
      (mumCompoundDigraph 5).grundy (@mumCompoundDigraph_wellFounded_flip 5 ⟨Nat.prime_five⟩)
        (mumCompoundDigraph_isOutLocallyFinite 5) H₂ ≠ 1 := by
  let H₁ : MuMPos 5 := ⟨{3, 3, 6}, by refine isValidMuMPos_five_triple ?_ ?_ ?_ ?_ ?_ ?_ <;> decide⟩
  let H₂ : MuMPos 5 := ⟨{3, 4, 6}, by refine isValidMuMPos_five_triple ?_ ?_ ?_ ?_ ?_ ?_ <;> decide⟩
  have hg1 := (grundy_compound_five_eq_fuel small3Memo5 small3Memo5_sound H₁ [3, 3, 6] rfl 150
    (by decide)).trans (by decide : grundyCompoundMemo5Fuel small3Memo5 150 [3, 3, 6] = 1)
  have hg2 := (grundy_compound_five_eq_fuel small3Memo5 small3Memo5_sound H₂ [3, 4, 6] rfl 150
    (by decide)).trans (by decide : grundyCompoundMemo5Fuel small3Memo5 150 [3, 4, 6] = 4)
  exact ⟨H₁, H₂, rfl, by decide, by decide, hg1, by rw [hg1]; decide,
    rfl, by decide, by decide, hg2, by rw [hg2]; decide⟩

attribute [nolint defsWithUnderscore]
  mexPNZList5 mexListAux subMovesList5 isStrandedList5 fullMovesList5 compoundMovesList5
  mumberList5Fuel mumberCompoundList5Fuel insertNat5 sortNat5 lookupMemo5
  grundyCompoundMemo5Fuel small3Memo5 table3Rows

end

end Papers.arxiv_2507_08830
