module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Wolnik, Anna Nenca, Pedro Paulo
   Balbi, Bernard De Baets, "Cellular automata can really solve the parity problem",
   arXiv:2501.08684, https://arxiv.org/abs/2501.08684. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08684.Defs

/-!
# Parity Conservation and Fixed Points of the Corrected BFO Rule

This module proves the two foundational global properties of the corrected radius-4 BFO cellular
automaton rule `bfoRule`: parity conservation over arbitrary cyclic grids (`ZMod n`) and the
characterization of its fixed points on odd-length grids as precisely the homogeneous
configurations, together with sharpness on even-length grids and auxiliary transition-image lemmas.

## Main declarations

* `Papers.arxiv_2501_08684.bfo_at_pairwise_disjoint`: pairwise disjointness of the twelve active
  transitions `at1`..`at12` on every 9-cell window.
* `Papers.arxiv_2501_08684.bfoFlip_zmod2_eq_sum`: expression of the `ZMod 2` indicator of
  `bfoFlip` as the sum of the `ZMod 2` indicators of `at1`..`at12`.
* `Papers.arxiv_2501_08684.bfo_parity`,
  `Papers.arxiv_2501_08684.bfo_parity_iterate`,
  `Papers.arxiv_2501_08684.parityBool_bfoRule_iterate`: conservation of `parity` and
  `parityBool` under `bfoRule` and its iterates.
* `Papers.arxiv_2501_08684.bfo_fixed_point_iff`,
  `Papers.arxiv_2501_08684.exists_bfoRule_ne_of_not_isHomogeneous`: fixed-point
  characterization of `bfoRule` on odd-length cyclic grids.
* `Papers.arxiv_2501_08684.not_bfo_fixed_point_even_witness`: explicit 2-cell non-homogeneous
  fixed point witnessing the necessity of the odd-length hypothesis.
* `Papers.arxiv_2501_08684.bfoRule_eq_true_of_false`,
  `Papers.arxiv_2501_08684.bfoRule_eq_false_of_true`,
  `Papers.arxiv_2501_08684.hasD78b_step_hasD56r`,
  `Papers.arxiv_2501_08684.hasD911_step_values`: active-transition flip classifications and
  one-step domain-image lemmas.

## Source correspondence

Corresponds to Section 2 (`\label{thm:BFO1}`, Table `\label{tab}`,
Table `\label{tab-2}`) and Section 4 (Table `\label{tab-3}`) of
`cellular_automata_can_really_solve_the_parity_problem_ver2.tex` (`arXiv:2501.08684`):

- Pairwise disjointness of `T₁, …, T₁₂` in Table `\label{tab}`: `bfo_at_pairwise_disjoint` and
  `bfoFlip_zmod2_eq_sum`.
- Theorem `\label{thm:BFO1}`: `bfo_parity`, `bfo_parity_iterate`, `parityBool_bfoRule_iterate`.
- Theorem `\label{thm:BFO2}`: `bfo_fixed_point_iff`, `exists_bfoRule_ne_of_not_isHomogeneous`,
  with even-length counterexample `not_bfo_fixed_point_even_witness`.
- Auxiliary Table `\label{tab}`, Table `\label{tab-2}`, and Table `\label{tab-3}` step lemmas:
  `bfoRule_eq_true_of_false`, `bfoRule_eq_false_of_true`, `hasD78b_step_hasD56r`,
  `hasD911_step_values`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_08684

/-! ### Pairwise disjointness and `ZMod 2` indicator decomposition -/

section PairwiseDisjoint

/-- Any two distinct active transitions among `at1`..`at12` cannot fire simultaneously on the same
9-cell window `w`. -/
theorem bfo_at_pairwise_disjoint (w : Fin 9 → Bool) :
    [at1 w, at2 w, at3 w, at4 w, at5 w, at6 w,
      at7 w, at8 w, at9 w, at10 w, at11 w, at12 w].Pairwise
      (fun a b ↦ ¬ (a = true ∧ b = true)) := by
  simp only [at1_def, at2_def, at3_def, at4_def, at5_def, at6_def,
    at7_def, at8_def, at9_def, at10_def, at11_def, at12_def]
  cases w 4 <;> cases w 3 <;> cases w 5 <;>
    cases w 2 <;> cases w 1 <;> cases w 6 <;>
    simp

private theorem zmod2_ite_foldl_or (l : List Bool) (a : Bool)
    (hl : (a :: l).Pairwise (fun x y ↦ ¬ (x = true ∧ y = true))) :
    (if l.foldl (· || ·) a then (1 : ZMod 2) else 0) =
      (if a then (1 : ZMod 2) else 0) +
        (l.map fun b ↦ if b then (1 : ZMod 2) else 0).sum := by
  induction l generalizing a with
  | nil => simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]; rfl
  | cons b t ih =>
    rw [List.pairwise_cons] at hl
    rcases hl with ⟨ha_bt, hbt⟩
    have hab : ¬ (a = true ∧ b = true) := ha_bt b List.mem_cons_self
    have hstep : (if (a || b) then (1 : ZMod 2) else 0) =
        (if a then 1 else 0) + (if b then 1 else 0) := by
      cases a <;> cases b <;> simp_all
    have hpair : ((a || b) :: t).Pairwise (fun x y ↦ ¬ (x = true ∧ y = true)) := by
      rw [List.pairwise_cons]
      refine ⟨fun y hy ↦ ?_, (List.pairwise_cons.mp hbt).2⟩
      intro ⟨hab', hy'⟩
      rcases Bool.or_eq_true _ _ |>.mp hab' with rfl | rfl
      · exact ha_bt y (List.mem_cons_of_mem b hy) ⟨rfl, hy'⟩
      · exact (List.pairwise_cons.mp hbt).1 y hy ⟨rfl, hy'⟩
    rw [List.foldl_cons, ih (a || b) hpair, hstep, List.map_cons, List.sum_cons, add_assoc]

/-- The `ZMod 2` indicator of `bfoFlip w` equals the sum of the `ZMod 2` indicators of
`at1 w`..`at12 w`. -/
theorem bfoFlip_zmod2_eq_sum (w : Fin 9 → Bool) :
    (if bfoFlip w then (1 : ZMod 2) else 0) =
      (if at1 w then (1 : ZMod 2) else 0) + (if at2 w then 1 else 0) +
        (if at3 w then 1 else 0) + (if at4 w then 1 else 0) +
        (if at5 w then 1 else 0) + (if at6 w then 1 else 0) +
        (if at7 w then 1 else 0) + (if at8 w then 1 else 0) +
        (if at9 w then 1 else 0) + (if at10 w then 1 else 0) +
        (if at11 w then 1 else 0) + (if at12 w then 1 else 0) := by
  rw [bfoFlip_def]
  have h := zmod2_ite_foldl_or
    [at2 w, at3 w, at4 w, at5 w, at6 w, at7 w, at8 w, at9 w, at10 w, at11 w, at12 w]
    (at1 w) (bfo_at_pairwise_disjoint w)
  change (if [at2 w, at3 w, at4 w, at5 w, at6 w, at7 w, at8 w, at9 w, at10 w, at11 w, at12 w].foldl
    (· || ·) (at1 w) then (1 : ZMod 2) else 0) = _
  rw [h]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  ring

end PairwiseDisjoint

/-! ### Parity preservation -/

section ParityConservation

private theorem zmod2_ite_xor (a b : Bool) :
    (if xor a b then (1 : ZMod 2) else 0) =
      (if a then (1 : ZMod 2) else 0) + (if b then 1 else 0) := by
  cases a <;> cases b <;> decide

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private theorem zmod_sum_shift {n : ℕ} [NeZero n] (f : ZMod n → ZMod 2) (c : ZMod n) :
    (∑ i : ZMod n, f (i + c)) = ∑ i : ZMod n, f i :=
  Fintype.sum_equiv (Equiv.addRight c) _ f (fun _ ↦ rfl)

private theorem at2_cyclicWindow_add_one {n : ℕ} (x : Config n) (i : ZMod n) :
    at2 (cyclicWindow 4 x (i + 1)) = at1 (cyclicWindow 4 x i) := by
  rw [at2_cyclicWindow, at1_cyclicWindow]
  have e1 : i + 1 - 4 = i - 3 := by ring
  have e2 : i + 1 - 3 = i - 2 := by ring
  have e3 : i + 1 - 2 = i - 1 := by ring
  have e4 : i + 1 - 1 = i := by ring
  rw [e1, e2, e3, e4]

private theorem at4_cyclicWindow_add_one {n : ℕ} (x : Config n) (i : ZMod n) :
    at4 (cyclicWindow 4 x (i + 1)) = at3 (cyclicWindow 4 x i) := by
  rw [at4_cyclicWindow, at3_cyclicWindow]
  have e1 : i + 1 - 4 = i - 3 := by ring
  have e2 : i + 1 - 3 = i - 2 := by ring
  have e3 : i + 1 - 2 = i - 1 := by ring
  have e4 : i + 1 - 1 = i := by ring
  rw [e1, e2, e3, e4]

private theorem at6_cyclicWindow_add_one {n : ℕ} (x : Config n) (i : ZMod n) :
    at6 (cyclicWindow 4 x (i + 1)) = at5 (cyclicWindow 4 x i) := by
  rw [at6_cyclicWindow, at5_cyclicWindow]
  have e1 : i + 1 - 2 = i - 1 := by ring
  have e2 : i + 1 - 1 = i := by ring
  have e3 : i + 1 + 1 = i + 2 := by ring
  rw [e1, e2, e3]

private theorem at8_cyclicWindow_sub_one {n : ℕ} (x : Config n) (i : ZMod n) :
    at8 (cyclicWindow 4 x (i - 1)) = at7 (cyclicWindow 4 x i) := by
  rw [at8_cyclicWindow, at7_cyclicWindow]
  have e1 : i - 1 - 2 = i - 3 := by ring
  have e2 : i - 1 - 1 = i - 2 := by ring
  have e3 : i - 1 + 1 = i := by ring
  have e4 : i - 1 + 2 = i + 1 := by ring
  have e5 : i - 1 + 3 = i + 2 := by ring
  rw [e1, e2, e3, e4, e5]

private theorem zmod2_at9_eq_at10_add_at11_add_at12 {n : ℕ} (x : Config n) (i : ZMod n) :
    (if at9 (cyclicWindow 4 x i) then (1 : ZMod 2) else 0) =
      (if at10 (cyclicWindow 4 x (i + 3)) then 1 else 0) +
        (if at11 (cyclicWindow 4 x (i + 3)) then 1 else 0) +
        (if at12 (cyclicWindow 4 x (i + 1)) then 1 else 0) := by
  rw [at9_cyclicWindow, at10_cyclicWindow, at11_cyclicWindow, at12_cyclicWindow]
  have e1 : i + 3 - 4 = i - 1 := by ring
  have e2 : i + 3 - 3 = i := by ring
  have e3 : i + 3 - 2 = i + 1 := by ring
  have e4 : i + 3 - 1 = i + 2 := by ring
  have e5 : i + 3 + 1 = i + 4 := by ring
  have e6 : i + 3 + 2 = i + 5 := by ring
  have f1 : i + 1 - 2 = i - 1 := by ring
  have f2 : i + 1 - 1 = i := by ring
  have f3 : i + 1 + 1 = i + 2 := by ring
  have f4 : i + 1 + 2 = i + 3 := by ring
  have f5 : i + 1 + 3 = i + 4 := by ring
  have f6 : i + 1 + 4 = i + 5 := by ring
  rw [e1, e2, e3, e4, e5, e6, f1, f2, f3, f4, f5, f6]
  cases x (i + 4) <;> cases x (i + 5) <;> simp [Bool.and_assoc]

private theorem sum_bfoFlip_eq_zero {n : ℕ} [NeZero n] (x : Config n) :
    (∑ i : ZMod n, if bfoFlip (cyclicWindow 4 x i) then (1 : ZMod 2) else 0) = 0 := by
  simp only [bfoFlip_zmod2_eq_sum]
  simp only [Finset.sum_add_distrib]
  have h12 : (∑ i : ZMod n, if at2 (cyclicWindow 4 x i) then (1 : ZMod 2) else 0) =
      ∑ i : ZMod n, if at1 (cyclicWindow 4 x i) then 1 else 0 := by
    rw [← zmod_sum_shift (fun j ↦ if at2 (cyclicWindow 4 x j) then (1 : ZMod 2) else 0) 1]
    simp only [at2_cyclicWindow_add_one]
  have h34 : (∑ i : ZMod n, if at4 (cyclicWindow 4 x i) then (1 : ZMod 2) else 0) =
      ∑ i : ZMod n, if at3 (cyclicWindow 4 x i) then 1 else 0 := by
    rw [← zmod_sum_shift (fun j ↦ if at4 (cyclicWindow 4 x j) then (1 : ZMod 2) else 0) 1]
    simp only [at4_cyclicWindow_add_one]
  have h56 : (∑ i : ZMod n, if at6 (cyclicWindow 4 x i) then (1 : ZMod 2) else 0) =
      ∑ i : ZMod n, if at5 (cyclicWindow 4 x i) then 1 else 0 := by
    rw [← zmod_sum_shift (fun j ↦ if at6 (cyclicWindow 4 x j) then (1 : ZMod 2) else 0) 1]
    simp only [at6_cyclicWindow_add_one]
  have h78 : (∑ i : ZMod n, if at8 (cyclicWindow 4 x i) then (1 : ZMod 2) else 0) =
      ∑ i : ZMod n, if at7 (cyclicWindow 4 x i) then 1 else 0 := by
    rw [← zmod_sum_shift (fun j ↦ if at8 (cyclicWindow 4 x j) then (1 : ZMod 2) else 0) (-1)]
    simp only [← sub_eq_add_neg, at8_cyclicWindow_sub_one]
  have h10 : (∑ i : ZMod n, if at10 (cyclicWindow 4 x i) then (1 : ZMod 2) else 0) =
      ∑ i : ZMod n, if at10 (cyclicWindow 4 x (i + 3)) then 1 else 0 :=
    (zmod_sum_shift (fun j ↦ if at10 (cyclicWindow 4 x j) then (1 : ZMod 2) else 0) 3).symm
  have h11 : (∑ i : ZMod n, if at11 (cyclicWindow 4 x i) then (1 : ZMod 2) else 0) =
      ∑ i : ZMod n, if at11 (cyclicWindow 4 x (i + 3)) then 1 else 0 :=
    (zmod_sum_shift (fun j ↦ if at11 (cyclicWindow 4 x j) then (1 : ZMod 2) else 0) 3).symm
  have h12' : (∑ i : ZMod n, if at12 (cyclicWindow 4 x i) then (1 : ZMod 2) else 0) =
      ∑ i : ZMod n, if at12 (cyclicWindow 4 x (i + 1)) then 1 else 0 :=
    (zmod_sum_shift (fun j ↦ if at12 (cyclicWindow 4 x j) then (1 : ZMod 2) else 0) 1).symm
  have h9_12 :
      (∑ i : ZMod n, if at10 (cyclicWindow 4 x (i + 3)) then (1 : ZMod 2) else 0) +
          (∑ i : ZMod n, if at11 (cyclicWindow 4 x (i + 3)) then 1 else 0) +
          (∑ i : ZMod n, if at12 (cyclicWindow 4 x (i + 1)) then 1 else 0) =
        ∑ i : ZMod n, if at9 (cyclicWindow 4 x i) then 1 else 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (zmod2_at9_eq_at10_add_at11_add_at12 x i).symm
  rw [h12, h34, h56, h78, h10, h11, h12']
  have s1 := zmod2_add_self (∑ i : ZMod n, if at1 (cyclicWindow 4 x i) then (1 : ZMod 2) else 0)
  have s3 := zmod2_add_self (∑ i : ZMod n, if at3 (cyclicWindow 4 x i) then (1 : ZMod 2) else 0)
  have s5 := zmod2_add_self (∑ i : ZMod n, if at5 (cyclicWindow 4 x i) then (1 : ZMod 2) else 0)
  have s7 := zmod2_add_self (∑ i : ZMod n, if at7 (cyclicWindow 4 x i) then (1 : ZMod 2) else 0)
  have s9 := zmod2_add_self (∑ i : ZMod n, if at9 (cyclicWindow 4 x i) then (1 : ZMod 2) else 0)
  set S1 := ∑ i : ZMod n, if at1 (cyclicWindow 4 x i) then (1 : ZMod 2) else 0
  set S3 := ∑ i : ZMod n, if at3 (cyclicWindow 4 x i) then (1 : ZMod 2) else 0
  set S5 := ∑ i : ZMod n, if at5 (cyclicWindow 4 x i) then (1 : ZMod 2) else 0
  set S7 := ∑ i : ZMod n, if at7 (cyclicWindow 4 x i) then (1 : ZMod 2) else 0
  set S9 := ∑ i : ZMod n, if at9 (cyclicWindow 4 x i) then (1 : ZMod 2) else 0
  set S10 := ∑ i : ZMod n, if at10 (cyclicWindow 4 x (i + 3)) then (1 : ZMod 2) else 0
  set S11 := ∑ i : ZMod n, if at11 (cyclicWindow 4 x (i + 3)) then (1 : ZMod 2) else 0
  set S12 := ∑ i : ZMod n, if at12 (cyclicWindow 4 x (i + 1)) then (1 : ZMod 2) else 0
  calc
    S1 + S1 + S3 + S3 + S5 + S5 + S7 + S7 + S9 + S10 + S11 + S12
      = (S1 + S1) + (S3 + S3) + (S5 + S5) + (S7 + S7) + (S9 + (S10 + S11 + S12)) := by ring
    _ = 0 + 0 + 0 + 0 + (S9 + S9) := by rw [s1, s3, s5, s7, h9_12]
    _ = 0 := by rw [s9]; ring

/-- The corrected BFO rule preserves the `ZMod 2` parity of any cyclic configuration. -/
theorem bfo_parity {n : ℕ} [NeZero n] (x : Config n) : parity (bfoRule x) = parity x := by
  rw [parity_def, parity_def]
  simp only [bfoRule_eq_xor, zmod2_ite_xor, Finset.sum_add_distrib]
  rw [sum_bfoFlip_eq_zero, add_zero]

/-- Every iterate of the corrected BFO rule preserves the `ZMod 2` parity of any cyclic
configuration. -/
theorem bfo_parity_iterate {n : ℕ} [NeZero n] (t : ℕ) (x : Config n) :
    parity ((bfoRule)^[t] x) = parity x := by
  induction t with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', bfo_parity, ih]

/-- Every iterate of the corrected BFO rule preserves the Boolean parity of any cyclic
configuration. -/
theorem parityBool_bfoRule_iterate {n : ℕ} [NeZero n] (t : ℕ) (x : Config n) :
    parityBool ((bfoRule)^[t] x) = parityBool x := by
  rw [parityBool_def, parityBool_def, bfo_parity_iterate]

end ParityConservation

/-! ### Fixed-point characterization on odd-length grids -/

section FixedPoints

private theorem bfoFlip_of_at1 {n : ℕ} {x : Config n} {i : ZMod n}
    (h : at1 (cyclicWindow 4 x i) = true) : bfoFlip (cyclicWindow 4 x i) = true := by
  rw [bfoFlip_def, h]; simp

private theorem bfoFlip_of_at3 {n : ℕ} {x : Config n} {i : ZMod n}
    (h : at3 (cyclicWindow 4 x i) = true) : bfoFlip (cyclicWindow 4 x i) = true := by
  rw [bfoFlip_def, h]; simp

private theorem bfoFlip_of_at5 {n : ℕ} {x : Config n} {i : ZMod n}
    (h : at5 (cyclicWindow 4 x i) = true) : bfoFlip (cyclicWindow 4 x i) = true := by
  rw [bfoFlip_def, h]; simp

private theorem bfoFlip_of_at7 {n : ℕ} {x : Config n} {i : ZMod n}
    (h : at7 (cyclicWindow 4 x i) = true) : bfoFlip (cyclicWindow 4 x i) = true := by
  rw [bfoFlip_def, h]; simp

private theorem bfoFlip_of_at8 {n : ℕ} {x : Config n} {i : ZMod n}
    (h : at8 (cyclicWindow 4 x i) = true) : bfoFlip (cyclicWindow 4 x i) = true := by
  rw [bfoFlip_def, h]; simp

private theorem bfoFlip_of_at9 {n : ℕ} {x : Config n} {i : ZMod n}
    (h : at9 (cyclicWindow 4 x i) = true) : bfoFlip (cyclicWindow 4 x i) = true := by
  rw [bfoFlip_def, h]; simp

private theorem bfoFlip_of_at11 {n : ℕ} {x : Config n} {i : ZMod n}
    (h : at11 (cyclicWindow 4 x i) = true) : bfoFlip (cyclicWindow 4 x i) = true := by
  rw [bfoFlip_def, h]; simp

private theorem bfoFlip_add_one_of_11101 {n : ℕ} {x : Config n} {p : ZMod n}
    (h0 : x p = true) (h1 : x (p + 1) = true) (h2 : x (p + 2) = true)
    (h3 : x (p + 3) = false) (h4 : x (p + 4) = true) :
    bfoFlip (cyclicWindow 4 x (p + 1)) = true := by
  apply bfoFlip_of_at9
  rw [at9_cyclicWindow]
  rw [show p + 1 - 1 = p by ring, show p + 1 + 1 = p + 2 by ring,
    show p + 1 + 2 = p + 3 by ring, show p + 1 + 3 = p + 4 by ring]
  rw [h0, h1, h2, h3, h4]
  rfl

private theorem bfoFlip_add_three_of_001010 {n : ℕ} {x : Config n} {p : ZMod n}
    (h0 : x p = false) (h1 : x (p + 1) = false) (h2 : x (p + 2) = true)
    (h3 : x (p + 3) = false) (h4 : x (p + 4) = true) (h5 : x (p + 5) = false) :
    bfoFlip (cyclicWindow 4 x (p + 3)) = true := by
  apply bfoFlip_of_at7
  rw [at7_cyclicWindow]
  rw [show p + 3 - 3 = p by ring, show p + 3 - 2 = p + 1 by ring,
    show p + 3 - 1 = p + 2 by ring, show p + 3 + 1 = p + 4 by ring,
    show p + 3 + 2 = p + 5 by ring]
  rw [h0, h1, h2, h3, h4, h5]
  rfl

private theorem bfoFlip_eq_false_of_false_at {n : ℕ} {x : Config n} {i : ZMod n}
    (hx : x i = false)
    (h1 : at1 (cyclicWindow 4 x i) = false) (h2 : at2 (cyclicWindow 4 x i) = false)
    (h3 : at3 (cyclicWindow 4 x i) = false) (h4 : at4 (cyclicWindow 4 x i) = false)
    (h7 : at7 (cyclicWindow 4 x i) = false) :
    bfoFlip (cyclicWindow 4 x i) = false := by
  have hw4 : cyclicWindow 4 x i 4 = false := by rw [cyclicWindow_four_center, hx]
  rw [bfoFlip_def, h1, h2, h3, h4, h7]
  rw [at5_def, at6_def, at8_def, at9_def, at10_def, at11_def, at12_def, hw4]
  simp

private theorem bfoFlip_eq_false_of_true_at {n : ℕ} {x : Config n} {i : ZMod n}
    (hx : x i = true)
    (h5 : at5 (cyclicWindow 4 x i) = false) (h6 : at6 (cyclicWindow 4 x i) = false)
    (h8 : at8 (cyclicWindow 4 x i) = false) (h9 : at9 (cyclicWindow 4 x i) = false)
    (h10 : at10 (cyclicWindow 4 x i) = false) (h11 : at11 (cyclicWindow 4 x i) = false)
    (h12 : at12 (cyclicWindow 4 x i) = false) :
    bfoFlip (cyclicWindow 4 x i) = false := by
  have hw4 : cyclicWindow 4 x i 4 = true := by rw [cyclicWindow_four_center, hx]
  rw [bfoFlip_def, h5, h6, h8, h9, h10, h11, h12]
  rw [at1_def, at2_def, at3_def, at4_def, at7_def, hw4]
  simp

private theorem bfoRule_constConfig {n : ℕ} (b : Bool) :
    bfoRule (constConfig n b) = constConfig n b := by
  funext i
  rw [bfoRule_eq_iff, bfoFlip_def]
  simp only [at1_cyclicWindow, at2_cyclicWindow, at3_cyclicWindow, at4_cyclicWindow,
    at5_cyclicWindow, at6_cyclicWindow, at7_cyclicWindow, at8_cyclicWindow,
    at9_cyclicWindow, at10_cyclicWindow, at11_cyclicWindow, at12_cyclicWindow,
    constConfig_apply]
  cases b <;> rfl

private theorem not_three_true_of_bfo_fixed {n : ℕ} [NeZero n] {x : Config n}
    (hx : ¬ IsHomogeneous x) (hfix : bfoRule x = x) (q : ZMod n) :
    ¬ (x q = true ∧ x (q + 1) = true ∧ x (q + 2) = true) := by
  have hno : ∀ p : ZMod n, ¬ (x p = true ∧ x (p + 1) = true ∧ x (p + 2) = true ∧
      x (p + 3) = false) := by
    intro p ⟨h0, h1, h2, h3⟩
    cases h4 : x (p + 4) with
    | false =>
      have hflip : bfoFlip (cyclicWindow 4 x (p + 3)) = true := by
        apply bfoFlip_of_at1
        rw [at1_cyclicWindow, show p + 3 - 3 = p by ring, show p + 3 - 2 = p + 1 by ring,
          show p + 3 - 1 = p + 2 by ring, show p + 3 + 1 = p + 4 by ring, h0, h1, h2, h3, h4]
        rfl
      have heq := (bfoRule_eq_iff x (p + 3)).mp (congrFun hfix (p + 3))
      rw [heq] at hflip
      cases hflip
    | true =>
      have hflip := bfoFlip_add_one_of_11101 h0 h1 h2 h3 h4
      have heq := (bfoRule_eq_iff x (p + 1)).mp (congrFun hfix (p + 1))
      rw [heq] at hflip
      cases hflip
  intro ⟨h0, h1, h2⟩
  have hstep : ∀ p : ZMod n, x p = true ∧ x (p + 1) = true ∧ x (p + 2) = true →
      x (p + 1) = true ∧ x (p + 2) = true ∧ x (p + 3) = true := by
    intro p ⟨hp0, hp1, hp2⟩
    refine ⟨hp1, hp2, ?_⟩
    cases hp3 : x (p + 3) with
    | false => exact absurd ⟨hp0, hp1, hp2, hp3⟩ (hno p)
    | true => rfl
  have hall : ∀ k : ℕ, x (q + (k : ZMod n)) = true := by
    have htri : ∀ k : ℕ, x (q + (k : ZMod n)) = true ∧
        x (q + (k : ZMod n) + 1) = true ∧ x (q + (k : ZMod n) + 2) = true := by
      intro k
      induction k with
      | zero => simpa using ⟨h0, h1, h2⟩
      | succ k ih =>
        have hk := hstep (q + (k : ZMod n)) ih
        rw [Nat.cast_succ, ← add_assoc]
        rw [show q + (k : ZMod n) + 1 + 1 = q + (k : ZMod n) + 2 by ring]
        rw [show q + (k : ZMod n) + 1 + 2 = q + (k : ZMod n) + 3 by ring]
        exact hk
    intro k
    exact (htri k).1
  apply hx
  right
  funext j
  rw [constConfig_apply]
  have hval := hall (j - q).val
  simpa using hval

private theorem not_two_true_of_bfo_fixed {n : ℕ} [NeZero n] {x : Config n}
    (hx : ¬ IsHomogeneous x) (hfix : bfoRule x = x) (p : ZMod n) :
    ¬ (x p = true ∧ x (p + 1) = true) := by
  intro ⟨h0, h1⟩
  have hm1 : x (p - 1) = false := by
    cases hm : x (p - 1) with
    | false => rfl
    | true =>
      exfalso
      apply not_three_true_of_bfo_fixed hx hfix (p - 1)
      rw [show p - 1 + 1 = p by ring, show p - 1 + 2 = p + 1 by ring]
      exact ⟨hm, h0, h1⟩
  have hp2 : x (p + 2) = false := by
    cases h2 : x (p + 2) with
    | false => rfl
    | true =>
      exact absurd ⟨h0, h1, h2⟩ (not_three_true_of_bfo_fixed hx hfix p)
  have hflip : bfoFlip (cyclicWindow 4 x p) = true := by
    apply bfoFlip_of_at5
    rw [at5_cyclicWindow, hm1, h0, h1, hp2]
    rfl
  have heq := (bfoRule_eq_iff x p).mp (congrFun hfix p)
  rw [heq] at hflip
  cases hflip

private theorem not_two_false_of_bfo_fixed {n : ℕ} [NeZero n] {x : Config n}
    (hx : ¬ IsHomogeneous x) (hfix : bfoRule x = x) (q : ZMod n) :
    ¬ (x q = false ∧ x (q + 1) = false) := by
  have hno : ∀ p : ZMod n, ¬ (x p = false ∧ x (p + 1) = false ∧ x (p + 2) = true) := by
    intro p ⟨h0, h1, h2⟩
    have h3 : x (p + 3) = false := by
      cases hp3 : x (p + 3) with
      | false => rfl
      | true =>
        exfalso
        apply not_two_true_of_bfo_fixed hx hfix (p + 2)
        rw [show p + 2 + 1 = p + 3 by ring]
        exact ⟨h2, hp3⟩
    cases hp4 : x (p + 4) with
    | false =>
      have hflip : bfoFlip (cyclicWindow 4 x (p + 3)) = true := by
        apply bfoFlip_of_at3
        rw [at3_cyclicWindow, show p + 3 - 3 = p by ring, show p + 3 - 2 = p + 1 by ring,
          show p + 3 - 1 = p + 2 by ring, show p + 3 + 1 = p + 4 by ring, h0, h1, h2, h3, hp4]
        rfl
      have heq := (bfoRule_eq_iff x (p + 3)).mp (congrFun hfix (p + 3))
      rw [heq] at hflip
      cases hflip
    | true =>
      have hp5 : x (p + 5) = false := by
        cases h5 : x (p + 5) with
        | false => rfl
        | true =>
          exfalso
          apply not_two_true_of_bfo_fixed hx hfix (p + 4)
          rw [show p + 4 + 1 = p + 5 by ring]
          exact ⟨hp4, h5⟩
      have hflip := bfoFlip_add_three_of_001010 h0 h1 h2 h3 hp4 hp5
      have heq := (bfoRule_eq_iff x (p + 3)).mp (congrFun hfix (p + 3))
      rw [heq] at hflip
      cases hflip
  intro ⟨h0, h1⟩
  have hstep : ∀ p : ZMod n, x p = false ∧ x (p + 1) = false →
      x (p + 1) = false ∧ x (p + 2) = false := by
    intro p ⟨hp0, hp1⟩
    refine ⟨hp1, ?_⟩
    cases hp2 : x (p + 2) with
    | false => rfl
    | true => exact absurd ⟨hp0, hp1, hp2⟩ (hno p)
  have hall : ∀ k : ℕ, x (q + (k : ZMod n)) = false := by
    have hpair : ∀ k : ℕ, x (q + (k : ZMod n)) = false ∧
        x (q + (k : ZMod n) + 1) = false := by
      intro k
      induction k with
      | zero => simpa using ⟨h0, h1⟩
      | succ k ih =>
        have hk := hstep (q + (k : ZMod n)) ih
        rw [Nat.cast_succ, ← add_assoc]
        rw [show q + (k : ZMod n) + 1 + 1 = q + (k : ZMod n) + 2 by ring]
        exact hk
    intro k
    exact (hpair k).1
  apply hx
  left
  funext j
  rw [constConfig_apply]
  have hval := hall (j - q).val
  simpa using hval

private theorem not_iterate_two_mul_add_one (m : ℕ) (b : Bool) :
    Bool.not^[2 * m + 1] b = !b := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : 2 * (m + 1) + 1 = 2 + (2 * m + 1) := by ring
    rw [h, Function.iterate_add_apply, ih]
    cases b <;> rfl

/-- On an odd-length cyclic grid, every non-homogeneous configuration changes at least one cell
under `bfoRule`. -/
theorem exists_bfoRule_ne_of_not_isHomogeneous {n : ℕ} [NeZero n] (hn : Odd n)
    {x : Config n} (hx : ¬ IsHomogeneous x) : ∃ i : ZMod n, bfoRule x i ≠ x i := by
  by_contra hnone
  push Not at hnone
  have hfix : bfoRule x = x := funext hnone
  have halt : ∀ i : ZMod n, x (i + 1) = !(x i) := by
    intro i
    cases hi : x i <;> cases hi1 : x (i + 1)
    · exact absurd ⟨hi, hi1⟩ (not_two_false_of_bfo_fixed hx hfix i)
    · rfl
    · rfl
    · exact absurd ⟨hi, hi1⟩ (not_two_true_of_bfo_fixed hx hfix i)
  have hnat : ∀ k : ℕ, x (k : ZMod n) = Bool.not^[k] (x 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, halt (k : ZMod n), ih, Function.iterate_succ_apply']
  rcases hn with ⟨m, hm⟩
  have hcontra : x 0 = !(x 0) := by
    calc
      x 0 = x ((n : ℕ) : ZMod n) := by rw [ZMod.natCast_self]
      _ = Bool.not^[n] (x 0) := hnat n
      _ = Bool.not^[2 * m + 1] (x 0) := congrArg (fun k ↦ Bool.not^[k] (x 0)) hm
      _ = !(x 0) := not_iterate_two_mul_add_one m (x 0)
  cases h0 : x 0 <;> rw [h0] at hcontra <;> cases hcontra

/-- On an odd-length cyclic grid, `x` is a fixed point of `bfoRule` if and only if `x` is
homogeneous. -/
theorem bfo_fixed_point_iff {n : ℕ} [NeZero n] (hn : Odd n) (x : Config n) :
    bfoRule x = x ↔ IsHomogeneous x := by
  constructor
  · intro hfix
    by_contra hnot
    rcases exists_bfoRule_ne_of_not_isHomogeneous hn hnot with ⟨i, hi⟩
    exact hi (congrFun hfix i)
  · rintro (rfl | rfl) <;> exact bfoRule_constConfig _

/-- Sharpness of the odd-length hypothesis: on the 2-cell grid, the alternating configuration
`01` is a non-homogeneous fixed point of `bfoRule`. -/
theorem not_bfo_fixed_point_even_witness :
    let x := ofBitList 2 [false, true]
    bfoRule x = x ∧ ¬ IsHomogeneous x := by
  intro x
  refine ⟨?_, ?_⟩
  · funext i
    fin_cases i <;> decide
  · rw [isHomogeneous_iff_forall_eq]
    intro h
    have h01 := h 0 1
    revert h01
    decide

end FixedPoints

/-! ### Active-transition flip classifications and Table 2 / Table 3 step helpers -/

section StepHelpers

/-- If cell `i` changes from `false` (`0`) to `true` (`1`) under `bfoRule`, then one of the
active transitions `at1`, `at2`, `at3`, `at4`, or `at7` holds on the centered window at `i`. -/
theorem bfoRule_eq_true_of_false {n : ℕ} {x : Config n} {i : ZMod n}
    (hx : x i = false) (hy : bfoRule x i = true) :
    at1 (cyclicWindow 4 x i) = true ∨ at2 (cyclicWindow 4 x i) = true ∨
      at3 (cyclicWindow 4 x i) = true ∨ at4 (cyclicWindow 4 x i) = true ∨
      at7 (cyclicWindow 4 x i) = true := by
  have hne : bfoRule x i ≠ x i := by rw [hx, hy]; decide
  have hflip := (bfoRule_ne_iff x i).mp hne
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨h1, h2, h3, h4, h7⟩
  have hfalse : bfoFlip (cyclicWindow 4 x i) = false :=
    bfoFlip_eq_false_of_false_at hx (Bool.eq_false_iff.mpr h1) (Bool.eq_false_iff.mpr h2)
      (Bool.eq_false_iff.mpr h3) (Bool.eq_false_iff.mpr h4) (Bool.eq_false_iff.mpr h7)
  rw [hfalse] at hflip
  cases hflip

/-- If cell `i` changes from `true` (`1`) to `false` (`0`) under `bfoRule`, then one of the
active transitions `at5`, `at6`, `at8`, `at9`, `at10`, `at11`, or `at12` holds on the centered
window at `i`. -/
theorem bfoRule_eq_false_of_true {n : ℕ} {x : Config n} {i : ZMod n}
    (hx : x i = true) (hy : bfoRule x i = false) :
    at5 (cyclicWindow 4 x i) = true ∨ at6 (cyclicWindow 4 x i) = true ∨
      at8 (cyclicWindow 4 x i) = true ∨ at9 (cyclicWindow 4 x i) = true ∨
      at10 (cyclicWindow 4 x i) = true ∨ at11 (cyclicWindow 4 x i) = true ∨
      at12 (cyclicWindow 4 x i) = true := by
  have hne : bfoRule x i ≠ x i := by rw [hx, hy]; decide
  have hflip := (bfoRule_ne_iff x i).mp hne
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨h5, h6, h8, h9, h10, h11, h12⟩
  have hfalse : bfoFlip (cyclicWindow 4 x i) = false :=
    bfoFlip_eq_false_of_true_at hx (Bool.eq_false_iff.mpr h5) (Bool.eq_false_iff.mpr h6)
      (Bool.eq_false_iff.mpr h8) (Bool.eq_false_iff.mpr h9) (Bool.eq_false_iff.mpr h10)
      (Bool.eq_false_iff.mpr h11) (Bool.eq_false_iff.mpr h12)
  rw [hfalse] at hflip
  cases hflip

/-- Applying `bfoRule` to an occurrence of the box variant `D₇,₈ᵇ` at `p` yields an occurrence
of `D₅,₆ʳ` at `p + 2`. -/
theorem hasD78b_step_hasD56r {n : ℕ} {x : Config n} {p : ZMod n} (h : HasD78b x p) :
    HasD56r (bfoRule x) (p + 2) := by
  rw [hasD78b_def, hasD78_def] at h
  rcases h with ⟨⟨h0, h1, h2, h3, h4, h5⟩, h6⟩
  rw [hasD56r_def, hasD56_def]
  have hy2 : bfoRule x (p + 2) = false := by
    have hflip : bfoFlip (cyclicWindow 4 x (p + 2)) = true := by
      apply bfoFlip_of_at8
      rw [at8_cyclicWindow, show p + 2 - 2 = p by ring, show p + 2 - 1 = p + 1 by ring,
        show p + 2 + 1 = p + 3 by ring, show p + 2 + 2 = p + 4 by ring,
        show p + 2 + 3 = p + 5 by ring, h0, h1, h2, h3, h4, h5]
      rfl
    rw [bfoRule_eq_xor, h2, hflip]
    rfl
  have hy3 : bfoRule x (p + 3) = true := by
    rw [bfoRule_eq_xor, h3, bfoFlip_add_three_of_001010 h0 h1 h2 h3 h4 h5]
    rfl
  have hy4 : bfoRule x (p + 4) = true := by
    rw [← h4, bfoRule_eq_iff]
    refine bfoFlip_eq_false_of_true_at h4 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [at5_cyclicWindow, show p + 4 + 1 = p + 5 by ring, h5]; simp
    · rw [at6_cyclicWindow, show p + 4 - 1 = p + 3 by ring, h3]; simp
    · rw [at8_cyclicWindow, show p + 4 + 2 = p + 6 by ring, h6]; simp
    · rw [at9_cyclicWindow, show p + 4 - 1 = p + 3 by ring, h3]; simp
    · rw [at10_cyclicWindow, show p + 4 - 4 = p by ring, h0]; simp
    · rw [at11_cyclicWindow, show p + 4 - 4 = p by ring, h0]; simp
    · rw [at12_cyclicWindow, show p + 4 - 1 = p + 3 by ring, h3]; simp
  have hy5 : bfoRule x (p + 5) = false := by
    rw [← h5, bfoRule_eq_iff]
    refine bfoFlip_eq_false_of_false_at h5 ?_ ?_ ?_ ?_ ?_
    · rw [at1_cyclicWindow, show p + 5 - 2 = p + 3 by ring, h3]; simp
    · rw [at2_cyclicWindow, show p + 5 - 4 = p + 1 by ring, h1]; simp
    · rw [at3_cyclicWindow, show p + 5 - 3 = p + 2 by ring, h2]; simp
    · rw [at4_cyclicWindow, show p + 5 - 2 = p + 3 by ring, h3]; simp
    · rw [at7_cyclicWindow, show p + 5 + 1 = p + 6 by ring, h6]; simp
  have hy6 : bfoRule x (p + 6) = false := by
    rw [← h6, bfoRule_eq_iff]
    refine bfoFlip_eq_false_of_false_at h6 ?_ ?_ ?_ ?_ ?_
    · rw [at1_cyclicWindow, show p + 6 - 1 = p + 5 by ring, h5]; simp
    · rw [at2_cyclicWindow, show p + 6 - 3 = p + 3 by ring, h3]; simp
    · rw [at3_cyclicWindow, show p + 6 - 1 = p + 5 by ring, h5]; simp
    · rw [at4_cyclicWindow, show p + 6 - 4 = p + 2 by ring, h2]; simp
    · rw [at7_cyclicWindow, show p + 6 - 1 = p + 5 by ring, h5]; simp
  rw [show p + 2 + 1 = p + 3 by ring, show p + 2 + 2 = p + 4 by ring,
    show p + 2 + 3 = p + 5 by ring, show p + 2 + 4 = p + 6 by ring]
  refine ⟨⟨hy2, hy3, hy4, hy5⟩, ?_⟩
  intro ⟨hbad, _⟩
  rw [hy6] at hbad
  cases hbad

/-- One-step values at offsets `p + 1` through `p + 4` in the image of `D₉,₁₁` under `bfoRule`. -/
theorem hasD911_step_values {n : ℕ} {x : Config n} {p : ZMod n} (h : HasD911 x p) :
    bfoRule x (p + 1) = false ∧ bfoRule x (p + 2) = true ∧
      bfoRule x (p + 3) = false ∧ bfoRule x (p + 4) = false := by
  rw [hasD911_def] at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [bfoRule_eq_xor, h1, bfoFlip_add_one_of_11101 h0 h1 h2 h3 h4]
    rfl
  · rw [← h2, bfoRule_eq_iff]
    refine bfoFlip_eq_false_of_true_at h2 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [at5_cyclicWindow, show p + 2 - 1 = p + 1 by ring, h1]; simp
    · rw [at6_cyclicWindow, show p + 2 - 2 = p by ring, h0]; simp
    · rw [at8_cyclicWindow, show p + 2 - 2 = p by ring, h0]; simp
    · rw [at9_cyclicWindow, show p + 2 + 2 = p + 4 by ring, h4]; simp
    · rw [at10_cyclicWindow, show p + 2 - 1 = p + 1 by ring, h1]; simp
    · rw [at11_cyclicWindow, show p + 2 - 1 = p + 1 by ring, h1]; simp
    · rw [at12_cyclicWindow, show p + 2 + 4 = p + 6 by ring, h6]; simp
  · rw [← h3, bfoRule_eq_iff]
    refine bfoFlip_eq_false_of_false_at h3 ?_ ?_ ?_ ?_ ?_
    · rw [at1_cyclicWindow, show p + 3 + 1 = p + 4 by ring, h4]; simp
    · rw [at2_cyclicWindow, show p + 3 - 1 = p + 2 by ring, h2]; simp
    · rw [at3_cyclicWindow, show p + 3 + 1 = p + 4 by ring, h4]; simp
    · rw [at4_cyclicWindow, show p + 3 - 1 = p + 2 by ring, h2]; simp
    · rw [at7_cyclicWindow, show p + 3 - 3 = p by ring, h0]; simp
  · have hflip : bfoFlip (cyclicWindow 4 x (p + 4)) = true := by
      apply bfoFlip_of_at11
      rw [at11_cyclicWindow, show p + 4 - 4 = p by ring, show p + 4 - 3 = p + 1 by ring,
        show p + 4 - 2 = p + 2 by ring, show p + 4 - 1 = p + 3 by ring,
        show p + 4 + 1 = p + 5 by ring, show p + 4 + 2 = p + 6 by ring,
        h0, h1, h2, h3, h4, h5, h6]
      rfl
    rw [bfoRule_eq_xor, h4, hflip]
    rfl

end StepHelpers

end Papers.arxiv_2501_08684
