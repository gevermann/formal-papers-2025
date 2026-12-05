module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chih-Cheng Rex Yuan, Bow-Yaw Wang,
   "SAT-Solving the Poset Cover Problem", arXiv:2505.04013, https://arxiv.org/abs/2505.04013.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_04013/README.md.
-/

public import Papers.arxiv_2505_04013.SatReduction

/-!
# Worked Examples and Intended-Domain Non-Vacuity Witnesses

This module formalizes all three worked examples from Section 2 (and Figures 1–4) of
Chih-Cheng Rex Yuan and Bow-Yaw Wang, *"SAT-Solving the Poset Cover Problem"*
(`arXiv:2505.04013`), and establishes concrete intended-domain non-vacuity witnesses for the
main SAT-reduction and swap-graph theorems.

## Main definitions

- `Papers.arxiv_2505_04013.ex1PosetP`, `Papers.arxiv_2505_04013.linABCD`,
  `Papers.arxiv_2505_04013.linACBD`: Example 1 (`example:posetp`, `main.tex:100-103`) and
  Example 2 (`example:posetl`, `main.tex:133-136`) on `Fin 4` (`0=a, 1=b, 2=c, 3=d`).
- `Papers.arxiv_2505_04013.ex3Upsilon`, `Papers.arxiv_2505_04013.ex3PosetA`,
  `Papers.arxiv_2505_04013.ex3PosetB`, `Papers.arxiv_2505_04013.ex3PosetD`: Example 3
  (`example:cover example`, `main.tex:177-180, 279`, Figure 3) on `Fin 5`
  (`0=a, 1=b, 2=c, 3=d, 4=e`).

## Main results

- `Papers.arxiv_2505_04013.ex1PosetP_covered_iff`,
  `Papers.arxiv_2505_04013.ex1PosetP_incomp_bc`,
  `Papers.arxiv_2505_04013.ex1PosetP_lang`, `Papers.arxiv_2505_04013.ex1_swapAt`: Hasse
  diagram, incomparability, language `L(P) = {abcd, acbd}`, and swap graph of Example 1.
- `Papers.arxiv_2505_04013.ex2_linearExt` & `Papers.arxiv_2505_04013.ex2_lang`: Example 2.
- `Papers.arxiv_2505_04013.ex3_two_distinct_minPosetCovers`: both `{A, B}` and `{A, D}` are
  minimum poset covers of `ex3Upsilon` (cardinality `2`, non-unique, with overlapping languages
  `abdce ∈ L(A) ∩ L(D)`).
- `Papers.arxiv_2505_04013.ex3_sat_threshold`: concrete intended-domain witness showing that
  both `naiveFormula ex3Upsilon k` and `swapGraphFormula ex3Upsilon k` are unsatisfiable for
  `k = 1` and satisfiable for `k = 2`.
-/

public section

namespace Papers.arxiv_2505_04013

/-! ### Examples 1 & 2 (`example:posetp`, `example:posetl`, Figures 1, 2, and 4) -/

section Example1And2

/-- The diamond poset `P` of Example 1 (`example:posetp`, `main.tex:100-103`) on
`Fin 4` (`0 = a, 1 = b, 2 = c, 3 = d`) with `a ≤ b, a ≤ c, a ≤ d, b ≤ d, c ≤ d`. -/
def ex1PosetP : Poset (Fin 4) where
  le x y := x = y ∨ x = 0 ∨ y = 3
  le_refl x := Or.inl rfl
  le_trans := by
    intro x y z h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | h2 | h2
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact (by decide : (3 : Fin 4) ≠ 0) h2 |>.elim
    · exact Or.inr (Or.inr h2)
  le_antisymm := by
    intro x y h1 h2
    revert x y h1 h2
    decide

/-- Order relation of `ex1PosetP`. -/
theorem ex1PosetP_le_iff (x y : Fin 4) : ex1PosetP.le x y ↔ x = y ∨ x = 0 ∨ y = 3 :=
  Iff.rfl

/-- Exact cover (Hasse diagram) relation of `ex1PosetP` (Section 2, `main.tex:105`, Figure 1):
`a ≺ b`, `a ≺ c`, `b ≺ d`, `c ≺ d`, and `¬(a ≺ d)`. -/
theorem ex1PosetP_covered_iff (x y : Fin 4) :
    ex1PosetP.covered x y ↔
      (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 3) ∨ (x = 2 ∧ y = 3) := by
  rw [Poset.covered_iff]
  simp only [Poset.lt_iff, ex1PosetP_le_iff]
  revert x y
  decide

/-- `b` and `c` are incomparable in `ex1PosetP` (`main.tex:486`). -/
theorem ex1PosetP_incomp_bc : ex1PosetP.incomp 1 2 := by
  rw [Poset.incomp_iff, ex1PosetP_le_iff, ex1PosetP_le_iff]
  decide

/-- The linear poset `abcd` of Example 2 (`example:posetl`, `main.tex:133-136`). -/
def linABCD : LinearPoset (Fin 4) :=
  LinearPoset.ofLinearOrder inferInstance

/-- The linear poset `acbd` (`main.tex:164`). -/
def linACBD : LinearPoset (Fin 4) :=
  LinearPoset.ofEquiv (Equiv.swap (1 : Fin 4) (2 : Fin 4))

/-- `linABCD` and `linACBD` are distinct. -/
theorem linABCD_ne_linACBD : linABCD ≠ linACBD := by
  intro h
  have h12 : linABCD.le 1 2 := (LinearPoset.ofLinearOrder_le inferInstance 1 2).mpr (by decide)
  have h21 : linACBD.le 2 1 := (LinearPoset.ofEquiv_le _ 2 1).mpr (by decide)
  rw [h] at h12
  exact (by decide : (1 : Fin 4) ≠ 2) (linACBD.le_antisymm h12 h21)

/-- Example 2 (`main.tex:162`): `P ⊑ abcd`. -/
theorem ex2_linearExt : LinearExt ex1PosetP linABCD := by
  refine LinearExt.mk fun x y hxy ↦ ?_
  rw [ex1PosetP_le_iff] at hxy
  rw [linABCD, LinearPoset.ofLinearOrder_le]
  revert x y hxy
  decide

/-- Example 2 (`main.tex:164`): `L(abcd) = {abcd}`. -/
theorem ex2_lang : lang linABCD.toPoset = {linABCD} :=
  lang_linearPoset linABCD

/-- Example 1 (`main.tex:164`): `L(P) = {abcd, acbd}`. -/
theorem ex1PosetP_lang : lang ex1PosetP = {linABCD, linACBD} := by
  ext L
  simp only [mem_lang_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hL
    have h01 : L.le 0 1 := hL.le (Or.inr (Or.inl rfl))
    have h02 : L.le 0 2 := hL.le (Or.inr (Or.inl rfl))
    have h03 : L.le 0 3 := hL.le (Or.inr (Or.inl rfl))
    have h13 : L.le 1 3 := hL.le (Or.inr (Or.inr rfl))
    have h23 : L.le 2 3 := hL.le (Or.inr (Or.inr rfl))
    rcases L.le_total 1 2 with h12 | h21
    · left
      have hsub : LinearExt linABCD.toPoset L := by
        refine LinearExt.mk fun x y hxy ↦ ?_
        rw [linABCD, LinearPoset.ofLinearOrder_le] at hxy
        match x, y with
        | 0, 0 => exact L.le_refl 0
        | 0, 1 => exact h01
        | 0, 2 => exact h02
        | 0, 3 => exact h03
        | 1, 1 => exact L.le_refl 1
        | 1, 2 => exact h12
        | 1, 3 => exact h13
        | 2, 2 => exact L.le_refl 2
        | 2, 3 => exact h23
        | 3, 3 => exact L.le_refl 3
        | 1, 0 | 2, 0 | 2, 1 | 3, 0 | 3, 1 | 3, 2 => exact (by decide : ¬ _ ≤ _) hxy |>.elim
      exact ((linearExt_linearPoset_iff linABCD L).mp hsub).symm
    · right
      have hsub : LinearExt linACBD.toPoset L := by
        refine LinearExt.mk fun x y hxy ↦ ?_
        rw [linACBD, LinearPoset.ofEquiv_le] at hxy
        match x, y with
        | 0, 0 => exact L.le_refl 0
        | 0, 1 => exact h01
        | 0, 2 => exact h02
        | 0, 3 => exact h03
        | 1, 1 => exact L.le_refl 1
        | 1, 3 => exact h13
        | 2, 1 => exact h21
        | 2, 2 => exact L.le_refl 2
        | 2, 3 => exact h23
        | 3, 3 => exact L.le_refl 3
        | 1, 0 | 1, 2 | 2, 0 | 3, 0 | 3, 1 | 3, 2 =>
          exact (by decide : ¬ Equiv.swap (1 : Fin 4) 2 _ ≤ Equiv.swap 1 2 _) hxy |>.elim
      exact ((linearExt_linearPoset_iff linACBD L).mp hsub).symm
  · rintro (rfl | rfl)
    · exact ex2_linearExt
    · refine LinearExt.mk fun x y hxy ↦ ?_
      rw [ex1PosetP_le_iff] at hxy
      rw [linACBD, LinearPoset.ofEquiv_le]
      revert x y hxy
      decide

/-- Example 1 swap relation (`main.tex:341`, Figure 4): `abcd ↔_{b,c} acbd`. -/
theorem ex1_swapAt : SwapAt (1 : Fin 4) (2 : Fin 4) linABCD linACBD := by
  have hcov : linABCD.covered (1 : Fin 4) (2 : Fin 4) := by
    rw [Poset.covered_iff]
    simp only [Poset.lt_iff, linABCD, LinearPoset.ofLinearOrder_le]
    decide
  have heq : swapFn linABCD (1 : Fin 4) (2 : Fin 4) = linACBD := by
    apply LinearPoset.ext
    funext x y
    rw [swapFn_le_iff, linABCD, LinearPoset.ofLinearOrder_le, linACBD, LinearPoset.ofEquiv_le]
  rw [← heq]
  exact swapAt_swapFn hcov

end Example1And2

/-! ### Example 3 (`example:cover example`, Figure 3, `main.tex:177-180, 279`) -/

section Example3

private def rankToLinearPoset (r : Fin 5 → Fin 5) (hr : Function.Injective r) :
    LinearPoset (Fin 5) :=
  (LinearPoset.ofLinearOrder inferInstance).comap hr

private theorem rankToLinearPoset_le_iff (r : Fin 5 → Fin 5) (hr : Function.Injective r)
    (x y : Fin 5) : (rankToLinearPoset r hr).le x y ↔ r x ≤ r y := by
  rw [rankToLinearPoset, LinearPoset.comap_le, LinearPoset.ofLinearOrder_le]

private def rankABDCE : Fin 5 → Fin 5
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 2
  | 4 => 4

private def rankBADCE : Fin 5 → Fin 5
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2
  | 4 => 4

private def rankABCDE : Fin 5 → Fin 5 := id

private def rankABDEC : Fin 5 → Fin 5
  | 0 => 0
  | 1 => 1
  | 2 => 4
  | 3 => 2
  | 4 => 3

private theorem rankABDCE_inj : Function.Injective rankABDCE := by decide
private theorem rankBADCE_inj : Function.Injective rankBADCE := by decide
private theorem rankABCDE_inj : Function.Injective rankABCDE := Function.injective_id
private theorem rankABDEC_inj : Function.Injective rankABDEC := by decide

/-- Linear poset `abdce` on `Fin 5` (`0=a, 1=b, 2=c, 3=d, 4=e`). -/
def linABDCE : LinearPoset (Fin 5) := rankToLinearPoset rankABDCE rankABDCE_inj

/-- Linear poset `badce` on `Fin 5`. -/
def linBADCE : LinearPoset (Fin 5) := rankToLinearPoset rankBADCE rankBADCE_inj

/-- Linear poset `abcde` on `Fin 5`. -/
def linABCDE : LinearPoset (Fin 5) := rankToLinearPoset rankABCDE rankABCDE_inj

/-- Linear poset `abdec` on `Fin 5`. -/
def linABDEC : LinearPoset (Fin 5) := rankToLinearPoset rankABDEC rankABDEC_inj

/-- Input set `Υ = {abdce, badce, abcde, abdec}` of Example 3 (`main.tex:178`). -/
def ex3Upsilon : Set (LinearPoset (Fin 5)) :=
  {linABDCE, linBADCE, linABCDE, linABDEC}

/-- Poset `A` (also `C`) of Figure 3 (`main.tex:191-206`): `a < b < d < e` and `b < c`. -/
def ex3PosetA : Poset (Fin 5) where
  le x y := x = y ∨ x = 0 ∨ (x = 1 ∧ y ≠ 0) ∨ (x = 3 ∧ y = 4)
  le_refl x := Or.inl rfl
  le_trans := by
    intro x y z h1 h2
    revert x y z h1 h2
    decide
  le_antisymm := by
    intro x y h1 h2
    revert x y h1 h2
    decide

/-- Poset `B` of Figure 3a (`main.tex:210-225`): the linear poset `badce`. -/
def ex3PosetB : Poset (Fin 5) :=
  linBADCE.toPoset

/-- Poset `D` of Figure 3b (`main.tex:254-269`): `a, b < d < c < e`. -/
def ex3PosetD : Poset (Fin 5) where
  le x y := x = y ∨ ((x = 0 ∨ x = 1) ∧ (y = 2 ∨ y = 3 ∨ y = 4)) ∨
    (x = 3 ∧ (y = 2 ∨ y = 4)) ∨ (x = 2 ∧ y = 4)
  le_refl x := Or.inl rfl
  le_trans := by
    intro x y z h1 h2
    revert x y z h1 h2
    decide
  le_antisymm := by
    intro x y h1 h2
    revert x y h1 h2
    decide

private theorem ex3PosetA_le_iff (x y : Fin 5) :
    ex3PosetA.le x y ↔ x = y ∨ x = 0 ∨ (x = 1 ∧ y ≠ 0) ∨ (x = 3 ∧ y = 4) :=
  Iff.rfl

private theorem ex3PosetD_le_iff (x y : Fin 5) :
    ex3PosetD.le x y ↔ x = y ∨ ((x = 0 ∨ x = 1) ∧ (y = 2 ∨ y = 3 ∨ y = 4)) ∨
      (x = 3 ∧ (y = 2 ∨ y = 4)) ∨ (x = 2 ∧ y = 4) :=
  Iff.rfl

private theorem eq_lin_of_chain {L : LinearPoset (Fin 5)} {r : Fin 5 → Fin 5}
    (hr : Function.Injective r)
    (h : ∀ x y : Fin 5, r x ≤ r y → L.le x y) :
    L = rankToLinearPoset r hr := by
  have hext : LinearExt (rankToLinearPoset r hr).toPoset L :=
    LinearExt.mk fun x y hxy ↦ h x y ((rankToLinearPoset_le_iff r hr x y).mp hxy)
  exact ((linearExt_linearPoset_iff _ L).mp hext).symm

/-- Language of Poset `A` in Example 3 (`main.tex:178`): `L(A) = {abdce, abcde, abdec}`. -/
theorem ex3PosetA_lang : lang ex3PosetA = {linABDCE, linABCDE, linABDEC} := by
  ext L
  simp only [mem_lang_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hL
    have h01 : L.le 0 1 := hL.le (Or.inr (Or.inl rfl))
    have h12 : L.le 1 2 := hL.le (Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩)))
    have h13 : L.le 1 3 := hL.le (Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩)))
    have h34 : L.le 3 4 := hL.le (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    -- Order between `c (2)` and `d (3), e (4)` yields the 3 linear extensions.
    rcases L.le_total 2 3 with h23 | h32
    · right; left
      -- Chain `0 ≤ 1 ≤ 2 ≤ 3 ≤ 4` (`abcde`).
      have h02 := L.le_trans h01 h12
      have h03 := L.le_trans h02 h23
      have h04 := L.le_trans h03 h34
      have h14 := L.le_trans h13 h34
      have h24 := L.le_trans h23 h34
      apply eq_lin_of_chain rankABCDE_inj
      intro x y hxy
      match x, y with
      | 0, 0 => exact L.le_refl 0
      | 0, 1 => exact h01
      | 0, 2 => exact h02
      | 0, 3 => exact h03
      | 0, 4 => exact h04
      | 1, 1 => exact L.le_refl 1
      | 1, 2 => exact h12
      | 1, 3 => exact h13
      | 1, 4 => exact h14
      | 2, 2 => exact L.le_refl 2
      | 2, 3 => exact h23
      | 2, 4 => exact h24
      | 3, 3 => exact L.le_refl 3
      | 3, 4 => exact h34
      | 4, 4 => exact L.le_refl 4
      | 1, 0 | 2, 0 | 2, 1 | 3, 0 | 3, 1 | 3, 2 | 4, 0 | 4, 1 | 4, 2 | 4, 3 =>
        exact (by decide : ¬ rankABCDE _ ≤ rankABCDE _) hxy |>.elim
    · rcases L.le_total 2 4 with h24 | h42
      · left
        -- Chain `0 ≤ 1 ≤ 3 ≤ 2 ≤ 4` (`abdce`).
        have h02 := L.le_trans h01 h12
        have h03 := L.le_trans h01 h13
        have h04 := L.le_trans h03 h34
        have h14 := L.le_trans h13 h34
        apply eq_lin_of_chain rankABDCE_inj
        intro x y hxy
        match x, y with
        | 0, 0 => exact L.le_refl 0
        | 0, 1 => exact h01
        | 0, 2 => exact h02
        | 0, 3 => exact h03
        | 0, 4 => exact h04
        | 1, 1 => exact L.le_refl 1
        | 1, 2 => exact h12
        | 1, 3 => exact h13
        | 1, 4 => exact h14
        | 2, 2 => exact L.le_refl 2
        | 2, 4 => exact h24
        | 3, 2 => exact h32
        | 3, 3 => exact L.le_refl 3
        | 3, 4 => exact h34
        | 4, 4 => exact L.le_refl 4
        | 1, 0 | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 4, 2 | 4, 3 =>
          exact (by decide : ¬ rankABDCE _ ≤ rankABDCE _) hxy |>.elim
      · right; right
        -- Chain `0 ≤ 1 ≤ 3 ≤ 4 ≤ 2` (`abdec`).
        have h02 := L.le_trans h01 h12
        have h03 := L.le_trans h01 h13
        have h04 := L.le_trans h03 h34
        have h14 := L.le_trans h13 h34
        apply eq_lin_of_chain rankABDEC_inj
        intro x y hxy
        match x, y with
        | 0, 0 => exact L.le_refl 0
        | 0, 1 => exact h01
        | 0, 2 => exact h02
        | 0, 3 => exact h03
        | 0, 4 => exact h04
        | 1, 1 => exact L.le_refl 1
        | 1, 2 => exact h12
        | 1, 3 => exact h13
        | 1, 4 => exact h14
        | 2, 2 => exact L.le_refl 2
        | 3, 2 => exact h32
        | 3, 3 => exact L.le_refl 3
        | 3, 4 => exact h34
        | 4, 2 => exact h42
        | 4, 4 => exact L.le_refl 4
        | 1, 0 | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 4, 3 =>
          exact (by decide : ¬ rankABDEC _ ≤ rankABDEC _) hxy |>.elim
  · rintro (rfl | rfl | rfl)
    · refine LinearExt.mk fun x y hxy ↦ ?_
      rw [ex3PosetA_le_iff] at hxy
      rw [linABDCE, rankToLinearPoset_le_iff]
      revert x y hxy; decide
    · refine LinearExt.mk fun x y hxy ↦ ?_
      rw [ex3PosetA_le_iff] at hxy
      rw [linABCDE, rankToLinearPoset_le_iff]
      revert x y hxy; decide
    · refine LinearExt.mk fun x y hxy ↦ ?_
      rw [ex3PosetA_le_iff] at hxy
      rw [linABDEC, rankToLinearPoset_le_iff]
      revert x y hxy; decide

/-- Language of Poset `B` in Example 3 (`main.tex:178`): `L(B) = {badce}`. -/
theorem ex3PosetB_lang : lang ex3PosetB = {linBADCE} :=
  lang_linearPoset linBADCE

/-- Language of Poset `D` in Example 3 (`main.tex:279`): `L(D) = {abdce, badce}`. -/
theorem ex3PosetD_lang : lang ex3PosetD = {linABDCE, linBADCE} := by
  ext L
  simp only [mem_lang_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hL
    have h03 : L.le 0 3 := hL.le (Or.inr (Or.inl ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩))
    have h13 : L.le 1 3 := hL.le (Or.inr (Or.inl ⟨Or.inr rfl, Or.inr (Or.inl rfl)⟩))
    have h32 : L.le 3 2 := hL.le (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)))
    have h24 : L.le 2 4 := hL.le (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    have h34 := L.le_trans h32 h24
    have h02 := L.le_trans h03 h32
    have h04 := L.le_trans h03 h34
    have h12 := L.le_trans h13 h32
    have h14 := L.le_trans h13 h34
    rcases L.le_total 0 1 with h01 | h10
    · left
      apply eq_lin_of_chain rankABDCE_inj
      intro x y hxy
      match x, y with
      | 0, 0 => exact L.le_refl 0
      | 0, 1 => exact h01
      | 0, 2 => exact h02
      | 0, 3 => exact h03
      | 0, 4 => exact h04
      | 1, 1 => exact L.le_refl 1
      | 1, 2 => exact h12
      | 1, 3 => exact h13
      | 1, 4 => exact h14
      | 2, 2 => exact L.le_refl 2
      | 2, 4 => exact h24
      | 3, 2 => exact h32
      | 3, 3 => exact L.le_refl 3
      | 3, 4 => exact h34
      | 4, 4 => exact L.le_refl 4
      | 1, 0 | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 4, 2 | 4, 3 =>
        exact (by decide : ¬ rankABDCE _ ≤ rankABDCE _) hxy |>.elim
    · right
      apply eq_lin_of_chain rankBADCE_inj
      intro x y hxy
      match x, y with
      | 0, 0 => exact L.le_refl 0
      | 0, 2 => exact h02
      | 0, 3 => exact h03
      | 0, 4 => exact h04
      | 1, 0 => exact h10
      | 1, 1 => exact L.le_refl 1
      | 1, 2 => exact h12
      | 1, 3 => exact h13
      | 1, 4 => exact h14
      | 2, 2 => exact L.le_refl 2
      | 2, 4 => exact h24
      | 3, 2 => exact h32
      | 3, 3 => exact L.le_refl 3
      | 3, 4 => exact h34
      | 4, 4 => exact L.le_refl 4
      | 0, 1 | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 4, 2 | 4, 3 =>
        exact (by decide : ¬ rankBADCE _ ≤ rankBADCE _) hxy |>.elim
  · rintro (rfl | rfl)
    · refine LinearExt.mk fun x y hxy ↦ ?_
      rw [ex3PosetD_le_iff] at hxy
      rw [linABDCE, rankToLinearPoset_le_iff]
      revert x y hxy; decide
    · refine LinearExt.mk fun x y hxy ↦ ?_
      rw [ex3PosetD_le_iff] at hxy
      rw [linBADCE, rankToLinearPoset_le_iff]
      revert x y hxy; decide

/-- `ex3Upsilon` is nonempty. -/
theorem ex3Upsilon_nonempty : ex3Upsilon.Nonempty :=
  ⟨linABDCE, Set.mem_insert linABDCE _⟩

/-- No single poset covers `ex3Upsilon` (proved via Appendix Corollary 2: swapping adjacent
incomparable `a, b` in `abcde` produces `bacde ∉ ex3Upsilon`). -/
theorem ex3Upsilon_not_single_poset : ¬ ∃ P : Poset (Fin 5), lang P = ex3Upsilon := by
  rintro ⟨P, hP⟩
  have hPeq : P = interPoset ex3Upsilon ex3Upsilon_nonempty := by
    apply Poset.ext
    funext x y
    exact propext (by rw [interPoset_le_iff, ← hP, le_iff_forall_mem_lang])
  rw [hPeq, lang_interPoset_eq_iff ex3Upsilon_nonempty] at hP
  have habcde : linABCDE ∈ ex3Upsilon :=
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hbadce : linBADCE ∈ ex3Upsilon := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hcov : linABCDE.covered 0 1 := by
    rw [Poset.covered_iff]
    simp only [Poset.lt_iff, linABCDE, rankToLinearPoset_le_iff, rankABCDE, id_eq]
    decide
  have hinc : (interPoset ex3Upsilon ex3Upsilon_nonempty).incomp 0 1 := by
    rw [Poset.incomp_iff, interPoset_le_iff, interPoset_le_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h01 := h linBADCE hbadce
      rw [linBADCE, rankToLinearPoset_le_iff] at h01
      exact (by decide : ¬ rankBADCE 0 ≤ rankBADCE 1) h01
    · have h10 := h linABCDE habcde
      rw [linABCDE, rankToLinearPoset_le_iff] at h10
      exact (by decide : ¬ rankABCDE 1 ≤ rankABCDE 0) h10
  have hbacde : swapFn linABCDE 0 1 ∈ ex3Upsilon := hP linABCDE habcde 0 1 hcov hinc
  have h10 : (swapFn linABCDE 0 1).le 1 0 := by
    rw [swapFn_le_iff, linABCDE, rankToLinearPoset_le_iff]
    decide
  have h23 : (swapFn linABCDE 0 1).le 2 3 := by
    rw [swapFn_le_iff, linABCDE, rankToLinearPoset_le_iff]
    decide
  rcases hbacde with h | h | h | h
  · rw [h, linABDCE, rankToLinearPoset_le_iff] at h10
    exact (by decide : ¬ rankABDCE 1 ≤ rankABDCE 0) h10
  · rw [h, linBADCE, rankToLinearPoset_le_iff] at h23
    exact (by decide : ¬ rankBADCE 2 ≤ rankBADCE 3) h23
  · rw [h, linABCDE, rankToLinearPoset_le_iff] at h10
    exact (by decide : ¬ rankABCDE 1 ≤ rankABCDE 0) h10
  · rw [h, linABDEC, rankToLinearPoset_le_iff] at h10
    exact (by decide : ¬ rankABDEC 1 ≤ rankABDEC 0) h10

/-- `ex3PosetA`, `ex3PosetB`, and `ex3PosetD` are pairwise distinct. -/
theorem ex3Posets_distinct :
    ex3PosetA ≠ ex3PosetB ∧ ex3PosetA ≠ ex3PosetD ∧ ex3PosetB ≠ ex3PosetD := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmem : linABCDE ∈ lang ex3PosetA := by rw [ex3PosetA_lang]; simp
    rw [h, ex3PosetB_lang, Set.mem_singleton_iff] at hmem
    have h01 : linABCDE.le 0 1 := by rw [linABCDE, rankToLinearPoset_le_iff]; decide
    rw [hmem, linBADCE, rankToLinearPoset_le_iff] at h01
    exact (by decide : ¬ rankBADCE 0 ≤ rankBADCE 1) h01
  · have hmem : linABCDE ∈ lang ex3PosetA := by rw [ex3PosetA_lang]; simp
    rw [h, ex3PosetD_lang] at hmem
    rcases hmem with heq | heq
    · have h23 : linABCDE.le 2 3 := by rw [linABCDE, rankToLinearPoset_le_iff]; decide
      rw [heq, linABDCE, rankToLinearPoset_le_iff] at h23
      exact (by decide : ¬ rankABDCE 2 ≤ rankABDCE 3) h23
    · have h23 : linABCDE.le 2 3 := by rw [linABCDE, rankToLinearPoset_le_iff]; decide
      rw [heq, linBADCE, rankToLinearPoset_le_iff] at h23
      exact (by decide : ¬ rankBADCE 2 ≤ rankBADCE 3) h23
  · have hmem : linABDCE ∈ lang ex3PosetD := by rw [ex3PosetD_lang]; simp
    rw [← h, ex3PosetB_lang, Set.mem_singleton_iff] at hmem
    have h01 : linABDCE.le 0 1 := by rw [linABDCE, rankToLinearPoset_le_iff]; decide
    rw [hmem, linBADCE, rankToLinearPoset_le_iff] at h01
    exact (by decide : ¬ rankBADCE 0 ≤ rankBADCE 1) h01

/-- **Example 3** (`example:cover example`, Figure 3, `main.tex:177-180, 279`):
Both `{ex3PosetA, ex3PosetB}` and `{ex3PosetA, ex3PosetD}` are minimum poset covers of
`ex3Upsilon` (cardinality `2`), proving non-uniqueness of minimal poset covers and exhibiting
overlapping cover languages (`linABDCE ∈ lang ex3PosetA ∩ lang ex3PosetD`). -/
theorem ex3_two_distinct_minPosetCovers :
    let C₁ : Finset (Poset (Fin 5)) := by classical exact {ex3PosetA, ex3PosetB}
    let C₂ : Finset (Poset (Fin 5)) := by classical exact {ex3PosetA, ex3PosetD}
    IsMinPosetCover ex3Upsilon C₁ ∧ IsMinPosetCover ex3Upsilon C₂ ∧
      C₁ ≠ C₂ ∧ minCoverCard ex3Upsilon = 2 ∧
      linABDCE ∈ lang ex3PosetA ∩ lang ex3PosetD := by
  classical
  let C₁ : Finset (Poset (Fin 5)) := {ex3PosetA, ex3PosetB}
  let C₂ : Finset (Poset (Fin 5)) := {ex3PosetA, ex3PosetD}
  have hcov1 : IsPosetCover ex3Upsilon (C₁ : Set (Poset (Fin 5))) := by
    rw [isPosetCover_iff]
    ext L
    simp only [C₁, Finset.coe_insert, Finset.coe_singleton, Set.mem_iUnion, Set.mem_insert_iff,
      Set.mem_singleton_iff, exists_prop, exists_eq_or_imp, exists_eq_left, ex3PosetA_lang,
      ex3PosetB_lang, ex3Upsilon]
    tauto
  have hcov2 : IsPosetCover ex3Upsilon (C₂ : Set (Poset (Fin 5))) := by
    rw [isPosetCover_iff]
    ext L
    simp only [C₂, Finset.coe_insert, Finset.coe_singleton, Set.mem_iUnion, Set.mem_insert_iff,
      Set.mem_singleton_iff, exists_prop, exists_eq_or_imp, exists_eq_left, ex3PosetA_lang,
      ex3PosetD_lang, ex3Upsilon]
    tauto
  have hcard1 : C₁.card = 2 := Finset.card_pair ex3Posets_distinct.1
  have hcard2 : C₂.card = 2 := Finset.card_pair ex3Posets_distinct.2.1
  have hge2 : ∀ C' : Finset (Poset (Fin 5)), IsPosetCover ex3Upsilon (C' : Set (Poset (Fin 5))) →
      2 ≤ C'.card := by
    intro C' hC'
    by_contra hlt
    have hpos : 0 < C'.card :=
      lt_of_lt_of_le (minCoverCard_pos_of_nonempty ex3Upsilon_nonempty) (minCoverCard_le_card hC')
    have hone : C'.card = 1 := by omega
    obtain ⟨P, rfl⟩ := Finset.card_eq_one.mp hone
    rw [isPosetCover_iff] at hC'
    have hlangP : lang P = ex3Upsilon := by
      rw [← hC']
      ext L
      simp only [Finset.coe_singleton, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop,
        exists_eq_left]
    exact ex3Upsilon_not_single_poset ⟨P, hlangP⟩
  have hmin1 : IsMinPosetCover ex3Upsilon C₁ :=
    (isMinPosetCover_iff _ _).mpr ⟨hcov1, fun C' hC' ↦ hcard1 ▸ hge2 C' hC'⟩
  have hmin2 : IsMinPosetCover ex3Upsilon C₂ :=
    (isMinPosetCover_iff _ _).mpr ⟨hcov2, fun C' hC' ↦ hcard2 ▸ hge2 C' hC'⟩
  have hneC : C₁ ≠ C₂ := by
    intro heq
    have hmem : ex3PosetB ∈ C₂ := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [C₂, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact ex3Posets_distinct.1 h.symm
    · exact ex3Posets_distinct.2.2 h
  have hover : linABDCE ∈ lang ex3PosetA ∩ lang ex3PosetD := by
    rw [ex3PosetA_lang, ex3PosetD_lang]
    exact ⟨Set.mem_insert _ _, Set.mem_insert _ _⟩
  exact ⟨hmin1, hmin2, hneC, hmin1.card_eq.symm.trans hcard1, hover⟩

/-- Intended-domain joint non-vacuity witness for Theorem 1, Proposition 1, and Section 3.3.3
on Example 3 (`Fin 5`, `|Υ| = 4`, `minCoverCard = 2`):
all four SAT encodings (`naiveFormula`, `swapGraphFormula`, `skipLNaiveFormula`,
`skipLSwapGraphFormula`) are unsatisfiable for `k = 1` and satisfiable for `k = 2`. -/
theorem ex3_sat_threshold :
    ¬ PropSat (naiveFormula ex3Upsilon 1) ∧
    ¬ PropSat (swapGraphFormula ex3Upsilon 1) ∧
    PropSat (naiveFormula ex3Upsilon 2) ∧
    PropSat (swapGraphFormula ex3Upsilon 2) ∧
    PropSat (skipLNaiveFormula ex3Upsilon 2) ∧
    PropSat (skipLSwapGraphFormula ex3Upsilon 2) := by
  have hmin2 : minCoverCard ex3Upsilon = 2 := ex3_two_distinct_minPosetCovers.2.2.2.1
  have hn1 : ¬ PropSat (naiveFormula ex3Upsilon 1) := by
    rw [naiveFormula_satisfiable_iff_minCoverCard_le ex3Upsilon_nonempty, hmin2]
    omega
  have hs1 : ¬ PropSat (swapGraphFormula ex3Upsilon 1) := by
    rw [swapGraphFormula_satisfiable_iff_minCoverCard_le ex3Upsilon_nonempty, hmin2]
    omega
  have hn2 : PropSat (naiveFormula ex3Upsilon 2) := by
    rw [naiveFormula_satisfiable_iff_minCoverCard_le ex3Upsilon_nonempty, hmin2]
  have hs2 : PropSat (swapGraphFormula ex3Upsilon 2) :=
    (swapGraphFormula_satisfiable_iff_naiveFormula_satisfiable ex3Upsilon_nonempty 2).mpr hn2
  have hsn2 : PropSat (skipLNaiveFormula ex3Upsilon 2) :=
    (skipLNaiveFormula_satisfiable_iff ex3Upsilon 2).mpr hn2
  have hss2 : PropSat (skipLSwapGraphFormula ex3Upsilon 2) :=
    (skipLSwapGraphFormula_satisfiable_iff ex3Upsilon 2).mpr hs2
  exact ⟨hn1, hs1, hn2, hs2, hsn2, hss2⟩

end Example3

end Papers.arxiv_2505_04013
