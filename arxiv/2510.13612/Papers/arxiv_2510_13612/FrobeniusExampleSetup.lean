module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. I. Farrán, J. C. Rosales, R.
   Tapia-Ramos, A. Vigneron-Tenorio, "On some affine semigroups characterized by a finite-state
   automata", arXiv:2510.13612 (v1), https://arxiv.org/abs/2510.13612. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13612.TreeExamples

import Mathlib.Tactic.FinCases

/-!
# Root Semigroup and Small-Element Representation for Example 15

This module sets up the ordinary semigroup $\Delta((9, 2))$ (`ex15Root`), its 20 minimal
generators (`msg_ex15Root`), its genus `7` (`genus_ex15Root`), and the computable small-element
representation (`ex15OfSmall`, `ex15Min`, `ex15FrobChildrenPairs`) for Example 15
(`\label{example:Frobenius}`, `Csemig_and_automata_arXiv.tex`, lines 571–577) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2510_13612.ex15Frob`, `Papers.arxiv_2510_13612.ex15Root`: the Frobenius
  element $(9, 2)$ and ordinary root $\Delta((9, 2))$.
- `Papers.arxiv_2510_13612.msg_ex15Root`, `Papers.arxiv_2510_13612.genus_ex15Root`:
  exact characterization of the 20 minimal generators and genus `7` of $\Delta((9, 2))$.
- `Papers.arxiv_2510_13612.ex15OfSmall`, `Papers.arxiv_2510_13612.ex15Min`,
  `Papers.arxiv_2510_13612.ex15FrobChildrenPairs`: computable representation and child filter
  for semigroups in $\mathcal{S}(P, (9, 2))$.

## Source correspondence

- Section 4, Example 15 (`\label{example:Frobenius}`, lines 571–577): `ex15Root`,
  `msg_ex15Root`, `genus_ex15Root`, `ex15OfSmall`, `ex15FrobChildrenPairs`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_13612

open scoped MonomialOrder

section Example15Setup

/-- The Frobenius element $f = (9, 2)$ of Example 15 (`Csemig_and_automata_arXiv.tex`, line 572).
-/
def ex15Frob : Fin 2 →₀ ℕ := vec2 9 2

/-- Definitional unfolding of `ex15Frob`. -/
lemma ex15Frob_def : ex15Frob = vec2 9 2 := by rfl

/-- The root $\Delta(f)$ of Example 15. -/
def ex15Root : AddSubmonoid (Fin 2 →₀ ℕ) :=
  ordinarySemigroup exCone53 MonomialOrder.degLex ex15Frob

/-- Definitional unfolding of `ex15Root`. -/
lemma ex15Root_def :
    ex15Root = ordinarySemigroup exCone53 MonomialOrder.degLex ex15Frob := by
  rfl

theorem mem_ex15Root_iff {v : Fin 2 →₀ ℕ} :
    v ∈ ex15Root ↔ v = 0 ∨ (3 * v 1 ≤ v 0 ∧ v 0 ≤ 5 * v 1 ∧ 12 ≤ v 0 + v 1) := by
  rw [ex15Root, mem_ordinarySemigroup_iff, mem_exCone53_iff, degLex_lt_iff_fin2]
  simp only [ex15Frob, vec2_zero, vec2_one]
  refine or_congr_right ⟨fun ⟨⟨h3, h5⟩, hlt⟩ ↦ ?_, fun ⟨h3, h5, h12⟩ ↦ ⟨⟨h3, h5⟩, .inl (by omega)⟩⟩
  rcases hlt with hdeg | ⟨hdeg, h0gt⟩
  · exact ⟨h3, h5, by omega⟩
  · omega

/-- The 20 minimal generators of $\Delta((9, 2))$ in Example 15
(`Csemig_and_automata_arXiv.tex`, lines 575–576). -/
@[expose] def ex15RootMsgPairs : List (ℕ × ℕ) :=
  [(9, 3), (10, 2), (10, 3), (11, 3), (12, 3), (12, 4), (13, 3), (13, 4), (14, 3), (14, 4),
   (15, 3), (15, 4), (15, 5), (16, 4), (16, 5), (17, 4), (17, 5), (18, 4), (18, 5), (19, 4)]

/-- Exact minimal generating set of $\Delta((9, 2))$ (`Csemig_and_automata_arXiv.tex`, lines
575–576). -/
theorem msg_ex15Root :
    msg ex15Root = {v | (v 0, v 1) ∈ ex15RootMsgPairs} := by
  have hmem_gen : ∀ p ∈ ex15RootMsgPairs, vec2 p.1 p.2 ∈ ex15Root := by
    intro p hp
    have hAll : ex15RootMsgPairs.all (fun q ↦
        decide (3 * q.2 ≤ q.1 ∧ q.1 ≤ 5 * q.2 ∧ 12 ≤ q.1 + q.2)) = true := by
      decide
    have hq := decide_eq_true_eq.mp (List.all_eq_true.mp hAll p hp)
    exact mem_ex15Root_iff.mpr (.inr (by simpa using hq))
  have hcl : AddSubmonoid.closure {v : Fin 2 →₀ ℕ | (v 0, v 1) ∈ ex15RootMsgPairs} = ex15Root := by
    refine le_antisymm (AddSubmonoid.closure_le.mpr fun v hv ↦ ?_) fun x hx ↦ ?_
    · rw [vec2_eta v]
      exact hmem_gen (v 0, v 1) hv
    · suffices ∀ n : ℕ, ∀ v : Fin 2 →₀ ℕ, v 0 + v 1 = n → v ∈ ex15Root →
          v ∈ AddSubmonoid.closure {w : Fin 2 →₀ ℕ | (w 0, w 1) ∈ ex15RootMsgPairs} from
        this (x 0 + x 1) x rfl hx
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro v hn hv
        rcases mem_ex15Root_iff.mp hv with rfl | ⟨h3, h5, h12⟩
        · exact zero_mem _
        · by_cases hy5 : v 1 ≤ 5
          · have hv_box : (v 0, v 1) ∈ ex53Box5 :=
              mem_ex53Box5_iff.mpr ⟨by omega, hy5, h3, h5⟩
            have hAll : ex53Box5.all (fun p ↦
                !decide (12 ≤ p.1 + p.2) || ex15RootMsgPairs.contains p ||
                  (decide (10 ≤ p.1 ∧ 2 ≤ p.2) &&
                    ex15RootMsgPairs.contains (p.1 - 10, p.2 - 2))) = true := by
              decide
            have hrow := List.all_eq_true.mp hAll (v 0, v 1) hv_box
            simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
              List.contains_eq_mem, decide_eq_true_eq, Bool.and_eq_true] at hrow
            rcases hrow with (hnot12 | hdir) | ⟨⟨h10, h2⟩, hsub⟩
            · exact absurd h12 hnot12
            · exact AddSubmonoid.subset_closure hdir
            · have h102 : (10, 2) ∈ ex15RootMsgPairs := by decide
              have hsplit : vec2 10 2 + vec2 (v 0 - 10) (v 1 - 2) = v := by
                ext i; fin_cases i <;> simp <;> omega
              rw [← hsplit]
              exact add_mem
                (AddSubmonoid.subset_closure (by simpa using h102))
                (AddSubmonoid.subset_closure (by simpa using hsub))
          · obtain ⟨huC, hvC, huv⟩ := exCone53_split h3 h5 (by omega : 3 ≤ v 1)
            set x₁ := min (5 * 3) (v 0 - 3 * (v 1 - 3))
            have hu_b := mem_exCone53_iff.mp huC
            have hv_b := mem_exCone53_iff.mp hvC
            have huR : vec2 x₁ 3 ∈ ex15Root :=
              mem_ex15Root_iff.mpr (.inr ⟨hu_b.1, hu_b.2, by
                simp only [vec2_zero, vec2_one] at hu_b ⊢; omega⟩)
            have hvR : vec2 (v 0 - x₁) (v 1 - 3) ∈ ex15Root :=
              mem_ex15Root_iff.mpr (.inr ⟨hv_b.1, hv_b.2, by
                simp only [vec2_zero, vec2_one] at hv_b ⊢; omega⟩)
            have hu_cl := ih (vec2 x₁ 3 0 + vec2 x₁ 3 1) (by simp; omega) _ rfl huR
            have hv_cl := ih (vec2 (v 0 - x₁) (v 1 - 3) 0 + vec2 (v 0 - x₁) (v 1 - 3) 1)
              (by simp; omega) _ rfl hvR
            have hv_eq : vec2 x₁ 3 + vec2 (v 0 - x₁) (v 1 - 3) = v :=
              huv.trans (vec2_eta v).symm
            exact hv_eq ▸ add_mem hu_cl hv_cl
  refine Set.Subset.antisymm (msg_subset_of_closure_eq hcl) fun g hg ↦ ?_
  have hdeg_le : g 0 + g 1 ≤ 23 := by
    have hAll : ex15RootMsgPairs.all (fun p ↦ decide (p.1 + p.2 ≤ 23)) = true := by decide
    simpa using List.all_eq_true.mp hAll (g 0, g 1) hg
  have hgR : g ∈ ex15Root := hcl ▸ AddSubmonoid.subset_closure hg
  have hg0 : g ≠ 0 := fun h0 ↦ by
    rcases mem_ex15Root_iff.mp hgR with h0' | ⟨_, _, h12⟩
    · have hAll : ex15RootMsgPairs.all (fun p ↦ !decide (p = (0, 0))) = true := by decide
      have hp := List.all_eq_true.mp hAll (g 0, g 1) hg
      simp [h0] at hp
    · simp [h0] at h12
  rw [mem_msg_iff]
  refine ⟨hgR, hg0, fun u hu v hv hu0 hv0 huv ↦ ?_⟩
  rcases mem_ex15Root_iff.mp hu with rfl | ⟨_, _, hu12⟩
  · exact hu0 rfl
  · rcases mem_ex15Root_iff.mp hv with rfl | ⟨_, _, hv12⟩
    · exact hv0 rfl
    · have h0 := DFunLike.congr_fun huv 0
      have h1 := DFunLike.congr_fun huv 1
      simp only [Finsupp.coe_add, Pi.add_apply] at h0 h1
      omega

/-- All nonzero elements of `exCone53` strictly `degLex`-smaller than `(9, 2)`. -/
@[expose] def ex15SmallPairs : List (ℕ × ℕ) :=
  [(3, 1), (4, 1), (5, 1), (6, 2), (7, 2), (8, 2)]

lemma mem_ex15SmallPairs_of_gap_root {v : Fin 2 →₀ ℕ} (hvC : v ∈ exCone53) (hv0 : v ≠ 0)
    (hvR : v ∉ ex15Root) (hvf : v ≠ ex15Frob) :
    (v 0, v 1) ∈ ex15SmallPairs := by
  have hv_b := mem_exCone53_iff.mp hvC
  have hv1_pos : 1 ≤ v 1 := by
    by_contra hlt
    apply hv0
    rw [vec2_eta v, show v 1 = 0 by omega, show v 0 = 0 by omega]
    simp
  have hv12 : v 0 + v 1 < 12 := by
    by_contra hge
    exact hvR (mem_ex15Root_iff.mpr (.inr ⟨hv_b.1, hv_b.2, not_lt.mp hge⟩))
  have hne92 : ¬ (v 0 = 9 ∧ v 1 = 2) := fun ⟨h0, h1⟩ ↦
    hvf (by rw [vec2_eta v, h0, h1]; rfl)
  have hAll : (List.range 12).all (fun a ↦ (List.range 4).all fun b ↦
      !decide (1 ≤ b ∧ 3 * b ≤ a ∧ a ≤ 5 * b ∧ a + b < 12 ∧ ¬ (a = 9 ∧ b = 2)) ||
        decide ((a, b) ∈ ex15SmallPairs)) = true := by
    decide
  have hrow := List.all_eq_true.mp
    (List.all_eq_true.mp hAll (v 0) (List.mem_range.mpr (by omega))) (v 1)
    (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at hrow
  exact hrow.resolve_left (not_not.mpr ⟨hv1_pos, hv_b.1, hv_b.2, hv12, hne92⟩)

/-- Exact genus $\mathrm{g}(\Delta((9, 2))) = 7$ in Example 15 (`Csemig_and_automata_arXiv.tex`,
line 574). -/
theorem genus_ex15Root : genus exCone53 ex15Root = 7 := by
  have hsub : gaps exCone53 ex15Root =
      (fun p : ℕ × ℕ ↦ vec2 p.1 p.2) '' ((9, 2) :: ex15SmallPairs).toFinset := by
    ext v
    rw [mem_gaps_iff, Set.mem_image]
    constructor
    · rintro ⟨hvC, hvR⟩
      have hv0 : v ≠ 0 := fun h0 ↦ hvR (h0 ▸ zero_mem ex15Root)
      refine ⟨(v 0, v 1), ?_, (vec2_eta v).symm⟩
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_cons]
      by_cases hvf : v = ex15Frob
      · left; subst hvf; simp [ex15Frob]
      · right; exact mem_ex15SmallPairs_of_gap_root hvC hv0 hvR hvf
    · rintro ⟨⟨a, b⟩, hab, rfl⟩
      rw [Finset.mem_coe, List.mem_toFinset] at hab
      have hAll : ((9, 2) :: ex15SmallPairs).all (fun p ↦
          decide (3 * p.2 ≤ p.1 ∧ p.1 ≤ 5 * p.2 ∧ p.1 + p.2 < 12)) = true := by
        decide
      have hp := decide_eq_true_eq.mp (List.all_eq_true.mp hAll (a, b) hab)
      refine ⟨mem_exCone53_iff.mpr ⟨by simp [hp.1], by simp [hp.2.1]⟩, fun hvR ↦ ?_⟩
      rcases mem_ex15Root_iff.mp hvR with h0 | ⟨_, _, h12⟩
      · have hAll0 : ((9, 2) :: ex15SmallPairs).all (fun p ↦ !decide (p = (0, 0))) = true := by
          decide
        have hp0 := List.all_eq_true.mp hAll0 (a, b) hab
        obtain ⟨ha0, hb0⟩ := (vec2_eq_zero_iff a b).mp h0
        simp [ha0, hb0] at hp0
      · simp at h12; omega
  rw [genus_def, hsub, Set.ncard_image_of_injective _ (fun p₁ p₂ h ↦
    Prod.ext (vec2_inj.mp h).1 (vec2_inj.mp h).2), Set.ncard_coe_finset]
  have hnodup : ((9, 2) :: ex15SmallPairs).Nodup := by decide
  rw [List.toFinset_card_of_nodup hnodup]
  decide

/-- Boolean validity check for adding a small-element list `ls ⊆ ex15SmallPairs` to `ex15Root`. -/
@[expose] def isEx15ValidSmall (ls : List (ℕ × ℕ)) : Bool :=
  ls.all (fun p ↦ ex15SmallPairs.contains p) && ls.Nodup &&
    ls.all fun a ↦ ls.all fun b ↦
      decide (12 ≤ a.1 + b.1 + a.2 + b.2) || ls.contains (a.1 + b.1, a.2 + b.2)

lemma ex15_small_bounds {ls : List (ℕ × ℕ)} (hok : isEx15ValidSmall ls = true) {x y : ℕ}
    (h : (x, y) ∈ ls) : 1 ≤ y ∧ 3 * y ≤ x ∧ x ≤ 5 * y ∧ x + y < 12 ∧ (x, y) ≠ (9, 2) := by
  simp only [isEx15ValidSmall, Bool.and_eq_true, List.all_eq_true,
    List.contains_eq_mem, decide_eq_true_eq] at hok
  have hmem := hok.1.1 (x, y) h
  have hAll : ex15SmallPairs.all (fun p ↦
      decide (1 ≤ p.2 ∧ 3 * p.2 ≤ p.1 ∧ p.1 ≤ 5 * p.2 ∧ p.1 + p.2 < 12 ∧ p ≠ (9, 2))) = true := by
    decide
  exact decide_eq_true_eq.mp (List.all_eq_true.mp hAll (x, y) hmem)

/-- Submonoid `ex15Root ∪ ls` for a verified small-element list `ls ⊆ ex15SmallPairs`. -/
def ex15OfSmall (ls : List (ℕ × ℕ)) (hok : isEx15ValidSmall ls = true) :
    AddSubmonoid (Fin 2 →₀ ℕ) where
  carrier := {v | v ∈ ex15Root ∨ (v 0, v 1) ∈ ls}
  zero_mem' := .inl (zero_mem ex15Root)
  add_mem' {a b} ha hb := by
    by_cases ha0 : a = 0
    · subst ha0; simpa using hb
    · by_cases hb0 : b = 0
      · subst hb0; simpa using ha
      · have haC : a ∈ exCone53 := by
          rcases ha with haR | haL
          · exact (isCSemigroup_ordinarySemigroup
              (hasFiniteInitialSegments_degLex exCone53) ex15Frob).le haR
          · have hbnd := ex15_small_bounds hok haL
            exact mem_exCone53_iff.mpr ⟨hbnd.2.1, hbnd.2.2.1⟩
        have hbC : b ∈ exCone53 := by
          rcases hb with hbR | hbL
          · exact (isCSemigroup_ordinarySemigroup
              (hasFiniteInitialSegments_degLex exCone53) ex15Frob).le hbR
          · have hbnd := ex15_small_bounds hok hbL
            exact mem_exCone53_iff.mpr ⟨hbnd.2.1, hbnd.2.2.1⟩
        have habC := mem_exCone53_iff.mp (add_mem haC hbC)
        rcases ha with haR | haL
        · have ha12 := ((mem_ex15Root_iff).mp haR).resolve_left ha0
          refine .inl (mem_ex15Root_iff.mpr (.inr ⟨habC.1, habC.2, ?_⟩))
          simp only [Finsupp.coe_add, Pi.add_apply]; omega
        · rcases hb with hbR | hbL
          · have hb12 := ((mem_ex15Root_iff).mp hbR).resolve_left hb0
            refine .inl (mem_ex15Root_iff.mpr (.inr ⟨habC.1, habC.2, ?_⟩))
            simp only [Finsupp.coe_add, Pi.add_apply]; omega
          · simp only [isEx15ValidSmall, Bool.and_eq_true, List.all_eq_true,
              Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hok
            rcases hok.2 (a 0, a 1) haL (b 0, b 1) hbL with h12 | hmem
            · refine .inl (mem_ex15Root_iff.mpr (.inr ⟨habC.1, habC.2, ?_⟩))
              simp only [Finsupp.coe_add, Pi.add_apply]; omega
            · exact .inr hmem

@[simp]
theorem mem_ex15OfSmall_iff {ls : List (ℕ × ℕ)} {hok : isEx15ValidSmall ls = true}
    {v : Fin 2 →₀ ℕ} :
    v ∈ ex15OfSmall ls hok ↔ v ∈ ex15Root ∨ (v 0, v 1) ∈ ls := by
  rfl

/-- Minimum nonzero element of `ex15OfSmall ls` under `degLex` (`(9, 3)` when `ls = []`). -/
@[expose] def ex15Min : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (9, 3)
  | [p] => p
  | a :: b :: t =>
    let m := ex15Min (b :: t)
    if pairDegLexLt a m then a else m

/-- The coordinate pair `ex15Min ls` yields the minimum nonzero element of `ex15OfSmall ls hok`
under `degLex`. -/
lemma ex15Min_mem_and_min {ls : List (ℕ × ℕ)} (hok : isEx15ValidSmall ls = true) :
    (vec2 (ex15Min ls).1 (ex15Min ls).2) ∈ ex15OfSmall ls hok ∧
      vec2 (ex15Min ls).1 (ex15Min ls).2 ≠ 0 ∧
      ∀ v ∈ ex15OfSmall ls hok, v ≠ 0 →
        vec2 (ex15Min ls).1 (ex15Min ls).2 ≼[MonomialOrder.degLex] v := by
  have h93R : vec2 9 3 ∈ ex15Root := mem_ex15Root_iff.mpr (.inr (by simp))
  have h93_minR : ∀ v ∈ ex15Root, v ≠ 0 →
      vec2 9 3 ≼[MonomialOrder.degLex] v := by
    intro v hv hv0
    rcases mem_ex15Root_iff.mp hv with rfl | ⟨h3, h5, h12⟩
    · exact absurd rfl hv0
    · by_cases heq : v = vec2 9 3
      · rw [heq]
      · refine le_of_lt (degLex_lt_iff_fin2.mpr ?_)
        simp only [vec2_zero, vec2_one]
        by_contra hnot
        push Not at hnot
        have hdeg : v 0 + v 1 = 12 := by omega
        have hv1 : v 1 = 2 ∨ v 1 = 3 := by omega
        rcases hv1 with h2 | h3'
        · have hv0' : v 0 = 10 := by omega
          omega
        · have hv0' : v 0 = 9 := by omega
          exact heq (by rw [vec2_eta v, hv0', h3'])
  cases ls with
  | nil =>
    dsimp only [ex15Min]
    refine ⟨(mem_ex15OfSmall_iff).mpr (.inl h93R), by simp [vec2_eq_zero_iff], fun v hv hv0 ↦ ?_⟩
    rcases (mem_ex15OfSmall_iff).mp hv with hvR | hnil
    · exact h93_minR v hvR hv0
    · simp at hnil
  | cons p ps =>
    have hspec : ∀ l : List (ℕ × ℕ), l ≠ [] →
        ex15Min l ∈ l ∧ ∀ q ∈ l, q = ex15Min l ∨ pairDegLexLt (ex15Min l) q = true := by
      intro l hl
      induction l with
      | nil => exact (hl rfl).elim
      | cons a t ih =>
        cases t with
        | nil =>
          refine ⟨by simp [ex15Min], fun q hq ↦ ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          subst hq
          exact .inl rfl
        | cons b t' =>
          obtain ⟨hm, hle⟩ := ih (by simp)
          dsimp only [ex15Min]
          split_ifs with hlt
          · refine ⟨List.mem_cons_self, fun q hq ↦ ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact .inl rfl
            · right
              rcases hle q hq' with rfl | hmq
              · exact hlt
              · rw [pairDegLexLt_iff] at hlt hmq ⊢
                exact lt_trans hlt hmq
          · refine ⟨List.mem_cons_of_mem a hm, fun q hq ↦ ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq'
            · by_cases heq : q = ex15Min (b :: t')
              · exact .inl heq
              · right
                rw [pairDegLexLt_iff]
                by_contra hnot
                have hlt' : vec2 q.1 q.2 ≺[MonomialOrder.degLex]
                    vec2 (ex15Min (b :: t')).1 (ex15Min (b :: t')).2 := by
                  refine lt_of_le_of_ne (not_lt.mp hnot) ?_
                  intro hsym
                  have heq' := vec2_inj.mp (MonomialOrder.degLex.toSyn.injective hsym)
                  exact heq (Prod.ext heq'.1 heq'.2)
                exact hlt (pairDegLexLt_iff.mpr hlt')
            · exact hle q hq'
    obtain ⟨hm_mem, hm_le⟩ := hspec (p :: ps) (by simp)
    have hm_bnd := ex15_small_bounds hok hm_mem
    refine ⟨(mem_ex15OfSmall_iff).mpr (.inr (by simpa using hm_mem)),
      fun h0 ↦ by have := DFunLike.congr_fun h0 1; simp at this; omega, fun v hv hv0 ↦ ?_⟩
    rcases (mem_ex15OfSmall_iff).mp hv with hvR | hvL
    · have hm_lt_93 : vec2 (ex15Min (p :: ps)).1 (ex15Min (p :: ps)).2 ≺[MonomialOrder.degLex]
          vec2 9 3 := degLex_lt_iff_fin2.mpr (.inl (by simp; omega))
      exact le_trans (le_of_lt hm_lt_93) (h93_minR v hvR hv0)
    · rcases hm_le (v 0, v 1) hvL with heq | hlt
      · have h0' : (ex15Min (p :: ps)).1 = v 0 := congrArg Prod.fst heq.symm
        have h1' : (ex15Min (p :: ps)).2 = v 1 := congrArg Prod.snd heq.symm
        rw [vec2_eta v, ← h0', ← h1']
      · have hlt' := pairDegLexLt_iff.mp hlt
        rw [← vec2_eta v] at hlt'
        exact le_of_lt hlt'

/-- Computable child predicate in Algorithm 2 for `ex15OfSmall ls`. -/
@[expose] def isEx15FrobChildPair (ls : List (ℕ × ℕ)) (x : ℕ × ℕ) : Bool :=
  ex15SmallPairs.contains x && !(ls.contains x) &&
    pairDegLexLt x (ex15Min ls) &&
    (decide (12 ≤ 2 * x.1 + 2 * x.2) || ls.contains (2 * x.1, 2 * x.2)) &&
    ls.all (fun s ↦ decide (12 ≤ x.1 + s.1 + x.2 + s.2) || ls.contains (x.1 + s.1, x.2 + s.2)) &&
    ex12PPairs.any fun p ↦
      decide (3 * (x.2 + p.2) ≤ x.1 + p.1 ∧ x.1 + p.1 ≤ 5 * (x.2 + p.2)) &&
        (decide (12 ≤ x.1 + p.1 + x.2 + p.2) || ls.contains (x.1 + p.1, x.2 + p.2))

/-- List of computable child extensions `x` of `ls` in Algorithm 2 for `ex15OfSmall ls`. -/
@[expose] def ex15FrobChildrenPairs (ls : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ex15SmallPairs.filter (isEx15FrobChildPair ls)

lemma isEx15FrobChildPair_def (ls : List (ℕ × ℕ)) (x : ℕ × ℕ) :
    isEx15FrobChildPair ls x =
      (ex15SmallPairs.contains x && !(ls.contains x) &&
        pairDegLexLt x (ex15Min ls) &&
        (decide (12 ≤ 2 * x.1 + 2 * x.2) || ls.contains (2 * x.1, 2 * x.2)) &&
        ls.all (fun s ↦
          decide (12 ≤ x.1 + s.1 + x.2 + s.2) || ls.contains (x.1 + s.1, x.2 + s.2)) &&
        ex12PPairs.any fun p ↦
          decide (3 * (x.2 + p.2) ≤ x.1 + p.1 ∧ x.1 + p.1 ≤ 5 * (x.2 + p.2)) &&
            (decide (12 ≤ x.1 + p.1 + x.2 + p.2) || ls.contains (x.1 + p.1, x.2 + p.2))) := by
  rfl

lemma ex15FrobChildrenPairs_def (ls : List (ℕ × ℕ)) :
    ex15FrobChildrenPairs ls = ex15SmallPairs.filter (isEx15FrobChildPair ls) := by
  rfl

lemma isEx15ValidSmall_cons_of_child {ls : List (ℕ × ℕ)} (hok : isEx15ValidSmall ls = true)
    {x : ℕ × ℕ} (hx : isEx15FrobChildPair ls x = true) :
    isEx15ValidSmall (x :: ls) = true := by
  simp only [isEx15FrobChildPair, Bool.and_eq_true, List.contains_eq_mem, Bool.not_eq_true',
    decide_eq_false_iff_not, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hx
  obtain ⟨⟨⟨⟨⟨hxS, hxnot⟩, _⟩, h2x⟩, hall⟩, _⟩ := hx
  simp only [isEx15ValidSmall, Bool.and_eq_true, List.all_eq_true,
    List.contains_eq_mem, List.nodup_cons, Bool.or_eq_true, decide_eq_true_eq] at hok ⊢
  refine ⟨⟨fun p hp ↦ (List.mem_cons.mp hp).elim (fun h ↦ h ▸ hxS) (hok.1.1 p),
    ⟨hxnot, hok.1.2⟩⟩, ?_⟩
  intro a ha b hb
  rcases List.mem_cons.mp ha with hax | haL
  · rw [hax]
    rcases List.mem_cons.mp hb with hbx | hbL
    · rw [hbx]
      rcases h2x with h12 | hmem
      · left; omega
      · right
        refine List.mem_cons.mpr (.inr ?_)
        rwa [← two_mul x.1, ← two_mul x.2]
    · rcases hall b hbL with h12 | hmem
      · left; exact h12
      · right; exact List.mem_cons.mpr (.inr hmem)
  · rcases List.mem_cons.mp hb with hbx | hbL
    · rw [hbx]
      rcases hall a haL with h12 | hmem
      · left; omega
      · right
        have heq : (a.1 + x.1, a.2 + x.2) = (x.1 + a.1, x.2 + a.2) :=
          Prod.ext (by omega) (by omega)
        rw [heq]
        exact List.mem_cons.mpr (.inr hmem)
    · rcases hok.2 a haL b hbL with h12 | hmem
      · left; exact h12
      · right; exact List.mem_cons.mpr (.inr hmem)

end Example15Setup

end Papers.arxiv_2510_13612
