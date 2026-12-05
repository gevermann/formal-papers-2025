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

public import Papers.arxiv_2510_13612.TwoDimCones

import Mathlib.Tactic.FinCases

/-!
# The Two-Dimensional Cone $\mathcal{C}_{5,3}$ and Bounded-Gap Submonoid Builder

This module formalizes the two-dimensional integer cone $\mathcal{C} = \langle (5, 1), (3, 1)
\rangle \le \mathbb{N}^2$ (`exCone53`) used in Examples 12, 15, and 19 of J. I. Farrán,
J. C. Rosales, R. Tapia-Ramos, and A. Vigneron-Tenorio, *On some affine semigroups characterized by
a finite-state automata* (`arXiv:2510.13612v1`), together with the bounded-gap submonoid constructor
`ex53OfGaps` and its `degLex` Frobenius-element computation inside `y ≤ 5`, under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2510_13612.exCone53`, `Papers.arxiv_2510_13612.mem_exCone53_iff`,
  `Papers.arxiv_2510_13612.exCone53_fg`, `Papers.arxiv_2510_13612.exCone53_hasFullDimCone`,
  `Papers.arxiv_2510_13612.exCone53_split`, `Papers.arxiv_2510_13612.msg_exCone53`:
  membership, full-dimensionality, vertical splitting, and minimal generators of
  $\mathcal{C}_{5,3}$.
- `Papers.arxiv_2510_13612.ex53Box5`, `Papers.arxiv_2510_13612.ex53Box4`,
  `Papers.arxiv_2510_13612.isEx53ValidGaps`, `Papers.arxiv_2510_13612.ex53OfGaps`,
  `Papers.arxiv_2510_13612.gaps_ex53OfGaps`, `Papers.arxiv_2510_13612.isCSemigroup_ex53OfGaps`,
  `Papers.arxiv_2510_13612.genus_ex53OfGaps`: computable finite-gap submonoid builder.
- `Papers.arxiv_2510_13612.pairDegLexLt`, `Papers.arxiv_2510_13612.ex53DegLexMax`,
  `Papers.arxiv_2510_13612.frobeniusElem_ex53OfGaps`,
  `Papers.arxiv_2510_13612.frobeniusWithBot_lt_vec2_iff`: exact `degLex` Frobenius evaluation.

## Source correspondence

- Sections 3–5, Examples 12, 15, and 19 (`Csemig_and_automata_arXiv.tex`, lines 475–623 and
  696–735): `exCone53` and bounded-gap submonoid infrastructure.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_13612

open scoped MonomialOrder

/-- The integer cone $\mathcal{C} \le \mathbb{N}^2$ spanned by `{(5, 1), (3, 1)}`
(`Csemig_and_automata_arXiv.tex`, Examples 12, 15, and 19). -/
def exCone53 : AddSubmonoid (Fin 2 →₀ ℕ) :=
  integerCone ({![5, 1], ![3, 1]} : Finset (Fin 2 → ℚ))

theorem mem_exCone53_iff {x : Fin 2 →₀ ℕ} :
    x ∈ exCone53 ↔ 3 * x 1 ≤ x 0 ∧ x 0 ≤ 5 * x 1 :=
  mem_integerCone_five_three_iff

theorem exCone53_fg : exCone53.FG :=
  fg_integerCone _

theorem exCone53_hasFullDimCone : HasFullDimCone exCone53 := by
  rw [hasFullDimCone_iff]
  have hspan : Submodule.span ℚ (natConeCast 2 '' (exCone53 : Set (Fin 2 →₀ ℕ))) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro w
    have h31 : natConeCast 2 (vec2 3 1) ∈
        Submodule.span ℚ (natConeCast 2 '' (exCone53 : Set (Fin 2 →₀ ℕ))) :=
      Submodule.subset_span ⟨vec2 3 1, mem_exCone53_iff.mpr (by simp), rfl⟩
    have h41 : natConeCast 2 (vec2 4 1) ∈
        Submodule.span ℚ (natConeCast 2 '' (exCone53 : Set (Fin 2 →₀ ℕ))) :=
      Submodule.subset_span ⟨vec2 4 1, mem_exCone53_iff.mpr (by simp), rfl⟩
    have he0 : (![1, 0] : Fin 2 → ℚ) ∈
        Submodule.span ℚ (natConeCast 2 '' (exCone53 : Set (Fin 2 →₀ ℕ))) := by
      have heq : natConeCast 2 (vec2 4 1) - natConeCast 2 (vec2 3 1) = (![1, 0] : Fin 2 → ℚ) := by
        ext i; fin_cases i <;> norm_num
      exact heq ▸ sub_mem h41 h31
    have he1 : (![0, 1] : Fin 2 → ℚ) ∈
        Submodule.span ℚ (natConeCast 2 '' (exCone53 : Set (Fin 2 →₀ ℕ))) := by
      have heq : natConeCast 2 (vec2 3 1) - (3 : ℚ) • (![1, 0] : Fin 2 → ℚ) =
          (![0, 1] : Fin 2 → ℚ) := by
        ext i; fin_cases i <;> norm_num
      exact heq ▸ sub_mem h31 (Submodule.smul_mem _ _ he0)
    have hw : w = w 0 • (![1, 0] : Fin 2 → ℚ) + w 1 • (![0, 1] : Fin 2 → ℚ) := by
      ext i; fin_cases i <;> simp
    rw [hw]
    exact add_mem (Submodule.smul_mem _ _ he0) (Submodule.smul_mem _ _ he1)
  rw [hspan, finrank_top, Module.finrank_fin_fun]

/-- Split any nonzero element `(x, y) ∈ exCone53` along `y = y₁ + (y - y₁)` inside `exCone53`. -/
theorem exCone53_split {x y y₁ : ℕ} (h3 : 3 * y ≤ x) (h5 : x ≤ 5 * y) (hy : y₁ ≤ y) :
    let x₁ := min (5 * y₁) (x - 3 * (y - y₁))
    vec2 x₁ y₁ ∈ exCone53 ∧ vec2 (x - x₁) (y - y₁) ∈ exCone53 ∧
      vec2 x₁ y₁ + vec2 (x - x₁) (y - y₁) = vec2 x y := by
  intro x₁
  have hx1_le : x₁ ≤ x := by dsimp [x₁]; omega
  refine ⟨mem_exCone53_iff.mpr (by simp only [vec2_zero, vec2_one]; dsimp [x₁]; omega),
    mem_exCone53_iff.mpr (by simp only [vec2_zero, vec2_one]; dsimp [x₁]; omega), ?_⟩
  rw [vec2_add, Nat.add_sub_of_le hx1_le, Nat.add_sub_of_le hy]

/-- Exact minimal generating set $\mathrm{msg}(\mathcal{C}_{5,3}) = \{(3,1),(4,1),(5,1)\}$. -/
theorem msg_exCone53 : msg exCone53 = {vec2 3 1, vec2 4 1, vec2 5 1} := by
  ext a
  rw [mem_msg_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨haC, ha0, hmin⟩
    have ha_b := mem_exCone53_iff.mp haC
    have ha1_pos : 1 ≤ a 1 := by
      by_contra hlt
      have h1z : a 1 = 0 := by omega
      have h0z : a 0 = 0 := by omega
      exact ha0 (by rw [vec2_eta a, h0z, h1z]; simp)
    by_cases ha1 : a 1 = 1
    · have ha0_cases : a 0 = 3 ∨ a 0 = 4 ∨ a 0 = 5 := by omega
      rcases ha0_cases with h3 | h4 | h5
      · exact .inl (by rw [vec2_eta a, h3, ha1])
      · exact .inr (.inl (by rw [vec2_eta a, h4, ha1]))
      · exact .inr (.inr (by rw [vec2_eta a, h5, ha1]))
    · exfalso
      obtain ⟨huC, hvC, huv⟩ := exCone53_split ha_b.1 ha_b.2 (by omega : 1 ≤ a 1)
      set x₁ := min (5 * 1) (a 0 - 3 * (a 1 - 1))
      have hu0 : vec2 x₁ 1 ≠ 0 := by
        intro h0
        have := DFunLike.congr_fun h0 1
        simp at this
      have hv0 : vec2 (a 0 - x₁) (a 1 - 1) ≠ 0 := by
        intro h0
        have := DFunLike.congr_fun h0 1
        simp only [vec2_one, Finsupp.coe_zero, Pi.zero_apply] at this
        omega
      exact hmin _ huC _ hvC hu0 hv0 (huv.trans (vec2_eta a).symm)
  · rintro (rfl | rfl | rfl) <;>
      refine ⟨mem_exCone53_iff.mpr (by simp), by simp, fun u hu v hv hu0 hv0 huv ↦ ?_⟩ <;>
      have hu_b := mem_exCone53_iff.mp hu <;>
      have hv_b := mem_exCone53_iff.mp hv <;>
      have hu1 : u 1 ≠ 0 := (fun h ↦ hu0 (by rw [vec2_eta u, h]; simp [show u 0 = 0 by omega])) <;>
      have hv1 : v 1 ≠ 0 := (fun h ↦ hv0 (by rw [vec2_eta v, h]; simp [show v 0 = 0 by omega])) <;>
      have h1 := DFunLike.congr_fun huv 1 <;>
      simp only [Finsupp.coe_add, Pi.add_apply, vec2_one] at h1 <;>
      omega

/-- All nonzero lattice points `(x, y) ∈ exCone53` with `1 ≤ y ≤ 5` (35 points). -/
@[expose] def ex53Box5 : List (ℕ × ℕ) :=
  [(3, 1), (4, 1), (5, 1),
   (6, 2), (7, 2), (8, 2), (9, 2), (10, 2),
   (9, 3), (10, 3), (11, 3), (12, 3), (13, 3), (14, 3), (15, 3),
   (12, 4), (13, 4), (14, 4), (15, 4), (16, 4), (17, 4), (18, 4), (19, 4), (20, 4),
   (15, 5), (16, 5), (17, 5), (18, 5), (19, 5), (20, 5), (21, 5), (22, 5), (23, 5),
   (24, 5), (25, 5)]

/-- Nonzero lattice points `(x, y) ∈ exCone53` with `1 ≤ y ≤ 4` (24 points). -/
@[expose] def ex53Box4 : List (ℕ × ℕ) :=
  [(3, 1), (4, 1), (5, 1),
   (6, 2), (7, 2), (8, 2), (9, 2), (10, 2),
   (9, 3), (10, 3), (11, 3), (12, 3), (13, 3), (14, 3), (15, 3),
   (12, 4), (13, 4), (14, 4), (15, 4), (16, 4), (17, 4), (18, 4), (19, 4), (20, 4)]

lemma mem_ex53Box5_iff {x y : ℕ} :
    (x, y) ∈ ex53Box5 ↔ 1 ≤ y ∧ y ≤ 5 ∧ 3 * y ≤ x ∧ x ≤ 5 * y := by
  constructor
  · intro h
    have hAll : ex53Box5.all (fun p ↦
        decide (1 ≤ p.2 ∧ p.2 ≤ 5 ∧ 3 * p.2 ≤ p.1 ∧ p.1 ≤ 5 * p.2)) = true := by
      decide
    exact decide_eq_true_eq.mp (List.all_eq_true.mp hAll (x, y) h)
  · rintro ⟨hy1, hy5, h3, h5⟩
    have hAll : (List.range 26).all (fun a ↦ (List.range 6).all fun b ↦
        !decide (1 ≤ b ∧ b ≤ 5 ∧ 3 * b ≤ a ∧ a ≤ 5 * b) ||
          decide ((a, b) ∈ ex53Box5)) = true := by
      decide
    have hx25 : x < 26 := by omega
    have hy6 : y < 6 := by omega
    have hrow := List.all_eq_true.mp
      (List.all_eq_true.mp hAll x (List.mem_range.mpr hx25)) y (List.mem_range.mpr hy6)
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at hrow
    exact hrow.resolve_left (not_not.mpr ⟨hy1, hy5, h3, h5⟩)

lemma mem_ex53Box4_of_bounds {x y : ℕ} (hy1 : 1 ≤ y) (hy4 : y ≤ 4) (h3 : 3 * y ≤ x)
    (h5 : x ≤ 5 * y) : (x, y) ∈ ex53Box4 := by
  have hAll : (List.range 21).all (fun a ↦ (List.range 5).all fun b ↦
      !decide (1 ≤ b ∧ b ≤ 4 ∧ 3 * b ≤ a ∧ a ≤ 5 * b) ||
        decide ((a, b) ∈ ex53Box4)) = true := by
    decide
  have hx20 : x < 21 := by omega
  have hy5 : y < 5 := by omega
  have hrow := List.all_eq_true.mp
    (List.all_eq_true.mp hAll x (List.mem_range.mpr hx20)) y (List.mem_range.mpr hy5)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at hrow
  exact hrow.resolve_left (not_not.mpr ⟨hy1, hy4, h3, h5⟩)

/-- Boolean validity check for a finite list of gaps `gs` inside `ex53Box5`: every gap lies in
`ex53Box5`, `gs` has no duplicates, and `exCone53 \ gs` is closed under addition. -/
@[expose] def isEx53ValidGaps (gs : List (ℕ × ℕ)) : Bool :=
  gs.all (fun p ↦ decide (1 ≤ p.2 ∧ p.2 ≤ 5 ∧ 3 * p.2 ≤ p.1 ∧ p.1 ≤ 5 * p.2)) &&
    gs.Nodup &&
    ex53Box4.all fun a ↦
      ex53Box4.all fun b ↦
        decide (5 < a.2 + b.2) ||
          gs.contains a || gs.contains b || !(gs.contains (a.1 + b.1, a.2 + b.2))

lemma isEx53ValidGaps_def (gs : List (ℕ × ℕ)) :
    isEx53ValidGaps gs =
      (gs.all (fun p ↦ decide (1 ≤ p.2 ∧ p.2 ≤ 5 ∧ 3 * p.2 ≤ p.1 ∧ p.1 ≤ 5 * p.2)) &&
        gs.Nodup &&
        ex53Box4.all fun a ↦
          ex53Box4.all fun b ↦
            decide (5 < a.2 + b.2) ||
              gs.contains a || gs.contains b || !(gs.contains (a.1 + b.1, a.2 + b.2))) := by
  rfl

lemma ex53_gap_bounds {gs : List (ℕ × ℕ)} (hok : isEx53ValidGaps gs = true)
    {x y : ℕ} (h : (x, y) ∈ gs) : 1 ≤ y ∧ y ≤ 5 ∧ 3 * y ≤ x ∧ x ≤ 5 * y := by
  simp only [isEx53ValidGaps, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  exact hok.1.1 (x, y) h

lemma ex53_nodup {gs : List (ℕ × ℕ)} (hok : isEx53ValidGaps gs = true) : gs.Nodup := by
  simp only [isEx53ValidGaps, Bool.and_eq_true, decide_eq_true_eq] at hok
  exact hok.1.2

lemma ex53_add_closed {gs : List (ℕ × ℕ)} (hok : isEx53ValidGaps gs = true)
    {a b : Fin 2 →₀ ℕ} (haC : a ∈ exCone53) (haG : (a 0, a 1) ∉ gs)
    (hbC : b ∈ exCone53) (hbG : (b 0, b 1) ∉ gs) :
    ((a + b) 0, (a + b) 1) ∉ gs := by
  intro habG
  have hbnd := ex53_gap_bounds hok habG
  have ha_b := mem_exCone53_iff.mp haC
  have hb_b := mem_exCone53_iff.mp hbC
  have hab0 : (a + b) 0 = a 0 + b 0 := rfl
  have hab1 : (a + b) 1 = a 1 + b 1 := rfl
  by_cases ha1 : a 1 = 0
  · have ha0 : a 0 = 0 := by omega
    have heq : (a 0 + b 0, a 1 + b 1) = (b 0, b 1) := Prod.ext (by omega) (by omega)
    rw [hab0, hab1, heq] at habG
    exact hbG habG
  · by_cases hb1 : b 1 = 0
    · have hb0 : b 0 = 0 := by omega
      have heq : (a 0 + b 0, a 1 + b 1) = (a 0, a 1) := Prod.ext (by omega) (by omega)
      rw [hab0, hab1, heq] at habG
      exact haG habG
    · have hab_le5 : a 1 + b 1 ≤ 5 := by rw [hab1] at hbnd; exact hbnd.2.1
      have ha_box : (a 0, a 1) ∈ ex53Box4 :=
        mem_ex53Box4_of_bounds (by omega) (by omega) ha_b.1 ha_b.2
      have hb_box : (b 0, b 1) ∈ ex53Box4 :=
        mem_ex53Box4_of_bounds (by omega) (by omega) hb_b.1 hb_b.2
      simp only [isEx53ValidGaps, Bool.and_eq_true, List.all_eq_true] at hok
      have hrow := hok.2 (a 0, a 1) ha_box (b 0, b 1) hb_box
      simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq,
        Bool.not_eq_true', decide_eq_false_iff_not] at hrow
      rcases hrow with ((hgt5 | h) | h) | h
      · omega
      · exact haG h
      · exact hbG h
      · exact h habG

/-- Submonoid of `exCone53` obtained by removing a verified finite gap list `gs` inside
`ex53Box5`. -/
def ex53OfGaps (gs : List (ℕ × ℕ)) (hok : isEx53ValidGaps gs = true) :
    AddSubmonoid (Fin 2 →₀ ℕ) where
  carrier := {v | v ∈ exCone53 ∧ (v 0, v 1) ∉ gs}
  zero_mem' := ⟨zero_mem exCone53, fun h ↦ by have := ex53_gap_bounds hok h; simp at this⟩
  add_mem' {_ _} ha hb :=
    ⟨add_mem ha.1 hb.1, ex53_add_closed hok ha.1 ha.2 hb.1 hb.2⟩

@[simp]
theorem mem_ex53OfGaps_iff {gs : List (ℕ × ℕ)} {hok : isEx53ValidGaps gs = true}
    {v : Fin 2 →₀ ℕ} :
    v ∈ ex53OfGaps gs hok ↔ v ∈ exCone53 ∧ (v 0, v 1) ∉ gs := by
  rfl

theorem ex53OfGaps_le {gs : List (ℕ × ℕ)} (hok : isEx53ValidGaps gs = true) :
    ex53OfGaps gs hok ≤ exCone53 :=
  fun _ hv ↦ hv.1

theorem gaps_ex53OfGaps {gs : List (ℕ × ℕ)} (hok : isEx53ValidGaps gs = true) :
    gaps exCone53 (ex53OfGaps gs hok) = {v | (v 0, v 1) ∈ gs} := by
  ext v
  rw [mem_gaps_iff, mem_ex53OfGaps_iff]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hvC, hnot⟩
    by_contra hnv
    exact hnot ⟨hvC, hnv⟩
  · intro hvG
    have hb := ex53_gap_bounds hok hvG
    exact ⟨mem_exCone53_iff.mpr ⟨hb.2.2.1, hb.2.2.2⟩, fun ⟨_, hn⟩ ↦ hn hvG⟩

theorem isCSemigroup_ex53OfGaps {gs : List (ℕ × ℕ)} (hok : isEx53ValidGaps gs = true) :
    IsCSemigroup exCone53 (ex53OfGaps gs hok) := by
  rw [isCSemigroup_iff]
  refine ⟨ex53OfGaps_le hok, ?_⟩
  have hsub : gaps exCone53 (ex53OfGaps gs hok) =
      (fun p : ℕ × ℕ ↦ vec2 p.1 p.2) '' gs.toFinset := by
    rw [gaps_ex53OfGaps hok]
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, List.mem_toFinset]
    exact ⟨fun h ↦ ⟨(v 0, v 1), h, (vec2_eta v).symm⟩,
      fun ⟨⟨a, b⟩, hab, hveq⟩ ↦ hveq ▸ (by simpa using hab)⟩
  rw [← gaps_def, hsub]
  exact (gs.toFinset.finite_toSet).image _

theorem genus_ex53OfGaps {gs : List (ℕ × ℕ)} (hok : isEx53ValidGaps gs = true) :
    genus exCone53 (ex53OfGaps gs hok) = gs.length := by
  rw [genus_def, gaps_ex53OfGaps hok]
  let pts : List (Fin 2 →₀ ℕ) := gs.map fun p ↦ vec2 p.1 p.2
  have hset : ({v : Fin 2 →₀ ℕ | (v 0, v 1) ∈ gs} : Set (Fin 2 →₀ ℕ)) =
      (pts.toFinset : Set (Fin 2 →₀ ℕ)) := by
    ext v
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, pts, List.mem_map]
    exact ⟨fun h ↦ ⟨(v 0, v 1), h, (vec2_eta v).symm⟩,
      fun ⟨⟨a, b⟩, hab, hveq⟩ ↦ hveq ▸ (by simpa using hab)⟩
  have hnodup : pts.Nodup := by
    refine List.Nodup.map ?_ (ex53_nodup hok)
    intro p₁ p₂ h
    exact Prod.ext (vec2_inj.mp h).1 (vec2_inj.mp h).2
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup, List.length_map]

/-- Boolean `degLex` comparison `(a ≺ b)` on integer pairs. -/
@[expose] def pairDegLexLt (a b : ℕ × ℕ) : Bool :=
  decide (a.1 + a.2 < b.1 + b.2 ∨ (a.1 + a.2 = b.1 + b.2 ∧ a.1 < b.1))

lemma pairDegLexLt_iff {a b : ℕ × ℕ} :
    pairDegLexLt a b = true ↔ vec2 a.1 a.2 ≺[MonomialOrder.degLex] vec2 b.1 b.2 := by
  rw [pairDegLexLt, decide_eq_true_eq, degLex_lt_iff_fin2]
  simp only [vec2_zero, vec2_one]

/-- Computable maximum of a list of pairs under `degLex`, returning `(0, 0)` on `[]`. -/
@[expose] def ex53DegLexMax : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (0, 0)
  | [p] => p
  | a :: b :: t =>
    let m := ex53DegLexMax (b :: t)
    if pairDegLexLt m a then a else m

private lemma ex53DegLexMax_mem_and_max {gs : List (ℕ × ℕ)} (hne : gs ≠ []) :
    ex53DegLexMax gs ∈ gs ∧
      ∀ p ∈ gs, p = ex53DegLexMax gs ∨ pairDegLexLt p (ex53DegLexMax gs) = true := by
  induction gs with
  | nil => exact (hne rfl).elim
  | cons a t ih =>
    cases t with
    | nil =>
      refine ⟨by simp [ex53DegLexMax], fun p hp ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact .inl rfl
    | cons b t' =>
      obtain ⟨hm, hle⟩ := ih (by simp)
      dsimp only [ex53DegLexMax]
      split_ifs with hlt
      · refine ⟨List.mem_cons_self, fun p hp ↦ ?_⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact .inl rfl
        · right
          rcases hle p hp' with rfl | hp_lt
          · exact hlt
          · rw [pairDegLexLt_iff] at hp_lt hlt ⊢
            exact lt_trans hp_lt hlt
      · refine ⟨List.mem_cons_of_mem a hm, fun p hp ↦ ?_⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · by_cases heq : p = ex53DegLexMax (b :: t')
          · exact .inl heq
          · right
            rw [pairDegLexLt_iff]
            by_contra hnot
            have hlt' : vec2 (ex53DegLexMax (b :: t')).1 (ex53DegLexMax (b :: t')).2 ≺[
                MonomialOrder.degLex] vec2 p.1 p.2 := by
              refine lt_of_le_of_ne (not_lt.mp hnot) ?_
              intro hsym
              have heq' := vec2_inj.mp (MonomialOrder.degLex.toSyn.injective hsym)
              exact heq (Prod.ext heq'.1 heq'.2).symm
            exact hlt (pairDegLexLt_iff.mpr hlt')
        · exact hle p hp'

theorem frobeniusElem_ex53OfGaps {gs : List (ℕ × ℕ)} (hok : isEx53ValidGaps gs = true)
    (hne : gs ≠ []) :
    frobeniusElem exCone53 MonomialOrder.degLex (ex53OfGaps gs hok) =
      vec2 (ex53DegLexMax gs).1 (ex53DegLexMax gs).2 := by
  obtain ⟨hm_mem, hm_max⟩ := ex53DegLexMax_mem_and_max hne
  have hS := isCSemigroup_ex53OfGaps hok
  have hm_gap : vec2 (ex53DegLexMax gs).1 (ex53DegLexMax gs).2 ∈
      gaps exCone53 (ex53OfGaps gs hok) := by
    rw [gaps_ex53OfGaps hok]
    simpa using hm_mem
  have hS_ne : ex53OfGaps gs hok ≠ exCone53 := fun hEq ↦ by
    rw [hEq, gaps_self] at hm_gap; exact hm_gap
  have hle : ∀ g ∈ gaps exCone53 (ex53OfGaps gs hok),
      g ≼[MonomialOrder.degLex] vec2 (ex53DegLexMax gs).1 (ex53DegLexMax gs).2 := by
    intro g hg
    rw [gaps_ex53OfGaps hok] at hg
    rcases hm_max (g 0, g 1) hg with heq | hlt
    · have hg0 : g 0 = (ex53DegLexMax gs).1 := congrArg Prod.fst heq
      have hg1 : g 1 = (ex53DegLexMax gs).2 := congrArg Prod.snd heq
      have hvec : g = vec2 (ex53DegLexMax gs).1 (ex53DegLexMax gs).2 := by
        rw [vec2_eta g, hg0, hg1]
      rw [hvec]
    · have hlt' := pairDegLexLt_iff.mp hlt
      rw [← vec2_eta g] at hlt'
      exact le_of_lt hlt'
  exact MonomialOrder.degLex.toSyn.injective
    (le_antisymm (hle _ (frobeniusElem_mem_gaps hS hS_ne)) (le_frobeniusElem_of_mem_gaps hS hm_gap))

theorem frobeniusWithBot_lt_vec2_iff {gs : List (ℕ × ℕ)} (hok : isEx53ValidGaps gs = true)
    (a : ℕ × ℕ) :
    MonomialOrder.degLex.toWithBotSyn
        (frobeniusWithBot exCone53 MonomialOrder.degLex (ex53OfGaps gs hok)) <
      (MonomialOrder.degLex.toSyn (vec2 a.1 a.2) :
        WithBot (MonomialOrder.degLex : MonomialOrder (Fin 2)).syn) ↔
      (gs = [] ∨ pairDegLexLt (ex53DegLexMax gs) a = true) := by
  have hS := isCSemigroup_ex53OfGaps hok
  rw [frobeniusWithBot_lt_coe_iff hS]
  cases gs with
  | nil =>
    have hEq : ex53OfGaps [] hok = exCone53 := by
      apply SetLike.coe_injective
      ext v
      simp
    simp [hEq]
  | cons p ps =>
    have hp_gap : vec2 p.1 p.2 ∈ gaps exCone53 (ex53OfGaps (p :: ps) hok) := by
      rw [gaps_ex53OfGaps hok]
      simp
    have hne : ex53OfGaps (p :: ps) hok ≠ exCone53 := fun hEq ↦ by
      rw [hEq, gaps_self] at hp_gap; exact hp_gap
    rw [frobeniusElem_ex53OfGaps hok (List.cons_ne_nil p ps), pairDegLexLt_iff]
    simp only [List.cons_ne_nil, false_or]
    exact ⟨fun h ↦ h.resolve_left hne, Or.inr⟩

end Papers.arxiv_2510_13612
