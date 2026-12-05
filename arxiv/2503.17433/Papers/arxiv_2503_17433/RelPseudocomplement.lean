module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "Congruences
   on posets, relatively pseudocomplemented and Boolean posets", arXiv:2503.17433,
   https://arxiv.org/abs/2503.17433v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17433.Defs
public import Papers.arxiv_2503_17433.PosetCongruence
public import Papers.arxiv_2503_17433.PosetSixExamples

import Mathlib.Tactic.FinCases

/-!
# Relatively Pseudocomplemented Posets and Their Congruences

This module formalizes Section 4 of Ivan Chajda and Helmut Länger, *"Congruences on posets,
relatively pseudocomplemented and Boolean posets"* (`arXiv:2503.17433v1`), covering basic
properties of relative pseudocomplementation, congruences on relatively pseudocomplemented posets,
the ternary Malcev operator `T(x, y, z) = Max L((x * y) * z, (z * y) * x)`, deductive systems and
ideal terms, and strong filters determining congruences `Θ_F`, verified under standard Lean axioms.

## Main declarations

- **Example 4.1**: `PosetSix.himp_table` (the 6×6 operation table of `*` on `PosetSix`).
- **Lemma 4.2**: `IsRelPseudocomplementedPoset.le_himp_iff`,
  `IsRelPseudocomplementedPoset.le_himp_comm`, `IsRelPseudocomplementedPoset.le_himp_self`,
  `IsRelPseudocomplementedPoset.himp_self_himp`, `IsRelPseudocomplementedPoset.himp_self_eq_top`,
  `IsRelPseudocomplementedPoset.top_himp`, `IsRelPseudocomplementedPoset.himp_eq_top_iff`,
  `IsRelPseudocomplementedPoset.le_himp`, `IsRelPseudocomplementedPoset.le_himp_himp`,
  `IsRelPseudocomplementedPoset.himp_le_himp_right`,
  `IsRelPseudocomplementedPoset.himp_le_himp_left`,
  `IsRelPseudocomplementedPoset.himp_himp_himp`,
  `IsRelPseudocomplementedPoset.le_himp_himp_left_iff`,
  `IsRelPseudocomplementedPoset.le_himp_himp_right_iff`,
  `IsRelPseudocomplementedPoset.lowerBounds_himp_eq`.
- **Definition 4.3 & Example 4.4**: `RelPseudocomplementedCon`
  API (`refl`, `symm`, `trans`, `eqClass`, `ker`, `le_def`, `diag`, `univ`) and complete
  classification `PosetSix.relPseudocomplementedCon_eq_cases`.
- **Malcev operator, Lemma 4.5 & Theorem 4.6**: `IsMalcevOp`,
  `rpcMalcevOp`, `isMalcevOp_rpcMalcevOp`, `isCompatibleTernaryOp_rpcMalcevOp`, and
  `relPseudocomplementedConOfCompatible`.
- **Example 4.7 (Figure 3)**: `PosetEight.himp_table`, `PosetEight.delta`, `PosetEight.theta1`,
  `PosetEight.theta2`, `PosetEight.nabla`, `PosetEight.relPseudocomplementedCon_eq_cases`, and
  `PosetEight.theta1_theta2_greatest_lower_bound`.
- **Lemma 4.8**: `RelPseudocomplementedCon.himp_mem_ker`,
  `RelPseudocomplementedCon.rel_of_himp_mem_ker`, and `PosetSix.lemma4_8_example`.
- **Definition 4.9 & Theorem 4.10**: `IsDeductiveSystem`,
  `RelPseudocomplementedCon.isDeductiveSystem_ker`, `IsIdealTerm`, `IsClosedUnderIdealTerm`,
  `rpcIdealTerm1`, `rpcIdealTerm2`, `isIdealTerm_rpcIdealTerm1`, `isIdealTerm_rpcIdealTerm2`,
  `isDeductiveSystem_of_closed_rpcIdealTerms`, and `ker_closed_rpcIdealTerms`.
- **Definition 4.11, Lemma 4.12 & Proposition 4.13**: `thetaOfSet`, `IsRpcFilter`,
  `IsStrongRpcFilter`, `IsDeductiveSystem.isRpcFilter`,
  `RelPseudocomplementedCon.isStrongRpcFilter_ker`, and `thetaOfSet_iff_himp_mem`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_17433

/-! ### Example 4.1: Relative pseudocomplementation table on `PosetSix` -/

namespace PosetSix

/-- Complete 6×6 operation table of relative pseudocomplementation `*` (`⇨`) on `PosetSix`
(Example 4.1). -/
theorem himp_table :
    ((zero ⇨ zero = one) ∧ (zero ⇨ a = one) ∧ (zero ⇨ b = one) ∧ (zero ⇨ c = one) ∧
      (zero ⇨ d = one) ∧ (zero ⇨ one = one)) ∧
    ((a ⇨ zero = b) ∧ (a ⇨ a = one) ∧ (a ⇨ b = b) ∧ (a ⇨ c = one) ∧ (a ⇨ d = one) ∧
      (a ⇨ one = one)) ∧
    ((b ⇨ zero = a) ∧ (b ⇨ a = a) ∧ (b ⇨ b = one) ∧ (b ⇨ c = one) ∧ (b ⇨ d = one) ∧
      (b ⇨ one = one)) ∧
    ((c ⇨ zero = zero) ∧ (c ⇨ a = a) ∧ (c ⇨ b = b) ∧ (c ⇨ c = one) ∧ (c ⇨ d = d) ∧
      (c ⇨ one = one)) ∧
    ((d ⇨ zero = zero) ∧ (d ⇨ a = a) ∧ (d ⇨ b = b) ∧ (d ⇨ c = c) ∧ (d ⇨ d = one) ∧
      (d ⇨ one = one)) ∧
    ((one ⇨ zero = zero) ∧ (one ⇨ a = a) ∧ (one ⇨ b = b) ∧ (one ⇨ c = c) ∧ (one ⇨ d = d) ∧
      (one ⇨ one = one)) := by
  repeat' constructor

end PosetSix

/-! ### Lemma 4.2: Basic properties of relative pseudocomplementation -/

namespace IsRelPseudocomplementedPoset

section Basic

variable {P : Type*} [PartialOrder P] [HImp P] [IsRelPseudocomplementedPoset P]

/-- Lemma 4.2 (i), part 1: `a ≤ b ⇨ c ↔ L(a, b) ≤ c`. -/
theorem le_himp_iff (a b c : P) : a ≤ b ⇨ c ↔ ∀ w ∈ lowerBounds {a, b}, w ≤ c := by
  rw [IsRelPseudocomplementedPoset.le_himp_iff_lowerBounds b c a, Set.pair_comm]

/-- Lemma 4.2 (i), part 2: `a ≤ b ⇨ c ↔ b ≤ a ⇨ c`. -/
theorem le_himp_comm (a b c : P) : a ≤ b ⇨ c ↔ b ≤ a ⇨ c := by
  rw [le_himp_iff, le_himp_iff, Set.pair_comm]

/-- Every element lies below `a ⇨ a`. -/
theorem le_himp_self (x a : P) : x ≤ a ⇨ a := by
  rw [le_himp_iff]; exact fun _ hw ↦ hw (Set.mem_insert_of_mem x rfl)

omit [HImp P] [IsRelPseudocomplementedPoset P] in
private lemma mem_lowerBounds_pair_iff {x y w : P} :
    w ∈ lowerBounds {x, y} ↔ w ≤ x ∧ w ≤ y := by
  simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq]

/-- `(a ⇨ a) ⇨ b = b` for all `a, b : P`. -/
theorem himp_self_himp_right (a b : P) : (a ⇨ a) ⇨ b = b := by
  apply le_antisymm
  · exact (le_himp_iff ((a ⇨ a) ⇨ b) (a ⇨ a) b).mp le_rfl ((a ⇨ a) ⇨ b)
      (mem_lowerBounds_pair_iff.mpr ⟨le_rfl, le_himp_self ((a ⇨ a) ⇨ b) a⟩)
  · rw [le_himp_iff]; exact fun _ hw ↦ hw (Set.mem_insert b {a ⇨ a})

/-- Lemma 4.2 (ii), second part without `OrderTop`: `(a ⇨ a) ⇨ a = a`. -/
theorem himp_self_himp (a : P) : (a ⇨ a) ⇨ a = a := himp_self_himp_right a a

/-- Equivalence `a ⇨ b = c ⇨ c ↔ a ≤ b` without `OrderTop`. -/
theorem himp_eq_himp_self_iff (a b c : P) : a ⇨ b = c ⇨ c ↔ a ≤ b := by
  refine ⟨fun h ↦ (le_himp_iff a a b).mp (h ▸ le_himp_self a c) a
    (mem_lowerBounds_pair_iff.mpr ⟨le_rfl, le_rfl⟩), fun hab ↦ ?_⟩
  apply le_antisymm (le_himp_self (a ⇨ b) c)
  rw [le_himp_iff]; exact fun _ hw ↦ (hw (Set.mem_insert_of_mem (c ⇨ c) rfl)).trans hab

/-- Lemma 4.2 (iv): `b ≤ a ⇨ b`. -/
theorem le_himp (a b : P) : b ≤ a ⇨ b := by
  rw [le_himp_iff]; exact fun _ hw ↦ hw (Set.mem_insert b {a})

/-- Lemma 4.2 (v): `a ≤ (a ⇨ b) ⇨ b`. -/
theorem le_himp_himp (a b : P) : a ≤ (a ⇨ b) ⇨ b := (le_himp_comm a (a ⇨ b) b).mpr le_rfl

/-- Lemma 4.2 (vi), monotonicity in the second argument: `a ≤ b → c ⇨ a ≤ c ⇨ b`. -/
theorem himp_le_himp_right {a b : P} (hab : a ≤ b) (c : P) : c ⇨ a ≤ c ⇨ b := by
  rw [le_himp_iff]; exact fun w hw ↦ ((le_himp_iff (c ⇨ a) c a).mp le_rfl w hw).trans hab

/-- Lemma 4.2 (vi), antitonicity in the first argument: `a ≤ b → b ⇨ c ≤ a ⇨ c`. -/
theorem himp_le_himp_left {a b : P} (hab : a ≤ b) (c : P) : b ⇨ c ≤ a ⇨ c := by
  rw [le_himp_iff]
  intro w hw
  obtain ⟨hw₁, hw₂⟩ := mem_lowerBounds_pair_iff.mp hw
  exact (le_himp_iff (b ⇨ c) b c).mp le_rfl w (mem_lowerBounds_pair_iff.mpr ⟨hw₁, hw₂.trans hab⟩)

/-- Lemma 4.2 (vi): `a ≤ b → c ⇨ a ≤ c ⇨ b ∧ b ⇨ c ≤ a ⇨ c`. -/
theorem himp_mono_anti {a b : P} (hab : a ≤ b) (c : P) : c ⇨ a ≤ c ⇨ b ∧ b ⇨ c ≤ a ⇨ c :=
  ⟨himp_le_himp_right hab c, himp_le_himp_left hab c⟩

/-- Lemma 4.2 (vii): `((a ⇨ b) ⇨ b) ⇨ b = a ⇨ b`. -/
theorem himp_himp_himp (a b : P) : ((a ⇨ b) ⇨ b) ⇨ b = a ⇨ b :=
  le_antisymm (himp_le_himp_left (le_himp_himp a b) b) (le_himp_himp (a ⇨ b) b)

/-- Lemma 4.2 (viii): `a ⇨ b ≤ ((a ⇨ b) ⇨ a) ⇨ b ↔ (a ⇨ b) ⇨ a ≤ (a ⇨ b) ⇨ b`. -/
theorem le_himp_himp_left_iff (a b : P) :
    a ⇨ b ≤ ((a ⇨ b) ⇨ a) ⇨ b ↔ (a ⇨ b) ⇨ a ≤ (a ⇨ b) ⇨ b :=
  le_himp_comm (a ⇨ b) ((a ⇨ b) ⇨ a) b

/-- Lemma 4.2 (ix): `a ⇨ b ≤ ((a ⇨ b) ⇨ b) ⇨ a ↔ (a ⇨ b) ⇨ b ≤ (a ⇨ b) ⇨ a`. -/
theorem le_himp_himp_right_iff (a b : P) :
    a ⇨ b ≤ ((a ⇨ b) ⇨ b) ⇨ a ↔ (a ⇨ b) ⇨ b ≤ (a ⇨ b) ⇨ a :=
  le_himp_comm (a ⇨ b) ((a ⇨ b) ⇨ b) a

/-- Lemma 4.2 (x): `L(a, a ⇨ b) = L(a, b)`. -/
theorem lowerBounds_himp_eq (a b : P) : lowerBounds {a, a ⇨ b} = lowerBounds {a, b} := by
  ext w
  simp only [mem_lowerBounds_pair_iff]
  exact ⟨fun ⟨hwa, hwab⟩ ↦ ⟨hwa, (le_himp_iff (a ⇨ b) a b).mp le_rfl w
      (mem_lowerBounds_pair_iff.mpr ⟨hwab, hwa⟩)⟩,
    fun ⟨hwa, hwb⟩ ↦ ⟨hwa, hwb.trans (le_himp a b)⟩⟩

end Basic

section OrderTop

variable {P : Type*} [PartialOrder P] [HImp P] [IsRelPseudocomplementedPoset P] [OrderTop P]

/-- Lemma 4.2 (ii), first part: `a ⇨ a = ⊤`. -/
@[simp] theorem himp_self_eq_top (a : P) : a ⇨ a = ⊤ := le_antisymm le_top (le_himp_self ⊤ a)

/-- Lemma 4.2 (ii), second part: `⊤ ⇨ a = a`. -/
@[simp] theorem top_himp (a : P) : (⊤ : P) ⇨ a = a := by
  rw [← himp_self_eq_top a, himp_self_himp]

/-- Lemma 4.2 (iii): `a ⇨ b = ⊤ ↔ a ≤ b`. -/
@[simp] theorem himp_eq_top_iff (a b : P) : a ⇨ b = ⊤ ↔ a ≤ b := by
  rw [← himp_self_eq_top a, himp_eq_himp_self_iff]

end OrderTop

end IsRelPseudocomplementedPoset

/-! ### Definition 4.3 & Example 4.4: Congruences on relatively pseudocomplemented posets -/

namespace RelPseudocomplementedCon

section Basic

variable {P : Type*} [PartialOrder P] [HImp P] (Θ Φ : RelPseudocomplementedCon P)

/-- Reflexivity of a congruence on a relatively pseudocomplemented poset. -/
@[refl] theorem refl (x : P) : Θ x x := Θ.iseqv.refl x

/-- Symmetry of a congruence on a relatively pseudocomplemented poset. -/
@[symm] theorem symm {x y : P} (h : Θ x y) : Θ y x := Θ.iseqv.symm h

/-- Transitivity of a congruence on a relatively pseudocomplemented poset. -/
@[trans] theorem trans {x y z : P} (h₁ : Θ x y) (h₂ : Θ y z) : Θ x z := Θ.iseqv.trans h₁ h₂

/-- The congruence class `[a]Θ := {x : P | Θ a x}`. -/
def eqClass (a : P) : Set P := Θ.toPosetCon.eqClass a

/-- Definitional unfolding of `RelPseudocomplementedCon.eqClass`. -/
theorem eqClass_def (a : P) : Θ.eqClass a = {x : P | Θ a x} := rfl

/-- Membership characterization for `RelPseudocomplementedCon.eqClass`. -/
@[simp, grind =] theorem mem_eqClass_iff {a x : P} : x ∈ Θ.eqClass a ↔ Θ a x := Iff.rfl

/-- The kernel `[1]Θ` of a congruence on a relatively pseudocomplemented poset with `1`. -/
def ker [OrderTop P] : Set P := Θ.toPosetCon.ker

/-- Definitional unfolding of `RelPseudocomplementedCon.ker`. -/
theorem ker_def [OrderTop P] : Θ.ker = Θ.eqClass ⊤ := rfl

/-- Membership characterization for `RelPseudocomplementedCon.ker`. -/
@[simp, grind =] theorem mem_ker_iff [OrderTop P] {x : P} : x ∈ Θ.ker ↔ Θ ⊤ x := Iff.rfl

/-- The top element always belongs to `Θ.ker`. -/
theorem top_mem_ker [OrderTop P] : (⊤ : P) ∈ Θ.ker := Θ.refl ⊤

/-- Definitional unfolding of `≤` on `RelPseudocomplementedCon P`. -/
theorem le_def : Θ ≤ Φ ↔ ∀ ⦃x y : P⦄, Θ x y → Φ x y := Iff.rfl

/-- The diagonal congruence `Δ` on `(P, ≤, *)` when `Max L` and `Min U` are everywhere nonempty. -/
def diag (hL : ∀ x y : P, (maxLowerBounds x y).Nonempty)
    (hU : ∀ x y : P, (minUpperBounds x y).Nonempty) : RelPseudocomplementedCon P where
  toPosetCon := PosetCon.diag hL hU
  himp := by rintro _ _ _ _ rfl rfl; rfl

/-- The universal congruence `∇` on `(P, ≤, *)` when `Max L` and `Min U` are everywhere nonempty. -/
def univ (hL : ∀ x y : P, (maxLowerBounds x y).Nonempty)
    (hU : ∀ x y : P, (minUpperBounds x y).Nonempty) : RelPseudocomplementedCon P where
  toPosetCon := PosetCon.univ hL hU
  himp _ _ := trivial

end Basic

end RelPseudocomplementedCon

namespace PosetSix

private instance instDecidableSameIccRpc (x y l u : PosetSix) : Decidable (sameIcc x y l u) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- The diagonal congruence `Δ` on `(PosetSix, ≤, *)`. -/
def rpcDelta : RelPseudocomplementedCon PosetSix where
  toPosetCon := delta
  himp := by rintro _ _ _ _ rfl rfl; rfl

/-- The congruence `Θ₅ := [0, a]² ∪ [b, 1]²` on `(PosetSix, ≤, *)`. -/
def rpcTheta5 : RelPseudocomplementedCon PosetSix where
  toPosetCon := theta5
  himp {a₁ b₁ a₂ b₂} h₁ h₂ := by
    simp only [theta5_apply, sameIcc] at h₁ h₂ ⊢
    cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide

/-- The congruence `Θ₈ := [0, b]² ∪ [a, 1]²` on `(PosetSix, ≤, *)`. -/
def rpcTheta8 : RelPseudocomplementedCon PosetSix where
  toPosetCon := theta8
  himp {a₁ b₁ a₂ b₂} h₁ h₂ := by
    simp only [theta8_apply, sameIcc] at h₁ h₂ ⊢
    cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide

/-- The universal congruence `∇` on `(PosetSix, ≤, *)`. -/
def rpcNabla : RelPseudocomplementedCon PosetSix where
  toPosetCon := nabla
  himp _ _ := trivial

/-- `Θ₁` on `PosetSix` is not compatible with `*` (`(0, a), (b, b) ∈ Θ₁` but `(1, b) ∉ Θ₁`). -/
theorem not_compatible_himp_theta1 : ¬ IsCompatibleBinary theta1 (· ⇨ ·) := by
  intro h
  have hab := h zero a b b
    (by simp only [theta1_apply]; decide) (by simp only [theta1_apply]; decide)
  simp only [theta1_apply, sameIcc] at hab; revert hab; decide

/-- `Θ₂` on `PosetSix` is not compatible with `*` (`(0, a), (b, b) ∈ Θ₂` but `(1, b) ∉ Θ₂`). -/
theorem not_compatible_himp_theta2 : ¬ IsCompatibleBinary theta2 (· ⇨ ·) := by
  intro h
  have hab := h zero a b b
    (by simp only [theta2_apply]; decide) (by simp only [theta2_apply]; decide)
  simp only [theta2_apply, sameIcc] at hab; revert hab; decide

/-- `Θ₃` on `PosetSix` is not compatible with `*` (`(0, b), (a, a) ∈ Θ₃` but `(1, a) ∉ Θ₃`). -/
theorem not_compatible_himp_theta3 : ¬ IsCompatibleBinary theta3 (· ⇨ ·) := by
  intro h
  have hab := h zero b a a
    (by simp only [theta3_apply]; decide) (by simp only [theta3_apply]; decide)
  simp only [theta3_apply, sameIcc] at hab; revert hab; decide

/-- `Θ₄` on `PosetSix` is not compatible with `*` (`(0, b), (a, a) ∈ Θ₄` but `(1, a) ∉ Θ₄`). -/
theorem not_compatible_himp_theta4 : ¬ IsCompatibleBinary theta4 (· ⇨ ·) := by
  intro h
  have hab := h zero b a a
    (by simp only [theta4_apply]; decide) (by simp only [theta4_apply]; decide)
  simp only [theta4_apply, sameIcc] at hab; revert hab; decide

/-- `Θ₆` on `PosetSix` is not compatible with `*` (`(0, c), (a, a) ∈ Θ₆` but `(1, a) ∉ Θ₆`). -/
theorem not_compatible_himp_theta6 : ¬ IsCompatibleBinary theta6 (· ⇨ ·) := by
  intro h
  have hab := h zero c a a
    (by simp only [theta6_apply]; decide) (by simp only [theta6_apply]; decide)
  simp only [theta6_apply, sameIcc] at hab; revert hab; decide

/-- `Θ₇` on `PosetSix` is not compatible with `*` (`(0, d), (a, a) ∈ Θ₇` but `(1, a) ∉ Θ₇`). -/
theorem not_compatible_himp_theta7 : ¬ IsCompatibleBinary theta7 (· ⇨ ·) := by
  intro h
  have hab := h zero d a a
    (by simp only [theta7_apply]; decide) (by simp only [theta7_apply]; decide)
  simp only [theta7_apply, sameIcc] at hab; revert hab; decide

/-- Example 4.4: Among the ten poset congruences on `PosetSix`, only the four congruences
`Δ`, `Θ₅`, `Θ₈`, and `∇` are compatible with relative pseudocomplementation `*`. -/
theorem relPseudocomplementedCon_eq_cases (Θ : RelPseudocomplementedCon PosetSix) :
    Θ = rpcDelta ∨ Θ = rpcTheta5 ∨ Θ = rpcTheta8 ∨ Θ = rpcNabla := by
  have h_bad : ∀ Φ : PosetCon PosetSix, Θ.toPosetCon = Φ → IsCompatibleBinary Φ (· ⇨ ·) := by
    rintro Φ rfl a₁ b₁ a₂ b₂ h₁ h₂; exact Θ.himp h₁ h₂
  rcases posetCon_eq_cases Θ.toPosetCon with h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (RelPseudocomplementedCon.ext (congrArg (fun c : PosetCon PosetSix ↦ c.r) h))
  · exact False.elim (not_compatible_himp_theta1 (h_bad _ h))
  · exact False.elim (not_compatible_himp_theta2 (h_bad _ h))
  · exact False.elim (not_compatible_himp_theta3 (h_bad _ h))
  · exact False.elim (not_compatible_himp_theta4 (h_bad _ h))
  · exact Or.inr (Or.inl (RelPseudocomplementedCon.ext
      (congrArg (fun c : PosetCon PosetSix ↦ c.r) h)))
  · exact False.elim (not_compatible_himp_theta6 (h_bad _ h))
  · exact False.elim (not_compatible_himp_theta7 (h_bad _ h))
  · exact Or.inr (Or.inr (Or.inl (RelPseudocomplementedCon.ext
      (congrArg (fun c : PosetCon PosetSix ↦ c.r) h))))
  · exact Or.inr (Or.inr (Or.inr (RelPseudocomplementedCon.ext
      (congrArg (fun c : PosetCon PosetSix ↦ c.r) h))))

end PosetSix

/-! ### Malcev operator, Lemma 4.5, and Theorem 4.6 -/

section Malcev

/-- A ternary set-valued operator `T : P → P → P → Set P` is a *Malcev operator* if
`T x x z = {z}` and `T x z z = {x}` for all `x, z : P`. -/
def IsMalcevOp {P : Type*} (T : P → P → P → Set P) : Prop :=
  (∀ x z : P, T x x z = {z}) ∧ (∀ x z : P, T x z z = {x})

/-- Definitional unfolding of `IsMalcevOp`. -/
theorem isMalcevOp_def {P : Type*} (T : P → P → P → Set P) :
    IsMalcevOp T = ((∀ x z : P, T x x z = {z}) ∧ (∀ x z : P, T x z z = {x})) := rfl

/-- The ternary Malcev operator `T(x, y, z) := Max L((x * y) * z, (z * y) * x)` on a relatively
pseudocomplemented poset. -/
def rpcMalcevOp {P : Type*} [PartialOrder P] [HImp P] (x y z : P) : Set P :=
  maxLowerBounds ((x ⇨ y) ⇨ z) ((z ⇨ y) ⇨ x)

/-- Definitional unfolding of `rpcMalcevOp`. -/
theorem rpcMalcevOp_def {P : Type*} [PartialOrder P] [HImp P] (x y z : P) :
    rpcMalcevOp x y z = maxLowerBounds ((x ⇨ y) ⇨ z) ((z ⇨ y) ⇨ x) := rfl

/-- Lemma 4.5: On any relatively pseudocomplemented poset (in particular under
ACC), `rpcMalcevOp` is a Malcev operator. -/
theorem isMalcevOp_rpcMalcevOp {P : Type*} [PartialOrder P] [HImp P]
    [IsRelPseudocomplementedPoset P] : IsMalcevOp (rpcMalcevOp (P := P)) := by
  refine ⟨fun x z ↦ ?_, fun x z ↦ ?_⟩
  · simp only [rpcMalcevOp_def, IsRelPseudocomplementedPoset.himp_self_himp_right]
    exact maxLowerBounds_eq_singleton_of_le (IsRelPseudocomplementedPoset.le_himp_himp z x)
  · simp only [rpcMalcevOp_def, IsRelPseudocomplementedPoset.himp_self_himp_right]
    exact maxLowerBounds_eq_singleton_of_ge (IsRelPseudocomplementedPoset.le_himp_himp x z)

/-- A binary relation compatible with `Max L` and `*` is compatible with `rpcMalcevOp`. -/
theorem isCompatibleTernaryOp_rpcMalcevOp {P : Type*} [PartialOrder P] [HImp P]
    {Θ : P → P → Prop} (hmaxL : IsCompatibleBinOp Θ maxLowerBounds)
    (hhimp : IsCompatibleBinary Θ (· ⇨ ·)) : IsCompatibleTernaryOp Θ rpcMalcevOp :=
  fun _ _ _ _ _ _ h₁ h₂ h₃ ↦
    hmaxL _ _ _ _ (hhimp _ _ _ _ (hhimp _ _ _ _ h₁ h₂) h₃)
      (hhimp _ _ _ _ (hhimp _ _ _ _ h₃ h₂) h₁)

/-- Symmetry and transitivity follow from reflexivity and compatibility with any Malcev
operator. -/
theorem equivalence_of_refl_isMalcevOp {P : Type*} {Θ : P → P → Prop} [Std.Refl Θ]
    {T : P → P → P → Set P} (hT : IsMalcevOp T) (hcompat : IsCompatibleTernaryOp Θ T) :
    Equivalence Θ where
  refl := refl
  symm {a b} hab := by
    obtain ⟨u, hu, v, hv, huv⟩ := hcompat a a a b b b (refl a) hab (refl b)
    rw [hT.1 a b, Set.mem_singleton_iff] at hu; rw [hT.2 a b, Set.mem_singleton_iff] at hv
    rwa [hu, hv] at huv
  trans {a b c} hab hbc := by
    obtain ⟨u, hu, v, hv, huv⟩ := hcompat a b b b b c hab (refl b) hbc
    rw [hT.2 a b, Set.mem_singleton_iff] at hu; rw [hT.1 b c, Set.mem_singleton_iff] at hv
    rwa [hu, hv] at huv

/-- Theorem 4.6: Any reflexive binary relation on a relatively pseudocomplemented
poset compatible with `Max L`, `Min U`, and `*` is a congruence on `(P, ≤, *)`. -/
def relPseudocomplementedConOfCompatible {P : Type*} [PartialOrder P] [HImp P]
    [IsRelPseudocomplementedPoset P] (Θ : P → P → Prop) [Std.Refl Θ]
    (hmaxL : IsCompatibleBinOp Θ maxLowerBounds) (hminU : IsCompatibleBinOp Θ minUpperBounds)
    (hhimp : IsCompatibleBinary Θ (· ⇨ ·)) : RelPseudocomplementedCon P where
  r := Θ
  iseqv := equivalence_of_refl_isMalcevOp isMalcevOp_rpcMalcevOp
    (isCompatibleTernaryOp_rpcMalcevOp hmaxL hhimp)
  maxL h₁ h₂ := hmaxL _ _ _ _ h₁ h₂
  minU h₁ h₂ := hminU _ _ _ _ h₁ h₂
  himp h₁ h₂ := hhimp _ _ _ _ h₁ h₂

end Malcev

/-! ### Example 4.7: The eight-element relatively pseudocomplemented poset `PosetEight` -/

namespace PosetEight

/-- Complete 8×8 operation table of relative pseudocomplementation `*` (`⇨`) on `PosetEight`
(Example 4.7, Figure 3). -/
theorem himp_table :
    ((zero ⇨ zero = one) ∧ (zero ⇨ a = one) ∧ (zero ⇨ b = one) ∧ (zero ⇨ c = one) ∧
      (zero ⇨ d = one) ∧ (zero ⇨ e = one) ∧ (zero ⇨ f = one) ∧ (zero ⇨ one = one)) ∧
    ((a ⇨ zero = b) ∧ (a ⇨ a = one) ∧ (a ⇨ b = b) ∧ (a ⇨ c = one) ∧
      (a ⇨ d = one) ∧ (a ⇨ e = one) ∧ (a ⇨ f = one) ∧ (a ⇨ one = one)) ∧
    ((b ⇨ zero = a) ∧ (b ⇨ a = a) ∧ (b ⇨ b = one) ∧ (b ⇨ c = one) ∧
      (b ⇨ d = one) ∧ (b ⇨ e = one) ∧ (b ⇨ f = one) ∧ (b ⇨ one = one)) ∧
    ((c ⇨ zero = zero) ∧ (c ⇨ a = a) ∧ (c ⇨ b = b) ∧ (c ⇨ c = one) ∧
      (c ⇨ d = d) ∧ (c ⇨ e = one) ∧ (c ⇨ f = one) ∧ (c ⇨ one = one)) ∧
    ((d ⇨ zero = zero) ∧ (d ⇨ a = a) ∧ (d ⇨ b = b) ∧ (d ⇨ c = c) ∧
      (d ⇨ d = one) ∧ (d ⇨ e = one) ∧ (d ⇨ f = one) ∧ (d ⇨ one = one)) ∧
    ((e ⇨ zero = zero) ∧ (e ⇨ a = a) ∧ (e ⇨ b = b) ∧ (e ⇨ c = c) ∧
      (e ⇨ d = d) ∧ (e ⇨ e = one) ∧ (e ⇨ f = f) ∧ (e ⇨ one = one)) ∧
    ((f ⇨ zero = zero) ∧ (f ⇨ a = a) ∧ (f ⇨ b = b) ∧ (f ⇨ c = c) ∧
      (f ⇨ d = d) ∧ (f ⇨ e = e) ∧ (f ⇨ f = one) ∧ (f ⇨ one = one)) ∧
    ((one ⇨ zero = zero) ∧ (one ⇨ a = a) ∧ (one ⇨ b = b) ∧ (one ⇨ c = c) ∧
      (one ⇨ d = d) ∧ (one ⇨ e = e) ∧ (one ⇨ f = f) ∧ (one ⇨ one = one)) := by
  repeat' constructor

/-- Predicate asserting that `x` and `y` both belong to `[l, u]` in `PosetEight`. -/
def sameIcc (x y l u : PosetEight) : Prop := l ≤ x ∧ x ≤ u ∧ l ≤ y ∧ y ≤ u

private instance instDecidableSameIccEight (x y l u : PosetEight) : Decidable (sameIcc x y l u) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Executable list of maximal lower bounds of `x` and `y` in `PosetEight`. -/
def maxLList (x y : PosetEight) : List PosetEight :=
  [zero, a, b, c, d, e, f, one].filter fun m ↦
    decide (m ≤ x ∧ m ≤ y ∧ ∀ z : PosetEight, z ≤ x → z ≤ y → m ≤ z → z = m)

/-- Membership in `maxLList x y` coincides with membership in `maxLowerBounds x y`. -/
theorem mem_maxLList_iff (x y m : PosetEight) : m ∈ maxLList x y ↔ m ∈ maxLowerBounds x y := by
  simp only [maxLList, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
    decide_eq_true_eq, mem_maxLowerBounds_iff]
  refine ⟨fun ⟨_, hm⟩ ↦ hm, fun hm ↦ ⟨?_, hm⟩⟩; cases m <;> simp

/-- Executable list of minimal upper bounds of `x` and `y` in `PosetEight`. -/
def minUList (x y : PosetEight) : List PosetEight :=
  [zero, a, b, c, d, e, f, one].filter fun m ↦
    decide (x ≤ m ∧ y ≤ m ∧ ∀ z : PosetEight, x ≤ z → y ≤ z → z ≤ m → z = m)

/-- Membership in `minUList x y` coincides with membership in `minUpperBounds x y`. -/
theorem mem_minUList_iff (x y m : PosetEight) : m ∈ minUList x y ↔ m ∈ minUpperBounds x y := by
  simp only [minUList, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
    decide_eq_true_eq, mem_minUpperBounds_iff]
  refine ⟨fun ⟨_, hm⟩ ↦ hm, fun hm ↦ ⟨?_, hm⟩⟩; cases m <;> simp

private lemma exists_maxL_iff (x y : PosetEight) (P : PosetEight → Prop) [DecidablePred P] :
    (∃ u ∈ maxLowerBounds x y, P u) ↔ ((maxLList x y).any fun u ↦ decide (P u)) = true := by
  simp only [List.any_eq_true, mem_maxLList_iff, decide_eq_true_eq]

private lemma exists_minU_iff (x y : PosetEight) (P : PosetEight → Prop) [DecidablePred P] :
    (∃ u ∈ minUpperBounds x y, P u) ↔ ((minUList x y).any fun u ↦ decide (P u)) = true := by
  simp only [List.any_eq_true, mem_minUList_iff, decide_eq_true_eq]

/-- Constructor for a two-interval congruence on `(PosetEight, ≤, *)`. -/
def mkTwoIccRpcCon (l₁ u₁ l₂ u₂ : PosetEight)
    (h_part : ∀ x : PosetEight, (l₁ ≤ x ∧ x ≤ u₁) ↔ ¬ (l₂ ≤ x ∧ x ≤ u₂))
    (h_maxL : ∀ a₁ b₁ a₂ b₂ : PosetEight,
      (sameIcc a₁ b₁ l₁ u₁ ∨ sameIcc a₁ b₁ l₂ u₂) →
      (sameIcc a₂ b₂ l₁ u₁ ∨ sameIcc a₂ b₂ l₂ u₂) →
      ∃ u ∈ maxLowerBounds a₁ a₂, ∃ v ∈ maxLowerBounds b₁ b₂,
        sameIcc u v l₁ u₁ ∨ sameIcc u v l₂ u₂)
    (h_minU : ∀ a₁ b₁ a₂ b₂ : PosetEight,
      (sameIcc a₁ b₁ l₁ u₁ ∨ sameIcc a₁ b₁ l₂ u₂) →
      (sameIcc a₂ b₂ l₁ u₁ ∨ sameIcc a₂ b₂ l₂ u₂) →
      ∃ u ∈ minUpperBounds a₁ a₂, ∃ v ∈ minUpperBounds b₁ b₂,
        sameIcc u v l₁ u₁ ∨ sameIcc u v l₂ u₂)
    (h_himp : ∀ a₁ b₁ a₂ b₂ : PosetEight,
      (sameIcc a₁ b₁ l₁ u₁ ∨ sameIcc a₁ b₁ l₂ u₂) →
      (sameIcc a₂ b₂ l₁ u₁ ∨ sameIcc a₂ b₂ l₂ u₂) →
      sameIcc (a₁ ⇨ a₂) (b₁ ⇨ b₂) l₁ u₁ ∨ sameIcc (a₁ ⇨ a₂) (b₁ ⇨ b₂) l₂ u₂) :
    RelPseudocomplementedCon PosetEight where
  r x y := sameIcc x y l₁ u₁ ∨ sameIcc x y l₂ u₂
  iseqv :=
    { refl := fun x ↦ by
        by_cases h : l₁ ≤ x ∧ x ≤ u₁
        · exact Or.inl ⟨h.1, h.2, h.1, h.2⟩
        · have h' : l₂ ≤ x ∧ x ≤ u₂ := Classical.byContradiction fun hn ↦ h ((h_part x).mpr hn)
          exact Or.inr ⟨h'.1, h'.2, h'.1, h'.2⟩
      symm := fun h ↦ by
        rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
        · exact Or.inl ⟨h3, h4, h1, h2⟩
        · exact Or.inr ⟨h3, h4, h1, h2⟩
      trans := fun {x y z} h₁ h₂ ↦ by
        rcases h₁ with ⟨hx1, hx2, hy1, hy2⟩ | ⟨hx1, hx2, hy1, hy2⟩
        · rcases h₂ with ⟨_, _, hz1, hz2⟩ | ⟨hy1', hy2', _, _⟩
          · exact Or.inl ⟨hx1, hx2, hz1, hz2⟩
          · exact False.elim ((h_part y).mp ⟨hy1, hy2⟩ ⟨hy1', hy2'⟩)
        · rcases h₂ with ⟨hy1', hy2', _, _⟩ | ⟨_, _, hz1, hz2⟩
          · exact False.elim ((h_part y).mp ⟨hy1', hy2'⟩ ⟨hy1, hy2⟩)
          · exact Or.inr ⟨hx1, hx2, hz1, hz2⟩ }
  maxL h₁ h₂ := h_maxL _ _ _ _ h₁ h₂
  minU h₁ h₂ := h_minU _ _ _ _ h₁ h₂
  himp h₁ h₂ := h_himp _ _ _ _ h₁ h₂

/-- Every pair of elements in `PosetEight` has a nonempty set of maximal lower bounds. -/
theorem maxLowerBounds_nonempty (x y : PosetEight) : (maxLowerBounds x y).Nonempty :=
  maxLowerBounds_nonempty_of_wellFoundedGT ⟨zero, fun _ _ ↦ bot_le⟩

/-- Every pair of elements in `PosetEight` has a nonempty set of minimal upper bounds. -/
theorem minUpperBounds_nonempty (x y : PosetEight) : (minUpperBounds x y).Nonempty :=
  minUpperBounds_nonempty_of_wellFoundedLT ⟨one, fun _ _ ↦ le_top⟩

/-- The diagonal congruence `Δ` on `(PosetEight, ≤, *)`. -/
def delta : RelPseudocomplementedCon PosetEight :=
  RelPseudocomplementedCon.diag maxLowerBounds_nonempty minUpperBounds_nonempty

/-- Evaluation of `PosetEight.delta`. -/
@[simp] theorem delta_apply (x y : PosetEight) : delta x y ↔ x = y := Iff.rfl

/-- Non-trivial congruence `Θ₁ := [0, a]² ∪ [b, 1]²` on `(PosetEight, ≤, *)`. -/
def theta1 : RelPseudocomplementedCon PosetEight :=
  mkTwoIccRpcCon zero a b one (by decide)
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by
      simp only [exists_maxL_iff, sameIcc] at h₁ h₂ ⊢
      cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by
      simp only [exists_minU_iff, sameIcc] at h₁ h₂ ⊢
      cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by
      simp only [sameIcc] at h₁ h₂ ⊢
      cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)

/-- Evaluation of `PosetEight.theta1`. -/
@[simp] theorem theta1_apply (x y : PosetEight) :
    theta1 x y ↔ sameIcc x y zero a ∨ sameIcc x y b one := Iff.rfl

/-- Non-trivial congruence `Θ₂ := [0, b]² ∪ [a, 1]²` on `(PosetEight, ≤, *)`. -/
def theta2 : RelPseudocomplementedCon PosetEight :=
  mkTwoIccRpcCon zero b a one (by decide)
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by
      simp only [exists_maxL_iff, sameIcc] at h₁ h₂ ⊢
      cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by
      simp only [exists_minU_iff, sameIcc] at h₁ h₂ ⊢
      cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by
      simp only [sameIcc] at h₁ h₂ ⊢
      cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)

/-- Evaluation of `PosetEight.theta2`. -/
@[simp] theorem theta2_apply (x y : PosetEight) :
    theta2 x y ↔ sameIcc x y zero b ∨ sameIcc x y a one := Iff.rfl

/-- The universal congruence `∇` on `(PosetEight, ≤, *)`. -/
def nabla : RelPseudocomplementedCon PosetEight :=
  RelPseudocomplementedCon.univ maxLowerBounds_nonempty minUpperBounds_nonempty

/-- Evaluation of `PosetEight.nabla`. -/
@[simp] theorem nabla_apply (x y : PosetEight) : nabla x y ↔ True := Iff.rfl

private instance instDecidableDeltaEight (x y : PosetEight) : Decidable (delta x y) :=
  decidable_of_iff _ (delta_apply x y).symm

private instance instDecidableTheta1Eight (x y : PosetEight) : Decidable (theta1 x y) :=
  decidable_of_iff _ (theta1_apply x y).symm

private instance instDecidableTheta2Eight (x y : PosetEight) : Decidable (theta2 x y) :=
  decidable_of_iff _ (theta2_apply x y).symm

private instance instDecidableNablaEight (x y : PosetEight) : Decidable (nabla x y) :=
  decidable_of_iff _ (nabla_apply x y).symm

private lemma eq_nabla_of_zero_one (Θ : RelPseudocomplementedCon PosetEight) (h01 : Θ zero one) :
    Θ = nabla := by
  ext x y; simp only [nabla_apply, iff_true]
  have hx : x ∈ Θ.toPosetCon.eqClass zero :=
    (Θ.toPosetCon.ordConnected_eqClass zero).out (Θ.refl zero) h01 ⟨bot_le, le_top⟩
  have hy : y ∈ Θ.toPosetCon.eqClass zero :=
    (Θ.toPosetCon.ordConnected_eqClass zero).out (Θ.refl zero) h01 ⟨bot_le, le_top⟩
  exact Θ.trans (Θ.symm hx) hy

private lemma eq_twoIcc_of_atom (Θ Φ : RelPseudocomplementedCon PosetEight) (u v : PosetEight)
    (h01 : ¬ Θ zero one) (h0u : Θ zero u) (hv1 : Θ v one)
    (h_sub : ∀ x y : PosetEight, Φ x y → sameIcc x y zero u ∨ sameIcc x y v one)
    (h_not : ∀ x y : PosetEight, ¬ Φ x y → (Φ x zero ∧ Φ y one) ∨ (Φ x one ∧ Φ y zero)) :
    Θ = Φ := by
  have h_icc : ∀ {p q x y : PosetEight}, Θ p q → p ≤ x → x ≤ q → p ≤ y → y ≤ q → Θ x y := by
    intro p q x y hpq hpx hxq hpy hyq
    have hx : x ∈ Θ.toPosetCon.eqClass p :=
      (Θ.toPosetCon.ordConnected_eqClass p).out (Θ.refl p) hpq ⟨hpx, hxq⟩
    have hy : y ∈ Θ.toPosetCon.eqClass p :=
      (Θ.toPosetCon.ordConnected_eqClass p).out (Θ.refl p) hpq ⟨hpy, hyq⟩
    exact Θ.trans (Θ.symm hx) hy
  have h_le : Φ ≤ Θ := fun x y hxy ↦ by
    rcases h_sub x y hxy with ⟨_, hxu, _, hyu⟩ | ⟨hvx, _, hvy, _⟩
    · exact h_icc h0u bot_le hxu bot_le hyu
    · exact h_icc hv1 hvx le_top hvy le_top
  refine le_antisymm ?_ h_le
  intro x y hxy; by_contra hnot
  rcases h_not x y hnot with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact h01 (Θ.trans (Θ.symm (h_le hx)) (Θ.trans hxy (h_le hy)))
  · exact h01 (Θ.trans (Θ.symm (h_le hy)) (Θ.trans (Θ.symm hxy) (h_le hx)))

private lemma not_theta1_split (x y : PosetEight) (hnot : ¬ theta1 x y) :
    (theta1 x zero ∧ theta1 y one) ∨ (theta1 x one ∧ theta1 y zero) := by revert x y hnot; decide

private lemma not_theta2_split (x y : PosetEight) (hnot : ¬ theta2 x y) :
    (theta2 x zero ∧ theta2 y one) ∨ (theta2 x one ∧ theta2 y zero) := by revert x y hnot; decide

private lemma maxL_cd {x : PosetEight} (hx : x ∈ maxLowerBounds c d) : x = a ∨ x = b := by
  simp only [mem_maxLowerBounds_iff] at hx; revert x; decide

private lemma maxL_ef {x : PosetEight} (hx : x ∈ maxLowerBounds e f) : x = c ∨ x = d := by
  simp only [mem_maxLowerBounds_iff] at hx; revert x; decide

private lemma himp_eq_left_of_le_ne {x y : PosetEight} (hx0 : x ≠ zero) (hle : x ≤ y)
    (hne : x ≠ y) : y ⇨ x = x := by revert x y hx0 hle hne; decide

/-- Example 4.7 (Figure 3): `PosetEight` equipped with `*` has only four congruences:
`Δ`, `Θ₁ = [0, a]² ∪ [b, 1]²`, `Θ₂ = [0, b]² ∪ [a, 1]²`, and `∇`. -/
theorem relPseudocomplementedCon_eq_cases (Θ : RelPseudocomplementedCon PosetEight) :
    Θ = delta ∨ Θ = theta1 ∨ Θ = theta2 ∨ Θ = nabla := by
  by_cases h01 : Θ zero one
  · exact Or.inr (Or.inr (Or.inr (eq_nabla_of_zero_one Θ h01)))
  by_cases h0a : Θ zero a
  · exact Or.inr (Or.inl (eq_twoIcc_of_atom Θ theta1 a b h01 h0a
      (Θ.symm (Θ.himp h0a (Θ.refl zero))) (fun _ _ h ↦ h) not_theta1_split))
  by_cases h0b : Θ zero b
  · exact Or.inr (Or.inr (Or.inl (eq_twoIcc_of_atom Θ theta2 b a h01 h0b
      (Θ.symm (Θ.himp h0b (Θ.refl zero))) (fun _ _ h ↦ h) not_theta2_split)))
  left
  have h_poset : Θ.toPosetCon = delta.toPosetCon := by
    rw [Θ.toPosetCon.eq_iff_eq_of_le delta.toPosetCon]
    intro x y hle
    refine ⟨fun hxy ↦ ?_, fun heq ↦ heq ▸ Θ.refl x⟩
    by_contra hne; change x ≠ y at hne
    have h0z : ∀ z : PosetEight, z ≠ zero → ¬ Θ zero z := by
      intro z hz h0z; cases z
      · exact hz rfl
      · exact h0a h0z
      · exact h0b h0z
      · exact h01 (Θ.symm (Θ.himp h0z (Θ.refl zero)))
      · exact h01 (Θ.symm (Θ.himp h0z (Θ.refl zero)))
      · exact h01 (Θ.symm (Θ.himp h0z (Θ.refl zero)))
      · exact h01 (Θ.symm (Θ.himp h0z (Θ.refl zero)))
      · exact h01 h0z
    have hx0 : x ≠ zero := by rintro rfl; exact h0z y (Ne.symm hne) hxy
    have ha1 : ¬ Θ a one := fun h ↦ h0b (Θ.symm (Θ.himp h (Θ.refl zero)))
    have hb1 : ¬ Θ b one := fun h ↦ h0a (Θ.symm (Θ.himp h (Θ.refl zero)))
    have hcd_ab : ∀ u v : PosetEight, (u = c ∨ u = d) → (v = e ∨ v = f) → ¬ Θ u v := by
      intro u v hu hv huv
      rcases hu with rfl | rfl
      · obtain ⟨p, hp, q, hq, hpq⟩ := Θ.maxL huv (Θ.refl d)
        have hq' : q = d := by
          rcases hv with rfl | rfl <;>
            (rw [maxLowerBounds_eq_singleton_of_ge (by decide), Set.mem_singleton_iff] at hq
             exact hq)
        subst hq'
        rcases maxL_cd hp with rfl | rfl
        · exact ha1 (Θ.symm (Θ.himp hpq (Θ.refl a)))
        · exact hb1 (Θ.symm (Θ.himp hpq (Θ.refl b)))
      · obtain ⟨p, hp, q, hq, hpq⟩ := Θ.maxL huv (Θ.refl c)
        have hq' : q = c := by
          rcases hv with rfl | rfl <;>
            (rw [maxLowerBounds_eq_singleton_of_ge (by decide), Set.mem_singleton_iff] at hq
             exact hq)
        subst hq'
        rcases maxL_cd (maxLowerBounds_comm c d ▸ hp) with rfl | rfl
        · exact ha1 (Θ.symm (Θ.himp hpq (Θ.refl a)))
        · exact hb1 (Θ.symm (Θ.himp hpq (Θ.refl b)))
    have he1 : ¬ Θ e one := fun h ↦ by
      obtain ⟨u, hu, v, hv, huv⟩ := Θ.maxL h (Θ.refl f)
      rw [maxLowerBounds_eq_singleton_of_ge (by decide), Set.mem_singleton_iff] at hv; subst hv
      exact hcd_ab u f (maxL_ef hu) (Or.inr rfl) huv
    have hf1 : ¬ Θ f one := fun h ↦ by
      obtain ⟨u, hu, v, hv, huv⟩ := Θ.maxL h (Θ.refl e)
      rw [maxLowerBounds_eq_singleton_of_ge (by decide), Set.mem_singleton_iff] at hv; subst hv
      exact hcd_ab u e (maxL_ef (maxLowerBounds_comm e f ▸ hu)) (Or.inl rfl) huv
    have hc1 : ¬ Θ c one := fun h ↦ he1 (Θ.symm
      ((Θ.toPosetCon.ordConnected_eqClass one).out (Θ.symm h) (Θ.refl one) ⟨by decide, by decide⟩))
    have hd1 : ¬ Θ d one := fun h ↦ he1 (Θ.symm
      ((Θ.toPosetCon.ordConnected_eqClass one).out (Θ.symm h) (Θ.refl one) ⟨by decide, by decide⟩))
    have h_not_eq_one : ∀ u : PosetEight, u ≠ one → ¬ Θ u one := by
      intro u hu hu1; cases u
      · exact h01 hu1
      · exact ha1 hu1
      · exact hb1 hu1
      · exact hc1 hu1
      · exact hd1 hu1
      · exact he1 hu1
      · exact hf1 hu1
      · exact hu rfl
    have h_xx : x ⇨ x = one := by cases x <;> rfl
    have hx1 : Θ x one := by
      have h := Θ.symm (Θ.himp hxy (Θ.refl x))
      rwa [h_xx, himp_eq_left_of_le_ne hx0 hle hne] at h
    exact h_not_eq_one x (by rintro rfl; exact hne (le_antisymm hle le_top)) hx1
  exact RelPseudocomplementedCon.ext (congrArg (fun c : PosetCon PosetEight ↦ c.r) h_poset)

/-- Example 4.7: In `(Con(PosetEight, ≤, *), ⊆)`, `Θ₁ ∧ Θ₂ = Δ`, whereas the set-theoretic
intersection `Θ₁ ∩ Θ₂` equals `Δ ∪ {c, d, e, f, 1}² ≠ Δ`. -/
theorem theta1_theta2_greatest_lower_bound :
    (∀ Ψ : RelPseudocomplementedCon PosetEight, Ψ ≤ theta1 → Ψ ≤ theta2 → Ψ = delta) ∧
    (∀ x y : PosetEight, (theta1 x y ∧ theta2 x y) ↔
      (x = y ∨ (x ∈ ({c, d, e, f, one} : Set PosetEight) ∧
        y ∈ ({c, d, e, f, one} : Set PosetEight)))) ∧
    (theta1 c d ∧ theta2 c d ∧ ¬ delta c d) := by
  refine ⟨?_, ?_, by decide⟩
  · intro Ψ h1 h2
    rcases relPseudocomplementedCon_eq_cases Ψ with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd (h2 (by decide : theta1 zero a)) (by decide)
    · exact absurd (h1 (by decide : theta2 zero b)) (by decide)
    · exact absurd (h1 (by decide : nabla zero one)) (by decide)
  · intro x y
    simp only [theta1_apply, theta2_apply, sameIcc, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x y; decide

end PosetEight

/-! ### Lemma 4.8: Congruence classes and kernels -/

namespace RelPseudocomplementedCon

variable {P : Type*} [PartialOrder P] [HImp P] [IsRelPseudocomplementedPoset P] [OrderTop P]

/-- Lemma 4.8 (i): If `(a, b) ∈ Θ`, then `a * b, b * a ∈ [1]Θ`. -/
theorem himp_mem_ker (Θ : RelPseudocomplementedCon P) {a b : P} (hab : Θ a b) :
    a ⇨ b ∈ Θ.ker ∧ b ⇨ a ∈ Θ.ker := by
  refine ⟨?_, ?_⟩
  · have h := Θ.himp hab (Θ.refl b)
    rw [IsRelPseudocomplementedPoset.himp_self_eq_top] at h; exact Θ.symm h
  · have h := Θ.himp (Θ.symm hab) (Θ.refl a)
    rw [IsRelPseudocomplementedPoset.himp_self_eq_top] at h; exact Θ.symm h

/-- Lemma 4.8 (ii): If `a * b, b * a ∈ [1]Θ` and
`((a * b) * b, (b * a) * a) ∈ Θ`, then `(a, b) ∈ Θ`. -/
theorem rel_of_himp_mem_ker (Θ : RelPseudocomplementedCon P) {a b : P}
    (hab : a ⇨ b ∈ Θ.ker) (hba : b ⇨ a ∈ Θ.ker)
    (hiter : Θ ((a ⇨ b) ⇨ b) ((b ⇨ a) ⇨ a)) : Θ a b := by
  have h₁ : Θ a ((b ⇨ a) ⇨ a) := by
    have h := Θ.himp hba (Θ.refl a); rwa [IsRelPseudocomplementedPoset.top_himp] at h
  have h₂ : Θ b ((a ⇨ b) ⇨ b) := by
    have h := Θ.himp hab (Θ.refl b); rwa [IsRelPseudocomplementedPoset.top_himp] at h
  exact Θ.trans h₁ (Θ.trans (Θ.symm hiter) (Θ.symm h₂))

end RelPseudocomplementedCon

namespace PosetSix

/-- Demonstration of Lemma 4.8 on `PosetSix` with `b, c` and the first non-trivial congruence
`Θ₅ = [0, a]² ∪ [b, 1]²` from Example 4.4 (referred to as `Θ₁` on line 552):
`b * c = 1 ∈ [1]Θ₅`, `c * b = b ∈ [1]Θ₅`, `((b * c) * c, (c * b) * b) = (c, 1) ∈ Θ₅`,
and `(b, c) ∈ Θ₅`. -/
theorem lemma4_8_example :
    (b ⇨ c = one ∧ one ∈ rpcTheta5.ker) ∧
    (c ⇨ b = b ∧ b ∈ rpcTheta5.ker) ∧
    ((b ⇨ c) ⇨ c = c ∧ (c ⇨ b) ⇨ b = one ∧ rpcTheta5 c one) ∧
    rpcTheta5 b c := by
  simp only [RelPseudocomplementedCon.mem_ker_iff]
  change (b ⇨ c = one ∧ theta5 ⊤ one) ∧ (c ⇨ b = b ∧ theta5 ⊤ b) ∧
    ((b ⇨ c) ⇨ c = c ∧ (c ⇨ b) ⇨ b = one ∧ theta5 c one) ∧ theta5 b c
  simp only [theta5_apply, sameIcc]; decide

end PosetSix

/-! ### Definition 4.9 & Theorem 4.10: Deductive systems and ideal terms -/

section DeductiveSystems

/-- Definition 4.9: A subset `D` of a relatively pseudocomplemented poset `(P, ≤, *)` with `1` is
a *deductive system* if `1 ∈ D` and `x ∈ D → x * y ∈ D → y ∈ D`. -/
def IsDeductiveSystem {P : Type*} [PartialOrder P] [HImp P] [OrderTop P] (D : Set P) : Prop :=
  (⊤ : P) ∈ D ∧ ∀ ⦃x y : P⦄, x ∈ D → x ⇨ y ∈ D → y ∈ D

/-- Definitional unfolding of `IsDeductiveSystem`. -/
theorem isDeductiveSystem_def {P : Type*} [PartialOrder P] [HImp P] [OrderTop P] (D : Set P) :
    IsDeductiveSystem D = ((⊤ : P) ∈ D ∧ ∀ ⦃x y : P⦄, x ∈ D → x ⇨ y ∈ D → y ∈ D) := rfl

/-- Characterization of `IsDeductiveSystem` using `x ⇨ x ∈ D` in place of `⊤ ∈ D`. -/
theorem isDeductiveSystem_iff_forall_himp_self {P : Type*} [PartialOrder P] [HImp P]
    [IsRelPseudocomplementedPoset P] [OrderTop P] (D : Set P) :
    IsDeductiveSystem D ↔ (∀ x : P, x ⇨ x ∈ D) ∧ ∀ ⦃x y : P⦄, x ∈ D → x ⇨ y ∈ D → y ∈ D := by
  simp only [isDeductiveSystem_def, IsRelPseudocomplementedPoset.himp_self_eq_top, forall_const]

/-- For every congruence `Θ` on `(P, ≤, *)`, the kernel `[1]Θ` is a deductive system. -/
theorem RelPseudocomplementedCon.isDeductiveSystem_ker {P : Type*} [PartialOrder P] [HImp P]
    [IsRelPseudocomplementedPoset P] [OrderTop P] (Θ : RelPseudocomplementedCon P) :
    IsDeductiveSystem Θ.ker where
  left := Θ.top_mem_ker
  right x y hx hxy := by
    have h := Θ.himp hx (Θ.refl y)
    rw [IsRelPseudocomplementedPoset.top_himp] at h
    exact Θ.trans hxy (Θ.symm h)

/-- An `(n, k)`-ary term `p(x₁, …, xₙ, y₁, …, yₖ)` is an *ideal term* in `y₁, …, yₖ` if
`p(a₁, …, aₙ, 1, …, 1) = 1` for all `a₁, …, aₙ ∈ P`. -/
def IsIdealTerm {P : Type*} [LE P] [OrderTop P] {n k : ℕ}
    (p : (Fin n → P) → (Fin k → P) → P) : Prop :=
  ∀ a : Fin n → P, p a (fun _ ↦ ⊤) = ⊤

/-- Definitional unfolding of `IsIdealTerm`. -/
theorem isIdealTerm_def {P : Type*} [LE P] [OrderTop P] {n k : ℕ}
    (p : (Fin n → P) → (Fin k → P) → P) :
    IsIdealTerm p = (∀ a : Fin n → P, p a (fun _ ↦ ⊤) = ⊤) := rfl

/-- A subset `D` of `P` is *closed* with respect to an ideal term `p(x₁, …, xₙ, y₁, …, yₖ)` if
`p(a₁, …, aₙ, b₁, …, bₖ) ∈ D` whenever `b₁, …, bₖ ∈ D`. -/
def IsClosedUnderIdealTerm {P : Type*} {n k : ℕ} (D : Set P)
    (p : (Fin n → P) → (Fin k → P) → P) : Prop :=
  ∀ (a : Fin n → P) (b : Fin k → P), (∀ i, b i ∈ D) → p a b ∈ D

/-- Definitional unfolding of `IsClosedUnderIdealTerm`. -/
theorem isClosedUnderIdealTerm_def {P : Type*} {n k : ℕ} (D : Set P)
    (p : (Fin n → P) → (Fin k → P) → P) :
    IsClosedUnderIdealTerm D p =
      (∀ (a : Fin n → P) (b : Fin k → P), (∀ i, b i ∈ D) → p a b ∈ D) := rfl

/-- The constant ideal term `t₁ := 1`. -/
def rpcIdealTerm1 {P : Type*} [LE P] [OrderTop P] : (Fin 0 → P) → (Fin 0 → P) → P :=
  fun _ _ ↦ ⊤

/-- The ideal term `t₂(x, y₁, y₂) := (y₁ * (y₂ * x)) * x`. -/
def rpcIdealTerm2 {P : Type*} [HImp P] : (Fin 1 → P) → (Fin 2 → P) → P :=
  fun x y ↦ (y 0 ⇨ (y 1 ⇨ x 0)) ⇨ x 0

/-- Theorem 4.10 (i), part 1: `t₁` is an ideal term. -/
theorem isIdealTerm_rpcIdealTerm1 {P : Type*} [LE P] [OrderTop P] :
    IsIdealTerm (rpcIdealTerm1 (P := P)) := fun _ ↦ rfl

section IdealTermTheorems

variable {P : Type*} [PartialOrder P] [HImp P] [IsRelPseudocomplementedPoset P] [OrderTop P]

/-- Theorem 4.10 (i), part 2: `t₂` is an ideal term. -/
theorem isIdealTerm_rpcIdealTerm2 : IsIdealTerm (rpcIdealTerm2 (P := P)) := fun a ↦ by
  simp only [rpcIdealTerm2, IsRelPseudocomplementedPoset.top_himp,
    IsRelPseudocomplementedPoset.himp_self_eq_top]

/-- Theorem 4.10 (ii): Any subset `D` closed with respect to `t₁` and `t₂` is a deductive
system. -/
theorem isDeductiveSystem_of_closed_rpcIdealTerms {D : Set P}
    (h₁ : IsClosedUnderIdealTerm D rpcIdealTerm1)
    (h₂ : IsClosedUnderIdealTerm D rpcIdealTerm2) : IsDeductiveSystem D where
  left := h₁ Fin.elim0 Fin.elim0 (fun i ↦ Fin.elim0 i)
  right a b ha hab := by
    have hmem : rpcIdealTerm2 ![b] ![a ⇨ b, a] ∈ D :=
      h₂ ![b] ![a ⇨ b, a] fun i ↦ by fin_cases i <;> assumption
    simpa only [rpcIdealTerm2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, IsRelPseudocomplementedPoset.himp_self_eq_top,
      IsRelPseudocomplementedPoset.top_himp] using hmem

/-- Theorem 4.10 (iii): For any congruence `Θ` on `(P, ≤, *)`, `[1]Θ` is closed with respect to
`t₁` and `t₂`. -/
theorem ker_closed_rpcIdealTerms (Θ : RelPseudocomplementedCon P) :
    IsClosedUnderIdealTerm Θ.ker rpcIdealTerm1 ∧ IsClosedUnderIdealTerm Θ.ker rpcIdealTerm2 := by
  refine ⟨fun _ _ _ ↦ Θ.top_mem_ker, fun a b hb ↦ ?_⟩
  have h1 := Θ.himp (hb 1) (Θ.refl (a 0))
  have h2 := Θ.himp (hb 0) h1
  have h3 := Θ.himp h2 (Θ.refl (a 0))
  rwa [IsRelPseudocomplementedPoset.top_himp, IsRelPseudocomplementedPoset.top_himp,
    IsRelPseudocomplementedPoset.himp_self_eq_top] at h3

end IdealTermTheorems

end DeductiveSystems

/-! ### Definition 4.11, Lemma 4.12, and Proposition 4.13: Filters and `Θ_F` -/

section RpcFilters

/-- The binary relation `Θ_A` associated with a subset `A` of `P`:
`(x, y) ∈ Θ_A` iff there exist `a, b ∈ A` with `L(x, a, b) = L(y, a, b)`. -/
def thetaOfSet {P : Type*} [PartialOrder P] (A : Set P) (x y : P) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, lowerBounds {x, a, b} = lowerBounds {y, a, b}

/-- Definitional unfolding of `thetaOfSet`. -/
theorem thetaOfSet_def {P : Type*} [PartialOrder P] (A : Set P) (x y : P) :
    thetaOfSet A x y = (∃ a ∈ A, ∃ b ∈ A, lowerBounds {x, a, b} = lowerBounds {y, a, b}) := rfl

/-- Definition 4.11: A subset `F` of `(P, ≤, *)` is a *filter* of `(P, ≤, *)` if it is a poset
filter of `(P, ≤)` satisfying `x * y ∈ F` for all `x, y ∈ F`. -/
def IsRpcFilter {P : Type*} [PartialOrder P] [HImp P] (F : Set P) : Prop :=
  IsPosetFilter F ∧ ∀ ⦃x y : P⦄, x ∈ F → y ∈ F → x ⇨ y ∈ F

/-- Definitional unfolding of `IsRpcFilter`. -/
theorem isRpcFilter_def {P : Type*} [PartialOrder P] [HImp P] (F : Set P) :
    IsRpcFilter F = (IsPosetFilter F ∧ ∀ ⦃x y : P⦄, x ∈ F → y ∈ F → x ⇨ y ∈ F) := rfl

/-- Definition 4.11: A filter `F` of `(P, ≤, *)` is *strong* if it is a strong filter of
`(P, ≤)`. -/
def IsStrongRpcFilter {P : Type*} [PartialOrder P] [HImp P] (F : Set P) : Prop :=
  IsRpcFilter F ∧ IsStrongPosetFilter F

/-- Definitional unfolding of `IsStrongRpcFilter`. -/
theorem isStrongRpcFilter_def {P : Type*} [PartialOrder P] [HImp P] (F : Set P) :
    IsStrongRpcFilter F = (IsRpcFilter F ∧ IsStrongPosetFilter F) := rfl

/-- Lemma 4.12, part 1: Every deductive system `D` of `(P, ≤, *)` is a filter of `(P, ≤, *)`. -/
theorem IsDeductiveSystem.isRpcFilter {P : Type*} [PartialOrder P] [HImp P]
    [IsRelPseudocomplementedPoset P] [OrderTop P] {D : Set P} (hD : IsDeductiveSystem D) :
    IsRpcFilter D where
  left := ⟨⟨⊤, hD.1⟩, fun x y hx hxy ↦
    hD.2 hx ((IsRelPseudocomplementedPoset.himp_eq_top_iff x y).mpr hxy ▸ hD.1)⟩
  right x y _ hy :=
    hD.2 hy ((IsRelPseudocomplementedPoset.himp_eq_top_iff y (x ⇨ y)).mpr
      (IsRelPseudocomplementedPoset.le_himp x y) ▸ hD.1)

/-- Lemma 4.12, part 2: For every congruence `Θ` on `(P, ≤, *)`, `[1]Θ` is a strong filter of
`(P, ≤, *)`. -/
theorem RelPseudocomplementedCon.isStrongRpcFilter_ker {P : Type*} [PartialOrder P] [HImp P]
    [IsRelPseudocomplementedPoset P] [OrderTop P] (Θ : RelPseudocomplementedCon P) :
    IsStrongRpcFilter Θ.ker :=
  ⟨Θ.isDeductiveSystem_ker.isRpcFilter, Θ.toPosetCon.isStrongPosetFilter_ker⟩

/-- Proposition 4.13: If `F` is a strong filter of `(P, ≤, *)`, then `(a, b) ∈ Θ_F` if and only
if `a * b, b * a ∈ F`. -/
theorem thetaOfSet_iff_himp_mem {P : Type*} [PartialOrder P] [HImp P]
    [IsRelPseudocomplementedPoset P] {F : Set P} (hF : IsStrongRpcFilter F) (a b : P) :
    thetaOfSet F a b ↔ a ⇨ b ∈ F ∧ b ⇨ a ∈ F := by
  constructor
  · rintro ⟨c, hc, d, hd, heq⟩
    obtain ⟨z, hzL, hzF⟩ := hF.2.2 hc hd
    have h_imp : ∀ {x y : P}, lowerBounds {x, c, d} = lowerBounds {y, c, d} → z ≤ x ⇨ y := by
      intro x y hxy
      rw [IsRelPseudocomplementedPoset.le_himp_iff]; intro w hw
      have hw_mem : w ∈ lowerBounds {x, c, d} := by
        intro u hu
        rcases hu with rfl | hu | hu
        · exact hw (Set.mem_insert_of_mem z rfl)
        · rw [hu]; exact (hw (Set.mem_insert z {x})).trans (hzL (Set.mem_insert c {d}))
        · rw [Set.mem_singleton_iff] at hu; rw [hu]
          exact (hw (Set.mem_insert z {x})).trans (hzL (Set.mem_insert_of_mem c rfl))
      rw [hxy] at hw_mem; exact hw_mem (Set.mem_insert y {c, d})
    exact ⟨hF.1.1.2 hzF (h_imp heq), hF.1.1.2 hzF (h_imp heq.symm)⟩
  · rintro ⟨hab, hba⟩
    refine ⟨a ⇨ b, hab, b ⇨ a, hba, ?_⟩
    ext w
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    refine ⟨fun ⟨hwa, hwab, hwba⟩ ↦ ?_, fun ⟨hwb, hwab, hwba⟩ ↦ ?_⟩
    · have hp : w ∈ lowerBounds {a, b} := by
        rw [← IsRelPseudocomplementedPoset.lowerBounds_himp_eq]
        exact IsRelPseudocomplementedPoset.mem_lowerBounds_pair_iff.mpr ⟨hwa, hwab⟩
      exact ⟨hp (Set.mem_insert_of_mem a rfl), hwab, hwba⟩
    · have hp : w ∈ lowerBounds {b, a} := by
        rw [← IsRelPseudocomplementedPoset.lowerBounds_himp_eq]
        exact IsRelPseudocomplementedPoset.mem_lowerBounds_pair_iff.mpr ⟨hwb, hwba⟩
      exact ⟨hp (Set.mem_insert_of_mem b rfl), hwab, hwba⟩

end RpcFilters

end Papers.arxiv_2503_17433
