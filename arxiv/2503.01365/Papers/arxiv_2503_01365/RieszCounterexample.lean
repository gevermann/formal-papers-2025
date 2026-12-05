module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Lachman, "Tensor Product in the
   Category of Effect Algebras", arXiv:2503.01365 (v1), https://arxiv.org/abs/2503.01365v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_01365.AdjunctionSquare
public import Mathlib.Algebra.Order.Monoid.Prod

/-!
# Wehrung's Counterexample and Non-Preservation of Riesz Decomposition (Section 5, Part 2)

This module formalizes the second part of Section 5 of Dominik Lachman's *Tensor Product in the
Category of Effect Algebras* (`ex:Werung` and the final corollary that the tensor product in `EA`
does not preserve Riesz decomposition in general), on canonical `Mathlib` and `PaperLib` carriers
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main Declarations

* **Erratum witness for literal `ex:Werung`**: `WehrungGSubgroup`, `wehrungLiteralGCone`,
  `not_isPointed_wehrungLiteralGCone`, `wehrungLiteralHCone`, and
  `not_isPointed_wehrungLiteralHCone` (showing that replacing `2ℕ` by `2ℤ` violates pointedness).
* **Sharp repair (`WehrungG`, `WehrungH`, `wehrungA`, `wehrungB`)**: `wehrungGCone`,
  `wehrungGCone_isPointed`, `wehrungHCone`, `wehrungHCone_isPointed`, `WehrungG`, `WehrungH`,
  `wehrungA`, and `wehrungB`.
* **Interpolation for factors and failure for tensor product**:
  `wehrungA_hasRieszInterpolation`, `wehrungB_hasRieszInterpolation`, and
  `not_hasRieszInterpolation_upogTensor_wehrung`.
* **Final corollary**: `eaTensor_not_preserve_rieszDecomposition`.
-/

public section

namespace Papers.arxiv_2503_01365

open Order GeneralizedEffectAlgebra CategoryTheory MonoidalCategory

/-! ### 1. Erratum Counterexample for Literal `ex:Werung` -/

section LiteralConeErratum

/-- Subgroup `G = { (x, y, z) ∈ ℤ³ | Even (x + y + z) }` of `ℤ × ℤ × ℤ`. -/
def WehrungGSubgroup : AddSubgroup (ℤ × ℤ × ℤ) where
  carrier := { p : ℤ × ℤ × ℤ | Even (p.1 + p.2.1 + p.2.2) }
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change Even (a.1 + a.2.1 + a.2.2) at ha
    change Even (b.1 + b.2.1 + b.2.2) at hb
    change Even ((a.1 + b.1) + (a.2.1 + b.2.1) + (a.2.2 + b.2.2))
    rw [show (a.1 + b.1) + (a.2.1 + b.2.1) + (a.2.2 + b.2.2) =
      (a.1 + a.2.1 + a.2.2) + (b.1 + b.2.1 + b.2.2) by ring]
    exact ha.add hb
  neg_mem' {a} ha := by
    change Even (a.1 + a.2.1 + a.2.2) at ha
    change Even (-a.1 + -a.2.1 + -a.2.2)
    rw [show -a.1 + -a.2.1 + -a.2.2 = -(a.1 + a.2.1 + a.2.2) by ring]
    exact ha.neg

/-- Membership characterization for `WehrungGSubgroup`. -/
@[simp, grind =] theorem mem_wehrungGSubgroup_iff {p : ℤ × ℤ × ℤ} :
    p ∈ WehrungGSubgroup ↔ Even (p.1 + p.2.1 + p.2.2) := Iff.rfl

/-- The literal submonoid `{0} × 2ℤ × 2ℤ` inside `WehrungGSubgroup` written in `ex:Werung`. -/
def wehrungLiteralGCone : AddSubmonoid WehrungGSubgroup where
  carrier := { p : WehrungGSubgroup | p.val.1 = 0 ∧ Even p.val.2.1 ∧ Even p.val.2.2 }
  zero_mem' := ⟨rfl, Even.zero, Even.zero⟩
  add_mem' {a b} ha hb := by
    rcases ha with ⟨ha1, ha21, ha22⟩
    rcases hb with ⟨hb1, hb21, hb22⟩
    exact ⟨by simp [ha1, hb1], ha21.add hb21, ha22.add hb22⟩

/-- Membership characterization for `wehrungLiteralGCone`. -/
@[simp, grind =] theorem mem_wehrungLiteralGCone_iff {p : WehrungGSubgroup} :
    p ∈ wehrungLiteralGCone ↔ p.val.1 = 0 ∧ Even p.val.2.1 ∧ Even p.val.2.2 := Iff.rfl

/-- The literal cone `{0} × 2ℤ × 2ℤ` fails pointedness, witnessed by `(0, 2, 0)`. -/
theorem not_isPointed_wehrungLiteralGCone : ¬ wehrungLiteralGCone.IsPointed := by
  intro hpt
  let p : WehrungGSubgroup := ⟨(0, 2, 0), ⟨1, by decide⟩⟩
  have hp : p ∈ wehrungLiteralGCone := ⟨rfl, ⟨1, by decide⟩, Even.zero⟩
  have hnp : -p ∈ wehrungLiteralGCone := ⟨by decide, ⟨-1, by decide⟩, Even.zero⟩
  have h0 : p = 0 := hpt p hp hnp
  have h20 : (p.val.2.1 : ℤ) = 0 := congrArg (fun q : WehrungGSubgroup ↦ q.val.2.1) h0
  exact absurd h20 (by decide)

/-- The literal submonoid `2ℤ` of `ℤ` written in `ex:Werung`. -/
def wehrungLiteralHCone : AddSubmonoid ℤ where
  carrier := { n : ℤ | Even n }
  zero_mem' := Even.zero
  add_mem' ha hb := ha.add hb

/-- Membership characterization for `wehrungLiteralHCone`. -/
@[simp, grind =] theorem mem_wehrungLiteralHCone_iff {n : ℤ} :
    n ∈ wehrungLiteralHCone ↔ Even n := Iff.rfl

/-- The literal cone `2ℤ` fails pointedness, witnessed by `2`. -/
theorem not_isPointed_wehrungLiteralHCone : ¬ wehrungLiteralHCone.IsPointed := by
  intro hpt
  have h2 : (2 : ℤ) ∈ wehrungLiteralHCone := ⟨1, by decide⟩
  have hn2 : -(2 : ℤ) ∈ wehrungLiteralHCone := ⟨-1, by decide⟩
  have h0 : (2 : ℤ) = 0 := hpt 2 h2 hn2
  exact absurd h0 (by decide)

end LiteralConeErratum

/-! ### 2. Sharp Repair: Wehrung's Groups `(WehrungG, WehrungH)` and `(wehrungA, wehrungB)` -/

section WehrungGroups

/-- Corrected positive cone `{0} × 2ℕ × 2ℕ` inside `WehrungGSubgroup`. -/
def wehrungGCone : AddSubmonoid WehrungGSubgroup where
  carrier :=
    { p : WehrungGSubgroup |
      p.val.1 = 0 ∧ 0 ≤ p.val.2.1 ∧ Even p.val.2.1 ∧ 0 ≤ p.val.2.2 ∧ Even p.val.2.2 }
  zero_mem' := ⟨rfl, le_rfl, Even.zero, le_rfl, Even.zero⟩
  add_mem' {a b} ha hb := by
    rcases ha with ⟨ha1, ha21_nn, ha21_ev, ha22_nn, ha22_ev⟩
    rcases hb with ⟨hb1, hb21_nn, hb21_ev, hb22_nn, hb22_ev⟩
    exact ⟨by simp [ha1, hb1], add_nonneg ha21_nn hb21_nn, ha21_ev.add hb21_ev,
      add_nonneg ha22_nn hb22_nn, ha22_ev.add hb22_ev⟩

/-- Membership characterization for `wehrungGCone`. -/
@[simp, grind =] theorem mem_wehrungGCone_iff {p : WehrungGSubgroup} :
    p ∈ wehrungGCone ↔
      p.val.1 = 0 ∧ 0 ≤ p.val.2.1 ∧ Even p.val.2.1 ∧ 0 ≤ p.val.2.2 ∧ Even p.val.2.2 :=
  Iff.rfl

/-- `wehrungGCone` is pointed (`C ∩ -C = {0}`). -/
theorem wehrungGCone_isPointed : wehrungGCone.IsPointed := by
  intro p hp hnp
  rcases mem_wehrungGCone_iff.mp hp with ⟨hp1, hp21, _, hp22, _⟩
  rcases mem_wehrungGCone_iff.mp hnp with ⟨_, hnp21, _, hnp22, _⟩
  have h21 : p.val.2.1 = 0 := by
    change 0 ≤ -p.val.2.1 at hnp21
    omega
  have h22 : p.val.2.2 = 0 := by
    change 0 ≤ -p.val.2.2 at hnp22
    omega
  exact Subtype.ext (Prod.ext hp1 (Prod.ext h21 h22))

private instance instFactIsPointedWehrungGCone : Fact wehrungGCone.IsPointed :=
  ⟨wehrungGCone_isPointed⟩

/-- Corrected positive cone `2ℕ` inside `ℤ`. -/
def wehrungHCone : AddSubmonoid ℤ where
  carrier := { n : ℤ | 0 ≤ n ∧ Even n }
  zero_mem' := ⟨le_rfl, Even.zero⟩
  add_mem' ha hb := ⟨add_nonneg ha.1 hb.1, ha.2.add hb.2⟩

/-- Membership characterization for `wehrungHCone`. -/
@[simp, grind =] theorem mem_wehrungHCone_iff {n : ℤ} :
    n ∈ wehrungHCone ↔ 0 ≤ n ∧ Even n := Iff.rfl

/-- `wehrungHCone` is pointed (`2ℕ ∩ -2ℕ = {0}`). -/
theorem wehrungHCone_isPointed : wehrungHCone.IsPointed := by
  intro n hn hnn
  rcases mem_wehrungHCone_iff.mp hn with ⟨hn0, _⟩
  rcases mem_wehrungHCone_iff.mp hnn with ⟨hnn0, _⟩
  omega

private instance instFactIsPointedWehrungHCone : Fact wehrungHCone.IsPointed :=
  ⟨wehrungHCone_isPointed⟩

/-- Wehrung's partially ordered abelian group `G` on `WehrungGSubgroup` with cone `{0} × 2ℕ × 2ℕ`.
-/
abbrev WehrungG : Type := Order.WithCone wehrungGCone

/-- Wehrung's partially ordered abelian group `H` on `ℤ` with cone `2ℕ`. -/
abbrev WehrungH : Type := Order.WithCone wehrungHCone

/-- Wehrung's unital partially ordered abelian group `A = ℚ ×ₗ WehrungG` with unit `(1, 0)`. -/
@[expose] def wehrungA : UnitalPOGroup.{0} :=
  have : Fact wehrungGCone.IsPointed := ⟨wehrungGCone_isPointed⟩
  UnitalPOGroup.of (ℚ ×ₗ WehrungG) (toLex ((1 : ℚ), (0 : WehrungG)))
    (Order.IsOrderUnit.of_forall_exists_le_nsmul
      (Prod.Lex.le_iff.mpr (Or.inl zero_lt_one)) fun x ↦ by
      obtain ⟨n, hn⟩ := exists_nat_gt (ofLex x).1
      refine ⟨n, Prod.Lex.le_iff.mpr (Or.inl ?_)⟩
      have hfst : ∀ k : ℕ, (ofLex (k • toLex ((1 : ℚ), (0 : WehrungG)))).1 = (k : ℚ) := by
        intro k
        induction k with
        | zero => simp
        | succ m ih => simp [succ_nsmul, ih]
      simpa [hfst n] using hn)

/-- Wehrung's unital partially ordered abelian group `B = ℚ ×ₗ WehrungH` with unit `(1, 0)`. -/
@[expose] def wehrungB : UnitalPOGroup.{0} :=
  have : Fact wehrungHCone.IsPointed := ⟨wehrungHCone_isPointed⟩
  UnitalPOGroup.of (ℚ ×ₗ WehrungH) (toLex ((1 : ℚ), (0 : WehrungH)))
    (Order.IsOrderUnit.of_forall_exists_le_nsmul
      (Prod.Lex.le_iff.mpr (Or.inl zero_lt_one)) fun x ↦ by
      obtain ⟨n, hn⟩ := exists_nat_gt (ofLex x).1
      refine ⟨n, Prod.Lex.le_iff.mpr (Or.inl ?_)⟩
      have hfst : ∀ k : ℕ, (ofLex (k • toLex ((1 : ℚ), (0 : WehrungH)))).1 = (k : ℚ) := by
        intro k
        induction k with
        | zero => simp
        | succ m ih => simp [succ_nsmul, ih]
      simpa [hfst n] using hn)

end WehrungGroups

/-! ### 3. Riesz Interpolation for `wehrungA` and `wehrungB` -/

section RieszFactors

private lemma hasRieszInterpolation_rat_lex {G : Type*} [Zero G] [PartialOrder G]
    [Order.HasRieszInterpolation G] :
    Order.HasRieszInterpolation (ℚ ×ₗ G) where
  exists_between x₁ x₂ y₁ y₂ hx₁y₁ hx₁y₂ hx₂y₁ hx₂y₂ := by
    let p₁ := (ofLex x₁).1
    let g₁ := (ofLex x₁).2
    let p₂ := (ofLex x₂).1
    let g₂ := (ofLex x₂).2
    let q₁ := (ofLex y₁).1
    let h₁ := (ofLex y₁).2
    let q₂ := (ofLex y₂).1
    let h₂ := (ofLex y₂).2
    by_cases hp12 : p₁ < p₂
    · exact ⟨x₂, Prod.Lex.le_iff.mpr (Or.inl hp12), le_rfl, hx₂y₁, hx₂y₂⟩
    · by_cases hp21 : p₂ < p₁
      · exact ⟨x₁, le_rfl, Prod.Lex.le_iff.mpr (Or.inl hp21), hx₁y₁, hx₁y₂⟩
      · by_cases hq12 : q₁ < q₂
        · exact ⟨y₁, hx₁y₁, hx₂y₁, le_rfl, Prod.Lex.le_iff.mpr (Or.inl hq12)⟩
        · by_cases hq21 : q₂ < q₁
          · exact ⟨y₂, hx₁y₂, hx₂y₂, Prod.Lex.le_iff.mpr (Or.inl hq21), le_rfl⟩
          · have hp_eq : p₁ = p₂ := le_antisymm (not_lt.mp hp21) (not_lt.mp hp12)
            have hq_eq : q₁ = q₂ := le_antisymm (not_lt.mp hq21) (not_lt.mp hq12)
            have hpq_le : p₁ ≤ q₁ := by
              rcases Prod.Lex.le_iff.mp hx₁y₁ with hlt | ⟨heq, _⟩
              · exact hlt.le
              · exact heq.le
            by_cases hpq_lt : p₁ < q₁
            · let m : ℚ := (p₁ + q₁) / 2
              have hm1 : p₁ < m := by dsimp [m]; linarith
              have hm2 : p₂ < m := hp_eq ▸ hm1
              have hm3 : m < q₁ := by dsimp [m]; linarith
              have hm4 : m < q₂ := hq_eq ▸ hm3
              refine ⟨toLex (m, (0 : G)),
                Prod.Lex.le_iff.mpr (Or.inl hm1),
                Prod.Lex.le_iff.mpr (Or.inl hm2),
                Prod.Lex.le_iff.mpr (Or.inl hm3),
                Prod.Lex.le_iff.mpr (Or.inl hm4)⟩
            · have hpq_eq : p₁ = q₁ := le_antisymm hpq_le (not_lt.mp hpq_lt)
              have hg₁h₁ : g₁ ≤ h₁ := by
                rcases Prod.Lex.le_iff.mp hx₁y₁ with hlt | ⟨_, hle⟩
                · exact absurd (hlt.trans_eq hpq_eq.symm) (lt_irrefl p₁)
                · exact hle
              have hg₁h₂ : g₁ ≤ h₂ := by
                rcases Prod.Lex.le_iff.mp hx₁y₂ with hlt | ⟨_, hle⟩
                · exact absurd (hlt.trans_eq (hpq_eq.trans hq_eq).symm) (lt_irrefl p₁)
                · exact hle
              have hg₂h₁ : g₂ ≤ h₁ := by
                rcases Prod.Lex.le_iff.mp hx₂y₁ with hlt | ⟨_, hle⟩
                · exact absurd (hlt.trans_eq (hp_eq.symm.trans hpq_eq).symm) (lt_irrefl p₂)
                · exact hle
              have hg₂h₂ : g₂ ≤ h₂ := by
                rcases Prod.Lex.le_iff.mp hx₂y₂ with hlt | ⟨_, hle⟩
                · exact absurd (hlt.trans_eq (hp_eq.symm.trans (hpq_eq.trans hq_eq)).symm)
                    (lt_irrefl p₂)
                · exact hle
              obtain ⟨g, h1, h2, h3, h4⟩ :=
                Order.HasRieszInterpolation.exists_between hg₁h₁ hg₁h₂ hg₂h₁ hg₂h₂
              refine ⟨toLex (p₁, g),
                Prod.Lex.le_iff.mpr (Or.inr ⟨rfl, h1⟩),
                Prod.Lex.le_iff.mpr (Or.inr ⟨hp_eq.symm, h2⟩),
                Prod.Lex.le_iff.mpr (Or.inr ⟨hpq_eq, h3⟩),
                Prod.Lex.le_iff.mpr (Or.inr ⟨hpq_eq.trans hq_eq, h4⟩)⟩

private lemma even_sub_of_even_sub {a b c : ℤ} (h1 : Even (c - a)) (h2 : Even (c - b)) :
    Even (b - a) := by
  rw [show b - a = (c - a) - (c - b) by ring]
  exact h1.sub h2

private lemma hasRieszInterpolation_wehrungG : Order.HasRieszInterpolation WehrungG := by
  rw [Order.WithCone.hasRieszInterpolation_iff_cone]
  intro x₁ x₂ y₁ y₂ h₁₁ h₁₂ h₂₁ h₂₂
  rcases mem_wehrungGCone_iff.mp h₁₁ with ⟨hx11_1, hx11_21_le, hx11_21_ev, hx11_22_le, hx11_22_ev⟩
  rcases mem_wehrungGCone_iff.mp h₁₂ with ⟨hx12_1, hx12_21_le, hx12_21_ev, hx12_22_le, hx12_22_ev⟩
  rcases mem_wehrungGCone_iff.mp h₂₁ with ⟨hx21_1, hx21_21_le, hx21_21_ev, hx21_22_le, hx21_22_ev⟩
  rcases mem_wehrungGCone_iff.mp h₂₂ with ⟨hx22_1, hx22_21_le, hx22_21_ev, hx22_22_le, hx22_22_ev⟩
  change y₁.val.1 - x₁.val.1 = 0 at hx11_1
  change y₁.val.1 - x₂.val.1 = 0 at hx21_1
  have hfst_eq : x₁.val.1 = x₂.val.1 := by omega
  have hev_21 : Even (x₂.val.2.1 - x₁.val.2.1) :=
    even_sub_of_even_sub hx11_21_ev hx21_21_ev
  have hev_22 : Even (x₂.val.2.2 - x₁.val.2.2) :=
    even_sub_of_even_sub hx11_22_ev hx21_22_ev
  let z21 : ℤ := max x₁.val.2.1 x₂.val.2.1
  let z22 : ℤ := max x₁.val.2.2 x₂.val.2.2
  have hz_mem : (x₁.val.1, z21, z22) ∈ WehrungGSubgroup := by
    rw [mem_wehrungGSubgroup_iff]
    have hdiff : Even ((x₁.val.1 + z21 + z22) - (x₁.val.1 + x₁.val.2.1 + x₁.val.2.2)) := by
      have hz21_ev : Even (z21 - x₁.val.2.1) := by
        dsimp [z21]
        rcases le_total x₁.val.2.1 x₂.val.2.1 with h | h
        · rwa [max_eq_right h]
        · rw [max_eq_left h, sub_self]; exact Even.zero
      have hz22_ev : Even (z22 - x₁.val.2.2) := by
        dsimp [z22]
        rcases le_total x₁.val.2.2 x₂.val.2.2 with h | h
        · rwa [max_eq_right h]
        · rw [max_eq_left h, sub_self]; exact Even.zero
      rw [show (x₁.val.1 + z21 + z22) - (x₁.val.1 + x₁.val.2.1 + x₁.val.2.2) =
        (z21 - x₁.val.2.1) + (z22 - x₁.val.2.2) by ring]
      exact hz21_ev.add hz22_ev
    have hx1_ev : Even (x₁.val.1 + x₁.val.2.1 + x₁.val.2.2) := x₁.2
    rw [show x₁.val.1 + z21 + z22 =
      ((x₁.val.1 + z21 + z22) - (x₁.val.1 + x₁.val.2.1 + x₁.val.2.2)) +
        (x₁.val.1 + x₁.val.2.1 + x₁.val.2.2) by ring]
    exact hdiff.add hx1_ev
  let z : WehrungGSubgroup := ⟨(x₁.val.1, z21, z22), hz_mem⟩
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · rw [mem_wehrungGCone_iff]
    refine ⟨by change x₁.val.1 - x₁.val.1 = 0; ring, ?_, ?_, ?_, ?_⟩
    · change 0 ≤ z21 - x₁.val.2.1; dsimp [z21]; omega
    · change Even (z21 - x₁.val.2.1); dsimp [z21]
      rcases le_total x₁.val.2.1 x₂.val.2.1 with h | h
      · rwa [max_eq_right h]
      · rw [max_eq_left h, sub_self]; exact Even.zero
    · change 0 ≤ z22 - x₁.val.2.2; dsimp [z22]; omega
    · change Even (z22 - x₁.val.2.2); dsimp [z22]
      rcases le_total x₁.val.2.2 x₂.val.2.2 with h | h
      · rwa [max_eq_right h]
      · rw [max_eq_left h, sub_self]; exact Even.zero
  · rw [mem_wehrungGCone_iff]
    refine ⟨by change x₁.val.1 - x₂.val.1 = 0; omega, ?_, ?_, ?_, ?_⟩
    · change 0 ≤ z21 - x₂.val.2.1; dsimp [z21]; omega
    · change Even (z21 - x₂.val.2.1); dsimp [z21]
      rcases le_total x₁.val.2.1 x₂.val.2.1 with h | h
      · rw [max_eq_right h, sub_self]; exact Even.zero
      · rw [max_eq_left h]
        simpa [neg_sub] using hev_21.neg
    · change 0 ≤ z22 - x₂.val.2.2; dsimp [z22]; omega
    · change Even (z22 - x₂.val.2.2); dsimp [z22]
      rcases le_total x₁.val.2.2 x₂.val.2.2 with h | h
      · rw [max_eq_right h, sub_self]; exact Even.zero
      · rw [max_eq_left h]
        simpa [neg_sub] using hev_22.neg
  · rw [mem_wehrungGCone_iff]
    refine ⟨by change y₁.val.1 - x₁.val.1 = 0; exact hx11_1, ?_, ?_, ?_, ?_⟩
    · change 0 ≤ y₁.val.2.1 - z21; dsimp [z21]
      change 0 ≤ y₁.val.2.1 - x₁.val.2.1 at hx11_21_le
      change 0 ≤ y₁.val.2.1 - x₂.val.2.1 at hx21_21_le
      omega
    · change Even (y₁.val.2.1 - z21); dsimp [z21]
      rcases le_total x₁.val.2.1 x₂.val.2.1 with h | h
      · rw [max_eq_right h]; exact hx21_21_ev
      · rw [max_eq_left h]; exact hx11_21_ev
    · change 0 ≤ y₁.val.2.2 - z22; dsimp [z22]
      change 0 ≤ y₁.val.2.2 - x₁.val.2.2 at hx11_22_le
      change 0 ≤ y₁.val.2.2 - x₂.val.2.2 at hx21_22_le
      omega
    · change Even (y₁.val.2.2 - z22); dsimp [z22]
      rcases le_total x₁.val.2.2 x₂.val.2.2 with h | h
      · rw [max_eq_right h]; exact hx21_22_ev
      · rw [max_eq_left h]; exact hx11_22_ev
  · rw [mem_wehrungGCone_iff]
    refine ⟨by change y₂.val.1 - x₁.val.1 = 0; exact hx12_1, ?_, ?_, ?_, ?_⟩
    · change 0 ≤ y₂.val.2.1 - z21; dsimp [z21]
      change 0 ≤ y₂.val.2.1 - x₁.val.2.1 at hx12_21_le
      change 0 ≤ y₂.val.2.1 - x₂.val.2.1 at hx22_21_le
      omega
    · change Even (y₂.val.2.1 - z21); dsimp [z21]
      rcases le_total x₁.val.2.1 x₂.val.2.1 with h | h
      · rw [max_eq_right h]; exact hx22_21_ev
      · rw [max_eq_left h]; exact hx12_21_ev
    · change 0 ≤ y₂.val.2.2 - z22; dsimp [z22]
      change 0 ≤ y₂.val.2.2 - x₁.val.2.2 at hx12_22_le
      change 0 ≤ y₂.val.2.2 - x₂.val.2.2 at hx22_22_le
      omega
    · change Even (y₂.val.2.2 - z22); dsimp [z22]
      rcases le_total x₁.val.2.2 x₂.val.2.2 with h | h
      · rw [max_eq_right h]; exact hx22_22_ev
      · rw [max_eq_left h]; exact hx12_22_ev

private lemma hasRieszInterpolation_wehrungH : Order.HasRieszInterpolation WehrungH := by
  rw [Order.WithCone.hasRieszInterpolation_iff_cone]
  intro x₁ x₂ y₁ y₂ h₁₁ h₁₂ h₂₁ h₂₂
  rcases mem_wehrungHCone_iff.mp h₁₁ with ⟨hx11_le, hx11_ev⟩
  rcases mem_wehrungHCone_iff.mp h₁₂ with ⟨hx12_le, hx12_ev⟩
  rcases mem_wehrungHCone_iff.mp h₂₁ with ⟨hx21_le, hx21_ev⟩
  rcases mem_wehrungHCone_iff.mp h₂₂ with ⟨hx22_le, hx22_ev⟩
  have hev : Even (x₂ - x₁) := even_sub_of_even_sub hx11_ev hx21_ev
  refine ⟨max x₁ x₂, ?_, ?_, ?_, ?_⟩
  · rw [mem_wehrungHCone_iff]
    refine ⟨by omega, ?_⟩
    rcases le_total x₁ x₂ with h | h
    · rwa [max_eq_right h]
    · rw [max_eq_left h, sub_self]; exact Even.zero
  · rw [mem_wehrungHCone_iff]
    refine ⟨by omega, ?_⟩
    rcases le_total x₁ x₂ with h | h
    · rw [max_eq_right h, sub_self]; exact Even.zero
    · rw [max_eq_left h]; simpa [neg_sub] using hev.neg
  · rw [mem_wehrungHCone_iff]
    refine ⟨by omega, ?_⟩
    rcases le_total x₁ x₂ with h | h
    · rw [max_eq_right h]; exact hx21_ev
    · rw [max_eq_left h]; exact hx11_ev
  · rw [mem_wehrungHCone_iff]
    refine ⟨by omega, ?_⟩
    rcases le_total x₁ x₂ with h | h
    · rw [max_eq_right h]; exact hx22_ev
    · rw [max_eq_left h]; exact hx12_ev

/-- Wehrung's unital po-group `wehrungA` satisfies the Riesz interpolation property. -/
theorem wehrungA_hasRieszInterpolation : Order.HasRieszInterpolation wehrungA :=
  @hasRieszInterpolation_rat_lex WehrungG _ _ hasRieszInterpolation_wehrungG

/-- Wehrung's unital po-group `wehrungB` satisfies the Riesz interpolation property. -/
theorem wehrungB_hasRieszInterpolation : Order.HasRieszInterpolation wehrungB :=
  @hasRieszInterpolation_rat_lex WehrungH _ _ hasRieszInterpolation_wehrungH

end RieszFactors

/-! ### 4. Failure of Riesz Interpolation in `POGTensor wehrungA wehrungB` -/

section TensorCounterexample

open scoped TensorProduct

private def wehrungG₁₁ : WehrungG :=
  Order.WithCone.toCone wehrungGCone ⟨(0, 1, 1), ⟨1, by decide⟩⟩

private def wehrungG₂₂ : WehrungG :=
  Order.WithCone.toCone wehrungGCone ⟨(0, 2, 2), ⟨2, by decide⟩⟩

private lemma two_zsmul_wehrungG₁₁ : (2 : ℤ) • wehrungG₁₁ = wehrungG₂₂ := by
  apply (Order.WithCone.ofCone wehrungGCone).injective
  apply Subtype.ext
  rw [map_zsmul]
  ext <;> simp [wehrungG₁₁, wehrungG₂₂]

private lemma zero_le_wehrungG₂₂ : (0 : WehrungG) ≤ wehrungG₂₂ := by
  rw [Order.WithCone.nonneg_iff_mem, mem_wehrungGCone_iff]
  exact ⟨rfl, by decide, ⟨1, by decide⟩, by decide, ⟨1, by decide⟩⟩

private def wehrungH₁ : WehrungH := Order.WithCone.toCone wehrungHCone (1 : ℤ)

private def wehrungH₂ : WehrungH := Order.WithCone.toCone wehrungHCone (2 : ℤ)

private lemma two_zsmul_wehrungH₁ : (2 : ℤ) • wehrungH₁ = wehrungH₂ := by
  apply (Order.WithCone.ofCone wehrungHCone).injective
  rw [map_zsmul]
  simp [wehrungH₁, wehrungH₂]

private lemma zero_le_wehrungH₂ : (0 : WehrungH) ≤ wehrungH₂ := by
  rw [Order.WithCone.nonneg_iff_mem, mem_wehrungHCone_iff]
  exact ⟨by decide, ⟨1, by decide⟩⟩

private def qProj : wehrungA →+ ℚ where
  toFun a := (ofLex a).1
  map_zero' := rfl
  map_add' _ _ := rfl

private def g₂₁Proj : wehrungA →+ ℤ where
  toFun a := (Order.WithCone.ofCone wehrungGCone (ofLex a).2).val.2.1
  map_zero' := rfl
  map_add' _ _ := rfl

private def g₂₁RatProj : wehrungA →+ ℚ :=
  (Int.castAddHom ℚ).comp g₂₁Proj

private def rProj : wehrungB →+ ℚ where
  toFun b := (ofLex b).1
  map_zero' := rfl
  map_add' _ _ := rfl

private def hProj : wehrungB →+ ℤ where
  toFun b := Order.WithCone.ofCone wehrungHCone (ofLex b).2
  map_zero' := rfl
  map_add' _ _ := rfl

private def hRatProj : wehrungB →+ ℚ :=
  (Int.castAddHom ℚ).comp hProj

private lemma qProj_toLex (q : ℚ) (g : WehrungG) : qProj (toLex (q, g)) = q := rfl

private lemma g₂₁RatProj_toLex (q : ℚ) (g : WehrungG) :
    g₂₁RatProj (toLex (q, g)) = ((Order.WithCone.ofCone wehrungGCone g).val.2.1 : ℚ) := rfl

private lemma rProj_toLex (r : ℚ) (h : WehrungH) : rProj (toLex (r, h)) = r := rfl

private lemma hRatProj_toLex (r : ℚ) (h : WehrungH) :
    hRatProj (toLex (r, h)) = ((Order.WithCone.ofCone wehrungHCone h : ℤ) : ℚ) := rfl

private noncomputable def tensorRatLift (φ : wehrungA →+ ℚ) (ψ : wehrungB →+ ℚ) :
    (wehrungA : Type) ⊗[ℤ] (wehrungB : Type) →+ ℚ :=
  let bi : wehrungA →+ wehrungB →+ ℚ :=
    { toFun := fun a ↦
        { toFun := fun b ↦ φ a * ψ b
          map_zero' := by simp
          map_add' := fun b₁ b₂ ↦ by rw [map_add, mul_add] }
      map_zero' := by ext b; simp
      map_add' := fun a₁ a₂ ↦ by ext b; simp [map_add, add_mul] }
  TensorProduct.liftAddHom bi fun k a b ↦ by
    change φ (k • a) * ψ b = φ a * ψ (k • b)
    rw [map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
    ring

private noncomputable def tensorRatHom (φ : wehrungA →+ ℚ) (ψ : wehrungB →+ ℚ) :
    POGTensor wehrungA wehrungB →+ ℚ :=
  (tensorRatLift φ ψ).comp
    (Order.WithCone.ofCone (G := (wehrungA : Type) ⊗[ℤ] (wehrungB : Type))
      (POGTensor.cone wehrungA wehrungB)).toAddMonoidHom

private lemma tensorRatHom_tmul (φ : wehrungA →+ ℚ) (ψ : wehrungB →+ ℚ)
    (a : wehrungA) (b : wehrungB) :
    tensorRatHom φ ψ (POGTensor.tmul a b) = φ a * ψ b := by
  change tensorRatLift φ ψ
      (Order.WithCone.ofCone (G := (wehrungA : Type) ⊗[ℤ] (wehrungB : Type))
        (POGTensor.cone wehrungA wehrungB) (POGTensor.tmul a b)) =
    φ a * ψ b
  rw [POGTensor.ofCone_tmul, tensorRatLift]
  exact TensorProduct.liftAddHom_tmul _ _ a b

private noncomputable def tensorIntLift (φ : wehrungA →+ ℤ) (ψ : wehrungB →+ ℤ) :
    (wehrungA : Type) ⊗[ℤ] (wehrungB : Type) →+ ℤ :=
  let bi : wehrungA →+ wehrungB →+ ℤ :=
    { toFun := fun a ↦
        { toFun := fun b ↦ φ a * ψ b
          map_zero' := by simp
          map_add' := fun b₁ b₂ ↦ by rw [map_add, mul_add] }
      map_zero' := by ext b; simp
      map_add' := fun a₁ a₂ ↦ by ext b; simp [map_add, add_mul] }
  TensorProduct.liftAddHom bi fun k a b ↦ by
    change φ (k • a) * ψ b = φ a * ψ (k • b)
    rw [map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
    ring

private noncomputable def tensorIntHom (φ : wehrungA →+ ℤ) (ψ : wehrungB →+ ℤ) :
    POGTensor wehrungA wehrungB →+ ℤ :=
  (tensorIntLift φ ψ).comp
    (Order.WithCone.ofCone (G := (wehrungA : Type) ⊗[ℤ] (wehrungB : Type))
      (POGTensor.cone wehrungA wehrungB)).toAddMonoidHom

private lemma tensorIntHom_tmul (φ : wehrungA →+ ℤ) (ψ : wehrungB →+ ℤ)
    (a : wehrungA) (b : wehrungB) :
    tensorIntHom φ ψ (POGTensor.tmul a b) = φ a * ψ b := by
  change tensorIntLift φ ψ
      (Order.WithCone.ofCone (G := (wehrungA : Type) ⊗[ℤ] (wehrungB : Type))
        (POGTensor.cone wehrungA wehrungB) (POGTensor.tmul a b)) =
    φ a * ψ b
  rw [POGTensor.ofCone_tmul, tensorIntLift]
  exact TensorProduct.liftAddHom_tmul _ _ a b

private noncomputable def funcF₁ : POGTensor wehrungA wehrungB →+ ℚ :=
  tensorRatHom qProj rProj

private noncomputable def funcF₂ : POGTensor wehrungA wehrungB →+ ℚ :=
  tensorRatHom qProj hRatProj

private noncomputable def funcF₃ : POGTensor wehrungA wehrungB →+ ℚ :=
  tensorRatHom g₂₁RatProj rProj

private noncomputable def funcF₄ : POGTensor wehrungA wehrungB →+ ℤ :=
  tensorIntHom g₂₁Proj hProj

private lemma qProj_nonneg_of_nonneg {a : wehrungA} (ha : 0 ≤ a) : 0 ≤ qProj a := by
  rcases Prod.Lex.le_iff.mp ha with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact (show (0 : ℚ) = qProj a from heq).le

private lemma g₂₁_nonneg_and_even_of_qProj_eq_zero {a : wehrungA} (ha : 0 ≤ a)
    (hq : qProj a = 0) : 0 ≤ g₂₁Proj a ∧ Even (g₂₁Proj a) := by
  have hg : (0 : WehrungG) ≤ (ofLex a).2 := by
    rcases Prod.Lex.le_iff.mp ha with hlt | ⟨_, hle⟩
    · exact absurd hq (ne_of_gt hlt)
    · exact hle
  rw [Order.WithCone.nonneg_iff_mem, mem_wehrungGCone_iff] at hg
  exact ⟨hg.2.1, hg.2.2.1⟩

private lemma rProj_nonneg_of_nonneg {b : wehrungB} (hb : 0 ≤ b) : 0 ≤ rProj b := by
  rcases Prod.Lex.le_iff.mp hb with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact (show (0 : ℚ) = rProj b from heq).le

private lemma hProj_nonneg_and_even_of_rProj_eq_zero {b : wehrungB} (hb : 0 ≤ b)
    (hr : rProj b = 0) : 0 ≤ hProj b ∧ Even (hProj b) := by
  have hh : (0 : WehrungH) ≤ (ofLex b).2 := by
    rcases Prod.Lex.le_iff.mp hb with hlt | ⟨_, hle⟩
    · exact absurd hr (ne_of_gt hlt)
    · exact hle
  rw [Order.WithCone.nonneg_iff_mem, mem_wehrungHCone_iff] at hh
  exact hh

private lemma funcF₁_nonneg_of_nonneg {w : POGTensor wehrungA wehrungB} (hw : 0 ≤ w) :
    0 ≤ funcF₁ w := by
  obtain ⟨n, a, b, ha, hb, rfl⟩ := (upogTensor_nonneg_iff w).mp hw
  rw [map_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [funcF₁, tensorRatHom_tmul]
  exact mul_nonneg (qProj_nonneg_of_nonneg (ha i)) (rProj_nonneg_of_nonneg (hb i))

private lemma funcF₂_nonneg_of_funcF₁_eq_zero {w : POGTensor wehrungA wehrungB} (hw : 0 ≤ w)
    (hf1 : funcF₁ w = 0) : 0 ≤ funcF₂ w := by
  obtain ⟨n, a, b, ha, hb, rfl⟩ := (upogTensor_nonneg_iff w).mp hw
  rw [map_sum] at hf1 ⊢
  have hterm0 : ∀ i ∈ Finset.univ, funcF₁ (POGTensor.tmul (a i) (b i)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by
      rw [funcF₁, tensorRatHom_tmul]
      exact mul_nonneg (qProj_nonneg_of_nonneg (ha i)) (rProj_nonneg_of_nonneg (hb i))).mp hf1
  refine Finset.sum_nonneg fun i hi ↦ ?_
  have hi0 := hterm0 i hi
  rw [funcF₁, tensorRatHom_tmul] at hi0
  rw [funcF₂, tensorRatHom_tmul]
  rcases mul_eq_zero.mp hi0 with hq | hr
  · rw [hq, zero_mul]
  · have hh : 0 ≤ hProj (b i) := (hProj_nonneg_and_even_of_rProj_eq_zero (hb i) hr).1
    exact mul_nonneg (qProj_nonneg_of_nonneg (ha i)) (by simpa [hRatProj] using hh)

private lemma funcF₃_nonneg_of_funcF₁_eq_zero {w : POGTensor wehrungA wehrungB} (hw : 0 ≤ w)
    (hf1 : funcF₁ w = 0) : 0 ≤ funcF₃ w := by
  obtain ⟨n, a, b, ha, hb, rfl⟩ := (upogTensor_nonneg_iff w).mp hw
  rw [map_sum] at hf1 ⊢
  have hterm0 : ∀ i ∈ Finset.univ, funcF₁ (POGTensor.tmul (a i) (b i)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by
      rw [funcF₁, tensorRatHom_tmul]
      exact mul_nonneg (qProj_nonneg_of_nonneg (ha i)) (rProj_nonneg_of_nonneg (hb i))).mp hf1
  refine Finset.sum_nonneg fun i hi ↦ ?_
  have hi0 := hterm0 i hi
  rw [funcF₁, tensorRatHom_tmul] at hi0
  rw [funcF₃, tensorRatHom_tmul]
  rcases mul_eq_zero.mp hi0 with hq | hr
  · have hg : 0 ≤ g₂₁Proj (a i) := (g₂₁_nonneg_and_even_of_qProj_eq_zero (ha i) hq).1
    exact mul_nonneg (by simpa [g₂₁RatProj] using hg) (rProj_nonneg_of_nonneg (hb i))
  · rw [hr, mul_zero]

private lemma four_dvd_funcF₄_of_eq_zero {w : POGTensor wehrungA wehrungB} (hw : 0 ≤ w)
    (hf1 : funcF₁ w = 0) (hf2 : funcF₂ w = 0) (hf3 : funcF₃ w = 0) : (4 : ℤ) ∣ funcF₄ w := by
  obtain ⟨n, a, b, ha, hb, rfl⟩ := (upogTensor_nonneg_iff w).mp hw
  rw [map_sum] at hf1 hf2 hf3 ⊢
  have hf1_term : ∀ i ∈ Finset.univ, funcF₁ (POGTensor.tmul (a i) (b i)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by
      rw [funcF₁, tensorRatHom_tmul]
      exact mul_nonneg (qProj_nonneg_of_nonneg (ha i)) (rProj_nonneg_of_nonneg (hb i))).mp hf1
  have hf2_term : ∀ i ∈ Finset.univ, funcF₂ (POGTensor.tmul (a i) (b i)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ by
      have hi0 := hf1_term i hi
      rw [funcF₁, tensorRatHom_tmul] at hi0
      rw [funcF₂, tensorRatHom_tmul]
      rcases mul_eq_zero.mp hi0 with hq | hr
      · rw [hq, zero_mul]
      · exact mul_nonneg (qProj_nonneg_of_nonneg (ha i))
          (by simpa [hRatProj] using (hProj_nonneg_and_even_of_rProj_eq_zero (hb i) hr).1)).mp hf2
  have hf3_term : ∀ i ∈ Finset.univ, funcF₃ (POGTensor.tmul (a i) (b i)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ by
      have hi0 := hf1_term i hi
      rw [funcF₁, tensorRatHom_tmul] at hi0
      rw [funcF₃, tensorRatHom_tmul]
      rcases mul_eq_zero.mp hi0 with hq | hr
      · exact mul_nonneg
          (by simpa [g₂₁RatProj] using (g₂₁_nonneg_and_even_of_qProj_eq_zero (ha i) hq).1)
          (rProj_nonneg_of_nonneg (hb i))
      · rw [hr, mul_zero]).mp hf3
  refine Finset.dvd_sum fun i hi ↦ ?_
  rw [funcF₄, tensorIntHom_tmul]
  have h1i := hf1_term i hi
  have h2i := hf2_term i hi
  have h3i := hf3_term i hi
  rw [funcF₁, tensorRatHom_tmul] at h1i
  rw [funcF₂, tensorRatHom_tmul] at h2i
  rw [funcF₃, tensorRatHom_tmul] at h3i
  by_cases hq0 : qProj (a i) = 0
  · by_cases hr0 : rProj (b i) = 0
    · obtain ⟨k, hk⟩ := (g₂₁_nonneg_and_even_of_qProj_eq_zero (ha i) hq0).2
      obtain ⟨l, hl⟩ := (hProj_nonneg_and_even_of_rProj_eq_zero (hb i) hr0).2
      refine ⟨k * l, ?_⟩
      rw [hk, hl]
      ring
    · have hg0 : (g₂₁Proj (a i) : ℚ) = 0 := by
        simpa [g₂₁RatProj] using (mul_eq_zero.mp h3i).resolve_right hr0
      have hg0' : g₂₁Proj (a i) = 0 := Int.cast_eq_zero.mp hg0
      rw [hg0', zero_mul]
      exact dvd_zero 4
  · have hr0 : rProj (b i) = 0 := (mul_eq_zero.mp h1i).resolve_left hq0
    have hh0 : (hProj (b i) : ℚ) = 0 := by
      simpa [hRatProj] using (mul_eq_zero.mp h2i).resolve_left hq0
    have hh0' : hProj (b i) = 0 := Int.cast_eq_zero.mp hh0
    rw [hh0', mul_zero]
    exact dvd_zero 4

/-- The tensor product `POGTensor wehrungA wehrungB` fails the Riesz interpolation property. -/
theorem not_hasRieszInterpolation_upogTensor_wehrung :
    ¬ Order.HasRieszInterpolation (Order.POGTensor wehrungA wehrungB) := by
  intro hRiesz
  let a₂₂ : wehrungA := toLex ((0 : ℚ), wehrungG₂₂)
  let a₁₁ : wehrungA := toLex ((0 : ℚ), wehrungG₁₁)
  let a₁₀ : wehrungA := toLex ((1 : ℚ), (0 : WehrungG))
  let b₁ : wehrungB := toLex ((0 : ℚ), wehrungH₁)
  let b₂ : wehrungB := toLex ((0 : ℚ), wehrungH₂)
  let b₁₀ : wehrungB := toLex ((1 : ℚ), (0 : WehrungH))
  let x₁ : Order.POGTensor wehrungA wehrungB := 0
  let x₂ : Order.POGTensor wehrungA wehrungB := POGTensor.tmul a₂₂ b₁
  let y₁ : Order.POGTensor wehrungA wehrungB := POGTensor.tmul a₂₂ b₁₀
  let y₂ : Order.POGTensor wehrungA wehrungB := POGTensor.tmul a₁₀ b₂
  have ha₂₂_nn : (0 : wehrungA) ≤ a₂₂ := Prod.Lex.le_iff.mpr (Or.inr ⟨rfl, zero_le_wehrungG₂₂⟩)
  have ha₁₀_nn : (0 : wehrungA) ≤ a₁₀ := Prod.Lex.le_iff.mpr (Or.inl zero_lt_one)
  have hb₂_nn : (0 : wehrungB) ≤ b₂ := Prod.Lex.le_iff.mpr (Or.inr ⟨rfl, zero_le_wehrungH₂⟩)
  have hb₁₀_nn : (0 : wehrungB) ≤ b₁₀ := Prod.Lex.le_iff.mpr (Or.inl zero_lt_one)
  have hx₁y₁ : x₁ ≤ y₁ := POGTensor.tmul_nonneg ha₂₂_nn hb₁₀_nn
  have hx₁y₂ : x₁ ≤ y₂ := POGTensor.tmul_nonneg ha₁₀_nn hb₂_nn
  have hx₂y₁ : x₂ ≤ y₁ := by
    rw [← sub_nonneg]
    dsimp [x₂, y₁]
    rw [← POGTensor.tmul_sub_right]
    refine POGTensor.tmul_nonneg ha₂₂_nn (Prod.Lex.le_iff.mpr (Or.inl ?_))
    change (0 : ℚ) < 1 - 0
    norm_num
  have hx₂y₂ : x₂ ≤ y₂ := by
    rw [← sub_nonneg]
    have ha₂₂_eq : a₂₂ = (2 : ℤ) • a₁₁ := by
      change (toLex ((0 : ℚ), wehrungG₂₂) : ℚ ×ₗ WehrungG) =
        (2 : ℤ) • (toLex ((0 : ℚ), wehrungG₁₁) : ℚ ×ₗ WehrungG)
      rw [two_zsmul, ← toLex_add]
      exact congrArg toLex
        (Prod.ext (by simp) (by simpa [two_zsmul] using two_zsmul_wehrungG₁₁.symm))
    have hb₂_eq : b₂ = (2 : ℤ) • b₁ := by
      change (toLex ((0 : ℚ), wehrungH₂) : ℚ ×ₗ WehrungH) =
        (2 : ℤ) • (toLex ((0 : ℚ), wehrungH₁) : ℚ ×ₗ WehrungH)
      rw [two_zsmul, ← toLex_add]
      exact congrArg toLex
        (Prod.ext (by simp) (by simpa [two_zsmul] using two_zsmul_wehrungH₁.symm))
    have hx₂_eq : x₂ = POGTensor.tmul a₁₁ b₂ := by
      dsimp [x₂]
      rw [ha₂₂_eq, POGTensor.tmul_zsmul, ← hb₂_eq]
    rw [hx₂_eq]
    dsimp [y₂]
    rw [← POGTensor.tmul_sub_left]
    refine POGTensor.tmul_nonneg (Prod.Lex.le_iff.mpr (Or.inl ?_)) hb₂_nn
    change (0 : ℚ) < 1 - 0
    norm_num
  obtain ⟨z, hxz₁, hxz₂, hzy₁, hzy₂⟩ := hRiesz.exists_between hx₁y₁ hx₁y₂ hx₂y₁ hx₂y₂
  have hz_nn : 0 ≤ z := hxz₁
  have hy₁z_nn : 0 ≤ y₁ - z := sub_nonneg.mpr hzy₁
  have hy₂z_nn : 0 ≤ y₂ - z := sub_nonneg.mpr hzy₂
  have hzx₂_nn : 0 ≤ z - x₂ := sub_nonneg.mpr hxz₂
  have hf1_y₁ : funcF₁ y₁ = 0 := by
    dsimp [y₁]; rw [funcF₁, tensorRatHom_tmul]; dsimp [a₂₂]; rw [qProj_toLex, zero_mul]
  have hf1_y₂ : funcF₁ y₂ = 0 := by
    dsimp [y₂]; rw [funcF₁, tensorRatHom_tmul]; dsimp [b₂]; rw [rProj_toLex, mul_zero]
  have hf1_x₂ : funcF₁ x₂ = 0 := by
    dsimp [x₂]; rw [funcF₁, tensorRatHom_tmul]; dsimp [a₂₂]; rw [qProj_toLex, zero_mul]
  have hf1_z : funcF₁ z = 0 := by
    have h1 := funcF₁_nonneg_of_nonneg hz_nn
    have h2 := funcF₁_nonneg_of_nonneg hy₁z_nn
    rw [map_sub, hf1_y₁, zero_sub, neg_nonneg] at h2
    exact le_antisymm h2 h1
  have hf1_y₁z : funcF₁ (y₁ - z) = 0 := by rw [map_sub, hf1_y₁, hf1_z, sub_self]
  have hf1_y₂z : funcF₁ (y₂ - z) = 0 := by rw [map_sub, hf1_y₂, hf1_z, sub_self]
  have hf1_zx₂ : funcF₁ (z - x₂) = 0 := by rw [map_sub, hf1_z, hf1_x₂, sub_self]
  have hf2_y₁ : funcF₂ y₁ = 0 := by
    dsimp [y₁]; rw [funcF₂, tensorRatHom_tmul]; dsimp [a₂₂]; rw [qProj_toLex, zero_mul]
  have hf2_x₂ : funcF₂ x₂ = 0 := by
    dsimp [x₂]; rw [funcF₂, tensorRatHom_tmul]; dsimp [a₂₂]; rw [qProj_toLex, zero_mul]
  have hf2_z : funcF₂ z = 0 := by
    have h1 := funcF₂_nonneg_of_funcF₁_eq_zero hz_nn hf1_z
    have h2 := funcF₂_nonneg_of_funcF₁_eq_zero hy₁z_nn hf1_y₁z
    rw [map_sub, hf2_y₁, zero_sub, neg_nonneg] at h2
    exact le_antisymm h2 h1
  have hf2_zx₂ : funcF₂ (z - x₂) = 0 := by rw [map_sub, hf2_z, hf2_x₂, sub_self]
  have hf3_y₂ : funcF₃ y₂ = 0 := by
    dsimp [y₂]; rw [funcF₃, tensorRatHom_tmul]; dsimp [b₂]; rw [rProj_toLex, mul_zero]
  have hf3_x₂ : funcF₃ x₂ = 0 := by
    dsimp [x₂]; rw [funcF₃, tensorRatHom_tmul]; dsimp [b₁]; rw [rProj_toLex, mul_zero]
  have hf3_z : funcF₃ z = 0 := by
    have h1 := funcF₃_nonneg_of_funcF₁_eq_zero hz_nn hf1_z
    have h2 := funcF₃_nonneg_of_funcF₁_eq_zero hy₂z_nn hf1_y₂z
    rw [map_sub, hf3_y₂, zero_sub, neg_nonneg] at h2
    exact le_antisymm h2 h1
  have hf3_zx₂ : funcF₃ (z - x₂) = 0 := by rw [map_sub, hf3_z, hf3_x₂, sub_self]
  have hdvd1 : (4 : ℤ) ∣ funcF₄ z :=
    four_dvd_funcF₄_of_eq_zero hz_nn hf1_z hf2_z hf3_z
  have hdvd2 : (4 : ℤ) ∣ funcF₄ (z - x₂) :=
    four_dvd_funcF₄_of_eq_zero hzx₂_nn hf1_zx₂ hf2_zx₂ hf3_zx₂
  have hf4_x₂ : funcF₄ x₂ = 2 := by
    dsimp [x₂]
    rw [funcF₄, tensorIntHom_tmul]
    change (Order.WithCone.ofCone wehrungGCone wehrungG₂₂).val.2.1 *
      Order.WithCone.ofCone wehrungHCone wehrungH₁ = 2
    simp [wehrungG₂₂, wehrungH₁]
  rw [map_sub, hf4_x₂] at hdvd2
  have hdvd_diff : (4 : ℤ) ∣ funcF₄ z - (funcF₄ z - 2) := dvd_sub hdvd1 hdvd2
  rw [sub_sub_cancel] at hdvd_diff
  omega

end TensorCounterexample

/-! ### 5. Tensor Product in `EffectCat` Does Not Preserve Riesz Decomposition -/

section EffectAlgebraCorollary

private noncomputable def pogUnitCatIsoToOrderIso {A B : POGUnitCat.{0}} (e : A ≅ B) :
    (A : Type) ≃o (B : Type) where
  toFun := e.hom
  invFun := e.inv
  left_inv a := by
    rw [← POGUnitCat.comp_apply e.hom e.inv a, e.hom_inv_id, POGUnitCat.id_apply]
  right_inv b := by
    rw [← POGUnitCat.comp_apply e.inv e.hom b, e.inv_hom_id, POGUnitCat.id_apply]
  map_rel_iff' {a₁ a₂} := by
    refine ⟨fun h ↦ ?_, fun h ↦ OrderHomClass.mono e.hom.hom h⟩
    have hinv : e.inv (e.hom a₁) ≤ e.inv (e.hom a₂) := OrderHomClass.mono e.inv.hom h
    rwa [← POGUnitCat.comp_apply e.hom e.inv a₁, ← POGUnitCat.comp_apply e.hom e.inv a₂,
      e.hom_inv_id, POGUnitCat.id_apply, POGUnitCat.id_apply] at hinv

/-- Corollary (Section 5): in general, the tensor product in `EffectCat` does not preserve the
Riesz decomposition property `(RDP)`. -/
theorem eaTensor_not_preserve_rieszDecomposition :
    ∃ E F : EffectCat.{0},
      Order.HasRieszDecomposition E ∧
      Order.HasRieszDecomposition F ∧
      ¬ Order.HasRieszDecomposition (E ⊗ F : EffectCat.{0}) := by
  let E : EffectCat.{0} := Order.mundiciFunctor.{0}.obj wehrungA
  let F : EffectCat.{0} := Order.mundiciFunctor.{0}.obj wehrungB
  have hE : Order.HasRieszDecomposition E :=
    @Order.POInterval.hasRieszDecomposition_of_hasRieszInterpolation wehrungA
      wehrungA_hasRieszInterpolation
  have hF : Order.HasRieszDecomposition F :=
    @Order.POInterval.hasRieszDecomposition_of_hasRieszInterpolation wehrungB
      wehrungB_hasRieszInterpolation
  refine ⟨E, F, hE, hF, fun hEF ↦ ?_⟩
  have hGrEF : Order.HasRieszInterpolation
      (Order.universalGroupFunctor.{0}.obj (E ⊗ F : EffectCat.{0})) :=
    @Order.HasRieszInterpolation.of_universalGroup (E ⊗ F : EffectCat.{0}) _ hEF
  have hIsoE : Order.universalGroupFunctor.{0}.obj E ≅ wehrungA :=
    @Order.universalGroupCounitIsoOfInterpolation.{0} wehrungA wehrungA_hasRieszInterpolation
  have hIsoF : Order.universalGroupFunctor.{0}.obj F ≅ wehrungB :=
    @Order.universalGroupCounitIsoOfInterpolation.{0} wehrungB wehrungB_hasRieszInterpolation
  have hIso : Order.universalGroupFunctor.{0}.obj (E ⊗ F) ≅
      Order.POGTensor wehrungA wehrungB :=
    grTensorIso E F ≪≫ (hIsoE ⊗ᵢ hIsoF) ≪≫
      eqToIso (Order.POGUnitCat.tensorObj_def wehrungA wehrungB)
  exact not_hasRieszInterpolation_upogTensor_wehrung
    ((OrderIso.hasRieszInterpolation_iff (pogUnitCatIsoToOrderIso hIso)).mp hGrEF)

end EffectAlgebraCorollary

end Papers.arxiv_2503_01365
