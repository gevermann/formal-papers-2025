/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjaye Ramgoolam, Michał Studziński,
   "Simple harmonic oscillators from non-semisimple walled Brauer algebras", arXiv:2509.04234
   (v1), https://arxiv.org/abs/2509.04234. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04234.HarmonicOscillator
import Mathlib.Tactic

/-!
# Green-Node Bijection and Harmonic Oscillator Counting in Restricted Bratteli Diagrams

This module formalizes Section 8 (`\label{sec:greennodes}`, lines 2142–2385) of Ramgoolam and
Studziński (`arXiv:2509.04234v1`):

## Main declarations

* `greenNodeCount` (`\mathcal{G}(l, d)` when `N = m + n - l`), together with `isMod_iff_inRBD_zero`
  and `card_isMod_eq_greenNodeCount_zero` identifying depth-`0` green nodes with `Mod(m, n, N)`.
* Bratteli move classification `StepDownKind`, `StepUpKind`, `IsStepDown`, `IsStepUp`, the exact
  excess-change equivalences (`\eqref{depthdecpathtypes}`, `\eqref{deltplusmvs}`), and the `C⁺`
  upward step `stepCPlus`.
* Lemma 9.1 (`le_k_of_inRBD_zero`, `firstRedAncestor`, `inRBD_firstRedAncestor`): every depth-`0`
  green node reaches a unique `Δ = 1` red ancestor via `C⁺` steps.
* Lemma 9.2 (`minimal_depth_le_of_red_reach`, `eq_firstRedAncestor_of_minimal_depth`,
  `firstRedAncestor_injective`): minimal-depth uniqueness and injectivity.
* Lemma 9.3 (`colLen_pos_ge_c1andbeyond`, `colLen_pos_ge_of_excess_one`,
  `exists_green_of_red_delta_one`): surjectivity in the `(m, n)`-stable regime `2 * l - 3 ≤ m, n`.
* Main bijection `greenAtZeroEquivRedDeltaOne` and `\eqref{GreensUniv}`
  (`greenNodeCount_zero_eq_redNodeCountAbove`, `greenNodeCount_zero_eq_deepRedCount`,
  `greenNodeCount_zero_eq_coeff_univOscSeries`).
* Case-1 disproof `greensUniv1_paper_false` for the literal `\eqref{GreensUniv1}` (`L2157`)
  expression `\mathcal{R}(l, 0^+, Δ = 1) = \mathcal{Z}_{univ}(l - d - 1)` at `l = 3, d = 1`, and
  the sharp general-depth theorem `greenNodeCount_depth` (`d ≤ l - 1`).
-/

public section

namespace Papers.arxiv_2509_04234

open PowerSeries
open scoped Nat

/-! ### 1. Green Node Counting and Equivalence with `Mod(m, n, N)` -/

section GreenCountAndMod

/-- Number of green (admissible) nodes at depth `d` in the restricted Bratteli diagram of
`B_N(m, n)` (`\mathcal{G}(l, d)` when `N = m + n - l`). -/
noncomputable def greenNodeCount (m n N d : ℕ) : ℕ :=
  Fintype.card { γ : BrauerTriple m (n - d) // InRBD m n N d γ ∧ IsAdmissible N γ }

/-- Definitional expansion of `greenNodeCount`. -/
theorem greenNodeCount_def (m n N d : ℕ) :
    greenNodeCount m n N d =
      Fintype.card { γ : BrauerTriple m (n - d) // InRBD m n N d γ ∧ IsAdmissible N γ } := by
  rfl

private theorem exists_isCorner_of_card_pos {μ : YoungDiagram} (h : 0 < μ.card) :
    ∃ c : ℕ × ℕ, μ.IsCorner c := by
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image μ.cells (fun c ↦ c.1 + c.2)
    (Finset.card_pos.mp h)
  refine ⟨c, ?_⟩
  rw [YoungDiagram.isCorner_def]
  refine ⟨hc, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have := hmax _ h1; omega
  · have := hmax _ h2; omega

private theorem bratteliEdge_congr {m L₁ L₂ : ℕ} (hL : L₁ = L₂)
    {a₁ : NodeAt m L₁} {b₁ : NodeAt m (L₁ + 1)}
    {a₂ : NodeAt m L₂} {b₂ : NodeAt m (L₂ + 1)}
    (hak : a₁.k = a₂.k) (hap : a₁.pos = a₂.pos) (han : a₁.neg = a₂.neg)
    (hbk : b₁.k = b₂.k) (hbp : b₁.pos = b₂.pos) (hbn : b₁.neg = b₂.neg) :
    BratteliEdge m L₁ a₁ b₁ ↔ BratteliEdge m L₂ a₂ b₂ := by
  subst hL
  have ha : a₁ = a₂ := by ext1 <;> assumption
  have hb : b₁ = b₂ := by ext1 <;> assumption
  subst ha hb
  rfl

private theorem bratteliReach_congr {m L₁ L₁' L₂ L₂' : ℕ} (h1 : L₁ = L₁') (h2 : L₂ = L₂')
    {a₁ : NodeAt m L₁} {a₂ : NodeAt m L₁'} {b₁ : NodeAt m L₂} {b₂ : NodeAt m L₂'}
    (hak : a₁.k = a₂.k) (hap : a₁.pos = a₂.pos) (han : a₁.neg = a₂.neg)
    (hbk : b₁.k = b₂.k) (hbp : b₁.pos = b₂.pos) (hbn : b₁.neg = b₂.neg)
    (h : BratteliReach m a₁ b₁) : BratteliReach m a₂ b₂ := by
  subst h1 h2
  have ha : a₁ = a₂ := by ext1 <;> assumption
  have hb : b₁ = b₂ := by ext1 <;> assumption
  subst ha hb
  exact h

private theorem bratteliReach_depth_zero {m n d₀ d₁ : ℕ} (hd₁ : d₁ = 0)
    {hd₀ : d₀ ≤ n} {hd1 : d₁ ≤ n} {a : BrauerTriple m (n - d₀)}
    {g₀ : BrauerTriple m (n - d₁)}
    (h : BratteliReach m (toNodeAtDepth m n d₀ hd₀ a) (toNodeAtDepth m n d₁ hd1 g₀)) :
    BratteliReach m (toNodeAtDepth m n d₀ hd₀ a)
      (toNodeAtEnd m n (g₀.cast rfl (by rw [hd₁, Nat.sub_zero]))) := by
  subst hd₁
  simpa [toNodeAtDepth_zero] using h

private def bratteliPath_snoc {m L : ℕ} {a : NodeAt m L} {target : NodeAt m (L + 1)}
    (q : BratteliPath m L a) (ha : BratteliEdge m L a target) :
    BratteliPath m (L + 1) target where
  toFun i := if hi : (i : ℕ) < L + 1 then q ⟨i, hi⟩ else target.cast (by omega) (by omega)
  apply_zero' := by
    have h0 : (0 : Fin (L + 2)).1 < L + 1 := Nat.succ_pos _
    rw [dite_eq_left h0]
    exact q.apply_zero'
  apply_last' := by
    have hL : ¬ (Fin.last (L + 1) : Fin (L + 2)).1 < L + 1 := by simp
    rw [dite_eq_right hL]
    ext <;> simp
  step_edge' i := by
    by_cases hi : (i.castSucc : ℕ) < L + 1
    · by_cases hi1 : (i.succ : ℕ) < L + 1
      · rw [dite_eq_left hi, dite_eq_left hi1]
        exact q.step_edge' ⟨i.1, by simp only [Fin.val_succ] at hi1; omega⟩
      · have heq : i.1 = L := by simp only [Fin.val_succ] at hi1; omega
        rw [dite_eq_left hi, dite_eq_right hi1]
        have hq : ∀ x : Fin (L + 1), x.1 = L →
            (q x).k = a.k ∧ (q x).pos = a.pos ∧ (q x).neg = a.neg := by
          intro x hx
          have hfl : x = Fin.last L := Fin.ext hx
          subst hfl
          rw [bratteliPath_apply_last]
          exact ⟨rfl, rfl, rfl⟩
        obtain ⟨hqk, hqp, hqn⟩ := hq ⟨i.castSucc, hi⟩ (by simp [heq])
        exact (bratteliEdge_congr heq hqk hqp hqn (by simp) (by simp) (by simp)).mpr ha
    · have := i.isLt; simp only [Fin.val_castSucc] at hi; omega

private theorem exists_bratteliPath (m L : ℕ) (x : NodeAt m L) :
    Nonempty (BratteliPath m L x) := by
  induction L with
  | zero =>
    have hx := nodeAt_zero_eq_rootNode x
    refine ⟨⟨fun i ↦ (rootNode m).cast (by have := i.isLt; omega) (by have := i.isLt; omega),
      by ext <;> simp, by subst hx; ext <;> simp, fun i ↦ Fin.elim0 i⟩⟩
  | succ L ih =>
    by_cases hL : L < m
    · have hxpos : 0 < x.pos.card := by rw [x.card_pos]; have := x.hk; omega
      obtain ⟨c, hc⟩ := exists_isCorner_of_card_pos hxpos
      have hk0 : x.k = 0 := by have := x.hk; omega
      have hneg0 : x.neg = ⊥ := by
        have hcn : x.neg.card = 0 := by rw [x.card_neg]; omega
        ext d; simp [Finset.card_eq_zero.mp hcn]
      let a : NodeAt m L :=
        { k := 0
          hk := by simp
          pos := x.pos.erase c
          neg := ⊥
          card_pos := by have := hc.card_erase; have := x.card_pos; omega
          card_neg := by simp [YoungDiagram.card]; omega }
      obtain ⟨q⟩ := ih a
      refine ⟨bratteliPath_snoc q ?_⟩
      rw [bratteliEdge_iff_lt hL]
      exact ⟨hk0, hneg0, YoungDiagram.erase_le _ _, hc.card_erase.symm⟩
    · have hmL : m ≤ L := Nat.le_of_not_lt hL
      by_cases hk0 : x.k = 0
      · have hxneg : 0 < x.neg.card := by rw [x.card_neg]; omega
        obtain ⟨c, hc⟩ := exists_isCorner_of_card_pos hxneg
        let a : NodeAt m L :=
          { k := 0
            hk := by simp
            pos := x.pos
            neg := x.neg.erase c
            card_pos := by have := x.card_pos; omega
            card_neg := by have := hc.card_erase; have := x.card_neg; omega }
        obtain ⟨q⟩ := ih a
        refine ⟨bratteliPath_snoc q ?_⟩
        rw [bratteliEdge_iff_ge hmL]; left
        exact ⟨hk0, rfl, YoungDiagram.erase_le _ _, hc.card_erase.symm⟩
      · have hk1 : 1 ≤ x.k := Nat.pos_of_ne_zero hk0
        let a : NodeAt m L :=
          { k := x.k - 1
            hk := by have := x.hk; omega
            pos := addFirstColBox x.pos
            neg := x.neg
            card_pos := by rw [card_addFirstColBox, x.card_pos]; have := x.hk; omega
            card_neg := by rw [x.card_neg]; have := x.hk; omega }
        obtain ⟨q⟩ := ih a
        refine ⟨bratteliPath_snoc q ?_⟩
        rw [bratteliEdge_iff_ge hmL]; right
        refine ⟨by dsimp [a]; omega, rfl, ?_, by simp [a]⟩
        simpa [a, addFirstColBox_def] using YoungDiagram.le_addCell x.pos (x.pos.colLen 0, 0)

private theorem bratteliPath_extend {m L₁ L₂ : ℕ} {a : NodeAt m L₁} {b : NodeAt m L₂}
    (hreach : BratteliReach m a b) (p : BratteliPath m L₁ a) :
    ∃ q : BratteliPath m L₂ b, ∀ i : Fin (L₁ + 1),
      q ⟨i.1, Nat.lt_succ_of_le (i.is_le.trans (bratteliReach_le hreach))⟩ = p i := by
  induction hreach with
  | refl => exact ⟨p, fun i ↦ rfl⟩
  | @tail L₂ L₃ b c hbc hedge ih =>
    obtain ⟨q, hq⟩ := ih p
    refine ⟨bratteliPath_snoc q hedge, fun i ↦ ?_⟩
    have hi : i.1 < L₂ + 1 := Nat.lt_succ_of_le (i.is_le.trans (bratteliReach_le hbc))
    change (if hi' : i.1 < L₂ + 1 then q ⟨i.1, hi'⟩ else _) = p i
    rw [dite_eq_left hi]
    exact hq i

private theorem bratteliReach_of_bratteliPath {m L : ℕ} {target : NodeAt m L}
    (p : BratteliPath m L target) :
    ∀ k (hk : k ≤ L), BratteliReach m (p ⟨k, Nat.lt_succ_of_le hk⟩) target := by
  intro k hk
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hk
  induction t generalizing k with
  | zero =>
    have hlast : ∀ x : Fin (L + 1), x.1 = L → BratteliReach m (p x) target := by
      intro x hx
      have hfl : x = Fin.last L := Fin.ext hx
      subst hfl
      rw [bratteliPath_apply_last]
      exact BratteliReach.refl target
    exact hlast ⟨k, Nat.lt_succ_of_le hk⟩ (by dsimp; omega)
  | succ t ih =>
    have hk1 : k + 1 ≤ L := by omega
    have hrec := ih (k + 1) hk1 (by omega)
    have hedge :
        BratteliEdge m k (p ⟨k, Nat.lt_succ_of_le hk⟩) (p ⟨k + 1, Nat.lt_succ_of_le hk1⟩) :=
      p.step_edge' ⟨k, by omega⟩
    exact bratteliReach_trans (BratteliReach.tail (BratteliReach.refl _) hedge) hrec

/-- Depth-`0` RBD membership is equivalent to membership in `Mod(m, n, N)` (`L979`, `L1606`). -/
theorem isMod_iff_inRBD_zero {m n N : ℕ} (g : BrauerTriple m n) :
    IsMod m n N g ↔ InRBD m n N 0 (g.cast rfl (Nat.sub_zero n).symm) := by
  rw [isMod_def, deltaMod_def, Fintype.card_pos_iff, inRBD_def]
  constructor
  · rintro ⟨hadm, ⟨p, hp⟩⟩
    refine ⟨Nat.zero_le n, ?_⟩
    rw [isAdmissiblePath_def] at hp
    rw [inRBDAtLevel_def]
    push Not at hp
    obtain ⟨i, hi⟩ := hp
    have hex : IsExcluded N (p i) := (not_isAdmissible_iff_isExcluded N (p i)).mp hi
    have hilt : i.1 < m + n := by
      rcases Nat.eq_or_lt_of_le i.is_le with heq | hlt
      · have hilast : i = Fin.last (m + n) := Fin.ext heq
        clear heq
        subst hilast
        rw [bratteliPath_apply_last, isExcluded_toNodeAtEnd] at hex
        exact absurd hadm ((not_isAdmissible_iff_isExcluded N g).mpr hex)
      · exact hlt
    refine ⟨by omega, ⟨toNodeAtEnd m n g, by simpa using hadm, ?_⟩, Or.inr ⟨i.1, by omega, p i, hex,
      ?_⟩⟩
    · simpa [toNodeAtDepth_zero] using BratteliReach.refl (toNodeAtEnd m n g)
    · simpa [toNodeAtDepth_zero] using bratteliReach_of_bratteliPath p i.1 (by omega)
  · rintro ⟨_, hrbd⟩
    have h0 : InRBD m n N 0 (g.cast rfl (Nat.sub_zero n).symm) :=
      (inRBD_def _ _ _ _ _).mpr ⟨Nat.zero_le n, hrbd⟩
    have hadm0 : IsAdmissible N (g.cast rfl (Nat.sub_zero n).symm) := isAdmissible_of_inRBD_zero h0
    have hadm : IsAdmissible N g := by simpa using hadm0
    refine ⟨hadm, ?_⟩
    obtain ⟨L', hL', r, hr, hreach⟩ := exists_red_above_of_inRBD_zero h0
    obtain ⟨q₀⟩ := exists_bratteliPath m L' r
    have hreach' : BratteliReach m r (toNodeAtEnd m n g) := by
      simpa [toNodeAtDepth_zero] using hreach
    obtain ⟨q, hq⟩ := bratteliPath_extend hreach' q₀
    refine ⟨q, fun hadm_q ↦ ?_⟩
    have hqL' : q ⟨L', Nat.lt_succ_of_le (by omega)⟩ = r := by
      simpa using hq (Fin.last L')
    rw [isAdmissiblePath_def] at hadm_q
    have hadmr := hadm_q ⟨L', Nat.lt_succ_of_le (by omega)⟩
    rw [hqL'] at hadmr
    exact ((not_isExcluded_iff_isAdmissible N r).mpr hadmr) hr

/-- At depth `0`, `greenNodeCount m n N 0` equals `|Mod(m, n, N)|`. -/
theorem card_isMod_eq_greenNodeCount_zero (m n N : ℕ) :
    Fintype.card { g : BrauerTriple m n // IsMod m n N g } = greenNodeCount m n N 0 := by
  classical
  rw [greenNodeCount_def]
  refine Fintype.card_congr
    { toFun := fun ⟨g, hg⟩ ↦
        let hg' := (isMod_iff_inRBD_zero g).mp hg
        ⟨g.cast rfl (Nat.sub_zero n).symm, hg', isAdmissible_of_inRBD_zero hg'⟩
      invFun := fun ⟨γ, hγ, _⟩ ↦
        ⟨γ.cast rfl (Nat.sub_zero n), (isMod_iff_inRBD_zero _).mpr (by simpa using hγ)⟩
      left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (by ext1 <;> simp)
      right_inv := fun ⟨γ, _⟩ ↦ Subtype.ext (by ext1 <;> simp) }

end GreenCountAndMod

/-! ### 2. Bratteli Move Step Classification (`\eqref{depthdecpathtypes}`, `\eqref{deltplusmvs}`) -/

section StepClassification

/-- Classification of downward Bratteli edges (`depth d + 1` to `depth d`,
`\eqref{depthdecpathtypes1}`):
* `A`: remove a box from `c₁(γ₊)` (`δ⁻(Δ) = -1`).
* `B1`: remove a box from `γ₊ \ c₁` (`δ⁻(Δ) = 0`).
* `B2`: add a box to `γ₋ \ c₁` (`δ⁻(Δ) = 0`).
* `C`: add a box to `c₁(γ₋)` (`δ⁻(Δ) = +1`). -/
inductive StepDownKind : Type
  | A | B1 | B2 | C
  deriving DecidableEq, Repr

/-- Classification of upward Bratteli links (`depth d` to `depth d + 1`, `\eqref{deltplusmvs}`):
* `A`: remove a box from `c₁(γ₋)` (`δ⁺(Δ) = -1`, inverse of `C⁻`).
* `B1`: add a box to `γ₊ \ c₁` (`δ⁺(Δ) = 0`, inverse of `B₁⁻`).
* `B2`: remove a box from `γ₋ \ c₁` (`δ⁺(Δ) = 0`, inverse of `B₂⁻`).
* `C`: add a box to `c₁(γ₊)` (`δ⁺(Δ) = +1`, inverse of `A⁻`). -/
inductive StepUpKind : Type
  | A | B1 | B2 | C
  deriving DecidableEq, Repr

/-- Downward Bratteli step predicate `IsStepDown kind a b` from `a : NodeAt m L` (`depth d + 1`)
to `b : NodeAt m (L + 1)` (`depth d`). -/
def IsStepDown (kind : StepDownKind) {m L : ℕ} (a : NodeAt m L) (b : NodeAt m (L + 1)) : Prop :=
  match kind with
  | .A => b.k = a.k + 1 ∧ b.neg = a.neg ∧ b.pos ≤ a.pos ∧ a.pos.card = b.pos.card + 1 ∧
      a.pos.colLen 0 = b.pos.colLen 0 + 1
  | .B1 => b.k = a.k + 1 ∧ b.neg = a.neg ∧ b.pos ≤ a.pos ∧ a.pos.card = b.pos.card + 1 ∧
      a.pos.colLen 0 = b.pos.colLen 0
  | .B2 => b.k = a.k ∧ b.pos = a.pos ∧ a.neg ≤ b.neg ∧ b.neg.card = a.neg.card + 1 ∧
      b.neg.colLen 0 = a.neg.colLen 0
  | .C => b.k = a.k ∧ b.pos = a.pos ∧ a.neg ≤ b.neg ∧ b.neg.card = a.neg.card + 1 ∧
      b.neg.colLen 0 = a.neg.colLen 0 + 1

/-- Definitional expansion of `IsStepDown`. -/
theorem isStepDown_def (kind : StepDownKind) {m L : ℕ} (a : NodeAt m L) (b : NodeAt m (L + 1)) :
    IsStepDown kind a b ↔
      match kind with
      | .A => b.k = a.k + 1 ∧ b.neg = a.neg ∧ b.pos ≤ a.pos ∧ a.pos.card = b.pos.card + 1 ∧
          a.pos.colLen 0 = b.pos.colLen 0 + 1
      | .B1 => b.k = a.k + 1 ∧ b.neg = a.neg ∧ b.pos ≤ a.pos ∧ a.pos.card = b.pos.card + 1 ∧
          a.pos.colLen 0 = b.pos.colLen 0
      | .B2 => b.k = a.k ∧ b.pos = a.pos ∧ a.neg ≤ b.neg ∧ b.neg.card = a.neg.card + 1 ∧
          b.neg.colLen 0 = a.neg.colLen 0
      | .C => b.k = a.k ∧ b.pos = a.pos ∧ a.neg ≤ b.neg ∧ b.neg.card = a.neg.card + 1 ∧
          b.neg.colLen 0 = a.neg.colLen 0 + 1 := by
  rfl

/-- Upward Bratteli step predicate `IsStepUp kind b a` from `b : NodeAt m (L + 1)` (`depth d`)
to `a : NodeAt m L` (`depth d + 1`), dual to `IsStepDown`. -/
def IsStepUp (kind : StepUpKind) {m L : ℕ} (b : NodeAt m (L + 1)) (a : NodeAt m L) : Prop :=
  match kind with
  | .A => IsStepDown .C a b
  | .B1 => IsStepDown .B1 a b
  | .B2 => IsStepDown .B2 a b
  | .C => IsStepDown .A a b

/-- Definitional expansion of `IsStepUp`. -/
theorem isStepUp_def (kind : StepUpKind) {m L : ℕ} (b : NodeAt m (L + 1)) (a : NodeAt m L) :
    IsStepUp kind b a ↔
      match kind with
      | .A => IsStepDown .C a b
      | .B1 => IsStepDown .B1 a b
      | .B2 => IsStepDown .B2 a b
      | .C => IsStepDown .A a b := by
  rfl

private theorem colLen_zero_le_of_le {μ ν : YoungDiagram} (h : μ ≤ ν) :
    μ.colLen 0 ≤ ν.colLen 0 :=
  YoungDiagram.colLen_le_of_le h 0

theorem bratteliEdge_iff_isStepDown {m L : ℕ} (hL : m ≤ L) (a : NodeAt m L)
    (b : NodeAt m (L + 1)) :
    BratteliEdge m L a b ↔
      IsStepDown .A a b ∨ IsStepDown .B1 a b ∨ IsStepDown .B2 a b ∨ IsStepDown .C a b := by
  rw [bratteliEdge_iff_ge hL]
  constructor
  · rintro (⟨hk, hpos, hle, hcard⟩ | ⟨hk, hneg, hle, hcard⟩)
    · have h0 := colLen_zero_le_of_le hle
      have h1 := colLen_add_box_le hle hcard
      rcases (by omega : b.neg.colLen 0 = a.neg.colLen 0 ∨
          b.neg.colLen 0 = a.neg.colLen 0 + 1) with heq | hsucc
      · exact Or.inr (Or.inr (Or.inl ⟨hk, hpos, hle, hcard, heq⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hk, hpos, hle, hcard, hsucc⟩))
    · have h0 := colLen_zero_le_of_le hle
      have h1 := colLen_add_box_le hle hcard
      rcases (by omega : a.pos.colLen 0 = b.pos.colLen 0 + 1 ∨
          a.pos.colLen 0 = b.pos.colLen 0) with hsucc | heq
      · exact Or.inl ⟨hk, hneg, hle, hcard, hsucc⟩
      · exact Or.inr (Or.inl ⟨hk, hneg, hle, hcard, heq⟩)
  · rintro (⟨hk, hneg, hle, hcard, _⟩ | ⟨hk, hneg, hle, hcard, _⟩ |
        ⟨hk, hpos, hle, hcard, _⟩ | ⟨hk, hpos, hle, hcard, _⟩)
    · exact Or.inr ⟨hk, hneg, hle, hcard⟩
    · exact Or.inr ⟨hk, hneg, hle, hcard⟩
    · exact Or.inl ⟨hk, hpos, hle, hcard⟩
    · exact Or.inl ⟨hk, hpos, hle, hcard⟩

theorem bratteliEdge_iff_isStepUp {m L : ℕ} (hL : m ≤ L) (a : NodeAt m L)
    (b : NodeAt m (L + 1)) :
    BratteliEdge m L a b ↔
      IsStepUp .A b a ∨ IsStepUp .B1 b a ∨ IsStepUp .B2 b a ∨ IsStepUp .C b a := by
  rw [bratteliEdge_iff_isStepDown hL]
  simp only [isStepUp_def]
  tauto

theorem excess_sub_eq_of_isStepDown_A {m L N : ℕ} {a : NodeAt m L} {b : NodeAt m (L + 1)}
    (h : IsStepDown .A a b) : excess N b - excess N a = -1 := by
  rcases h with ⟨_, hneg, _, _, hcol⟩
  rw [excess_def, excess_def, ht_def, ht_def, hneg, hcol]
  omega

theorem excess_sub_eq_of_isStepDown_B1 {m L N : ℕ} {a : NodeAt m L} {b : NodeAt m (L + 1)}
    (h : IsStepDown .B1 a b) : excess N b - excess N a = 0 := by
  rcases h with ⟨_, hneg, _, _, hcol⟩
  rw [excess_def, excess_def, ht_def, ht_def, hneg, hcol]
  omega

theorem excess_sub_eq_of_isStepDown_B2 {m L N : ℕ} {a : NodeAt m L} {b : NodeAt m (L + 1)}
    (h : IsStepDown .B2 a b) : excess N b - excess N a = 0 := by
  rcases h with ⟨_, hpos, _, _, hcol⟩
  rw [excess_def, excess_def, ht_def, ht_def, hpos, hcol]
  omega

theorem excess_sub_eq_of_isStepDown_C {m L N : ℕ} {a : NodeAt m L} {b : NodeAt m (L + 1)}
    (h : IsStepDown .C a b) : excess N b - excess N a = 1 := by
  rcases h with ⟨_, hpos, _, _, hcol⟩
  rw [excess_def, excess_def, ht_def, ht_def, hpos, hcol]
  omega

/-- First equivalence of `\eqref{depthdecpathtypes}` (`L2197`): `δ⁻(Δ) = -1 ↔ A⁻`. -/
theorem excess_sub_eq_neg_one_iff_isStepDown_A {m L N : ℕ} (hL : m ≤ L)
    {a : NodeAt m L} {b : NodeAt m (L + 1)} (he : BratteliEdge m L a b) :
    excess N b - excess N a = -1 ↔ IsStepDown .A a b := by
  rw [bratteliEdge_iff_isStepDown hL] at he
  constructor
  · intro hex
    rcases he with hA | hB1 | hB2 | hC
    · exact hA
    · have := excess_sub_eq_of_isStepDown_B1 (N := N) hB1; omega
    · have := excess_sub_eq_of_isStepDown_B2 (N := N) hB2; omega
    · have := excess_sub_eq_of_isStepDown_C (N := N) hC; omega
  · exact excess_sub_eq_of_isStepDown_A

/-- Second equivalence of `\eqref{depthdecpathtypes}` (`L2198–2199`):
`δ⁻(Δ) = 0 ↔ B₁⁻ ∨ B₂⁻`. -/
theorem excess_sub_eq_zero_iff_isStepDown_B {m L N : ℕ} (hL : m ≤ L)
    {a : NodeAt m L} {b : NodeAt m (L + 1)} (he : BratteliEdge m L a b) :
    excess N b - excess N a = 0 ↔ IsStepDown .B1 a b ∨ IsStepDown .B2 a b := by
  rw [bratteliEdge_iff_isStepDown hL] at he
  constructor
  · intro hex
    rcases he with hA | hB1 | hB2 | hC
    · have := excess_sub_eq_of_isStepDown_A (N := N) hA; omega
    · exact Or.inl hB1
    · exact Or.inr hB2
    · have := excess_sub_eq_of_isStepDown_C (N := N) hC; omega
  · rintro (hB1 | hB2)
    · exact excess_sub_eq_of_isStepDown_B1 hB1
    · exact excess_sub_eq_of_isStepDown_B2 hB2

/-- Third equivalence of `\eqref{depthdecpathtypes}` (`L2200`): `δ⁻(Δ) = +1 ↔ C⁻`. -/
theorem excess_sub_eq_one_iff_isStepDown_C {m L N : ℕ} (hL : m ≤ L)
    {a : NodeAt m L} {b : NodeAt m (L + 1)} (he : BratteliEdge m L a b) :
    excess N b - excess N a = 1 ↔ IsStepDown .C a b := by
  rw [bratteliEdge_iff_isStepDown hL] at he
  constructor
  · intro hex
    rcases he with hA | hB1 | hB2 | hC
    · have := excess_sub_eq_of_isStepDown_A (N := N) hA; omega
    · have := excess_sub_eq_of_isStepDown_B1 (N := N) hB1; omega
    · have := excess_sub_eq_of_isStepDown_B2 (N := N) hB2; omega
    · exact hC
  · exact excess_sub_eq_of_isStepDown_C

/-- First equivalence of `\eqref{deltplusmvs}` (`L2219`): `δ⁺(Δ) = -1 ↔ A⁺`. -/
theorem excess_up_eq_neg_one_iff_isStepUp_A {m L N : ℕ} (hL : m ≤ L)
    {a : NodeAt m L} {b : NodeAt m (L + 1)} (he : BratteliEdge m L a b) :
    excess N a - excess N b = -1 ↔ IsStepUp .A b a := by
  rw [isStepUp_def, ← excess_sub_eq_one_iff_isStepDown_C (N := N) hL he]
  constructor <;> intro <;> omega

/-- Second equivalence of `\eqref{deltplusmvs}` (`L2220–2221`):
`δ⁺(Δ) = 0 ↔ B₁⁺ ∨ B₂⁺`. -/
theorem excess_up_eq_zero_iff_isStepUp_B {m L N : ℕ} (hL : m ≤ L)
    {a : NodeAt m L} {b : NodeAt m (L + 1)} (he : BratteliEdge m L a b) :
    excess N a - excess N b = 0 ↔ IsStepUp .B1 b a ∨ IsStepUp .B2 b a := by
  rw [isStepUp_def, isStepUp_def, ← excess_sub_eq_zero_iff_isStepDown_B (N := N) hL he]
  constructor <;> intro <;> omega

/-- Third equivalence of `\eqref{deltplusmvs}` (`L2222`): `δ⁺(Δ) = +1 ↔ C⁺`. -/
theorem excess_up_eq_one_iff_isStepUp_C {m L N : ℕ} (hL : m ≤ L)
    {a : NodeAt m L} {b : NodeAt m (L + 1)} (he : BratteliEdge m L a b) :
    excess N a - excess N b = 1 ↔ IsStepUp .C b a := by
  rw [isStepUp_def, ← excess_sub_eq_neg_one_iff_isStepDown_A (N := N) hL he]
  constructor <;> intro <;> omega

private theorem eq_addFirstColBox_of_le_card_colLen {μ ν : YoungDiagram} (hle : μ ≤ ν)
    (hcard : ν.card = μ.card + 1) (hcol : ν.colLen 0 = μ.colLen 0 + 1) :
    ν = addFirstColBox μ := by
  have hmem : (μ.colLen 0, 0) ∈ ν := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  have hnmem : (μ.colLen 0, 0) ∉ μ := by rw [YoungDiagram.mem_iff_lt_colLen]; exact lt_irrefl _
  have hsub : insert (μ.colLen 0, 0) μ.cells ⊆ ν.cells := by
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · exact hmem
    · exact hle hc'
  have hcard_ins : (insert (μ.colLen 0, 0) μ.cells).card = ν.cells.card := by
    rw [Finset.card_insert_of_notMem hnmem]; exact hcard.symm
  have hcells := Finset.eq_of_subset_of_card_le hsub hcard_ins.ge
  rw [YoungDiagram.ext_iff, ← hcells, addFirstColBox_def,
    (isAddable_colLen_zero μ).cells_addCell_eq_insert]

theorem isStepDown_A_iff_addFirstColBox {m L : ℕ} {a : NodeAt m L} {b : NodeAt m (L + 1)} :
    IsStepDown .A a b ↔ b.k = a.k + 1 ∧ a.neg = b.neg ∧ a.pos = addFirstColBox b.pos := by
  constructor
  · rintro ⟨hk, hneg, hle, hcard, hcol⟩
    exact ⟨hk, hneg.symm, eq_addFirstColBox_of_le_card_colLen hle hcard hcol⟩
  · rintro ⟨hk, hneg, hpos⟩
    refine ⟨hk, hneg.symm, ?_, ?_, ?_⟩
    · rw [hpos, addFirstColBox_def]; exact YoungDiagram.le_addCell _ _
    · rw [hpos, card_addFirstColBox]
    · rw [hpos, colLen_addFirstColBox, ite_eq_left rfl]

theorem isStepUp_C_iff_addFirstColBox {m L : ℕ} {a : NodeAt m L} {b : NodeAt m (L + 1)} :
    IsStepUp .C b a ↔ b.k = a.k + 1 ∧ a.neg = b.neg ∧ a.pos = addFirstColBox b.pos :=
  isStepDown_A_iff_addFirstColBox

theorem delFirstCol_eq_of_isStepDown_A {m L : ℕ} {a : NodeAt m L} {b : NodeAt m (L + 1)}
    (h : IsStepDown .A a b) : delFirstCol a.pos = delFirstCol b.pos := by
  have hpos := (isStepDown_A_iff_addFirstColBox.mp h).2.2
  rw [hpos, delFirstCol_addFirstColBox]

theorem delFirstCol_eq_of_isStepDown_C {m L : ℕ} {a : NodeAt m L} {b : NodeAt m (L + 1)}
    (h : IsStepDown .C a b) : delFirstCol b.neg = delFirstCol a.neg := by
  rcases h with ⟨_, _, hle, hcard, hcol⟩
  rw [eq_addFirstColBox_of_le_card_colLen hle hcard hcol, delFirstCol_addFirstColBox]

/-- Upward `C⁺` Bratteli move from depth `d` to depth `d + 1` when `1 ≤ γ.k`, adding one box to
`c₁(γ₊)` and decrementing `k`. -/
def stepCPlus {m n d : ℕ} (γ : BrauerTriple m (n - d)) (hk : 1 ≤ γ.k) :
    BrauerTriple m (n - (d + 1)) where
  k := γ.k - 1
  hk := by have := γ.hk; omega
  pos := addFirstColBox γ.pos
  neg := γ.neg
  card_pos := by rw [card_addFirstColBox, γ.card_pos]; have := γ.hk; omega
  card_neg := by rw [γ.card_neg]; have := γ.hk; omega

@[simp]
theorem stepCPlus_k {m n d : ℕ} (γ : BrauerTriple m (n - d)) (hk : 1 ≤ γ.k) :
    (stepCPlus γ hk).k = γ.k - 1 := by rfl

@[simp]
theorem stepCPlus_pos {m n d : ℕ} (γ : BrauerTriple m (n - d)) (hk : 1 ≤ γ.k) :
    (stepCPlus γ hk).pos = addFirstColBox γ.pos := by rfl

@[simp]
theorem stepCPlus_neg {m n d : ℕ} (γ : BrauerTriple m (n - d)) (hk : 1 ≤ γ.k) :
    (stepCPlus γ hk).neg = γ.neg := by rfl

theorem delFirstCol_stepCPlus_pos {m n d : ℕ} (γ : BrauerTriple m (n - d)) (hk : 1 ≤ γ.k) :
    delFirstCol (stepCPlus γ hk).pos = delFirstCol γ.pos := by
  simp

@[simp]
theorem ht_stepCPlus {m n d : ℕ} (γ : BrauerTriple m (n - d)) (hk : 1 ≤ γ.k) :
    ht (stepCPlus γ hk) = ht γ + 1 := by
  rw [ht_def, ht_def, stepCPlus_pos, stepCPlus_neg, colLen_addFirstColBox, ite_eq_left rfl]
  omega

@[simp]
theorem excess_stepCPlus {m n d : ℕ} (N : ℕ) (γ : BrauerTriple m (n - d)) (hk : 1 ≤ γ.k) :
    excess N (stepCPlus γ hk) = excess N γ + 1 := by
  rw [excess_def, excess_def, ht_stepCPlus]
  omega

theorem succ_le_of_one_le_k {m n d : ℕ} {γ : BrauerTriple m (n - d)} (hk : 1 ≤ γ.k) :
    d + 1 ≤ n := by
  have := γ.hk
  omega

theorem bratteliEdge_stepCPlus {m n d : ℕ} (γ : BrauerTriple m (n - d)) (hk : 1 ≤ γ.k) :
    BratteliEdge m (m + n - (d + 1))
      (toNodeAtDepth m n (d + 1) (succ_le_of_one_le_k hk) (stepCPlus γ hk))
      ((toNodeAtDepth m n d ((Nat.le_succ d).trans (succ_le_of_one_le_k hk)) γ).cast
        (by have := succ_le_of_one_le_k hk; omega)
        (by have := succ_le_of_one_le_k hk; omega)) := by
  have hd1 : d + 1 ≤ n := succ_le_of_one_le_k hk
  rw [bratteliEdge_iff_ge (by omega)]
  right
  refine ⟨by simp; omega, by simp, ?_, by simp⟩
  simp only [BrauerTriple.cast_pos, toNodeAtDepth_pos, stepCPlus_pos, addFirstColBox_def]
  exact YoungDiagram.le_addCell _ _

theorem isStepUp_C_stepCPlus {m n d : ℕ} (γ : BrauerTriple m (n - d)) (hk : 1 ≤ γ.k) :
    IsStepUp .C
      ((toNodeAtDepth m n d ((Nat.le_succ d).trans (succ_le_of_one_le_k hk)) γ).cast
        (by have := succ_le_of_one_le_k hk; omega)
        (by have := succ_le_of_one_le_k hk; omega))
      (toNodeAtDepth m n (d + 1) (succ_le_of_one_le_k hk) (stepCPlus γ hk)) := by
  rw [isStepUp_C_iff_addFirstColBox]
  exact ⟨by simp; omega, by simp, by simp⟩

theorem bratteliReach_stepCPlus {m n d : ℕ} (γ : BrauerTriple m (n - d)) (hk : 1 ≤ γ.k) :
    BratteliReach m
      (toNodeAtDepth m n (d + 1) (succ_le_of_one_le_k hk) (stepCPlus γ hk))
      (toNodeAtDepth m n d ((Nat.le_succ d).trans (succ_le_of_one_le_k hk)) γ) := by
  have he := bratteliEdge_stepCPlus γ hk
  have hd1 : d + 1 ≤ n := succ_le_of_one_le_k hk
  have h1 := BratteliReach.tail (BratteliReach.refl _) he
  exact bratteliReach_congr rfl (by omega) rfl rfl rfl (by simp) (by simp) (by simp) h1

end StepClassification

/-! ### 3. Lemmas 9.1 & 9.2: Existence, Minimal Depth, Uniqueness, and Injectivity -/

section FirstRedAncestor

private def iterStepCPlusAux {m n d : ℕ} :
    ∀ (p : ℕ) (γ : BrauerTriple m (n - d)), p ≤ γ.k →
      { δ : BrauerTriple m (n - (d + p)) //
        δ.k = γ.k - p ∧ δ.pos = addFirstColBox^[p] γ.pos ∧ δ.neg = γ.neg }
  | 0, γ, _ => ⟨γ.cast rfl (by simp), by simp, by simp, by simp⟩
  | p + 1, γ, hp =>
      let prev := iterStepCPlusAux p γ (Nat.le_of_succ_le hp)
      have hk_prev : 1 ≤ prev.1.k := by have := prev.2.1; omega
      let next := (stepCPlus prev.1 hk_prev).cast rfl (by omega)
      ⟨next,
        by simp only [next, BrauerTriple.cast_k, stepCPlus_k, prev.2.1]; omega,
        by simp only [next, BrauerTriple.cast_pos, stepCPlus_pos, prev.2.2.1,
          Function.iterate_succ_apply'],
        by simp only [next, BrauerTriple.cast_neg, stepCPlus_neg, prev.2.2.2]⟩

/-- Iterate the `C⁺` move `p` times from depth `d` to depth `d + p` when `p ≤ γ.k`. -/
def iterStepCPlus {m n d : ℕ} (p : ℕ) (γ : BrauerTriple m (n - d)) (hp : p ≤ γ.k) :
    BrauerTriple m (n - (d + p)) :=
  (iterStepCPlusAux p γ hp).1

@[simp]
theorem iterStepCPlus_k {m n d : ℕ} (p : ℕ) (γ : BrauerTriple m (n - d)) (hp : p ≤ γ.k) :
    (iterStepCPlus p γ hp).k = γ.k - p :=
  (iterStepCPlusAux p γ hp).2.1

@[simp]
theorem iterStepCPlus_neg {m n d : ℕ} (p : ℕ) (γ : BrauerTriple m (n - d)) (hp : p ≤ γ.k) :
    (iterStepCPlus p γ hp).neg = γ.neg :=
  (iterStepCPlusAux p γ hp).2.2.2

@[simp]
theorem iterStepCPlus_pos {m n d : ℕ} (p : ℕ) (γ : BrauerTriple m (n - d)) (hp : p ≤ γ.k) :
    (iterStepCPlus p γ hp).pos = addFirstColBox^[p] γ.pos :=
  (iterStepCPlusAux p γ hp).2.2.1

theorem delFirstCol_iterStepCPlus_pos {m n d : ℕ} (p : ℕ) (γ : BrauerTriple m (n - d))
    (hp : p ≤ γ.k) : delFirstCol (iterStepCPlus p γ hp).pos = delFirstCol γ.pos := by
  rw [iterStepCPlus_pos]
  clear hp
  induction p with
  | zero => rfl
  | succ p ih => rw [Function.iterate_succ_apply', delFirstCol_addFirstColBox, ih]

@[simp]
theorem ht_iterStepCPlus {m n d : ℕ} (p : ℕ) (γ : BrauerTriple m (n - d)) (hp : p ≤ γ.k) :
    ht (iterStepCPlus p γ hp) = ht γ + p := by
  rw [ht_def, ht_def, iterStepCPlus_pos, iterStepCPlus_neg]
  clear hp
  induction p with
  | zero => simp
  | succ p ih =>
      rw [Function.iterate_succ_apply', colLen_addFirstColBox, ite_eq_left rfl]
      omega

@[simp]
theorem excess_iterStepCPlus {m n d : ℕ} (N p : ℕ) (γ : BrauerTriple m (n - d)) (hp : p ≤ γ.k) :
    excess N (iterStepCPlus p γ hp) = excess N γ + p := by
  rw [excess_def, excess_def, ht_iterStepCPlus]
  omega

theorem bratteliReach_iterStepCPlus {m n d : ℕ} :
    ∀ (p : ℕ) (hd : d + p ≤ n) (γ : BrauerTriple m (n - d)) (hp : p ≤ γ.k),
      BratteliReach m (toNodeAtDepth m n (d + p) hd (iterStepCPlus p γ hp))
        (toNodeAtDepth m n d (by omega) γ)
  | 0, hd, γ, hp => by
      have h0 : BratteliReach m (toNodeAtDepth m n d (by omega) γ)
          (toNodeAtDepth m n d (by omega) γ) := BratteliReach.refl _
      exact bratteliReach_congr (by omega) rfl (by simp) (by simp) (by simp) rfl rfl rfl h0
  | p + 1, hd, γ, hp => by
      have ih := bratteliReach_iterStepCPlus p (by omega) γ (Nat.le_of_succ_le hp)
      have hk_p : 1 ≤ (iterStepCPlus p γ (Nat.le_of_succ_le hp)).k := by
        rw [iterStepCPlus_k]; omega
      have hstep := bratteliReach_stepCPlus (iterStepCPlus p γ (Nat.le_of_succ_le hp)) hk_p
      have hstep' : BratteliReach m
          (toNodeAtDepth m n (d + (p + 1)) hd (iterStepCPlus (p + 1) γ hp))
          (toNodeAtDepth m n (d + p) (by omega)
            (iterStepCPlus p γ (Nat.le_of_succ_le hp))) :=
        bratteliReach_congr (by omega) rfl
          (by simp; omega) (by simp [Function.iterate_succ_apply']) (by simp)
          rfl rfl rfl hstep
      exact bratteliReach_trans hstep' ih

/-- **Lemma 9.1 (`L2241–2254`)**: for any depth-`0` green node `g` in the RBD, the required number
of `C⁺` steps `(1 - excess N g).toNat` is at most `g.k`. -/
theorem le_k_of_inRBD_zero {m n N : ℕ} {g : BrauerTriple m n}
    (hg : InRBD m n N 0 (g.cast rfl (Nat.sub_zero n).symm)) :
    (1 - excess N g).toNat ≤ g.k := by
  have hadm := isAdmissible_of_inRBD_zero hg
  have hex_g : excess N g ≤ 0 := by
    simpa using (isAdmissible_iff_excess_le_zero N _).mp hadm
  obtain ⟨L', hL', r, hr, hreach⟩ := exists_red_above_of_inRBD_zero hg
  have hk_sub := excess_sub_le_k_sub_of_bratteliReach N hreach
  have hex_r : 1 ≤ excess N r := (isExcluded_iff_zero_lt_excess N r).mp hr
  rw [excess_toNodeAtDepth, toNodeAtDepth_k] at hk_sub
  simp only [excess_cast, BrauerTriple.cast_k] at hk_sub
  omega

/-- Canonical minimal-depth red ancestor obtained by applying `C⁺` moves `(1 - excess N g).toNat`
times to a depth-`0` green node `g`. -/
def firstRedAncestor (N : ℕ) {m n : ℕ} (g : BrauerTriple m n)
    (hk : (1 - excess N g).toNat ≤ g.k) :
    BrauerTriple m (n - (1 - excess N g).toNat) :=
  (iterStepCPlus (1 - excess N g).toNat (g.cast rfl (Nat.sub_zero n).symm)
    (by simpa using hk)).cast rfl (by rw [Nat.zero_add])

/-- Definitional expansion of `firstRedAncestor`. -/
theorem firstRedAncestor_def (N : ℕ) {m n : ℕ} (g : BrauerTriple m n)
    (hk : (1 - excess N g).toNat ≤ g.k) :
    firstRedAncestor N g hk =
      (iterStepCPlus (1 - excess N g).toNat (g.cast rfl (Nat.sub_zero n).symm)
        (by simpa using hk)).cast rfl (by rw [Nat.zero_add]) := by
  rfl

theorem excess_firstRedAncestor {m n N : ℕ} {g : BrauerTriple m n} (hadm : IsAdmissible N g)
    (hk : (1 - excess N g).toNat ≤ g.k) :
    excess N (firstRedAncestor N g hk) = 1 := by
  have hex : excess N g ≤ 0 := (isAdmissible_iff_excess_le_zero N g).mp hadm
  rw [firstRedAncestor_def, excess_cast, excess_iterStepCPlus, excess_cast]
  omega

theorem one_le_depth_firstRedAncestor {m n N : ℕ} {g : BrauerTriple m n}
    (hadm : IsAdmissible N g) : 1 ≤ (1 - excess N g).toNat := by
  have hex : excess N g ≤ 0 := (isAdmissible_iff_excess_le_zero N g).mp hadm
  omega

theorem depth_firstRedAncestor_le_n {m n N : ℕ} {g : BrauerTriple m n}
    (hk : (1 - excess N g).toNat ≤ g.k) : (1 - excess N g).toNat ≤ n :=
  hk.trans (g.hk.trans (min_le_right m n))

theorem bratteliReach_firstRedAncestor {m n N : ℕ} {g : BrauerTriple m n}
    (hk : (1 - excess N g).toNat ≤ g.k) :
    BratteliReach m
      (toNodeAtDepth m n (1 - excess N g).toNat (depth_firstRedAncestor_le_n hk)
        (firstRedAncestor N g hk))
      (toNodeAtEnd m n g) := by
  have hdn := depth_firstRedAncestor_le_n hk
  have h0 := bratteliReach_iterStepCPlus (m := m) (n := n) (d := 0)
    (1 - excess N g).toNat (by simpa using hdn)
    (g.cast rfl (Nat.sub_zero n).symm) (by simpa using hk)
  exact bratteliReach_congr (by omega) (by omega)
    (by simp [firstRedAncestor_def]) (by simp [firstRedAncestor_def])
    (by simp [firstRedAncestor_def]) (by simp) (by simp) (by simp) h0

/-- **Lemma 9.1 (`L2241–2254`)**: `firstRedAncestor N g` belongs to `RBD` at depth
`1 ≤ d_* ≤ l - 1` when `N = m + n - l`. -/
theorem inRBD_firstRedAncestor {m n l : ℕ} {g : BrauerTriple m n}
    (hg : InRBD m n (m + n - l) 0 (g.cast rfl (Nat.sub_zero n).symm)) :
    let d := (1 - excess (m + n - l) g).toNat
    let hk := le_k_of_inRBD_zero hg
    1 ≤ d ∧ d ≤ l - 1 ∧
      InRBD m n (m + n - l) d (firstRedAncestor (m + n - l) g hk) := by
  intro d hk
  have hadm0 := isAdmissible_of_inRBD_zero hg
  have hadm : IsAdmissible (m + n - l) g := by simpa using hadm0
  have hd1 : 1 ≤ d := one_le_depth_firstRedAncestor hadm
  have hdn : d ≤ n := depth_firstRedAncestor_le_n hk
  have hex1 : excess (m + n - l) (firstRedAncestor (m + n - l) g hk) = 1 :=
    excess_firstRedAncestor hadm hk
  have hexcl : IsExcluded (m + n - l) (firstRedAncestor (m + n - l) g hk) := by
    rw [isExcluded_iff_zero_lt_excess, hex1]; omega
  have hlt : d < l := depth_lt_of_isExcluded hdn hexcl
  refine ⟨hd1, by omega, (inRBD_def _ _ _ _ _).mpr ⟨hdn, ?_⟩⟩
  rw [inRBDAtLevel_def]
  exact ⟨by omega, ⟨toNodeAtEnd m n g, by simpa using hadm, bratteliReach_firstRedAncestor hk⟩,
    Or.inl (by simpa using hexcl)⟩

private theorem eq_of_bratteliReach_excess_sub_eq {m L₁ L₂ N : ℕ} (hm : m ≤ L₁)
    {a : NodeAt m L₁} {b : NodeAt m L₂} (h : BratteliReach m a b)
    (hex : excess N a - excess N b = (L₂ : ℤ) - L₁) :
    a.k + (L₂ - L₁) = b.k ∧ a.neg = b.neg ∧ a.pos = addFirstColBox^[L₂ - L₁] b.pos := by
  induction h with
  | refl => simp
  | @tail L₂ a' b c hbc hedge ih =>
    have hL12 : L₁ ≤ L₂ := bratteliReach_le hbc
    have h1 := excess_sub_le_steps_of_bratteliReach N hbc
    have h2 := excess_diff_of_bratteliEdge N hedge
    have hbc_ex : excess N a' - excess N b = (L₂ : ℤ) - L₁ := by omega
    have hedge_ex : excess N c - excess N b = -1 := by omega
    have hA := (excess_sub_eq_neg_one_iff_isStepDown_A (hm.trans hL12) hedge).mp hedge_ex
    obtain ⟨hk_eq, hneg_eq, hpos_eq⟩ := isStepDown_A_iff_addFirstColBox.mp hA
    obtain ⟨ih_k, ih_neg, ih_pos⟩ := ih hbc_ex
    refine ⟨by omega, ih_neg.trans hneg_eq, ?_⟩
    rw [ih_pos, hpos_eq, show L₂ + 1 - L₁ = (L₂ - L₁) + 1 by omega, Function.iterate_succ_apply]

/-- **Lemma 9.2 (`L2258–2277`, minimality)**: any red ancestor `r` at depth `d'` reaching `g`
satisfies `(1 - excess N g).toNat ≤ d'`. -/
theorem minimal_depth_le_of_red_reach {m n N d' : ℕ} (hd' : d' ≤ n)
    {r : BrauerTriple m (n - d')} {g : BrauerTriple m n} (hr : IsExcluded N r)
    (hreach : BratteliReach m (toNodeAtDepth m n d' hd' r) (toNodeAtEnd m n g)) :
    (1 - excess N g).toNat ≤ d' := by
  have hsub := excess_sub_le_steps_of_bratteliReach N hreach
  have hex_r : 1 ≤ excess N r := (isExcluded_iff_zero_lt_excess N r).mp hr
  rw [excess_toNodeAtDepth, excess_toNodeAtEnd] at hsub
  omega

/-- **Lemma 9.2 (`L2258–2277`, uniqueness)**: any red ancestor `r` at the minimal depth
`d' = (1 - excess N g).toNat` reaching `g` equals `firstRedAncestor N g`. -/
theorem eq_firstRedAncestor_of_minimal_depth {m n N d' : ℕ} (hd' : d' ≤ n)
    {r : BrauerTriple m (n - d')} {g : BrauerTriple m n} (hg : IsAdmissible N g)
    (hr : IsExcluded N r)
    (hreach : BratteliReach m (toNodeAtDepth m n d' hd' r) (toNodeAtEnd m n g))
    (hd_eq : d' = (1 - excess N g).toNat) :
    r.cast rfl (by rw [hd_eq]) =
      firstRedAncestor N g (by
        have := excess_sub_le_k_sub_of_bratteliReach N hreach
        have hex_r : 1 ≤ excess N r := (isExcluded_iff_zero_lt_excess N r).mp hr
        rw [excess_toNodeAtDepth, excess_toNodeAtEnd, toNodeAtDepth_k, toNodeAtEnd_k] at this
        omega) := by
  have hex_g : excess N g ≤ 0 := (isAdmissible_iff_excess_le_zero N g).mp hg
  have hex_r : 1 ≤ excess N r := (isExcluded_iff_zero_lt_excess N r).mp hr
  have hsub := excess_sub_le_steps_of_bratteliReach N hreach
  rw [excess_toNodeAtDepth, excess_toNodeAtEnd] at hsub
  have heq_ex : excess N (toNodeAtDepth m n d' hd' r) - excess N (toNodeAtEnd m n g) =
      ((m + n : ℕ) : ℤ) - ((m + n - d' : ℕ) : ℤ) := by
    rw [excess_toNodeAtDepth, excess_toNodeAtEnd]
    omega
  have hmL : m ≤ m + n - d' := by omega
  obtain ⟨hk_r, hneg_r, hpos_r⟩ := eq_of_bratteliReach_excess_sub_eq (N := N) hmL hreach heq_ex
  have hdiff : m + n - (m + n - d') = d' := by omega
  simp only [hdiff, toNodeAtDepth_k, toNodeAtDepth_neg, toNodeAtDepth_pos, toNodeAtEnd_k,
    toNodeAtEnd_neg, toNodeAtEnd_pos] at hk_r hneg_r hpos_r
  ext1
  · simp only [BrauerTriple.cast_k, firstRedAncestor_def, iterStepCPlus_k, BrauerTriple.cast_k]
    omega
  · simp only [BrauerTriple.cast_pos, firstRedAncestor_def, iterStepCPlus_pos,
      BrauerTriple.cast_pos]
    rw [hpos_r, hd_eq]
  · simp only [BrauerTriple.cast_neg, firstRedAncestor_def, iterStepCPlus_neg,
      BrauerTriple.cast_neg]
    exact hneg_r

private theorem addFirstColBox_injective : Function.Injective addFirstColBox := by
  intro μ ν h
  have := congrArg delFirstColBox h
  simpa [delFirstColBox_addFirstColBox] using this

/-- **Lemma 9.2 (`L2258–2277`, injectivity)**: distinct depth-`0` green nodes map to distinct
minimal-depth `Δ = 1` red ancestors. -/
theorem firstRedAncestor_injective {m n N : ℕ} {g₁ g₂ : BrauerTriple m n}
    (hk₁ : (1 - excess N g₁).toNat ≤ g₁.k) (hk₂ : (1 - excess N g₂).toNat ≤ g₂.k)
    (hd_eq : (1 - excess N g₁).toNat = (1 - excess N g₂).toNat)
    (hr_eq : (firstRedAncestor N g₁ hk₁).cast rfl (by rw [hd_eq]) =
      firstRedAncestor N g₂ hk₂) :
    g₁ = g₂ := by
  have hk_eq : (firstRedAncestor N g₁ hk₁).k = (firstRedAncestor N g₂ hk₂).k := by
    simpa using congrArg BrauerTriple.k hr_eq
  have hpos_eq : (firstRedAncestor N g₁ hk₁).pos = (firstRedAncestor N g₂ hk₂).pos := by
    simpa using congrArg BrauerTriple.pos hr_eq
  have hneg_eq : (firstRedAncestor N g₁ hk₁).neg = (firstRedAncestor N g₂ hk₂).neg := by
    simpa using congrArg BrauerTriple.neg hr_eq
  simp only [firstRedAncestor_def, iterStepCPlus_k, iterStepCPlus_pos, iterStepCPlus_neg,
    BrauerTriple.cast_k, BrauerTriple.cast_pos, BrauerTriple.cast_neg] at hk_eq hpos_eq hneg_eq
  rw [hd_eq] at hpos_eq
  ext1
  · omega
  · exact addFirstColBox_injective.iterate _ hpos_eq
  · exact hneg_eq

end FirstRedAncestor

/-! ### 4. Lemma 9.3: Surjectivity in the `(m, n)`-Stable Regime -/

section Surjectivity

/-- Key inequality `\eqref{c1andbeyond}` (`L2334`) in the stable regime `2 * l - 3 ≤ m`. -/
theorem colLen_pos_ge_c1andbeyond {m n l d : ℕ} (hl : 2 ≤ l) (hm : 2 * l - 3 ≤ m) (hd : d ≤ n)
    (Y : BrauerTriple m (n - d)) :
    ((delFirstCol Y.pos).card : ℤ) + 2 * d + 2 * Y.k + 2 * excess (m + n - l) Y - 3 ≤
      Y.pos.colLen 0 := by
  by_cases hmn : l ≤ m + n
  · have hsimp := simpEq hmn hd Y
    have hneg_le : Y.neg.colLen 0 ≤ n - d := by
      have h1 := card_delFirstCol_add_colLen Y.neg
      have h2 := Y.card_neg
      omega
    have hex : excess (m + n - l) Y = (Y.pos.colLen 0 : ℤ) + Y.neg.colLen 0 - (m + n - l) := by
      rw [excess_def, ht_def]; omega
    omega
  · have hlmnd : l = 2 ∧ m = 1 ∧ n = 0 ∧ d = 0 := by omega
    rcases hlmnd with ⟨rfl, rfl, rfl, rfl⟩
    have hk0 : Y.k = 0 := by have := Y.hk; omega
    have hneg0 : Y.neg.colLen 0 = 0 := by
      have h1 := card_delFirstCol_add_colLen Y.neg
      have h2 := Y.card_neg
      omega
    have hpos_card : Y.pos.card = 1 := by have := Y.card_pos; omega
    have hpos0 : 0 < Y.pos.colLen 0 := by
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by change 0 < Y.pos.card; omega)
      exact YoungDiagram.mem_iff_lt_colLen.mp (Y.pos.up_left_mem c.1.zero_le c.2.zero_le hc)
    have h1 := card_delFirstCol_add_colLen Y.pos
    rw [excess_def, ht_def]
    omega

/-- Specialization of `\eqref{c1andbeyond}` to `1 ≤ d` and `Δ = 1` (`L2342`). -/
theorem colLen_pos_ge_of_excess_one {m n l d : ℕ} (hl : 2 ≤ l) (hm : 2 * l - 3 ≤ m)
    (hd1 : 1 ≤ d) (hdn : d ≤ n) {Y : BrauerTriple m (n - d)}
    (hex : excess (m + n - l) Y = 1) :
    (delFirstCol Y.pos).card + 2 * Y.k + 1 ≤ Y.pos.colLen 0 := by
  have h := colLen_pos_ge_c1andbeyond hl hm hdn Y
  rw [hex] at h
  omega

/-- **Lemma 9.3 (`L2282–2372`, surjectivity)**: in the stable regime `2 * l - 3 ≤ m`, every
red node `Y_*` in the RBD at depth `1 ≤ d ≤ l - 1` with `excess (m + n - l) Y_* = 1` is the
`firstRedAncestor` of a depth-`0` green node `g` in the RBD. -/
theorem exists_green_of_red_delta_one {m n l d : ℕ} (hl : 2 ≤ l) (hm : 2 * l - 3 ≤ m)
    (hd1 : 1 ≤ d) (_hdl : d ≤ l - 1) {Y : BrauerTriple m (n - d)}
    (hY : InRBD m n (m + n - l) d Y) (hex : excess (m + n - l) Y = 1) :
    ∃ g : BrauerTriple m n,
      ∃ hg : InRBD m n (m + n - l) 0 (g.cast rfl (Nat.sub_zero n).symm),
      ∃ hd_eq : (1 - excess (m + n - l) g).toNat = d,
      (firstRedAncestor (m + n - l) g (le_k_of_inRBD_zero hg)).cast rfl (by rw [hd_eq]) = Y := by
  have hdn : d ≤ n := by
    rw [inRBD_def] at hY
    exact hY.1
  have hmn : l ≤ m + n := by omega
  have hcb := colLen_pos_ge_c1andbeyond hl hm hdn Y
  rw [hex] at hcb
  have hcol1 : Y.pos.colLen 1 ≤ (delFirstCol Y.pos).card := colLen_one_le_card_delFirstCol Y.pos
  have hcol_step : Y.pos.colLen 1 + d ≤ Y.pos.colLen 0 := by omega
  obtain ⟨g0, hreach, hk_g, hc0_g, _, _, hneg_g⟩ :=
    reach_iter_stepAMinus d d le_rfl hdn Y hcol_step
  let g : BrauerTriple m n := g0.cast rfl (by rw [Nat.sub_self, Nat.sub_zero])
  have hg_reach : BratteliReach m (toNodeAtDepth m n d hdn Y) (toNodeAtEnd m n g) :=
    bratteliReach_congr rfl rfl rfl rfl rfl (by simp [g]) (by simp [g]) (by simp [g])
      (bratteliReach_depth_zero (Nat.sub_self d) hreach)
  have hex_g : excess (m + n - l) g = 1 - (d : ℤ) := by
    have hhtY : ht Y = Y.pos.colLen 0 + Y.neg.colLen 0 := ht_def Y
    have hhtg : ht g = g.pos.colLen 0 + g.neg.colLen 0 := ht_def g
    have hneg_eq : g.neg.colLen 0 = Y.neg.colLen 0 := by simp [g, hneg_g]
    have hc0_eq : g.pos.colLen 0 = Y.pos.colLen 0 - d := by simpa [g] using hc0_g
    rw [excess_def] at hex ⊢
    omega
  have hadm_g : IsAdmissible (m + n - l) g := by
    rw [isAdmissible_iff_excess_le_zero, hex_g]
    omega
  have hexcl_Y : IsExcluded (m + n - l) Y := by
    rw [isExcluded_iff_zero_lt_excess, hex]
    omega
  have hg_inRBD : InRBD m n (m + n - l) 0 (g.cast rfl (Nat.sub_zero n).symm) := by
    refine (inRBD_def _ _ _ _ _).mpr ⟨Nat.zero_le n, ?_⟩
    rw [inRBDAtLevel_def]
    refine ⟨by omega, ⟨toNodeAtEnd m n g, by simpa using hadm_g, ?_⟩,
      Or.inr ⟨m + n - d, by omega, toNodeAtDepth m n d hdn Y, by simpa using hexcl_Y, ?_⟩⟩
    · simpa [toNodeAtDepth_zero] using BratteliReach.refl (toNodeAtEnd m n g)
    · simpa [toNodeAtDepth_zero] using hg_reach
  have hd_eq : (1 - excess (m + n - l) g).toNat = d := by
    rw [hex_g]; omega
  refine ⟨g, hg_inRBD, hd_eq, ?_⟩
  have heq := (eq_firstRedAncestor_of_minimal_depth hdn hadm_g hexcl_Y hg_reach hd_eq.symm).symm
  have hcast := congrArg
    (fun x : BrauerTriple m (n - (1 - excess (m + n - l) g).toNat) ↦
      x.cast rfl (by rw [hd_eq])) heq
  simpa using hcast

end Surjectivity

/-! ### 5. Main Bijection, `\eqref{GreensUniv}`, Case-1 Disproof, and Sharp Depth Generalization -/

section MainTheorems

private theorem sigma_red_ext {m n l N : ℕ} {d₁ d₂ : Finset.Icc 1 (l - 1)}
    (hd : d₁.1 = d₂.1)
    {r₁ : { r : BrauerTriple m (n - d₁.1) // InRBD m n N d₁.1 r ∧ excess N r = 1 }}
    {r₂ : { r : BrauerTriple m (n - d₂.1) // InRBD m n N d₂.1 r ∧ excess N r = 1 }}
    (hr : r₁.1.cast rfl (by rw [hd]) = r₂.1) :
    (⟨d₁, r₁⟩ : Σ d : Finset.Icc 1 (l - 1),
        { r : BrauerTriple m (n - d.1) // InRBD m n N d.1 r ∧ excess N r = 1 }) =
      ⟨d₂, r₂⟩ := by
  have hd_sub : d₁ = d₂ := Subtype.ext hd
  subst hd_sub
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
  simpa using hr

/-- Explicit bijection (`L2159`, `L2376`) between depth-`0` green nodes in the RBD of `B_N(m, n)`
and `Δ = 1` red nodes at depths `1 ≤ d ≤ l - 1` in the stable regime `2 * l - 3 ≤ min m n`. -/
noncomputable def greenAtZeroEquivRedDeltaOne {m n l : ℕ} (hl : 2 ≤ l)
    (hm : 2 * l - 3 ≤ m) (_hn : 2 * l - 3 ≤ n) :
    { g : BrauerTriple m n // InRBD m n (m + n - l) 0 (g.cast rfl (Nat.sub_zero n).symm) } ≃
      Σ d : Finset.Icc 1 (l - 1),
        { r : BrauerTriple m (n - d.1) //
          InRBD m n (m + n - l) d.1 r ∧ excess (m + n - l) r = 1 } where
  toFun g :=
    have hadm : IsAdmissible (m + n - l) g.1 := by simpa using isAdmissible_of_inRBD_zero g.2
    have hin := inRBD_firstRedAncestor g.2
    ⟨⟨(1 - excess (m + n - l) g.1).toNat, Finset.mem_Icc.mpr ⟨hin.1, hin.2.1⟩⟩,
      ⟨firstRedAncestor (m + n - l) g.1 (le_k_of_inRBD_zero g.2),
        hin.2.2, excess_firstRedAncestor hadm (le_k_of_inRBD_zero g.2)⟩⟩
  invFun y :=
    have hm_mem := Finset.mem_Icc.mp y.1.2
    have hex := exists_green_of_red_delta_one hl hm hm_mem.1 hm_mem.2 y.2.2.1 y.2.2.2
    ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
  left_inv g := by
    dsimp only
    have hadm : IsAdmissible (m + n - l) g.1 := by simpa using isAdmissible_of_inRBD_zero g.2
    have hin := inRBD_firstRedAncestor g.2
    let hex := exists_green_of_red_delta_one hl hm hin.1 hin.2.1 hin.2.2
      (excess_firstRedAncestor hadm (le_k_of_inRBD_zero g.2))
    let g' := Classical.choose hex
    obtain ⟨hg', hd_eq', hr_eq'⟩ := Classical.choose_spec hex
    exact Subtype.ext (firstRedAncestor_injective (le_k_of_inRBD_zero hg')
      (le_k_of_inRBD_zero g.2) hd_eq' hr_eq')
  right_inv y := by
    dsimp only
    rcases y with ⟨⟨d, hd⟩, ⟨Y, hY, hexY⟩⟩
    have hm_mem := Finset.mem_Icc.mp hd
    let hex := exists_green_of_red_delta_one hl hm hm_mem.1 hm_mem.2 hY hexY
    let g := Classical.choose hex
    obtain ⟨hg, hd_eq, hr_eq⟩ := Classical.choose_spec hex
    exact sigma_red_ext hd_eq hr_eq

/-- Depth-`0` green-node count equals `redNodeCountAbove l 0 1` (`L2147`). -/
theorem greenNodeCount_zero_eq_redNodeCountAbove {m n l : ℕ} (hl : 2 ≤ l)
    (hm : 2 * l - 3 ≤ m) (hn : 2 * l - 3 ≤ n) :
    greenNodeCount m n (m + n - l) 0 = redNodeCountAbove l 0 1 := by
  classical
  let e₀ : { γ : BrauerTriple m (n - 0) //
        InRBD m n (m + n - l) 0 γ ∧ IsAdmissible (m + n - l) γ } ≃
      { g : BrauerTriple m n // InRBD m n (m + n - l) 0 (g.cast rfl (Nat.sub_zero n).symm) } :=
    { toFun := fun ⟨γ, hγ, _⟩ ↦ ⟨γ.cast rfl (Nat.sub_zero n), by simpa using hγ⟩
      invFun := fun ⟨g, hg⟩ ↦
        ⟨g.cast rfl (Nat.sub_zero n).symm, hg, isAdmissible_of_inRBD_zero hg⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by ext1 <;> simp)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by ext1 <;> simp) }
  rw [greenNodeCount_def, Fintype.card_congr e₀,
    Fintype.card_congr (greenAtZeroEquivRedDeltaOne hl hm hn), Fintype.card_sigma,
    redNodeCountAbove_def, zero_add]
  rw [Finset.sum_coe_sort (Finset.Icc 1 (l - 1)) (fun d : ℕ ↦
    Fintype.card { r : BrauerTriple m (n - d) //
      InRBD m n (m + n - l) d r ∧ excess (m + n - l) r = 1 })]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_mem := Finset.mem_Icc.mp hd
  have h1 : 1 ≤ min (l - d) d := le_min (by omega) hd_mem.1
  exact card_redNodes_inRBD_eq_redNodeCountAtDelta hl le_rfl h1 hm hn

/-- **Theorem `\eqref{GreensUniv}` (`L2152`, `deepRedCount` form)**: in the stable regime,
`greenNodeCount m n (m + n - l) 0 = deepRedCount (l - 1)`. -/
theorem greenNodeCount_zero_eq_deepRedCount {m n l : ℕ} (hl : 2 ≤ l)
    (hm : 2 * l - 3 ≤ m) (hn : 2 * l - 3 ≤ n) :
    greenNodeCount m n (m + n - l) 0 = deepRedCount (l - 1) := by
  rw [greenNodeCount_zero_eq_redNodeCountAbove hl hm hn, redNodeCountAbove_zero_one]

/-- **Theorem `\eqref{GreensUniv}` (`L2152`, series form)**: over any commutative binomial ring `R`,
`greenNodeCount m n (m + n - l) 0` equals the `[X^(l - 1)]` coefficient of `univOscSeries R`. -/
theorem greenNodeCount_zero_eq_coeff_univOscSeries (R : Type*) [CommRing R] [BinomialRing R]
    {m n l : ℕ} (hl : 2 ≤ l) (hm : 2 * l - 3 ≤ m) (hn : 2 * l - 3 ≤ n) :
    (greenNodeCount m n (m + n - l) 0 : R) = PowerSeries.coeff (l - 1) (univOscSeries R) := by
  rw [greenNodeCount_zero_eq_deepRedCount hl hm hn, coeff_univOscSeries]

/-- **Theorem `\eqref{GreensUniv}` (`L2152`, `ℤ`-coefficient `.toNat` form)**:
`greenNodeCount m n (m + n - l) 0 = (PowerSeries.coeff (l - 1) (univOscSeries ℤ)).toNat`. -/
theorem greenNodeCount_zero_eq_toNat_coeff_univOscSeries {m n l : ℕ} (hl : 2 ≤ l)
    (hm : 2 * l - 3 ≤ m) (hn : 2 * l - 3 ≤ n) :
    greenNodeCount m n (m + n - l) 0 = (PowerSeries.coeff (l - 1) (univOscSeries ℤ)).toNat := by
  rw [greenNodeCount_zero_eq_deepRedCount hl hm hn, coeff_univOscSeries, Int.toNat_natCast]

/-- In the stable regime `2 * l - 3 ≤ min m n`, the number of modified irreps `|Mod(m, n, N)|`
equals `deepRedCount (l - 1)` (`L979`, `L2138–2152`). -/
theorem card_isMod_eq_deepRedCount {m n l : ℕ} (hl : 2 ≤ l)
    (hm : 2 * l - 3 ≤ m) (hn : 2 * l - 3 ≤ n) :
    Fintype.card { γ : BrauerTriple m n // IsMod m n (m + n - l) γ } = deepRedCount (l - 1) := by
  rw [card_isMod_eq_greenNodeCount_zero, greenNodeCount_zero_eq_deepRedCount hl hm hn]

/-- **Case-1 disproof for literal `\eqref{GreensUniv1}` (`L2157`)**: the printed middle term
`\mathcal{R}(l, 0^+, Δ = 1)` does not equal `\mathcal{Z}_{univ}(l - d - 1)` for `l = 3, d = 1`
(`3 ≠ 1`). -/
theorem greensUniv1_paper_false :
    redNodeCountAbove 3 0 1 ≠ deepRedCount (3 - 1 - 1) := by
  rw [redNodeCountAbove_zero_one]
  have h : deepRedCount 2 = 3 ∧ deepRedCount 1 = 1 := by
    have ht := deepRedCount_table_1_12
    refine ⟨?_, ?_⟩
    · have h1 := congrArg (fun xs ↦ xs.getD 1 0) ht; simpa using h1
    · have h0 := congrArg (fun xs ↦ xs.getD 0 0) ht; simpa using h0
  rw [show (3 - 1 : ℕ) = 2 by rfl, show (2 - 1 : ℕ) = 1 by rfl]
  omega

private theorem inRBD_depth_green_iff_zero {m n l d : ℕ} (hl : 2 ≤ l)
    (hm : 2 * l - 3 ≤ m) (hn : 2 * l - 3 ≤ n) (hd : d ≤ l - 2)
    (γ : BrauerTriple m (n - d)) :
    InRBD m n (m + n - l) d γ ∧ IsAdmissible (m + n - l) γ ↔
      InRBD m (n - d) (m + (n - d) - (l - d)) 0 (γ.cast rfl (Nat.sub_zero (n - d)).symm) ∧
        IsAdmissible (m + (n - d) - (l - d)) γ := by
  have hdn : d ≤ n := by omega
  have hN : m + (n - d) - (l - d) = m + n - l := by omega
  rw [hN]
  constructor
  · rintro ⟨hγ, hadm⟩
    refine ⟨(inRBD_def _ _ _ _ _).mpr ⟨Nat.zero_le (n - d), ?_⟩, hadm⟩
    rw [inRBD_def] at hγ
    rcases hγ with ⟨_, hrbd⟩
    rw [inRBDAtLevel_def] at hrbd ⊢
    rcases hrbd with ⟨_, _, hx | ⟨L', hL', r, hr, hreach⟩⟩
    · exact absurd (by simpa using hx : IsExcluded (m + n - l) γ)
        ((not_isExcluded_iff_isAdmissible _ _).mpr hadm)
    · refine ⟨by omega, ⟨toNodeAtEnd m (n - d) γ, by simpa using hadm, ?_⟩,
        Or.inr ⟨L', by omega, r, hr, ?_⟩⟩
      · simpa [toNodeAtDepth_zero] using BratteliReach.refl (toNodeAtEnd m (n - d) γ)
      · exact bratteliReach_congr rfl (by omega) rfl rfl rfl (by simp) (by simp) (by simp) hreach
  · rintro ⟨hγ0, hadm⟩
    refine ⟨(inRBD_def _ _ _ _ _).mpr ⟨hdn, ?_⟩, hadm⟩
    have hanc : ∃ L' < m + n - d, ∃ r : NodeAt m L',
        IsExcluded (m + n - l) r ∧ BratteliReach m r (toNodeAtDepth m n d hdn γ) := by
      rw [inRBD_def] at hγ0
      rcases hγ0 with ⟨_, hrbd0⟩
      rw [inRBDAtLevel_def] at hrbd0
      rcases hrbd0 with ⟨_, _, hx | ⟨L', hL', r, hr, hreach⟩⟩
      · exact absurd (by simpa using hx : IsExcluded (m + n - l) γ)
          ((not_isExcluded_iff_isAdmissible _ _).mpr hadm)
      · refine ⟨L', by omega, r, hr, ?_⟩
        exact bratteliReach_congr rfl (by omega) rfl rfl rfl (by simp) (by simp) (by simp) hreach
    rcases hanc with ⟨L', hL', r, hr, hreach_r⟩
    rw [inRBDAtLevel_def]
    refine ⟨by omega, ?_, Or.inr ⟨L', hL', r, hr, hreach_r⟩⟩
    rcases Nat.eq_or_lt_of_le (Nat.zero_le d) with hd0 | hd1
    · subst hd0
      refine ⟨toNodeAtEnd m n (γ.cast rfl (Nat.sub_zero n)), by simpa using hadm, ?_⟩
      simpa [toNodeAtDepth_zero] using
        BratteliReach.refl (toNodeAtEnd m n (γ.cast rfl (Nat.sub_zero n)))
    · have hl' : 2 ≤ l - d := by omega
      have hm' : 2 * (l - d) - 3 ≤ m := by omega
      have hn' : 2 * (l - d) - 3 ≤ n - d := by omega
      have hγ0' : InRBD m (n - d) (m + (n - d) - (l - d)) 0
          (γ.cast rfl (Nat.sub_zero (n - d)).symm) := by
        simpa [hN] using hγ0
      have hk_bnd := inRBD_pos_bound hl' hm' hn' hγ0'
      have hneg_card : 1 ≤ γ.neg.card := by
        rw [γ.card_neg]
        simp only [BrauerTriple.cast_k] at hk_bnd
        omega
      have hneg_pos : 0 < γ.neg.colLen 0 := by
        obtain ⟨c, hc⟩ := Finset.card_pos.mp (by change 0 < γ.neg.card; omega)
        exact YoungDiagram.mem_iff_lt_colLen.mp (γ.neg.up_left_mem c.1.zero_le c.2.zero_le hc)
      obtain ⟨g0, hg_reach, _, hg_pos, hg_neg⟩ :=
        reach_iter_stepB2Minus d d le_rfl hdn γ
      let g := toNodeAtEnd m n (g0.cast rfl (by rw [Nat.sub_self, Nat.sub_zero]))
      have hadm_g : IsAdmissible (m + n - l) g := by
        rw [isAdmissible_def, ht_def] at hadm ⊢
        have hg_pos' : g.pos = γ.pos := by simpa [g] using hg_pos
        have hg_neg' : g.neg.colLen 0 = γ.neg.colLen 0 := by
          simpa [g, hneg_pos] using hg_neg
        rw [hg_pos', hg_neg']
        exact hadm
      exact ⟨g, hadm_g, bratteliReach_depth_zero (Nat.sub_self d) hg_reach⟩

/-- **Sharp repair for `\eqref{GreensUniv1}` (`L2157`, `L2378–2382`)**: for `2 ≤ l`,
`2 * l - 3 ≤ min m n`, and `d ≤ l - 1`,
`greenNodeCount m n (m + n - l) d = redNodeCountAbove l d 1 = deepRedCount (l - 1 - d)`. -/
theorem greenNodeCount_depth {m n l d : ℕ} (hl : 2 ≤ l)
    (hm : 2 * l - 3 ≤ m) (hn : 2 * l - 3 ≤ n) (hd : d ≤ l - 1) :
    greenNodeCount m n (m + n - l) d = redNodeCountAbove l d 1 ∧
      greenNodeCount m n (m + n - l) d = deepRedCount (l - 1 - d) := by
  have hdn : d ≤ n := by omega
  rcases Nat.eq_or_lt_of_le hd with rfl | hd_lt
  · have hzero : greenNodeCount m n (m + n - l) (l - 1) = 0 := by
      rw [greenNodeCount_def, Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨γ, hγ, hadm⟩ ↦ ?_⟩
      rw [inRBD_def] at hγ
      rcases hγ with ⟨_, hrbd⟩
      rw [inRBDAtLevel_def] at hrbd
      rcases hrbd with ⟨_, _, hx | ⟨L', hL', r, hr, _⟩⟩
      · exact (not_isExcluded_iff_isAdmissible _ _).mpr hadm (by simpa using hx)
      · have hht := ht_nodeAt_le m L' r
        rw [isExcluded_def] at hr
        omega
    have hR : redNodeCountAbove l (l - 1) 1 = 0 := by
      rw [redNodeCountAbove_def, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    have hD : deepRedCount (l - 1 - (l - 1)) = 0 := by simp
    exact ⟨by rw [hzero, hR], by rw [hzero, hD]⟩
  · have hd2 : d ≤ l - 2 := by omega
    have h_eq : greenNodeCount m n (m + n - l) d =
        greenNodeCount m (n - d) (m + (n - d) - (l - d)) 0 := by
      classical
      rw [greenNodeCount_def, greenNodeCount_def]
      refine Fintype.card_congr
        { toFun := fun ⟨γ, hγ⟩ ↦
            ⟨γ.cast rfl (Nat.sub_zero (n - d)).symm, by
              have h := (inRBD_depth_green_iff_zero hl hm hn hd2 γ).mp hγ
              simpa using h⟩
          invFun := fun ⟨γ, hγ⟩ ↦
            ⟨γ.cast rfl (Nat.sub_zero (n - d)),
              (inRBD_depth_green_iff_zero hl hm hn hd2 _).mpr (by simpa using hγ)⟩
          left_inv := fun ⟨γ, _⟩ ↦ Subtype.ext (by ext1 <;> simp)
          right_inv := fun ⟨γ, _⟩ ↦ Subtype.ext (by ext1 <;> simp) }
    rw [h_eq, greenNodeCount_zero_eq_deepRedCount (by omega) (by omega) (by omega),
      redNodeCountAbove_one, show l - d - 1 = l - 1 - d by omega]
    exact ⟨rfl, rfl⟩

/-- Series form of the sharp depth-`d` theorem `\eqref{GreensUniv1}`. -/
theorem greenNodeCount_depth_eq_coeff_univOscSeries (R : Type*) [CommRing R] [BinomialRing R]
    {m n l d : ℕ} (hl : 2 ≤ l) (hm : 2 * l - 3 ≤ m) (hn : 2 * l - 3 ≤ n) (hd : d ≤ l - 1) :
    (greenNodeCount m n (m + n - l) d : R) =
      PowerSeries.coeff (l - 1 - d) (univOscSeries R) := by
  rw [(greenNodeCount_depth hl hm hn hd).2, coeff_univOscSeries]

/-- `ℤ`-coefficient `.toNat` form of the sharp depth-`d` theorem `\eqref{GreensUniv1}`. -/
theorem greenNodeCount_depth_eq_toNat_coeff_univOscSeries {m n l d : ℕ} (hl : 2 ≤ l)
    (hm : 2 * l - 3 ≤ m) (hn : 2 * l - 3 ≤ n) (hd : d ≤ l - 1) :
    greenNodeCount m n (m + n - l) d =
      (PowerSeries.coeff (l - 1 - d) (univOscSeries ℤ)).toNat := by
  rw [(greenNodeCount_depth hl hm hn hd).2, coeff_univOscSeries, Int.toNat_natCast]

end MainTheorems

end Papers.arxiv_2509_04234
