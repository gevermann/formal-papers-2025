module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan H. C. Shum, Angela Capel, "Efficient
   quantum Gibbs sampling of stabilizer codes using hybrid computation", arXiv:2511.10839,
   https://arxiv.org/abs/2511.10839. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10839.CommutingCXTools
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rotated Surface Code and Even-L Decoupling Circuit (Section 3)

This module formalizes:
1. The rotated surface code `rscHamiltonian L` on `RscQubit L := Fin (L + 1) × Fin (L + 1)`
   (`main.tex:129-149`), with pairwise commutativity of all stabilizers (`rsc_stabilizers_commute`).
2. The row-star commuting `CX` primitive `rscRowStarsCX`, its 3-layer Manhattan-distance-1
   compilation `rscRowStarsCircuit`, and its closed-form `X`/`Z` actions
   (`rscRowStarsCX_xAction_apply`, `rscRowStarsCX_zAction_apply`).
3. The even `L = 2 * m` quantum decoupling circuit `rscEvenDecoupleCircuit m` (`m` commuting `CX`
   layers compiled to `≤ 3 * m + 3` strict disjoint-qubit Manhattan-distance-1 layers).

## Main definitions

* `Papers.arxiv_2511_10839.RscQubit`, `rscDist`, `rscHamiltonian`: rotated surface code.
* `Papers.arxiv_2511_10839.rscRowStarsCX`, `rscRowStarsCircuit`, `rscEvenDecoupleCX`,
  `rscEvenDecoupleCircuit`: even-`L` decoupling layers and their Manhattan-distance-1 compilation.

## Main results

* `Papers.arxiv_2511_10839.rsc_stabilizers_commute`: all `X` and `Z` stabilizers commute.
* `Papers.arxiv_2511_10839.rscEvenDecoupleCircuit_props`: validity, depth `≤ 3 * m + 3`,
  Manhattan-distance-1 locality, and matrix equality with `rscEvenDecoupleCX m`.
* `Papers.arxiv_2511_10839.rscRowStarsCX_xAction_apply`, `rscRowStarsCX_zAction_apply`:
  closed-form single-row `X`/`Z` Pauli action.
-/

public section

namespace Papers.arxiv_2511_10839

open Matrix Finset Cslib.Quantum Cslib.BitString

section RotatedSurfaceCodeDef

/-- Qubit index set of the `L × L` rotated surface code: `(L + 1)²` vertices of `[0, L] × [0, L]`
(`main.tex:133`). -/
abbrev RscQubit (L : ℕ) := Fin (L + 1) × Fin (L + 1)

/-- Manhattan distance on the rotated surface code lattice `RscQubit L`. -/
def rscDist {L : ℕ} (a b : RscQubit L) : ℕ :=
  Int.natAbs ((a.1.1 : ℤ) - (b.1.1 : ℤ)) + Int.natAbs ((a.2.1 : ℤ) - (b.2.1 : ℤ))

theorem rscDist_eq {L : ℕ} (a b : RscQubit L) :
    rscDist a b =
      Int.natAbs ((a.1.1 : ℤ) - (b.1.1 : ℤ)) + Int.natAbs ((a.2.1 : ℤ) - (b.2.1 : ℤ)) := by
  rfl

/-- Indicator bitmask of the 4-qubit bulk plaquette with lower-left corner `(x, y)`. -/
def sqMask {L : ℕ} (x y : Fin L) : RscQubit L → Bool :=
  fun q ↦ decide ((q.1.1 = x.1 ∨ q.1.1 = x.1 + 1) ∧ (q.2.1 = y.1 ∨ q.2.1 = y.1 + 1))

theorem sqMask_apply {L : ℕ} (x y : Fin L) (q : RscQubit L) :
    sqMask x y q =
      decide ((q.1.1 = x.1 ∨ q.1.1 = x.1 + 1) ∧ (q.2.1 = y.1 ∨ q.2.1 = y.1 + 1)) := by
  rfl

/-- Indicator bitmask of the 2-qubit horizontal boundary edge `{(x, y), (x + 1, y)}`. -/
def hEdgeMask {L : ℕ} (x : Fin L) (y : Fin (L + 1)) : RscQubit L → Bool :=
  fun q ↦ decide ((q.1.1 = x.1 ∨ q.1.1 = x.1 + 1) ∧ q.2 = y)

theorem hEdgeMask_apply {L : ℕ} (x : Fin L) (y : Fin (L + 1)) (q : RscQubit L) :
    hEdgeMask x y q = decide ((q.1.1 = x.1 ∨ q.1.1 = x.1 + 1) ∧ q.2 = y) := by
  rfl

/-- Indicator bitmask of the 2-qubit vertical boundary edge `{(x, y), (x, y + 1)}`. -/
def vEdgeMask {L : ℕ} (x : Fin (L + 1)) (y : Fin L) : RscQubit L → Bool :=
  fun q ↦ decide (q.1 = x ∧ (q.2.1 = y.1 ∨ q.2.1 = y.1 + 1))

theorem vEdgeMask_apply {L : ℕ} (x : Fin (L + 1)) (y : Fin L) (q : RscQubit L) :
    vEdgeMask x y q = decide (q.1 = x ∧ (q.2.1 = y.1 ∨ q.2.1 = y.1 + 1)) := by
  rfl

/-- Bulk `X`-plaquette indices `(x, y)` with `x + y` even (`main.tex:142, 149`). -/
def rscBulkXIdx (L : ℕ) : Finset (Fin L × Fin L) :=
  Finset.univ.filter fun p ↦ (p.1.1 + p.2.1) % 2 = 0

/-- Bulk `Z`-plaquette indices `(x, y)` with `x + y` odd (`main.tex:142, 149`). -/
def rscBulkZIdx (L : ℕ) : Finset (Fin L × Fin L) :=
  Finset.univ.filter fun p ↦ (p.1.1 + p.2.1) % 2 = 1

/-- Left boundary (`x = 0`) `X`-edge indices (`y` odd, bordering bulk `Z`-squares `(0, y)`). -/
def rscLeftXIdx (L : ℕ) : Finset (Fin L) :=
  Finset.univ.filter fun y ↦ y.1 % 2 = 1

/-- Right boundary (`x = L`) `X`-edge indices (`(L - 1) + y` odd, bordering `(L - 1, y)`). -/
def rscRightXIdx (L : ℕ) : Finset (Fin L) :=
  Finset.univ.filter fun y ↦ (L - 1 + y.1) % 2 = 1

/-- Bottom boundary (`y = 0`) `Z`-edge indices (`x` even, bordering bulk `X`-squares `(x, 0)`). -/
def rscBotZIdx (L : ℕ) : Finset (Fin L) :=
  Finset.univ.filter fun x ↦ x.1 % 2 = 0

/-- Top boundary (`y = L`) `Z`-edge indices (`x + (L - 1)` even, bordering `(x, L - 1)`). -/
def rscTopZIdx (L : ℕ) : Finset (Fin L) :=
  Finset.univ.filter fun x ↦ (x.1 + (L - 1)) % 2 = 0

theorem mem_rscBulkXIdx {L : ℕ} {p : Fin L × Fin L} :
    p ∈ rscBulkXIdx L ↔ (p.1.1 + p.2.1) % 2 = 0 := by simp [rscBulkXIdx]

theorem mem_rscBulkZIdx {L : ℕ} {p : Fin L × Fin L} :
    p ∈ rscBulkZIdx L ↔ (p.1.1 + p.2.1) % 2 = 1 := by simp [rscBulkZIdx]

theorem mem_rscLeftXIdx {L : ℕ} {y : Fin L} :
    y ∈ rscLeftXIdx L ↔ y.1 % 2 = 1 := by simp [rscLeftXIdx]

theorem mem_rscRightXIdx {L : ℕ} {y : Fin L} :
    y ∈ rscRightXIdx L ↔ (L - 1 + y.1) % 2 = 1 := by simp [rscRightXIdx]

theorem mem_rscBotZIdx {L : ℕ} {x : Fin L} :
    x ∈ rscBotZIdx L ↔ x.1 % 2 = 0 := by simp [rscBotZIdx]

theorem mem_rscTopZIdx {L : ℕ} {x : Fin L} :
    x ∈ rscTopZIdx L ↔ (x.1 + (L - 1)) % 2 = 0 := by simp [rscTopZIdx]

/-- `X`-stabilizer part of the rotated surface code Hamiltonian. -/
noncomputable def rscXHam (L : ℕ) : Matrix (RscQubit L → Bool) (RscQubit L → Bool) ℂ :=
  -(∑ p ∈ rscBulkXIdx L, pauliXPow (sqMask p.1 p.2) +
    ∑ y ∈ rscLeftXIdx L, pauliXPow (vEdgeMask 0 y) +
    ∑ y ∈ rscRightXIdx L, pauliXPow (vEdgeMask (Fin.last L) y))

/-- `Z`-stabilizer part of the rotated surface code Hamiltonian. -/
noncomputable def rscZHam (L : ℕ) : Matrix (RscQubit L → Bool) (RscQubit L → Bool) ℂ :=
  -(∑ p ∈ rscBulkZIdx L, pauliZPow (sqMask p.1 p.2) +
    ∑ x ∈ rscBotZIdx L, pauliZPow (hEdgeMask x 0) +
    ∑ x ∈ rscTopZIdx L, pauliZPow (hEdgeMask x (Fin.last L)))

/-- Full rotated surface code Hamiltonian `H_RSC(L) = H_X(L) + H_Z(L)` (`main.tex:137-142`). -/
noncomputable def rscHamiltonian (L : ℕ) : Matrix (RscQubit L → Bool) (RscQubit L → Bool) ℂ :=
  rscXHam L + rscZHam L

theorem rscXHam_eq (L : ℕ) :
    rscXHam L =
      -(∑ p ∈ rscBulkXIdx L, pauliXPow (sqMask p.1 p.2) +
        ∑ y ∈ rscLeftXIdx L, pauliXPow (vEdgeMask 0 y) +
        ∑ y ∈ rscRightXIdx L, pauliXPow (vEdgeMask (Fin.last L) y)) := by rfl

theorem rscZHam_eq (L : ℕ) :
    rscZHam L =
      -(∑ p ∈ rscBulkZIdx L, pauliZPow (sqMask p.1 p.2) +
        ∑ x ∈ rscBotZIdx L, pauliZPow (hEdgeMask x 0) +
        ∑ x ∈ rscTopZIdx L, pauliZPow (hEdgeMask x (Fin.last L))) := by rfl

theorem rscHamiltonian_eq (L : ℕ) : rscHamiltonian L = rscXHam L + rscZHam L := by rfl

private theorem bool_mul_eq_true (a b : Bool) : (a * b = true) ↔ (a = true ∧ b = true) := by
  cases a <;> cases b <;> decide

private theorem bool_mul_eq_false (a b : Bool) : (a * b = false) ↔ (a = false ∨ b = false) := by
  cases a <;> cases b <;> decide

private theorem dotProduct_sq_sq {L : ℕ} {p₁ p₂ : Fin L × Fin L}
    (hodd : (p₁.1.1 + p₁.2.1) % 2 = 0) (heven : (p₂.1.1 + p₂.2.1) % 2 = 1) :
    sqMask p₁.1 p₁.2 ⬝ᵥ sqMask p₂.1 p₂.2 = false := by
  refine bool_sum_eq_false_of_even_card _ ?_
  let sx : Finset (Fin (L + 1)) := Finset.univ.filter fun a ↦
    (a.1 = p₁.1.1 ∨ a.1 = p₁.1.1 + 1) ∧ (a.1 = p₂.1.1 ∨ a.1 = p₂.1.1 + 1)
  let sy : Finset (Fin (L + 1)) := Finset.univ.filter fun b ↦
    (b.1 = p₁.2.1 ∨ b.1 = p₁.2.1 + 1) ∧ (b.1 = p₂.2.1 ∨ b.1 = p₂.2.1 + 1)
  have hfilt : (Finset.univ.filter fun q : RscQubit L ↦
      (sqMask p₁.1 p₁.2 q * sqMask p₂.1 p₂.2 q) = true) = sx ×ˢ sy := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, sx, sy, sqMask,
      bool_mul_eq_true, decide_eq_true_eq]
    tauto
  rw [hfilt, Finset.card_product]
  have hne : p₁ ≠ p₂ := fun h ↦ by subst h; omega
  by_cases hx : p₁.1 = p₂.1
  · have hcardx : sx.card = 2 := by
      have hpair : sx = {⟨p₁.1.1, by omega⟩, ⟨p₁.1.1 + 1, by omega⟩} := by
        ext a; simp only [sx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, hx]; tauto
      rw [hpair, Finset.card_pair (fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega)]
    rw [hcardx]; exact ⟨sy.card, by ring⟩
  · by_cases hy : p₁.2 = p₂.2
    · have hcardy : sy.card = 2 := by
        have hpair : sy = {⟨p₁.2.1, by omega⟩, ⟨p₁.2.1 + 1, by omega⟩} := by
          ext b; simp only [sy, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, hy]; tauto
        rw [hpair, Finset.card_pair (fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega)]
      rw [hcardy]; exact ⟨sx.card, by ring⟩
    · have hcase : sx = ∅ ∨ sy = ∅ := by
        by_contra hne_both; push Not at hne_both
        obtain ⟨a, ha⟩ := hne_both.1
        obtain ⟨b, hb⟩ := hne_both.2
        simp only [sx, sy, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have hxval : p₁.1.1 ≠ p₂.1.1 := fun h ↦ hx (Fin.ext h)
        have hyval : p₁.2.1 ≠ p₂.2.1 := fun h ↦ hy (Fin.ext h)
        omega
      rcases hcase with h0 | h0 <;> simp [h0]

/-- All `X`- and `Z`-stabilizers of the rotated surface code pairwise commute for every `L : ℕ`.
-/
theorem rsc_stabilizers_commute (L : ℕ) :
    (∀ p₁ ∈ rscBulkXIdx L, ∀ p₂ ∈ rscBulkZIdx L,
      Commute (pauliXPow (sqMask p₁.1 p₁.2)) (pauliZPow (sqMask p₂.1 p₂.2))) ∧
    (∀ p₁ ∈ rscBulkXIdx L, ∀ x ∈ rscBotZIdx L,
      Commute (pauliXPow (sqMask p₁.1 p₁.2)) (pauliZPow (hEdgeMask x 0))) ∧
    (∀ p₁ ∈ rscBulkXIdx L, ∀ x ∈ rscTopZIdx L,
      Commute (pauliXPow (sqMask p₁.1 p₁.2)) (pauliZPow (hEdgeMask x (Fin.last L)))) ∧
    (∀ y ∈ rscLeftXIdx L, ∀ p₂ ∈ rscBulkZIdx L,
      Commute (pauliXPow (vEdgeMask 0 y)) (pauliZPow (sqMask p₂.1 p₂.2))) ∧
    (∀ y ∈ rscRightXIdx L, ∀ p₂ ∈ rscBulkZIdx L,
      Commute (pauliXPow (vEdgeMask (Fin.last L) y)) (pauliZPow (sqMask p₂.1 p₂.2))) ∧
    (∀ y ∈ rscLeftXIdx L, ∀ x ∈ rscBotZIdx L,
      Commute (pauliXPow (vEdgeMask 0 y)) (pauliZPow (hEdgeMask x 0))) ∧
    (∀ y ∈ rscLeftXIdx L, ∀ x ∈ rscTopZIdx L,
      Commute (pauliXPow (vEdgeMask 0 y)) (pauliZPow (hEdgeMask x (Fin.last L)))) ∧
    (∀ y ∈ rscRightXIdx L, ∀ x ∈ rscBotZIdx L,
      Commute (pauliXPow (vEdgeMask (Fin.last L) y)) (pauliZPow (hEdgeMask x 0))) ∧
    (∀ y ∈ rscRightXIdx L, ∀ x ∈ rscTopZIdx L,
      Commute (pauliXPow (vEdgeMask (Fin.last L) y)) (pauliZPow (hEdgeMask x (Fin.last L)))) := by
  have hcomm : ∀ a b : RscQubit L → Bool, a ⬝ᵥ b = false →
      Commute (pauliXPow a) (pauliZPow b) := fun a b h ↦ by
    rw [Commute, SemiconjBy, pauliZPow_mul_pauliXPow, h, signVal_false, Complex.ofReal_one,
      one_smul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p₁ hp₁ p₂ hp₂
    exact hcomm _ _ (dotProduct_sq_sq (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2)
  · intro p₁ hp₁ x hx
    refine hcomm _ _ (bool_sum_eq_false_of_even_card _ ?_)
    have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hx).2
    by_cases hmatch : p₁.2.1 = 0 ∧ p₁.1 = x
    · have hpair : (Finset.univ.filter fun q : RscQubit L ↦
          sqMask p₁.1 p₁.2 q * hEdgeMask x 0 q = true) =
          {(⟨x.1, by omega⟩, 0), (⟨x.1 + 1, by omega⟩, 0)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff, sqMask, hEdgeMask, bool_mul_eq_true,
          decide_eq_true_eq]
        rcases hmatch with ⟨hy0, hx0⟩; subst hx0
        constructor
        · rintro ⟨⟨ha, _⟩, ⟨_, hb⟩⟩; exact ha.imp (fun h ↦ ⟨h, hb⟩) (fun h ↦ ⟨h, hb⟩)
        · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp_all
      rw [hpair, Finset.card_pair (fun h ↦ by
        have := congr_arg (fun q : RscQubit L ↦ q.1.1) h; dsimp at this; omega)]
      exact ⟨1, rfl⟩
    · have hempty : (Finset.univ.filter fun q : RscQubit L ↦
          sqMask p₁.1 p₁.2 q * hEdgeMask x 0 q = true) = ∅ := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          sqMask, hEdgeMask, bool_mul_eq_true, decide_eq_true_eq]
        rintro ⟨⟨ha1, hb1⟩, ⟨ha2, hb2⟩⟩
        have hb0 : b.1 = 0 := congr_arg Fin.val hb2
        have hp2 : p₁.2.1 = 0 := by omega
        have hp1 : p₁.1.1 = x.1 := by omega
        exact hmatch ⟨hp2, Fin.ext hp1⟩
      rw [hempty]; exact ⟨0, rfl⟩
  · intro p₁ hp₁ x hx
    refine hcomm _ _ (bool_sum_eq_false_of_even_card _ ?_)
    have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hx).2
    by_cases hmatch : p₁.2.1 + 1 = L ∧ p₁.1 = x
    · have hpair : (Finset.univ.filter fun q : RscQubit L ↦
          sqMask p₁.1 p₁.2 q * hEdgeMask x (Fin.last L) q = true) =
          {(⟨x.1, by omega⟩, Fin.last L), (⟨x.1 + 1, by omega⟩, Fin.last L)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff, sqMask, hEdgeMask, bool_mul_eq_true,
          decide_eq_true_eq]
        rcases hmatch with ⟨hyL, hx0⟩; subst hx0
        constructor
        · rintro ⟨⟨ha, _⟩, ⟨_, hb⟩⟩; exact ha.imp (fun h ↦ ⟨h, hb⟩) (fun h ↦ ⟨h, hb⟩)
        · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp_all
      rw [hpair, Finset.card_pair (fun h ↦ by
        have := congr_arg (fun q : RscQubit L ↦ q.1.1) h; dsimp at this; omega)]
      exact ⟨1, rfl⟩
    · have hempty : (Finset.univ.filter fun q : RscQubit L ↦
          sqMask p₁.1 p₁.2 q * hEdgeMask x (Fin.last L) q = true) = ∅ := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          sqMask, hEdgeMask, bool_mul_eq_true, decide_eq_true_eq]
        rintro ⟨⟨ha1, hb1⟩, ⟨ha2, hb2⟩⟩
        have hbL : b.1 = L := congr_arg Fin.val hb2
        have hp2 : p₁.2.1 + 1 = L := by have := p₁.2.2; omega
        have hp1 : p₁.1.1 = x.1 := by have := p₁.2.2; omega
        exact hmatch ⟨hp2, Fin.ext hp1⟩
      rw [hempty]; exact ⟨0, rfl⟩
  · intro y hy p₂ hp₂
    refine hcomm _ _ (bool_sum_eq_false_of_even_card _ ?_)
    have h1 := (Finset.mem_filter.mp hy).2; have h2 := (Finset.mem_filter.mp hp₂).2
    by_cases hmatch : p₂.1.1 = 0 ∧ p₂.2 = y
    · have hpair : (Finset.univ.filter fun q : RscQubit L ↦
          vEdgeMask 0 y q * sqMask p₂.1 p₂.2 q = true) =
          {(0, ⟨y.1, by omega⟩), (0, ⟨y.1 + 1, by omega⟩)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff, sqMask, vEdgeMask, bool_mul_eq_true,
          decide_eq_true_eq]
        rcases hmatch with ⟨hx0, hy0⟩; subst hy0
        constructor
        · rintro ⟨⟨ha, hb⟩, _⟩; exact hb.imp (fun h ↦ ⟨ha, h⟩) (fun h ↦ ⟨ha, h⟩)
        · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp_all
      rw [hpair, Finset.card_pair (fun h ↦ by
        have := congr_arg (fun q : RscQubit L ↦ q.2.1) h; dsimp at this; omega)]
      exact ⟨1, rfl⟩
    · have hempty : (Finset.univ.filter fun q : RscQubit L ↦
          vEdgeMask 0 y q * sqMask p₂.1 p₂.2 q = true) = ∅ := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          sqMask, vEdgeMask, bool_mul_eq_true, decide_eq_true_eq]
        rintro ⟨⟨ha1, hb1⟩, ⟨ha2, hb2⟩⟩
        have ha0 : a.1 = 0 := congr_arg Fin.val ha1
        have hp1 : p₂.1.1 = 0 := by omega
        have hp2 : p₂.2.1 = y.1 := by omega
        exact hmatch ⟨hp1, Fin.ext hp2⟩
      rw [hempty]; exact ⟨0, rfl⟩
  · intro y hy p₂ hp₂
    refine hcomm _ _ (bool_sum_eq_false_of_even_card _ ?_)
    have h1 := (Finset.mem_filter.mp hy).2; have h2 := (Finset.mem_filter.mp hp₂).2
    by_cases hmatch : p₂.1.1 + 1 = L ∧ p₂.2 = y
    · have hpair : (Finset.univ.filter fun q : RscQubit L ↦
          vEdgeMask (Fin.last L) y q * sqMask p₂.1 p₂.2 q = true) =
          {(Fin.last L, ⟨y.1, by omega⟩), (Fin.last L, ⟨y.1 + 1, by omega⟩)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff, sqMask, vEdgeMask, bool_mul_eq_true,
          decide_eq_true_eq]
        rcases hmatch with ⟨hxL, hy0⟩; subst hy0
        constructor
        · rintro ⟨⟨ha, hb⟩, _⟩; exact hb.imp (fun h ↦ ⟨ha, h⟩) (fun h ↦ ⟨ha, h⟩)
        · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp_all
      rw [hpair, Finset.card_pair (fun h ↦ by
        have := congr_arg (fun q : RscQubit L ↦ q.2.1) h; dsimp at this; omega)]
      exact ⟨1, rfl⟩
    · have hempty : (Finset.univ.filter fun q : RscQubit L ↦
          vEdgeMask (Fin.last L) y q * sqMask p₂.1 p₂.2 q = true) = ∅ := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          sqMask, vEdgeMask, bool_mul_eq_true, decide_eq_true_eq]
        rintro ⟨⟨ha1, hb1⟩, ⟨ha2, hb2⟩⟩
        have haL : a.1 = L := congr_arg Fin.val ha1
        have hp1 : p₂.1.1 + 1 = L := by have := p₂.1.2; omega
        have hp2 : p₂.2.1 = y.1 := by have := p₂.1.2; omega
        exact hmatch ⟨hp1, Fin.ext hp2⟩
      rw [hempty]; exact ⟨0, rfl⟩
  · intro y hy x hx
    refine hcomm _ _ (Finset.sum_eq_zero fun ⟨a, b⟩ _ ↦ ?_)
    have h1 := (Finset.mem_filter.mp hy).2
    rw [show (0 : Bool) = false from rfl, bool_mul_eq_false]
    by_contra h; push Not at h
    simp only [vEdgeMask, hEdgeMask, Bool.not_eq_false, decide_eq_true_eq] at h
    have hb0 : b.1 = 0 := congr_arg Fin.val h.2.2; omega
  · intro y hy x hx
    refine hcomm _ _ (Finset.sum_eq_zero fun ⟨a, b⟩ _ ↦ ?_)
    have h1 := (Finset.mem_filter.mp hy).2; have h2 := (Finset.mem_filter.mp hx).2
    rw [show (0 : Bool) = false from rfl, bool_mul_eq_false]
    by_contra h; push Not at h
    simp only [vEdgeMask, hEdgeMask, Bool.not_eq_false, decide_eq_true_eq] at h
    have ha0 : a.1 = 0 := congr_arg Fin.val h.1.1
    have hbL : b.1 = L := congr_arg Fin.val h.2.2
    have hyL := y.2; omega
  · intro y hy x hx
    refine hcomm _ _ (Finset.sum_eq_zero fun ⟨a, b⟩ _ ↦ ?_)
    have h1 := (Finset.mem_filter.mp hy).2; have h2 := (Finset.mem_filter.mp hx).2
    rw [show (0 : Bool) = false from rfl, bool_mul_eq_false]
    by_contra h; push Not at h
    simp only [vEdgeMask, hEdgeMask, Bool.not_eq_false, decide_eq_true_eq] at h
    have haL : a.1 = L := congr_arg Fin.val h.1.1
    have hb0 : b.1 = 0 := congr_arg Fin.val h.2.2
    have hxL := x.2; omega
  · intro y hy x hx
    refine hcomm _ _ (Finset.sum_eq_zero fun ⟨a, b⟩ _ ↦ ?_)
    have h1 := (Finset.mem_filter.mp hy).2; have h2 := (Finset.mem_filter.mp hx).2
    rw [show (0 : Bool) = false from rfl, bool_mul_eq_false]
    by_contra h; push Not at h
    simp only [vEdgeMask, hEdgeMask, Bool.not_eq_false, decide_eq_true_eq] at h
    have haL : a.1 = L := congr_arg Fin.val h.1.1
    have hbL : b.1 = L := congr_arg Fin.val h.2.2
    have hxL := x.2; have hyL := y.2; omega

end RotatedSurfaceCodeDef

section EvenRotatedSurfaceCode

/-- Decoupled `X`-site set for even `L = 2 * m`: `{(2r, y) : 0 ≤ r ≤ m, y ≠ m}`
(`main.tex:184`, cardinality `2 m (m + 1)`). -/
def rscEvenXSites (m : ℕ) : Finset (RscQubit (2 * m)) :=
  Finset.univ.filter fun q ↦ q.1.1 % 2 = 0 ∧ q.2.1 ≠ m

theorem mem_rscEvenXSites {m : ℕ} {q : RscQubit (2 * m)} :
    q ∈ rscEvenXSites m ↔ q.1.1 % 2 = 0 ∧ q.2.1 ≠ m := by simp [rscEvenXSites]

/-- Center logical qubit `(m, m)` of the even `2m × 2m` rotated surface code (`main.tex:228`). -/
def rscEvenCenter (m : ℕ) : RscQubit (2 * m) := (⟨m, by omega⟩, ⟨m, by omega⟩)

theorem rscEvenCenter_eq (m : ℕ) : rscEvenCenter m = (⟨m, by omega⟩, ⟨m, by omega⟩) := by rfl

/-- Generic row-star commuting `CXLayer` on `RscQubit (2 * m)` with controls on row `yc`
(even `x`) and targets on rows `yc` (odd `x`) and `yt`. -/
def rscRowStarsCX (m : ℕ) (yc yt : Fin (2 * m + 1)) (rightBdy : Bool) :
    CXLayer (RscQubit (2 * m)) :=
  if rightBdy then
    (List.ofFn fun r : Fin m ↦
      [((⟨2 * r.1, by omega⟩, yc), (⟨2 * r.1 + 1, by omega⟩, yc)),
       ((⟨2 * r.1, by omega⟩, yc), (⟨2 * r.1, by omega⟩, yt)),
       ((⟨2 * r.1, by omega⟩, yc), (⟨2 * r.1 + 1, by omega⟩, yt))]).flatten ++
    [((⟨2 * m, by omega⟩, yc), (⟨2 * m, by omega⟩, yt))]
  else
    [((⟨0, by omega⟩, yc), (⟨0, by omega⟩, yt))] ++
    (List.ofFn fun r : Fin m ↦
      [((⟨2 * r.1 + 2, by omega⟩, yc), (⟨2 * r.1 + 1, by omega⟩, yc)),
       ((⟨2 * r.1 + 2, by omega⟩, yc), (⟨2 * r.1 + 2, by omega⟩, yt)),
       ((⟨2 * r.1 + 2, by omega⟩, yc), (⟨2 * r.1 + 1, by omega⟩, yt))]).flatten

/-- 3-layer Manhattan-distance-1 compilation of `rscRowStarsCX`. -/
noncomputable def rscRowStarsCircuit (m : ℕ) (yc yt : Fin (2 * m + 1)) (hy : yc ≠ yt)
    (rightBdy : Bool) : LayeredCircuit (RscQubit (2 * m)) :=
  if rightBdy then
    zipAllLayers
      ([[cxGate (⟨2 * m, by omega⟩, yc) (⟨2 * m, by omega⟩, yt)
          (fun h ↦ hy (Prod.mk.inj h).2)]] ::
        List.ofFn fun r : Fin m ↦
          starOutCircuit
            (⟨2 * r.1, by omega⟩, yc) (⟨2 * r.1 + 1, by omega⟩, yc)
            (⟨2 * r.1, by omega⟩, yt) (⟨2 * r.1 + 1, by omega⟩, yt)
            (fun h ↦ by
              have := congr_arg (fun q : RscQubit (2 * m) ↦ q.1.1) h; dsimp at this; omega)
            (fun h ↦ hy (Prod.mk.inj h).2)
            (fun h ↦ hy (Prod.mk.inj h).2))
  else
    zipAllLayers
      ([[cxGate (⟨0, by omega⟩, yc) (⟨0, by omega⟩, yt)
          (fun h ↦ hy (Prod.mk.inj h).2)]] ::
        List.ofFn fun r : Fin m ↦
          starOutCircuit
            (⟨2 * r.1 + 2, by omega⟩, yc) (⟨2 * r.1 + 1, by omega⟩, yc)
            (⟨2 * r.1 + 2, by omega⟩, yt) (⟨2 * r.1 + 1, by omega⟩, yt)
            (fun h ↦ by
              have := congr_arg (fun q : RscQubit (2 * m) ↦ q.1.1) h; dsimp at this; omega)
            (fun h ↦ hy (Prod.mk.inj h).2)
            (fun h ↦ hy (Prod.mk.inj h).2))

theorem rscRowStarsCircuit_props (m : ℕ) (yc yt : Fin (2 * m + 1)) (hy : yc ≠ yt)
    (hdy : Int.natAbs ((yc.1 : ℤ) - (yt.1 : ℤ)) ≤ 1) (rightBdy : Bool) :
    IsValidLayeredCircuit (rscRowStarsCircuit m yc yt hy rightBdy) ∧
    (rscRowStarsCircuit m yc yt hy rightBdy).depth ≤ 3 ∧
    IsLocalLayeredCircuit rscDist 1 (rscRowStarsCircuit m yc yt hy rightBdy) ∧
    (∀ L ∈ rscRowStarsCircuit m yc yt hy rightBdy, ∀ g ∈ L, ∀ q ∈ g.support,
      q.2 = yc ∨ q.2 = yt) ∧
    (rscRowStarsCircuit m yc yt hy rightBdy).matrix =
      cxLayerMatrix (rscRowStarsCX m yc yt rightBdy) := by
  have hcomm_list : ∀ (A : LayeredCircuit (RscQubit (2 * m)))
      (Bs : List (LayeredCircuit (RscQubit (2 * m)))),
      (∀ B ∈ Bs, Commute A.matrix B.matrix) →
      Commute A.matrix (Bs.map LayeredCircuit.matrix).prod := by
    intro A Bs
    induction Bs with
    | nil => intro _; simp [Commute, SemiconjBy]
    | cons B rest ih =>
      intro hB
      simp only [List.map_cons, List.prod_cons]
      exact (hB B (List.mem_cons_self ..)).mul_right
        (ih fun B' hB' ↦ hB B' (List.mem_cons_of_mem _ hB'))
  unfold rscRowStarsCircuit rscRowStarsCX
  cases rightBdy
  · simp only [Bool.false_eq_true, ↓reduceIte]
    let bdy : LayeredCircuit (RscQubit (2 * m)) :=
      [[cxGate (⟨0, by omega⟩, yc) (⟨0, by omega⟩, yt) (fun h ↦ hy (Prod.mk.inj h).2)]]
    let stars : Fin m → LayeredCircuit (RscQubit (2 * m)) := fun r ↦
      starOutCircuit
        (⟨2 * r.1 + 2, by omega⟩, yc) (⟨2 * r.1 + 1, by omega⟩, yc)
        (⟨2 * r.1 + 2, by omega⟩, yt) (⟨2 * r.1 + 1, by omega⟩, yt)
        (fun h ↦ by
          have := congr_arg (fun q : RscQubit (2 * m) ↦ q.1.1) h; dsimp at this; omega)
        (fun h ↦ hy (Prod.mk.inj h).2) (fun h ↦ hy (Prod.mk.inj h).2)
    have hbdy_supp : ∀ L ∈ bdy, ∀ g ∈ L, ∀ q ∈ g.support, q.1.1 = 0 ∧ (q.2 = yc ∨ q.2 = yt) := by
      intro L hL g hg q hq
      rw [List.mem_singleton] at hL; subst hL; rw [List.mem_singleton] at hg; subst hg
      simp only [cxGate_eq, LocalGate.support_two, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> simp
    have hstar_supp : ∀ r : Fin m, ∀ L ∈ stars r, ∀ g ∈ L, ∀ q ∈ g.support,
        (q.1.1 = 2 * r.1 + 2 ∨ q.1.1 = 2 * r.1 + 1) ∧ (q.2 = yc ∨ q.2 = yt) := by
      intro r L hL g hg q hq
      rcases mem_starOutCircuit_support hL hg hq with rfl | rfl | rfl | rfl <;> simp
    have hdisj : (bdy :: List.ofFn stars).Pairwise fun C₁ C₂ ↦
        ∀ L₁ ∈ C₁, ∀ L₂ ∈ C₂, ∀ g₁ ∈ L₁, ∀ g₂ ∈ L₂, Disjoint g₁.support g₂.support := by
      rw [List.pairwise_cons]
      refine ⟨fun C hC L₁ hL₁ L₂ hL₂ g₁ hg₁ g₂ hg₂ ↦ ?_, ?_⟩
      · rw [List.mem_ofFn] at hC; obtain ⟨r, rfl⟩ := hC
        rw [Finset.disjoint_left]; intro q hq1 hq2
        have h1 := (hbdy_supp L₁ hL₁ g₁ hg₁ q hq1).1
        have h2 := (hstar_supp r L₂ hL₂ g₂ hg₂ q hq2).1; omega
      · rw [List.pairwise_ofFn]; intro r₁ r₂ hlt L₁ hL₁ L₂ hL₂ g₁ hg₁ g₂ hg₂
        rw [Finset.disjoint_left]; intro q hq1 hq2
        have h1 := (hstar_supp r₁ L₁ hL₁ g₁ hg₁ q hq1).1
        have h2 := (hstar_supp r₂ L₂ hL₂ g₂ hg₂ q hq2).1
        have : r₁.1 < r₂.1 := hlt; omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine isValidLayeredCircuit_zipAllLayers (bdy :: List.ofFn stars) (fun C hC ↦ ?_) hdisj
      rw [List.mem_cons] at hC; rcases hC with rfl | hmem
      · rw [isValidLayeredCircuit_iff]; intro L hL
        rw [List.mem_singleton] at hL; subst hL; simp [isDisjointLayer_iff]
      · rw [List.mem_ofFn] at hmem; obtain ⟨r, rfl⟩ := hmem
        exact isValidLayeredCircuit_starOutCircuit
          (fun h ↦ by
            have := congr_arg (fun q : RscQubit (2 * m) ↦ q.1.1) h; dsimp at this; omega)
          (fun h ↦ hy (Prod.mk.inj h).2) (fun h ↦ hy (Prod.mk.inj h).2)
          (fun h ↦ hy (Prod.mk.inj h).2) (fun h ↦ hy (Prod.mk.inj h).2)
          (fun h ↦ by
            have := congr_arg (fun q : RscQubit (2 * m) ↦ q.1.1) h; dsimp at this; omega)
    · refine depth_zipAllLayers_le _ 3 fun C hC ↦ ?_
      rw [List.mem_cons] at hC; rcases hC with rfl | hmem
      · simp
      · rw [List.mem_ofFn] at hmem; obtain ⟨r, rfl⟩ := hmem; simp
    · refine isLocalLayeredCircuit_zipAllLayers _ fun C hC ↦ ?_
      rw [List.mem_cons] at hC; rcases hC with rfl | hmem
      · rw [isLocalLayeredCircuit_iff]; intro L hL g hg _ _ _ _ hEq
        rw [List.mem_singleton] at hL; subst hL; rw [List.mem_singleton] at hg; subst hg
        rw [cxGate_eq] at hEq; cases hEq; rw [rscDist_eq]; simpa using hdy
      · rw [List.mem_ofFn] at hmem; obtain ⟨r, rfl⟩ := hmem
        exact isLocalLayeredCircuit_starOutCircuit _ _ _
          (by rw [rscDist_eq]; dsimp; omega)
          (by rw [rscDist_eq]; simpa using hdy)
          (by rw [rscDist_eq]; simpa using hdy)
    · intro L hL g hg q hq
      obtain ⟨C, hC, L', hL', g', hg', hq'⟩ := mem_zipAllLayers_support _ hL hg hq
      rw [List.mem_cons] at hC; rcases hC with rfl | hmem
      · exact (hbdy_supp L' hL' g' hg' q hq').2
      · rw [List.mem_ofFn] at hmem; obtain ⟨r, rfl⟩ := hmem
        exact (hstar_supp r L' hL' g' hg' q hq').2
    · rw [matrix_zipAllLayers_of_disjoint _ hdisj, List.reverse_cons, List.map_append,
        List.prod_append, List.map_singleton, List.prod_singleton, cxLayerMatrix_append]
      congr 1
      · have hstars_eq : ∀ n : ℕ, (hn : n ≤ m) →
            ((List.ofFn fun r : Fin n ↦ stars ⟨r.1, by omega⟩).reverse.map
                LayeredCircuit.matrix).prod =
              cxLayerMatrix ((List.ofFn fun r : Fin n ↦
                [((⟨2 * r.1 + 2, by omega⟩, yc), (⟨2 * r.1 + 1, by omega⟩, yc)),
                 ((⟨2 * r.1 + 2, by omega⟩, yc), (⟨2 * r.1 + 2, by omega⟩, yt)),
                 ((⟨2 * r.1 + 2, by omega⟩, yc), (⟨2 * r.1 + 1, by omega⟩, yt))]).flatten) := by
          intro n
          induction n with
          | zero => intro _; simp
          | succ n ihn =>
            intro hn
            rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
              List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
              List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton,
              cxLayerMatrix_append]
            have hcast1 : (List.ofFn fun i : Fin n ↦ stars ⟨(Fin.castSucc i).1, by omega⟩) =
                List.ofFn fun i : Fin n ↦ stars ⟨i.1, by omega⟩ := rfl
            rw [hcast1, ihn (by omega)]
            congr 1
            exact starOutCircuit_matrix
              (fun h ↦ by
                have := congr_arg (fun q : RscQubit (2 * m) ↦ q.1.1) h; dsimp at this; omega)
              (fun h ↦ hy (Prod.mk.inj h).2) (fun h ↦ hy (Prod.mk.inj h).2)
              (fun h ↦ hy (Prod.mk.inj h).2) (fun h ↦ hy (Prod.mk.inj h).2)
              (fun h ↦ by
                have := congr_arg (fun q : RscQubit (2 * m) ↦ q.1.1) h; dsimp at this; omega)
        exact hstars_eq m le_rfl
      · have hne0 : ((⟨0, by omega⟩, yc) : RscQubit (2 * m)) ≠ (⟨0, by omega⟩, yt) :=
          fun h ↦ hy (Prod.mk.inj h).2
        rw [cxLayerMatrix_cons, dite_eq_left hne0, cxLayerMatrix_nil, Matrix.one_mul]
        simp [bdy]
  · simp only [↓reduceIte]
    let bdy : LayeredCircuit (RscQubit (2 * m)) :=
      [[cxGate (⟨2 * m, by omega⟩, yc) (⟨2 * m, by omega⟩, yt) (fun h ↦ hy (Prod.mk.inj h).2)]]
    let stars : Fin m → LayeredCircuit (RscQubit (2 * m)) := fun r ↦
      starOutCircuit
        (⟨2 * r.1, by omega⟩, yc) (⟨2 * r.1 + 1, by omega⟩, yc)
        (⟨2 * r.1, by omega⟩, yt) (⟨2 * r.1 + 1, by omega⟩, yt)
        (fun h ↦ by
          have := congr_arg (fun q : RscQubit (2 * m) ↦ q.1.1) h; dsimp at this; omega)
        (fun h ↦ hy (Prod.mk.inj h).2) (fun h ↦ hy (Prod.mk.inj h).2)
    have hbdy_supp : ∀ L ∈ bdy, ∀ g ∈ L, ∀ q ∈ g.support,
        q.1.1 = 2 * m ∧ (q.2 = yc ∨ q.2 = yt) := by
      intro L hL g hg q hq
      rw [List.mem_singleton] at hL; subst hL; rw [List.mem_singleton] at hg; subst hg
      simp only [cxGate_eq, LocalGate.support_two, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> simp
    have hstar_supp : ∀ r : Fin m, ∀ L ∈ stars r, ∀ g ∈ L, ∀ q ∈ g.support,
        (q.1.1 = 2 * r.1 ∨ q.1.1 = 2 * r.1 + 1) ∧ (q.2 = yc ∨ q.2 = yt) := by
      intro r L hL g hg q hq
      rcases mem_starOutCircuit_support hL hg hq with rfl | rfl | rfl | rfl <;> simp
    have hdisj : (bdy :: List.ofFn stars).Pairwise fun C₁ C₂ ↦
        ∀ L₁ ∈ C₁, ∀ L₂ ∈ C₂, ∀ g₁ ∈ L₁, ∀ g₂ ∈ L₂, Disjoint g₁.support g₂.support := by
      rw [List.pairwise_cons]
      refine ⟨fun C hC L₁ hL₁ L₂ hL₂ g₁ hg₁ g₂ hg₂ ↦ ?_, ?_⟩
      · rw [List.mem_ofFn] at hC; obtain ⟨r, rfl⟩ := hC
        rw [Finset.disjoint_left]; intro q hq1 hq2
        have h1 := (hbdy_supp L₁ hL₁ g₁ hg₁ q hq1).1
        have h2 := (hstar_supp r L₂ hL₂ g₂ hg₂ q hq2).1; omega
      · rw [List.pairwise_ofFn]; intro r₁ r₂ hlt L₁ hL₁ L₂ hL₂ g₁ hg₁ g₂ hg₂
        rw [Finset.disjoint_left]; intro q hq1 hq2
        have h1 := (hstar_supp r₁ L₁ hL₁ g₁ hg₁ q hq1).1
        have h2 := (hstar_supp r₂ L₂ hL₂ g₂ hg₂ q hq2).1
        have : r₁.1 < r₂.1 := hlt; omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine isValidLayeredCircuit_zipAllLayers (bdy :: List.ofFn stars) (fun C hC ↦ ?_) hdisj
      rw [List.mem_cons] at hC; rcases hC with rfl | hmem
      · rw [isValidLayeredCircuit_iff]; intro L hL
        rw [List.mem_singleton] at hL; subst hL; simp [isDisjointLayer_iff]
      · rw [List.mem_ofFn] at hmem; obtain ⟨r, rfl⟩ := hmem
        exact isValidLayeredCircuit_starOutCircuit
          (fun h ↦ by
            have := congr_arg (fun q : RscQubit (2 * m) ↦ q.1.1) h; dsimp at this; omega)
          (fun h ↦ hy (Prod.mk.inj h).2) (fun h ↦ hy (Prod.mk.inj h).2)
          (fun h ↦ hy (Prod.mk.inj h).2) (fun h ↦ hy (Prod.mk.inj h).2)
          (fun h ↦ by
            have := congr_arg (fun q : RscQubit (2 * m) ↦ q.1.1) h; dsimp at this; omega)
    · refine depth_zipAllLayers_le _ 3 fun C hC ↦ ?_
      rw [List.mem_cons] at hC; rcases hC with rfl | hmem
      · simp
      · rw [List.mem_ofFn] at hmem; obtain ⟨r, rfl⟩ := hmem; simp
    · refine isLocalLayeredCircuit_zipAllLayers _ fun C hC ↦ ?_
      rw [List.mem_cons] at hC; rcases hC with rfl | hmem
      · rw [isLocalLayeredCircuit_iff]; intro L hL g hg _ _ _ _ hEq
        rw [List.mem_singleton] at hL; subst hL; rw [List.mem_singleton] at hg; subst hg
        rw [cxGate_eq] at hEq; cases hEq; rw [rscDist_eq]; simpa using hdy
      · rw [List.mem_ofFn] at hmem; obtain ⟨r, rfl⟩ := hmem
        exact isLocalLayeredCircuit_starOutCircuit _ _ _
          (by rw [rscDist_eq]; dsimp; omega)
          (by rw [rscDist_eq]; simpa using hdy)
          (by rw [rscDist_eq]; simpa using hdy)
    · intro L hL g hg q hq
      obtain ⟨C, hC, L', hL', g', hg', hq'⟩ := mem_zipAllLayers_support _ hL hg hq
      rw [List.mem_cons] at hC; rcases hC with rfl | hmem
      · exact (hbdy_supp L' hL' g' hg' q hq').2
      · rw [List.mem_ofFn] at hmem; obtain ⟨r, rfl⟩ := hmem
        exact (hstar_supp r L' hL' g' hg' q hq').2
    · rw [matrix_zipAllLayers_of_disjoint _ hdisj, List.reverse_cons, List.map_append,
        List.prod_append, List.map_singleton, List.prod_singleton, cxLayerMatrix_append]
      have hcomm_bdy :
          Commute bdy.matrix ((List.ofFn stars).reverse.map LayeredCircuit.matrix).prod :=
        hcomm_list bdy _ fun C hC ↦
          commute_layeredCircuit_of_disjoint
            ((List.pairwise_cons.mp hdisj).1 C (List.mem_reverse.mp hC))
      rw [← hcomm_bdy.eq]
      congr 1
      · have hneM : ((⟨2 * m, by omega⟩, yc) : RscQubit (2 * m)) ≠ (⟨2 * m, by omega⟩, yt) :=
          fun h ↦ hy (Prod.mk.inj h).2
        rw [cxLayerMatrix_cons, dite_eq_left hneM, cxLayerMatrix_nil, Matrix.one_mul]
        simp [bdy]
      · have hstars_eq : ∀ n : ℕ, (hn : n ≤ m) →
            ((List.ofFn fun r : Fin n ↦ stars ⟨r.1, by omega⟩).reverse.map
                LayeredCircuit.matrix).prod =
              cxLayerMatrix ((List.ofFn fun r : Fin n ↦
                [((⟨2 * r.1, by omega⟩, yc), (⟨2 * r.1 + 1, by omega⟩, yc)),
                 ((⟨2 * r.1, by omega⟩, yc), (⟨2 * r.1, by omega⟩, yt)),
                 ((⟨2 * r.1, by omega⟩, yc), (⟨2 * r.1 + 1, by omega⟩, yt))]).flatten) := by
          intro n
          induction n with
          | zero => intro _; simp
          | succ n ihn =>
            intro hn
            rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
              List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
              List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton,
              cxLayerMatrix_append]
            have hcast1 : (List.ofFn fun i : Fin n ↦ stars ⟨(Fin.castSucc i).1, by omega⟩) =
                List.ofFn fun i : Fin n ↦ stars ⟨i.1, by omega⟩ := rfl
            rw [hcast1, ihn (by omega)]
            congr 1
            exact starOutCircuit_matrix
              (fun h ↦ by
                have := congr_arg (fun q : RscQubit (2 * m) ↦ q.1.1) h; dsimp at this; omega)
              (fun h ↦ hy (Prod.mk.inj h).2) (fun h ↦ hy (Prod.mk.inj h).2)
              (fun h ↦ hy (Prod.mk.inj h).2) (fun h ↦ hy (Prod.mk.inj h).2)
              (fun h ↦ by
                have := congr_arg (fun q : RscQubit (2 * m) ↦ q.1.1) h; dsimp at this; omega)
        exact hstars_eq m le_rfl

/-- Combined step-`k` commuting `CXLayer` (`k < m`) of the even-`2m` decoupling circuit. -/
def rscEvenStepCX (m k : ℕ) (hk : k < m) : CXLayer (RscQubit (2 * m)) :=
  rscRowStarsCX m ⟨k, by omega⟩ ⟨k + 1, by omega⟩ (decide (k % 2 = 0)) ++
  rscRowStarsCX m ⟨2 * m - k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩ (decide (k % 2 ≠ 0))

theorem rscEvenStepCX_eq (m k : ℕ) (hk : k < m) :
    rscEvenStepCX m k hk =
      rscRowStarsCX m ⟨k, by omega⟩ ⟨k + 1, by omega⟩ (decide (k % 2 = 0)) ++
      rscRowStarsCX m ⟨2 * m - k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩ (decide (k % 2 ≠ 0)) := by
  rfl

/-- Full quantum decoupling `CXLayer` for even `L = 2 * m` (`m` commuting layers). -/
def rscEvenDecoupleCX (m : ℕ) : CXLayer (RscQubit (2 * m)) :=
  (List.ofFn fun k : Fin m ↦ rscEvenStepCX m k.1 k.2).flatten

theorem rscEvenDecoupleCX_eq (m : ℕ) :
    rscEvenDecoupleCX m = (List.ofFn fun k : Fin m ↦ rscEvenStepCX m k.1 k.2).flatten := by rfl

/-- Strict disjoint-qubit Manhattan-distance-1 compilation of step `k` (`depth ≤ 3` for `k < m - 1`,
`depth ≤ 6` for `k = m - 1`). -/
noncomputable def rscEvenStepCircuit (m k : ℕ) (hk : k < m) : LayeredCircuit (RscQubit (2 * m)) :=
  let cBot := rscRowStarsCircuit m ⟨k, by omega⟩ ⟨k + 1, by omega⟩
    (fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega) (decide (k % 2 = 0))
  let cTop := rscRowStarsCircuit m ⟨2 * m - k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩
    (fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega) (decide (k % 2 ≠ 0))
  if k + 1 < m then zipLayers cBot cTop else cBot ++ cTop

/-- Strict disjoint-qubit Manhattan-distance-1 quantum decoupling circuit for even `L = 2 * m`
(`depth ≤ 3 * m + 3`). -/
noncomputable def rscEvenDecoupleCircuit (m : ℕ) : LayeredCircuit (RscQubit (2 * m)) :=
  (List.ofFn fun k : Fin m ↦ rscEvenStepCircuit m k.1 k.2).flatten

/-- `rscEvenDecoupleCircuit m` is valid, Manhattan-distance-1 local, has depth `≤ 3 * m + 3`,
and implements the exact unitary `cxLayerMatrix (rscEvenDecoupleCX m)`. -/
theorem rscEvenDecoupleCircuit_props (m : ℕ) :
    IsValidLayeredCircuit (rscEvenDecoupleCircuit m) ∧
    (rscEvenDecoupleCircuit m).depth ≤ 3 * m + 3 ∧
    IsLocalLayeredCircuit rscDist 1 (rscEvenDecoupleCircuit m) ∧
    (rscEvenDecoupleCircuit m).matrix = cxLayerMatrix (rscEvenDecoupleCX m) := by
  have hstep : ∀ k : ℕ, (hk : k < m) →
      IsValidLayeredCircuit (rscEvenStepCircuit m k hk) ∧
      (rscEvenStepCircuit m k hk).depth ≤ (if k + 1 < m then 3 else 6) ∧
      IsLocalLayeredCircuit rscDist 1 (rscEvenStepCircuit m k hk) ∧
      (rscEvenStepCircuit m k hk).matrix = cxLayerMatrix (rscEvenStepCX m k hk) := by
    intro k hk
    let hyB : (⟨k, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨k + 1, by omega⟩ :=
      fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
    let hyT : (⟨2 * m - k, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨2 * m - 1 - k, by omega⟩ :=
      fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
    obtain ⟨hvB, hdB, hlB, hsB, hmB⟩ := rscRowStarsCircuit_props m ⟨k, by omega⟩ ⟨k + 1, by omega⟩
      hyB (by dsimp; omega) (decide (k % 2 = 0))
    obtain ⟨hvT, hdT, hlT, hsT, hmT⟩ := rscRowStarsCircuit_props m
      ⟨2 * m - k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩
      hyT (by dsimp; omega) (decide (k % 2 ≠ 0))
    unfold rscEvenStepCircuit rscEvenStepCX
    dsimp only
    split_ifs with hlt
    · have hdisj :
          ∀ L₁ ∈ rscRowStarsCircuit m ⟨k, by omega⟩ ⟨k + 1, by omega⟩ hyB (decide (k % 2 = 0)),
          ∀ L₂ ∈ rscRowStarsCircuit m ⟨2 * m - k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩ hyT
            (decide (k % 2 ≠ 0)),
          ∀ g₁ ∈ L₁, ∀ g₂ ∈ L₂, Disjoint g₁.support g₂.support := by
        intro L₁ hL₁ L₂ hL₂ g₁ hg₁ g₂ hg₂
        rw [Finset.disjoint_left]; intro q hq1 hq2
        have h1 := hsB L₁ hL₁ g₁ hg₁ q hq1
        have h2 := hsT L₂ hL₂ g₂ hg₂ q hq2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        · have hv1 := congr_arg Fin.val h1; have hv2 := congr_arg Fin.val h2
          dsimp at hv1 hv2; omega
      refine ⟨isValidLayeredCircuit_zipLayers hvB hvT hdisj, ?_,
        isLocalLayeredCircuit_zipLayers hlB hlT, ?_⟩
      · rw [depth_zipLayers]; exact max_le hdB hdT
      · rw [matrix_zipLayers_of_disjoint hdisj, hmB, hmT, cxLayerMatrix_append]
    · refine ⟨IsValidLayeredCircuit.append hvB hvT, ?_, IsLocalLayeredCircuit.append hlB hlT, ?_⟩
      · rw [LayeredCircuit.depth_append]; omega
      · rw [LayeredCircuit.matrix_append, hmB, hmT, cxLayerMatrix_append]
  have hgen : ∀ n : ℕ, (hn : n ≤ m) →
      IsValidLayeredCircuit ((List.ofFn fun k : Fin n ↦
        rscEvenStepCircuit m k.1 (by omega)).flatten) ∧
      LayeredCircuit.depth ((List.ofFn fun k : Fin n ↦
        rscEvenStepCircuit m k.1 (by omega)).flatten) ≤
        3 * n + (if n = m then 3 else 0) ∧
      IsLocalLayeredCircuit rscDist 1
        ((List.ofFn fun k : Fin n ↦ rscEvenStepCircuit m k.1 (by omega)).flatten) ∧
      LayeredCircuit.matrix ((List.ofFn fun k : Fin n ↦
        rscEvenStepCircuit m k.1 (by omega)).flatten) =
        cxLayerMatrix ((List.ofFn fun k : Fin n ↦ rscEvenStepCX m k.1 (by omega)).flatten) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨(by rw [isValidLayeredCircuit_iff]; intro _ h; cases h), (by simp),
        (by rw [isLocalLayeredCircuit_iff]; intro _ h; cases h), (by simp)⟩
    | succ n ihn =>
      intro hn
      obtain ⟨hv, hd, hl, hm⟩ := ihn (by omega)
      obtain ⟨hvs, hds, hls, hms⟩ := hstep n (by omega)
      rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton,
        List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton]
      have hcastC : (List.ofFn fun i : Fin n ↦
          rscEvenStepCircuit m (Fin.castSucc i).1 (by omega)) =
          List.ofFn fun i : Fin n ↦ rscEvenStepCircuit m i.1 (by omega) := rfl
      have hcastX : (List.ofFn fun i : Fin n ↦
          rscEvenStepCX m (Fin.castSucc i).1 (by omega)) =
          List.ofFn fun i : Fin n ↦ rscEvenStepCX m i.1 (by omega) := rfl
      rw [hcastC, hcastX]
      simp only [Fin.val_last]
      refine ⟨IsValidLayeredCircuit.append hv hvs, ?_, IsLocalLayeredCircuit.append hl hls, ?_⟩
      · rw [LayeredCircuit.depth_append]
        split_ifs at hd hds ⊢ <;> omega
      · rw [LayeredCircuit.matrix_append, hm, hms, cxLayerMatrix_append]
  obtain ⟨hv, hd, hl, hm⟩ := hgen m le_rfl
  exact ⟨hv, by simpa [rscEvenDecoupleCircuit] using hd, hl, hm⟩

/-- Controls of `rscRowStarsCX m yc yt rb` have even `x` and `y = yc`. -/
theorem rscRowStarsCX_mem_ctrl (m : ℕ) (yc yt : Fin (2 * m + 1)) (rb : Bool)
    {p : RscQubit (2 * m) × RscQubit (2 * m)} (hp : p ∈ rscRowStarsCX m yc yt rb) :
    p.1.1.1 % 2 = 0 ∧ p.1.2 = yc := by
  unfold rscRowStarsCX at hp
  cases rb
  · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_flatten, List.mem_ofFn,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | ⟨_, ⟨r, rfl⟩, hmem⟩
    · exact ⟨rfl, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl <;> exact ⟨by dsimp; omega, rfl⟩
  · simp only [↓reduceIte, List.mem_append, List.mem_flatten, List.mem_ofFn,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨_, ⟨r, rfl⟩, hmem⟩ | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl <;> exact ⟨by dsimp; omega, rfl⟩
    · exact ⟨by dsimp; omega, rfl⟩

/-- Targets of `rscRowStarsCX m yc yt rb` lie on row `yt` or have odd `x` on row `yc`. -/
theorem rscRowStarsCX_mem_tgt (m : ℕ) (yc yt : Fin (2 * m + 1)) (rb : Bool)
    {p : RscQubit (2 * m) × RscQubit (2 * m)} (hp : p ∈ rscRowStarsCX m yc yt rb) :
    p.2.2 = yt ∨ (p.2.1.1 % 2 = 1 ∧ p.2.2 = yc) := by
  unfold rscRowStarsCX at hp
  cases rb
  · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_flatten, List.mem_ofFn,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | ⟨_, ⟨r, rfl⟩, hmem⟩
    · exact Or.inl rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact Or.inr ⟨by dsimp; omega, rfl⟩
      · exact Or.inl rfl
      · exact Or.inl rfl
  · simp only [↓reduceIte, List.mem_append, List.mem_flatten, List.mem_ofFn,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨_, ⟨r, rfl⟩, hmem⟩ | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact Or.inr ⟨by dsimp; omega, rfl⟩
      · exact Or.inl rfl
      · exact Or.inl rfl
    · exact Or.inl rfl

/-- Every `rscRowStarsCX` layer is a valid commuting `CX` layer when `yc ≠ yt`. -/
theorem isCommutingCXLayer_rscRowStarsCX (m : ℕ) (yc yt : Fin (2 * m + 1)) (hy : yc ≠ yt)
    (rightBdy : Bool) : IsCommutingCXLayer (rscRowStarsCX m yc yt rightBdy) := by
  refine ⟨fun p hp heq ↦ ?_, fun p hp q hq heq ↦ ?_⟩
  · have hc := rscRowStarsCX_mem_ctrl m yc yt rightBdy hp
    have ht := rscRowStarsCX_mem_tgt m yc yt rightBdy hp
    rw [heq] at hc
    rcases ht with ht | ht
    · exact hy (hc.2.symm.trans ht)
    · omega
  · have hc := rscRowStarsCX_mem_ctrl m yc yt rightBdy hp
    have ht := rscRowStarsCX_mem_tgt m yc yt rightBdy hq
    rw [heq] at hc
    rcases ht with ht | ht
    · exact hy (hc.2.symm.trans ht)
    · omega

/-- Every step `rscEvenStepCX m k hk` is a valid commuting `CX` layer. -/
theorem isCommutingCXLayer_rscEvenStepCX (m k : ℕ) (hk : k < m) :
    IsCommutingCXLayer (rscEvenStepCX m k hk) := by
  have hctrl : ∀ p ∈ rscEvenStepCX m k hk,
      p.1.1.1 % 2 = 0 ∧ (p.1.2.1 = k ∨ p.1.2.1 = 2 * m - k) := by
    intro p hp; rw [rscEvenStepCX, List.mem_append] at hp
    rcases hp with h | h
    · have hc := rscRowStarsCX_mem_ctrl m _ _ _ h
      exact ⟨hc.1, Or.inl (congr_arg Fin.val hc.2)⟩
    · have hc := rscRowStarsCX_mem_ctrl m _ _ _ h
      exact ⟨hc.1, Or.inr (congr_arg Fin.val hc.2)⟩
  have htgt : ∀ p ∈ rscEvenStepCX m k hk,
      (p.2.2.1 = k + 1 ∨ p.2.2.1 = 2 * m - 1 - k) ∨
        (p.2.1.1 % 2 = 1 ∧ (p.2.2.1 = k ∨ p.2.2.1 = 2 * m - k)) := by
    intro p hp; rw [rscEvenStepCX, List.mem_append] at hp
    rcases hp with h | h
    · rcases rscRowStarsCX_mem_tgt m _ _ _ h with ht | ⟨ho, ht⟩
      · exact Or.inl (Or.inl (congr_arg Fin.val ht))
      · exact Or.inr ⟨ho, Or.inl (congr_arg Fin.val ht)⟩
    · rcases rscRowStarsCX_mem_tgt m _ _ _ h with ht | ⟨ho, ht⟩
      · exact Or.inl (Or.inr (congr_arg Fin.val ht))
      · exact Or.inr ⟨ho, Or.inr (congr_arg Fin.val ht)⟩
  refine ⟨fun p hp heq ↦ ?_, fun p hp q hq heq ↦ ?_⟩
  · have hc := hctrl p hp; have ht := htgt p hp; rw [heq] at hc; omega
  · have hc := hctrl p hp; have ht := htgt q hq; rw [heq] at hc; omega

/-- Exact `X`-action of `rscRowStarsCX` at every site `q`. -/
theorem rscRowStarsCX_xAction_apply (m : ℕ) (yc yt : Fin (2 * m + 1)) (hy : yc ≠ yt)
    (rb : Bool) (a : RscQubit (2 * m) → Bool) (q : RscQubit (2 * m)) :
    cxLayerXAction (rscRowStarsCX m yc yt rb) a q =
      if h1 : q.2 = yc ∧ q.1.1 % 2 = 1 then
        a q + a (if rb then ⟨q.1.1 - 1, by omega⟩ else ⟨q.1.1 + 1, by have := h1.2; omega⟩, yc)
      else if q.2 = yt then
        if rb then
          a q + a (⟨2 * (q.1.1 / 2), by omega⟩, yc)
        else
          a q + a (if q.1.1 = 0 then ⟨0, by omega⟩ else ⟨2 * ((q.1.1 + 1) / 2), by omega⟩, yc)
      else a q := by
  rw [cxLayerXAction_commuting_apply (isCommutingCXLayer_rscRowStarsCX m yc yt hy rb)]
  have hfold_filter : ∀ (l : CXLayer (RscQubit (2 * m))),
      (∀ p ∈ l, p.2 ≠ q) →
      (l.filter fun p ↦ decide (p.2 = q)).foldr (fun p acc ↦ a p.1 + acc) false = false := by
    intro l hl
    have hnil : l.filter (fun p ↦ decide (p.2 = q)) = [] :=
      List.filter_eq_nil_iff.mpr fun p hp ↦ by simp [hl p hp]
    rw [hnil]; rfl
  have hfold_append : ∀ (l₁ l₂ : CXLayer (RscQubit (2 * m))),
      ((l₁ ++ l₂).filter fun p ↦ decide (p.2 = q)).foldr (fun p acc ↦ a p.1 + acc) false =
        (l₁.filter fun p ↦ decide (p.2 = q)).foldr (fun p acc ↦ a p.1 + acc) false +
        (l₂.filter fun p ↦ decide (p.2 = q)).foldr (fun p acc ↦ a p.1 + acc) false := by
    intro l₁ l₂
    rw [List.filter_append, List.foldr_append]
    generalize l₁.filter (fun p ↦ decide (p.2 = q)) = u
    generalize (l₂.filter fun p ↦ decide (p.2 = q)).foldr (fun p acc ↦ a p.1 + acc) false = v
    induction u with
    | nil => simp; rfl
    | cons x xs ih => simp only [List.foldr_cons, ih, add_assoc]
  have hfold_flatten_single : ∀ {n : ℕ} (f : Fin n → CXLayer (RscQubit (2 * m))) (r₀ : Fin n),
      (∀ r : Fin n, r ≠ r₀ → ∀ p ∈ f r, p.2 ≠ q) →
      ((List.ofFn f).flatten.filter fun p ↦ decide (p.2 = q)).foldr
          (fun p acc ↦ a p.1 + acc) false =
        ((f r₀).filter fun p ↦ decide (p.2 = q)).foldr (fun p acc ↦ a p.1 + acc) false := by
    intro n f r₀ hother
    have hgen : ∀ (l : List (Fin n)), r₀ ∈ l → l.Nodup →
        ((l.map f).flatten.filter fun p ↦ decide (p.2 = q)).foldr (fun p acc ↦ a p.1 + acc) false =
          ((f r₀).filter fun p ↦ decide (p.2 = q)).foldr (fun p acc ↦ a p.1 + acc) false := by
      intro l
      induction l with
      | nil => intro h; cases h
      | cons r rs ih =>
        intro hmem hnd
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.flatten_cons, hfold_append]
        rcases List.mem_cons.mp hmem with rfl | htail
        · have hrest0 : ((rs.map f).flatten.filter fun p ↦ decide (p.2 = q)).foldr
              (fun p acc ↦ a p.1 + acc) false = false := by
            refine hfold_filter _ fun p hp ↦ ?_
            rw [List.mem_flatten] at hp; obtain ⟨seg, hseg, hp⟩ := hp
            rw [List.mem_map] at hseg; obtain ⟨r', hr', rfl⟩ := hseg
            exact hother r' (fun heq ↦ hnd.1 (heq ▸ hr')) p hp
          rw [hrest0]; cases ((f r₀).filter _).foldr _ false <;> decide
        · have hhd0 : ((f r).filter fun p ↦ decide (p.2 = q)).foldr
              (fun p acc ↦ a p.1 + acc) false = false :=
            hfold_filter _ (hother r (fun heq ↦ hnd.1 (heq ▸ htail)))
          rw [hhd0, ih htail hnd.2]; cases ((f r₀).filter _).foldr _ false <;> decide
    have hofFn : List.ofFn f = (List.finRange n).map f := List.ofFn_eq_map
    rw [hofFn]
    exact hgen (List.finRange n) (List.mem_finRange r₀) (List.nodup_finRange n)
  have hadd_false : ∀ b : Bool, b + false = b := fun b ↦ by cases b <;> decide
  have hfalse_add : ∀ b : Bool, false + b = b := fun b ↦ by cases b <;> decide
  unfold rscRowStarsCX
  cases rb
  · simp only [Bool.false_eq_true, ↓reduceIte, hfold_append]
    let f : Fin m → CXLayer (RscQubit (2 * m)) := fun r ↦
      [((⟨2 * r.1 + 2, by omega⟩, yc), (⟨2 * r.1 + 1, by omega⟩, yc)),
       ((⟨2 * r.1 + 2, by omega⟩, yc), (⟨2 * r.1 + 2, by omega⟩, yt)),
       ((⟨2 * r.1 + 2, by omega⟩, yc), (⟨2 * r.1 + 1, by omega⟩, yt))]
    by_cases h1 : q.2 = yc ∧ q.1.1 % 2 = 1
    · rw [dite_eq_left h1]
      have hb0 : ([((⟨0, by omega⟩, yc), (⟨0, by omega⟩, yt))].filter fun p ↦
          decide (p.2 = q)).foldr (fun p acc ↦ a p.1 + acc) false = false :=
        hfold_filter _ fun p hp ↦ by
          rw [List.mem_singleton] at hp; subst hp
          intro heq; exact hy (h1.1.symm.trans (congr_arg Prod.snd heq).symm)
      rw [hb0, hfalse_add]
      let r₀ : Fin m := ⟨q.1.1 / 2, by omega⟩
      rw [hfold_flatten_single f r₀ fun r hr p hp ↦ by
        simp only [f, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · intro heq; apply hr; ext
          have := congr_arg (fun z : RscQubit (2 * m) ↦ z.1.1) heq; dsimp [r₀] at this ⊢; omega
        · intro heq; exact hy (h1.1.symm.trans (congr_arg Prod.snd heq).symm)
        · intro heq; exact hy (h1.1.symm.trans (congr_arg Prod.snd heq).symm)]
      have hm1 : ((⟨2 * r₀.1 + 1, by omega⟩, yc) : RscQubit (2 * m)) = q :=
        Prod.ext (Fin.ext (by dsimp [r₀]; omega)) h1.1.symm
      have hm2 : ((⟨2 * r₀.1 + 2, by omega⟩, yt) : RscQubit (2 * m)) ≠ q :=
        fun h ↦ hy (h1.1.symm.trans (congr_arg Prod.snd h).symm)
      have hm3 : ((⟨2 * r₀.1 + 1, by omega⟩, yt) : RscQubit (2 * m)) ≠ q :=
        fun h ↦ hy (h1.1.symm.trans (congr_arg Prod.snd h).symm)
      simp only [f, List.filter_cons, List.filter_nil, hm1, hm2, hm3, decide_true, decide_false,
        Bool.false_eq_true, ↓reduceIte, List.foldr_cons, List.foldr_nil, hadd_false]
      congr 2; ext <;> dsimp [r₀]; omega
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : q.2 = yt
      · simp only [h2, ↓reduceIte]
        by_cases hq0 : q.1.1 = 0
        · simp only [hq0, ↓reduceIte]
          have hqeq : ((⟨0, by omega⟩, yt) : RscQubit (2 * m)) = q :=
            Prod.ext (Fin.ext (by dsimp; omega)) h2.symm
          have hrest0 : ((List.ofFn f).flatten.filter fun p ↦ decide (p.2 = q)).foldr
              (fun p acc ↦ a p.1 + acc) false = false := by
            refine hfold_filter _ fun p hp ↦ ?_
            rw [List.mem_flatten] at hp; obtain ⟨seg, hseg, hp⟩ := hp
            rw [List.mem_ofFn] at hseg; obtain ⟨r, rfl⟩ := hseg
            simp only [f, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl <;>
            · intro heq; have := congr_arg (fun z : RscQubit (2 * m) ↦ z.1.1) heq
              dsimp at this; omega
          change a q + (([((⟨0, by omega⟩, yc), (⟨0, by omega⟩, yt))].filter fun p ↦
            decide (p.2 = q)).foldr (fun p acc ↦ a p.1 + acc) false +
            ((List.ofFn f).flatten.filter fun p ↦ decide (p.2 = q)).foldr
              (fun p acc ↦ a p.1 + acc) false) = _
          rw [hrest0, hadd_false]
          simp only [List.filter_cons, List.filter_nil, hqeq, decide_true, ↓reduceIte,
            List.foldr_cons, List.foldr_nil, hadd_false]
        · simp only [hq0, ↓reduceIte]
          have hb0 : ([((⟨0, by omega⟩, yc), (⟨0, by omega⟩, yt))].filter fun p ↦
              decide (p.2 = q)).foldr (fun p acc ↦ a p.1 + acc) false = false :=
            hfold_filter _ fun p hp ↦ by
              rw [List.mem_singleton] at hp; subst hp
              intro heq; have := congr_arg (fun z : RscQubit (2 * m) ↦ z.1.1) heq
              dsimp at this; omega
          rw [hb0, hfalse_add]
          let r₀ : Fin m := ⟨(q.1.1 - 1) / 2, by omega⟩
          rw [hfold_flatten_single f r₀ fun r hr p hp ↦ by
            simp only [f, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl
            · intro heq; exact hy ((congr_arg Prod.snd heq).trans h2)
            · intro heq; apply hr; ext
              have := congr_arg (fun z : RscQubit (2 * m) ↦ z.1.1) heq; dsimp [r₀] at this ⊢; omega
            · intro heq; apply hr; ext
              have := congr_arg (fun z : RscQubit (2 * m) ↦ z.1.1) heq; dsimp [r₀] at this ⊢; omega]
          have hm1 : ((⟨2 * r₀.1 + 1, by omega⟩, yc) : RscQubit (2 * m)) ≠ q :=
            fun h ↦ hy ((congr_arg Prod.snd h).trans h2)
          by_cases hqeven : q.1.1 % 2 = 0
          · have hm2 : ((⟨2 * r₀.1 + 2, by omega⟩, yt) : RscQubit (2 * m)) = q :=
              Prod.ext (Fin.ext (by dsimp [r₀]; omega)) h2.symm
            have hm3 : ((⟨2 * r₀.1 + 1, by omega⟩, yt) : RscQubit (2 * m)) ≠ q :=
              fun h ↦ by
                have := congr_arg (fun z : RscQubit (2 * m) ↦ z.1.1) h; dsimp [r₀] at this; omega
            simp only [f, List.filter_cons, List.filter_nil, hm1, hm2, hm3, decide_true,
              decide_false, Bool.false_eq_true, ↓reduceIte, List.foldr_cons, List.foldr_nil,
              hadd_false]
            congr 2; ext <;> dsimp [r₀]; omega
          · have hm2 : ((⟨2 * r₀.1 + 2, by omega⟩, yt) : RscQubit (2 * m)) ≠ q :=
              fun h ↦ by
                have := congr_arg (fun z : RscQubit (2 * m) ↦ z.1.1) h; dsimp [r₀] at this; omega
            have hm3 : ((⟨2 * r₀.1 + 1, by omega⟩, yt) : RscQubit (2 * m)) = q :=
              Prod.ext (Fin.ext (by dsimp [r₀]; omega)) h2.symm
            simp only [f, List.filter_cons, List.filter_nil, hm1, hm2, hm3, decide_true,
              decide_false, Bool.false_eq_true, ↓reduceIte, List.foldr_cons, List.foldr_nil,
              hadd_false]
            congr 2; ext <;> dsimp [r₀]; omega
      · simp only [h2, ↓reduceIte]
        have h0 : ∀ p ∈ [((⟨0, by omega⟩, yc), (⟨0, by omega⟩, yt))] ++ (List.ofFn f).flatten,
            p.2 ≠ q := by
          intro p hp
          have ht := rscRowStarsCX_mem_tgt m yc yt false (by simpa [rscRowStarsCX, f] using hp)
          intro heq; subst heq; rcases ht with ht | ht
          · exact h2 ht
          · exact h1 ⟨ht.2, ht.1⟩
        have hb0 := hfold_filter [((⟨0, by omega⟩, yc), (⟨0, by omega⟩, yt))]
          (fun p hp ↦ h0 p (List.mem_append_left _ hp))
        have hf0 := hfold_filter (List.ofFn f).flatten
          (fun p hp ↦ h0 p (List.mem_append_right _ hp))
        rw [hb0, hf0, hadd_false, hadd_false]
  · simp only [↓reduceIte, hfold_append]
    let f : Fin m → CXLayer (RscQubit (2 * m)) := fun r ↦
      [((⟨2 * r.1, by omega⟩, yc), (⟨2 * r.1 + 1, by omega⟩, yc)),
       ((⟨2 * r.1, by omega⟩, yc), (⟨2 * r.1, by omega⟩, yt)),
       ((⟨2 * r.1, by omega⟩, yc), (⟨2 * r.1 + 1, by omega⟩, yt))]
    by_cases h1 : q.2 = yc ∧ q.1.1 % 2 = 1
    · rw [dite_eq_left h1]
      have hb0 : ([((⟨2 * m, by omega⟩, yc), (⟨2 * m, by omega⟩, yt))].filter fun p ↦
          decide (p.2 = q)).foldr (fun p acc ↦ a p.1 + acc) false = false :=
        hfold_filter _ fun p hp ↦ by
          rw [List.mem_singleton] at hp; subst hp
          intro heq; exact hy (h1.1.symm.trans (congr_arg Prod.snd heq).symm)
      rw [hb0, hadd_false]
      let r₀ : Fin m := ⟨q.1.1 / 2, by omega⟩
      rw [hfold_flatten_single f r₀ fun r hr p hp ↦ by
        simp only [f, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · intro heq; apply hr; ext
          have := congr_arg (fun z : RscQubit (2 * m) ↦ z.1.1) heq; dsimp [r₀] at this ⊢; omega
        · intro heq; exact hy (h1.1.symm.trans (congr_arg Prod.snd heq).symm)
        · intro heq; exact hy (h1.1.symm.trans (congr_arg Prod.snd heq).symm)]
      have hm1 : ((⟨2 * r₀.1 + 1, by omega⟩, yc) : RscQubit (2 * m)) = q :=
        Prod.ext (Fin.ext (by dsimp [r₀]; omega)) h1.1.symm
      have hm2 : ((⟨2 * r₀.1, by omega⟩, yt) : RscQubit (2 * m)) ≠ q :=
        fun h ↦ hy (h1.1.symm.trans (congr_arg Prod.snd h).symm)
      have hm3 : ((⟨2 * r₀.1 + 1, by omega⟩, yt) : RscQubit (2 * m)) ≠ q :=
        fun h ↦ hy (h1.1.symm.trans (congr_arg Prod.snd h).symm)
      simp only [f, List.filter_cons, List.filter_nil, hm1, hm2, hm3, decide_true, decide_false,
        Bool.false_eq_true, ↓reduceIte, List.foldr_cons, List.foldr_nil, hadd_false]
      congr 2; ext <;> dsimp [r₀]; omega
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : q.2 = yt
      · simp only [h2, ↓reduceIte]
        by_cases hqM : q.1.1 = 2 * m
        · have hqeq : ((⟨2 * m, by omega⟩, yt) : RscQubit (2 * m)) = q :=
            Prod.ext (Fin.ext (by dsimp; omega)) h2.symm
          have hf0 : ((List.ofFn f).flatten.filter fun p ↦ decide (p.2 = q)).foldr
              (fun p acc ↦ a p.1 + acc) false = false := by
            refine hfold_filter _ fun p hp ↦ ?_
            rw [List.mem_flatten] at hp; obtain ⟨seg, hseg, hp⟩ := hp
            rw [List.mem_ofFn] at hseg; obtain ⟨r, rfl⟩ := hseg
            simp only [f, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl <;>
            · intro heq; have := congr_arg (fun z : RscQubit (2 * m) ↦ z.1.1) heq
              dsimp at this; omega
          change a q + (((List.ofFn f).flatten.filter fun p ↦ decide (p.2 = q)).foldr
              (fun p acc ↦ a p.1 + acc) false +
            ([((⟨2 * m, by omega⟩, yc), (⟨2 * m, by omega⟩, yt))].filter fun p ↦
              decide (p.2 = q)).foldr (fun p acc ↦ a p.1 + acc) false) = _
          rw [hf0, hfalse_add]
          simp only [List.filter_cons, List.filter_nil, hqeq, decide_true,
            ↓reduceIte, List.foldr_cons, List.foldr_nil, hadd_false]
          congr 2; ext <;> dsimp; omega
        · have hb0 : ([((⟨2 * m, by omega⟩, yc), (⟨2 * m, by omega⟩, yt))].filter fun p ↦
              decide (p.2 = q)).foldr (fun p acc ↦ a p.1 + acc) false = false :=
            hfold_filter _ fun p hp ↦ by
              rw [List.mem_singleton] at hp; subst hp
              intro heq; have := congr_arg (fun z : RscQubit (2 * m) ↦ z.1.1) heq
              dsimp at this; omega
          rw [hb0, hadd_false]
          let r₀ : Fin m := ⟨q.1.1 / 2, by omega⟩
          rw [hfold_flatten_single f r₀ fun r hr p hp ↦ by
            simp only [f, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl
            · intro heq; exact hy ((congr_arg Prod.snd heq).trans h2)
            · intro heq; apply hr; ext
              have := congr_arg (fun z : RscQubit (2 * m) ↦ z.1.1) heq; dsimp [r₀] at this ⊢; omega
            · intro heq; apply hr; ext
              have := congr_arg (fun z : RscQubit (2 * m) ↦ z.1.1) heq; dsimp [r₀] at this ⊢; omega]
          have hm1 : ((⟨2 * r₀.1 + 1, by omega⟩, yc) : RscQubit (2 * m)) ≠ q :=
            fun h ↦ hy ((congr_arg Prod.snd h).trans h2)
          by_cases hqeven : q.1.1 % 2 = 0
          · have hm2 : ((⟨2 * r₀.1, by omega⟩, yt) : RscQubit (2 * m)) = q :=
              Prod.ext (Fin.ext (by dsimp [r₀]; omega)) h2.symm
            have hm3 : ((⟨2 * r₀.1 + 1, by omega⟩, yt) : RscQubit (2 * m)) ≠ q :=
              fun h ↦ by
                have := congr_arg (fun z : RscQubit (2 * m) ↦ z.1.1) h; dsimp [r₀] at this; omega
            simp only [f, List.filter_cons, List.filter_nil, hm1, hm2, hm3, decide_true,
              decide_false, Bool.false_eq_true, ↓reduceIte, List.foldr_cons, List.foldr_nil,
              hadd_false]
            rfl
          · have hm2 : ((⟨2 * r₀.1, by omega⟩, yt) : RscQubit (2 * m)) ≠ q :=
              fun h ↦ by
                have := congr_arg (fun z : RscQubit (2 * m) ↦ z.1.1) h; dsimp [r₀] at this; omega
            have hm3 : ((⟨2 * r₀.1 + 1, by omega⟩, yt) : RscQubit (2 * m)) = q :=
              Prod.ext (Fin.ext (by dsimp [r₀]; omega)) h2.symm
            simp only [f, List.filter_cons, List.filter_nil, hm1, hm2, hm3, decide_true,
              decide_false, Bool.false_eq_true, ↓reduceIte, List.foldr_cons, List.foldr_nil,
              hadd_false]
            rfl
      · simp only [h2, ↓reduceIte]
        have h0 : ∀ p ∈ (List.ofFn f).flatten ++
            [((⟨2 * m, by omega⟩, yc), (⟨2 * m, by omega⟩, yt))], p.2 ≠ q := by
          intro p hp
          have ht := rscRowStarsCX_mem_tgt m yc yt true (by simpa [rscRowStarsCX, f] using hp)
          intro heq; subst heq; rcases ht with ht | ht
          · exact h2 ht
          · exact h1 ⟨ht.2, ht.1⟩
        have hf0 := hfold_filter (List.ofFn f).flatten
          (fun p hp ↦ h0 p (List.mem_append_left _ hp))
        have hb0 := hfold_filter [((⟨2 * m, by omega⟩, yc), (⟨2 * m, by omega⟩, yt))]
          (fun p hp ↦ h0 p (List.mem_append_right _ hp))
        rw [hf0, hb0, hadd_false, hadd_false]

/-- Exact `Z`-action of `rscRowStarsCX` at every site `q`. -/
theorem rscRowStarsCX_zAction_apply (m : ℕ) (yc yt : Fin (2 * m + 1)) (hy : yc ≠ yt)
    (rb : Bool) (b : RscQubit (2 * m) → Bool) (q : RscQubit (2 * m)) :
    cxLayerZAction (rscRowStarsCX m yc yt rb) b q =
      if q.2 = yc ∧ q.1.1 % 2 = 0 then
        if rb then
          if hlt : q.1.1 < 2 * m then
            b q + b (⟨q.1.1 + 1, by omega⟩, yc) + b (q.1, yt) + b (⟨q.1.1 + 1, by omega⟩, yt)
          else
            b q + b (q.1, yt)
        else
          if hpos : 0 < q.1.1 then
            b q + b (⟨q.1.1 - 1, by omega⟩, yc) + b (q.1, yt) + b (⟨q.1.1 - 1, by omega⟩, yt)
          else
            b q + b (q.1, yt)
      else b q := by
  rw [cxLayerZAction_commuting_apply (isCommutingCXLayer_rscRowStarsCX m yc yt hy rb)]
  have hfold_filter : ∀ (l : CXLayer (RscQubit (2 * m))),
      (∀ p ∈ l, p.1 ≠ q) →
      (l.filter fun p ↦ decide (p.1 = q)).foldr (fun p acc ↦ b p.2 + acc) false = false := by
    intro l hl
    have hnil : l.filter (fun p ↦ decide (p.1 = q)) = [] :=
      List.filter_eq_nil_iff.mpr fun p hp ↦ by simp [hl p hp]
    rw [hnil]; rfl
  have hfold_append : ∀ (l₁ l₂ : CXLayer (RscQubit (2 * m))),
      ((l₁ ++ l₂).filter fun p ↦ decide (p.1 = q)).foldr (fun p acc ↦ b p.2 + acc) false =
        (l₁.filter fun p ↦ decide (p.1 = q)).foldr (fun p acc ↦ b p.2 + acc) false +
        (l₂.filter fun p ↦ decide (p.1 = q)).foldr (fun p acc ↦ b p.2 + acc) false := by
    intro l₁ l₂
    rw [List.filter_append, List.foldr_append]
    generalize l₁.filter (fun p ↦ decide (p.1 = q)) = u
    generalize (l₂.filter fun p ↦ decide (p.1 = q)).foldr (fun p acc ↦ b p.2 + acc) false = v
    induction u with
    | nil => simp; rfl
    | cons x xs ih => simp only [List.foldr_cons, ih, add_assoc]
  have hfold_flatten_single : ∀ {n : ℕ} (f : Fin n → CXLayer (RscQubit (2 * m))) (r₀ : Fin n),
      (∀ r : Fin n, r ≠ r₀ → ∀ p ∈ f r, p.1 ≠ q) →
      ((List.ofFn f).flatten.filter fun p ↦ decide (p.1 = q)).foldr
          (fun p acc ↦ b p.2 + acc) false =
        ((f r₀).filter fun p ↦ decide (p.1 = q)).foldr (fun p acc ↦ b p.2 + acc) false := by
    intro n f r₀ hother
    have hgen : ∀ (l : List (Fin n)), r₀ ∈ l → l.Nodup →
        ((l.map f).flatten.filter fun p ↦ decide (p.1 = q)).foldr (fun p acc ↦ b p.2 + acc) false =
          ((f r₀).filter fun p ↦ decide (p.1 = q)).foldr (fun p acc ↦ b p.2 + acc) false := by
      intro l
      induction l with
      | nil => intro h; cases h
      | cons r rs ih =>
        intro hmem hnd
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.flatten_cons, hfold_append]
        rcases List.mem_cons.mp hmem with rfl | htail
        · have hrest0 : ((rs.map f).flatten.filter fun p ↦ decide (p.1 = q)).foldr
              (fun p acc ↦ b p.2 + acc) false = false := by
            refine hfold_filter _ fun p hp ↦ ?_
            rw [List.mem_flatten] at hp; obtain ⟨seg, hseg, hp⟩ := hp
            rw [List.mem_map] at hseg; obtain ⟨r', hr', rfl⟩ := hseg
            exact hother r' (fun heq ↦ hnd.1 (heq ▸ hr')) p hp
          rw [hrest0]; cases ((f r₀).filter _).foldr _ false <;> decide
        · have hhd0 : ((f r).filter fun p ↦ decide (p.1 = q)).foldr
              (fun p acc ↦ b p.2 + acc) false = false :=
            hfold_filter _ (hother r (fun heq ↦ hnd.1 (heq ▸ htail)))
          rw [hhd0, ih htail hnd.2]; cases ((f r₀).filter _).foldr _ false <;> decide
    have hofFn : List.ofFn f = (List.finRange n).map f := List.ofFn_eq_map
    rw [hofFn]
    exact hgen (List.finRange n) (List.mem_finRange r₀) (List.nodup_finRange n)
  have hadd_false : ∀ x : Bool, x + false = x := fun x ↦ by cases x <;> decide
  have hfalse_add : ∀ x : Bool, false + x = x := fun x ↦ by cases x <;> decide
  by_cases hctrl : q.2 = yc ∧ q.1.1 % 2 = 0
  · simp only [hctrl, and_self, ↓reduceIte]
    unfold rscRowStarsCX
    cases rb
    · simp only [Bool.false_eq_true, ↓reduceIte, hfold_append]
      let f : Fin m → CXLayer (RscQubit (2 * m)) := fun r ↦
        [((⟨2 * r.1 + 2, by omega⟩, yc), (⟨2 * r.1 + 1, by omega⟩, yc)),
         ((⟨2 * r.1 + 2, by omega⟩, yc), (⟨2 * r.1 + 2, by omega⟩, yt)),
         ((⟨2 * r.1 + 2, by omega⟩, yc), (⟨2 * r.1 + 1, by omega⟩, yt))]
      by_cases hpos : 0 < q.1.1
      · simp only [hpos, ↓reduceDIte]
        have hb0 : ([((⟨0, by omega⟩, yc), (⟨0, by omega⟩, yt))].filter fun p ↦
            decide (p.1 = q)).foldr (fun p acc ↦ b p.2 + acc) false = false :=
          hfold_filter _ fun p hp ↦ by
            rw [List.mem_singleton] at hp; subst hp
            intro heq; have := congr_arg (fun z : RscQubit (2 * m) ↦ z.1.1) heq
            dsimp at this; omega
        rw [hb0, hfalse_add]
        let r₀ : Fin m := ⟨(q.1.1 - 2) / 2, by omega⟩
        rw [hfold_flatten_single f r₀ fun r hr p hp ↦ by
          simp only [f, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl <;>
          · intro heq; apply hr; ext
            have := congr_arg (fun z : RscQubit (2 * m) ↦ z.1.1) heq; dsimp [r₀] at this ⊢; omega]
        have hqeq : ((⟨2 * r₀.1 + 2, by omega⟩, yc) : RscQubit (2 * m)) = q :=
          Prod.ext (Fin.ext (by dsimp [r₀]; omega)) hctrl.1.symm
        simp only [f, List.filter_cons, List.filter_nil, hqeq, decide_true, ↓reduceIte,
          List.foldr_cons, List.foldr_nil, hadd_false]
        have he1 : (⟨2 * r₀.1 + 1, by omega⟩ : Fin (2 * m + 1)) = ⟨q.1.1 - 1, by omega⟩ :=
          Fin.ext (by dsimp [r₀]; omega)
        have he2 : (⟨2 * r₀.1 + 2, by omega⟩ : Fin (2 * m + 1)) = q.1 :=
          Fin.ext (by dsimp [r₀]; omega)
        rw [he1, he2]; simp only [add_assoc]
      · simp only [hpos, ↓reduceDIte]
        have hqeq : ((⟨0, by omega⟩, yc) : RscQubit (2 * m)) = q :=
          Prod.ext (Fin.ext (by dsimp; omega)) hctrl.1.symm
        have hf0 : ((List.ofFn f).flatten.filter fun p ↦ decide (p.1 = q)).foldr
            (fun p acc ↦ b p.2 + acc) false = false := by
          refine hfold_filter _ fun p hp ↦ ?_
          rw [List.mem_flatten] at hp; obtain ⟨seg, hseg, hp⟩ := hp
          rw [List.mem_ofFn] at hseg; obtain ⟨r, rfl⟩ := hseg
          simp only [f, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl <;>
          · intro heq; have := congr_arg (fun z : RscQubit (2 * m) ↦ z.1.1) heq
            dsimp at this; omega
        change b q + (([((⟨0, by omega⟩, yc), (⟨0, by omega⟩, yt))].filter fun p ↦
            decide (p.1 = q)).foldr (fun p acc ↦ b p.2 + acc) false +
          ((List.ofFn f).flatten.filter fun p ↦ decide (p.1 = q)).foldr
            (fun p acc ↦ b p.2 + acc) false) = _
        rw [hf0, hadd_false]
        simp only [List.filter_cons, List.filter_nil, hqeq, decide_true, ↓reduceIte,
          List.foldr_cons, List.foldr_nil, hadd_false]
        congr 2; ext <;> dsimp; omega
    · simp only [↓reduceIte, hfold_append]
      let f : Fin m → CXLayer (RscQubit (2 * m)) := fun r ↦
        [((⟨2 * r.1, by omega⟩, yc), (⟨2 * r.1 + 1, by omega⟩, yc)),
         ((⟨2 * r.1, by omega⟩, yc), (⟨2 * r.1, by omega⟩, yt)),
         ((⟨2 * r.1, by omega⟩, yc), (⟨2 * r.1 + 1, by omega⟩, yt))]
      by_cases hlt : q.1.1 < 2 * m
      · simp only [hlt, ↓reduceDIte]
        have hb0 : ([((⟨2 * m, by omega⟩, yc), (⟨2 * m, by omega⟩, yt))].filter fun p ↦
            decide (p.1 = q)).foldr (fun p acc ↦ b p.2 + acc) false = false :=
          hfold_filter _ fun p hp ↦ by
            rw [List.mem_singleton] at hp; subst hp
            intro heq; have := congr_arg (fun z : RscQubit (2 * m) ↦ z.1.1) heq
            dsimp at this; omega
        rw [hb0, hadd_false]
        let r₀ : Fin m := ⟨q.1.1 / 2, by omega⟩
        rw [hfold_flatten_single f r₀ fun r hr p hp ↦ by
          simp only [f, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl <;>
          · intro heq; apply hr; ext
            have := congr_arg (fun z : RscQubit (2 * m) ↦ z.1.1) heq; dsimp [r₀] at this ⊢; omega]
        have hqeq : ((⟨2 * r₀.1, by omega⟩, yc) : RscQubit (2 * m)) = q :=
          Prod.ext (Fin.ext (by dsimp [r₀]; omega)) hctrl.1.symm
        simp only [f, List.filter_cons, List.filter_nil, hqeq, decide_true, ↓reduceIte,
          List.foldr_cons, List.foldr_nil, hadd_false]
        have he1 : (⟨2 * r₀.1 + 1, by omega⟩ : Fin (2 * m + 1)) = ⟨q.1.1 + 1, by omega⟩ :=
          Fin.ext (by dsimp [r₀]; omega)
        have he2 : (⟨2 * r₀.1, by omega⟩ : Fin (2 * m + 1)) = q.1 :=
          Fin.ext (by dsimp [r₀]; omega)
        rw [he1, he2]; simp only [add_assoc]
      · simp only [hlt, ↓reduceDIte]
        have hqeq : ((⟨2 * m, by omega⟩, yc) : RscQubit (2 * m)) = q :=
          Prod.ext (Fin.ext (by dsimp; omega)) hctrl.1.symm
        have hf0 : ((List.ofFn f).flatten.filter fun p ↦ decide (p.1 = q)).foldr
            (fun p acc ↦ b p.2 + acc) false = false := by
          refine hfold_filter _ fun p hp ↦ ?_
          rw [List.mem_flatten] at hp; obtain ⟨seg, hseg, hp⟩ := hp
          rw [List.mem_ofFn] at hseg; obtain ⟨r, rfl⟩ := hseg
          simp only [f, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl <;>
          · intro heq; have := congr_arg (fun z : RscQubit (2 * m) ↦ z.1.1) heq
            dsimp at this; omega
        change b q + (((List.ofFn f).flatten.filter fun p ↦ decide (p.1 = q)).foldr
            (fun p acc ↦ b p.2 + acc) false +
          ([((⟨2 * m, by omega⟩, yc), (⟨2 * m, by omega⟩, yt))].filter fun p ↦
            decide (p.1 = q)).foldr (fun p acc ↦ b p.2 + acc) false) = _
        rw [hf0, hfalse_add]
        simp only [List.filter_cons, List.filter_nil, hqeq, decide_true,
          ↓reduceIte, List.foldr_cons, List.foldr_nil, hadd_false]
        congr 2; ext <;> dsimp; omega
  · simp only [hctrl, ↓reduceIte]
    have h0 := hfold_filter (rscRowStarsCX m yc yt rb) fun p hp heq ↦ by
      have hc := rscRowStarsCX_mem_ctrl m yc yt rb hp
      rw [heq] at hc; exact hctrl ⟨hc.2, hc.1⟩
    rw [h0, hadd_false]

end EvenRotatedSurfaceCode

end Papers.arxiv_2511_10839
