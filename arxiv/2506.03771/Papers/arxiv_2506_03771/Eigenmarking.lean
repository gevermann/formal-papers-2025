module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatpong Katanyukul, "Toward Entailment
   Checking: Explore Eigenmarking Search", arXiv:2506.03771, https://arxiv.org/abs/2506.03771.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03771.Background
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Eigenmarking Scheme (Section 4 & Section 5)

Formalization of the primary **Eigenmarking** scheme (`main.tex:486-528, 603-634, 808-809,
866-899`) of Tatpong Katanyukul, *"Toward Entailment Checking: Explore Eigenmarking Search"*
(`arXiv:2506.03771`).

## Main definitions

- `TwoTagReg n`: the `(n + 3)`-qubit computational basis `((t₁, t₀, x), y)` (`main.tex:508`).
- `eigenmarkPreDiff` and `eigenmarkState`: the state `|ψ₄⟩` after `H^{⊗(n+3)}`, `U_{f, π/2}`,
  `CR(π/2)` on `(t₀, y)`, and `CR(-π/2)` on `(t₁, y)`, and `|ψ₅⟩ = (2A - I)|ψ₄⟩`
  (`main.tex:494-510`).
- `eigenmarkProb`, `eigenmarkFactor`, `eigenmarkGlobalMargin`, `eigenmarkLocalMargin`:
  Born-rule marginal probabilities, marking factor (`w = max C_01`, `w₀ = max C_10`), and global
  and local winning margins (`main.tex:595-634, 681-705`).

## Main results

- `eigenmarkProb_eq`: exact closed-form marginal measurement probabilities for all `n` and every
  Boolean search oracle `f : (Fin n → Bool) → Bool`.
- `eigenmark_no_winner_prefix_standout`: when there are no winners, prefixes `01` and `10` both
  stand out at `7×` the probability of prefixes `00` and `11` (`main.tex:519-522`).
- `eigenmarkFactor_eq_zero_iff_no_winner`, `eigenmarkFactor_pos_iff_has_winner`, and
  `eigenmarkFactor_entailment_iff`: `M = 0 ↔ α ⊨ β` and `M > 0 ↔ ¬(α ⊨ β)` for every `n`.
- `eigenmark_winner_strictly_dominates`, `eigenmarkGlobalMargin_pos`, and
  `eigenmarkLocalMargin_pos`: every winning state under prefix `01` strictly dominates every
  other state across the entire `(t₁, t₀, x)` register, yielding strictly positive global and
  local winning margins for every nontrivial winning set (`main.tex:808-809, 869`).
-/

public section

namespace Papers.arxiv_2506_03771

open Complex Finset Matrix Real Cslib.Quantum Cslib.Logic.PL

/-- Computational basis `((t₁, t₀, x), y)` of the `(n + 3)`-qubit register used by Eigenmarking
and Null marking (`main.tex:508, 532`). -/
abbrev TwoTagReg (n : ℕ) := (Bool × Bool × (Fin n → Bool)) × Bool

/-- Exact cardinality `|TwoTagReg n| = 8 · 2^n`. -/
theorem card_twoTagReg (n : ℕ) : Fintype.card (TwoTagReg n) = 8 * 2 ^ n := by
  simp [TwoTagReg, Fintype.card_fin, Fintype.card_bool]
  ring

/-! ### Circuit Evolution of Eigenmarking (`main.tex:494-510`) -/

/-- Phase factor `φ(t₁, t₀, x, y)` imparted by `U_{f, π/2}` (step 4), `CR(π/2)` on `(t₀, y)` and
`CR(-π/2)` on `(t₁, y)` (step 5) (`main.tex:494-506`). -/
noncomputable def eigenmarkPhase {n : ℕ} (f : (Fin n → Bool) → Bool) (p : TwoTagReg n) : ℂ :=
  let t₁ := p.1.1
  let t₀ := p.1.2.1
  let x := p.1.2.2
  let y := p.2
  (if f x && y then phaseRotMatrix (Real.pi / 2) true true else 1) *
    ctrlPhaseRot (Real.pi / 2) (t₀, y) (t₀, y) *
    ctrlPhaseRot (-(Real.pi / 2)) (t₁, y) (t₁, y)

theorem eigenmarkPhase_norm {n : ℕ} (f : (Fin n → Bool) → Bool) (p : TwoTagReg n) :
    ‖eigenmarkPhase f p‖ = 1 := by
  rcases p with ⟨⟨t₁, t₀, x⟩, y⟩
  unfold eigenmarkPhase
  rw [norm_mul, norm_mul, norm_ctrlPhaseRot_diag, norm_ctrlPhaseRot_diag, mul_one, mul_one]
  split_ifs
  · rw [phaseRotMatrix_pi_div_two_true_true, Complex.norm_I]
  · exact norm_one

/-- Explicit values of `eigenmarkPhase` on all `(t₁, t₀, x, y)`. -/
theorem eigenmarkPhase_eval {n : ℕ} (f : (Fin n → Bool) → Bool)
    (t₁ t₀ : Bool) (x : Fin n → Bool) (y : Bool) :
    eigenmarkPhase f ((t₁, t₀, x), y) =
      if y = false then 1
      else (if f x then Complex.I else 1) *
        (if t₀ then Complex.I else 1) *
        (if t₁ then -Complex.I else 1) := by
  have hpi : Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I := by
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have hnpi : Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) = -Complex.I := by
    push_cast
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
  unfold eigenmarkPhase
  cases y
  · simp [ctrlPhaseRot_apply]
  · simp only [Bool.true_eq_false, ite_false, Bool.and_true, phaseRotMatrix_pi_div_two_true_true,
      ctrlPhaseRot_apply, ite_true, hpi, hnpi]

/-- State `|ψ₄⟩` immediately before inversion about the mean (`main.tex:496-508`). -/
noncomputable def eigenmarkPreDiff {n : ℕ} (f : (Fin n → Bool) → Bool) :
    EuclideanSpace ℂ (TwoTagReg n) :=
  WithLp.toLp 2 fun p => eigenmarkPhase f p * (uniformState (TwoTagReg n)).ofLp p

/-- Final Eigenmarking state `|ψ₅⟩ = (2A - I)|ψ₄⟩` before measurement (`main.tex:509`). -/
noncomputable def eigenmarkState {n : ℕ} (f : (Fin n → Bool) → Bool) :
    EuclideanSpace ℂ (TwoTagReg n) :=
  inversionAboutMean (TwoTagReg n) (eigenmarkPreDiff f)

/-- `|ψ₄⟩` is a unit quantum state. -/
theorem norm_eigenmarkPreDiff {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ‖eigenmarkPreDiff f‖ = 1 := by
  have hsq : ‖eigenmarkPreDiff f‖ ^ 2 = ‖uniformState (TwoTagReg n)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun p _ => ?_
    change ‖eigenmarkPhase f p * (uniformState (TwoTagReg n)).ofLp p‖ ^ 2 = _
    rw [norm_mul, eigenmarkPhase_norm, one_mul]
  rw [norm_uniformState] at hsq
  nlinarith [norm_nonneg (eigenmarkPreDiff f)]

/-- `|ψ₅⟩ = (2A - I)|ψ₄⟩` is a unit quantum state. -/
theorem norm_eigenmarkState {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ‖eigenmarkState f‖ = 1 := by
  rw [eigenmarkState, norm_inversionAboutMean, norm_eigenmarkPreDiff]

/-- Sum of all `8 · 2^n` Eigenmarking phases equals `(6 · 2^n - 2m) + 2m i`. -/
theorem sum_eigenmarkPhase {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∑ p : TwoTagReg n, eigenmarkPhase f p =
      ((6 * (2 ^ n : ℕ) : ℂ) - 2 * (winCount f : ℂ)) + (2 * (winCount f : ℂ)) * Complex.I := by
  rw [Fintype.sum_prod_type]
  have hy : ∀ a : Bool × Bool × (Fin n → Bool),
      ∑ y : Bool, eigenmarkPhase f (a, y) =
        eigenmarkPhase f (a, false) + eigenmarkPhase f (a, true) := fun a => by
    rw [Fintype.sum_bool, add_comm]
  simp_rw [hy, Finset.sum_add_distrib]
  have h0 : ∑ a : Bool × Bool × (Fin n → Bool), eigenmarkPhase f (a, false) =
      4 * (2 ^ n : ℂ) := by
    have hconst : ∀ a : Bool × Bool × (Fin n → Bool), eigenmarkPhase f (a, false) = 1 := by
      rintro ⟨t₁, t₀, x⟩
      simp [eigenmarkPhase_eval]
    simp [hconst, Fintype.card_fin, Fintype.card_bool]
    ring
  have h1 : ∑ a : Bool × Bool × (Fin n → Bool), eigenmarkPhase f (a, true) =
      2 * ((2 ^ n : ℕ) : ℂ) - 2 * (winCount f : ℂ) + (2 * (winCount f : ℂ)) * Complex.I := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, eigenmarkPhase_eval, Bool.true_eq_false, Bool.false_eq_true,
      ite_false, ite_true, mul_one]
    have hinner : ∀ x : Fin n → Bool,
        ((if f x then Complex.I else 1) * Complex.I * (-Complex.I) +
          (if f x then Complex.I else 1) * (-Complex.I)) +
        ((if f x then Complex.I else 1) * Complex.I +
          (if f x then Complex.I else 1)) =
          if f x then 2 * Complex.I else 2 := by
      intro x
      cases f x
      · simp only [Bool.false_eq_true, ite_false]
        ring_nf
        simp
        ring
      · simp only [ite_true]
        ring_nf
        simp
        ring
    simp_rw [← Finset.sum_add_distrib, hinner]
    rw [sum_if_win f (2 * Complex.I) 2, Nat.cast_sub (winCount_le f)]
    push_cast
    ring
  rw [h0, h1]
  push_cast
  ring

/-- Exact amplitude of `|ψ₅⟩` on every basis state `((t₁, t₀, x), y)`:
`((3 - λ + λ i) / 2 - φ(t₁, t₀, x, y)) / √(8 · 2^n)`. -/
theorem eigenmarkState_apply {n : ℕ} (f : (Fin n → Bool) → Bool) (p : TwoTagReg n) :
    (eigenmarkState f).ofLp p =
      ((((3 - winFrac f : ℝ) : ℂ) + ((winFrac f : ℝ) : ℂ) * Complex.I) / 2 -
        eigenmarkPhase f p) * (((Real.sqrt (8 * 2 ^ n))⁻¹ : ℝ) : ℂ) := by
  have hN0 : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  rw [eigenmarkState, inversionAboutMean_apply, card_twoTagReg]
  change 2 * (((8 * 2 ^ n : ℕ) : ℂ)⁻¹ *
      ∑ q : TwoTagReg n, eigenmarkPhase f q * (uniformState (TwoTagReg n)).ofLp q) -
      eigenmarkPhase f p * (uniformState (TwoTagReg n)).ofLp p = _
  simp only [uniformState_apply, card_twoTagReg, ← Finset.sum_mul, sum_eigenmarkPhase]
  have hscale :
      2 * (((8 * 2 ^ n : ℕ) : ℂ)⁻¹ *
        (((6 * (2 ^ n : ℕ) : ℂ) - 2 * (winCount f : ℂ)) + (2 * (winCount f : ℂ)) * Complex.I)) =
      (((3 - winFrac f : ℝ) : ℂ) + ((winFrac f : ℝ) : ℂ) * Complex.I) / 2 := by
    rw [winFrac_eq]
    push_cast
    field_simp [hN0]
    ring
  have hcast : (((Real.sqrt ((8 * 2 ^ n : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) =
      (((Real.sqrt (8 * 2 ^ n))⁻¹ : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast]
  calc
    2 * (((8 * 2 ^ n : ℕ) : ℂ)⁻¹ *
        ((((6 * (2 ^ n : ℕ) : ℂ) - 2 * (winCount f : ℂ)) +
          2 * (winCount f : ℂ) * Complex.I) * (((Real.sqrt (8 * 2 ^ n))⁻¹ : ℝ) : ℂ))) -
        eigenmarkPhase f p * (((Real.sqrt (8 * 2 ^ n))⁻¹ : ℝ) : ℂ)
      = (2 * (((8 * 2 ^ n : ℕ) : ℂ)⁻¹ *
          (((6 * (2 ^ n : ℕ) : ℂ) - 2 * (winCount f : ℂ)) +
            2 * (winCount f : ℂ) * Complex.I))) * (((Real.sqrt (8 * 2 ^ n))⁻¹ : ℝ) : ℂ) -
        eigenmarkPhase f p * (((Real.sqrt (8 * 2 ^ n))⁻¹ : ℝ) : ℂ) := by ring
    _ = ((((3 - winFrac f : ℝ) : ℂ) + ((winFrac f : ℝ) : ℂ) * Complex.I) / 2 -
          eigenmarkPhase f p) * (((Real.sqrt (8 * 2 ^ n))⁻¹ : ℝ) : ℂ) := by
        rw [hscale, sub_mul]

/-! ### Marginal Probabilities and Exact Closed Forms (`main.tex:515-522, 603-634`) -/

/-- Marginal Born probability `P(t₁, t₀, x)` of measuring `(t₁, t₀, x)` under Eigenmarking
(summing over ancilla `y` via `Cslib.Quantum.measureProb`). -/
noncomputable def eigenmarkProb {n : ℕ} (f : (Fin n → Bool) → Bool)
    (t₁ t₀ : Bool) (x : Fin n → Bool) : ℝ :=
  ancillaMarginalProb (eigenmarkState f) (t₁, t₀, x)

theorem eigenmarkProb_nonneg {n : ℕ} (f : (Fin n → Bool) → Bool)
    (t₁ t₀ : Bool) (x : Fin n → Bool) :
    0 ≤ eigenmarkProb f t₁ t₀ x :=
  ancillaMarginalProb_nonneg _ _

/-- Helper computing `‖((3 - λ + λ i) / 2 - φ) * (√(8 · 2^n))⁻¹‖²`. -/
private theorem norm_sq_eigenmark_term (n : ℕ) (lam : ℝ) (φ : ℂ) :
    ‖((((3 - lam : ℝ) : ℂ) + (lam : ℂ) * Complex.I) / 2 - φ) *
      (((Real.sqrt (8 * 2 ^ n))⁻¹ : ℝ) : ℂ)‖ ^ 2 =
      ((3 - lam - 2 * φ.re) ^ 2 + (lam - 2 * φ.im) ^ 2) / (32 * (2 ^ n : ℝ)) := by
  have hpos : (0 : ℝ) < 8 * (2 ^ n : ℝ) := by positivity
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt hpos.le, Complex.sq_norm, Complex.normSq_apply]
  have hre : ((((3 - lam : ℝ) : ℂ) + (lam : ℂ) * Complex.I) / 2 - φ).re =
      (3 - lam - 2 * φ.re) / 2 := by
    simp only [sub_re, div_ofNat_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_zero, add_zero]
    ring
  have him : ((((3 - lam : ℝ) : ℂ) + (lam : ℂ) * Complex.I) / 2 - φ).im =
      (lam - 2 * φ.im) / 2 := by
    simp only [sub_im, div_ofNat_im, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
      mul_one, zero_add, add_zero]
    ring
  rw [hre, him]
  field_simp [hpos.ne']
  ring

/-- **Exact closed-form marginal measurement probabilities for Eigenmarking** (all `n`, any `f`):
with `λ = winFrac f = m / 2^n`,
- `(0, 1, x)` winning: `(13 - 6λ + 2λ²) / (16 · 2^n)`
- `(1, 0, x)` non-winning: `(7 - 2λ + 2λ²) / (16 · 2^n)`
- `(0, 1, x)` non-winning, `(0, 0, x)` winning, `(1, 1, x)` winning: `(7 - 6λ + 2λ²) / (16 · 2^n)`
- `(0, 0, x)` non-winning, `(1, 1, x)` non-winning, `(1, 0, x)` winning:
  `(1 - 2λ + 2λ²) / (16 · 2^n)`. -/
theorem eigenmarkProb_eq {n : ℕ} (f : (Fin n → Bool) → Bool)
    (t₁ t₀ : Bool) (x : Fin n → Bool) :
    eigenmarkProb f t₁ t₀ x =
      let lam := winFrac f
      match t₁, t₀, f x with
      | false, true, true => (13 - 6 * lam + 2 * lam ^ 2) / (16 * (2 ^ n : ℝ))
      | true, false, false => (7 - 2 * lam + 2 * lam ^ 2) / (16 * (2 ^ n : ℝ))
      | false, true, false => (7 - 6 * lam + 2 * lam ^ 2) / (16 * (2 ^ n : ℝ))
      | false, false, true => (7 - 6 * lam + 2 * lam ^ 2) / (16 * (2 ^ n : ℝ))
      | true, true, true => (7 - 6 * lam + 2 * lam ^ 2) / (16 * (2 ^ n : ℝ))
      | false, false, false => (1 - 2 * lam + 2 * lam ^ 2) / (16 * (2 ^ n : ℝ))
      | true, true, false => (1 - 2 * lam + 2 * lam ^ 2) / (16 * (2 ^ n : ℝ))
      | true, false, true => (1 - 2 * lam + 2 * lam ^ 2) / (16 * (2 ^ n : ℝ)) := by
  unfold eigenmarkProb
  rw [ancillaMarginalProb_eq, eigenmarkState_apply, eigenmarkState_apply,
    norm_sq_eigenmark_term, norm_sq_eigenmark_term]
  have h0 : eigenmarkPhase f ((t₁, t₀, x), false) = 1 := by simp [eigenmarkPhase_eval]
  have hphi1 : eigenmarkPhase f ((t₁, t₀, x), true) =
      match t₁, t₀, f x with
      | false, true, true => -1
      | true, false, false => -Complex.I
      | false, true, false => Complex.I
      | false, false, true => Complex.I
      | true, true, true => Complex.I
      | false, false, false => 1
      | true, true, false => 1
      | true, false, true => 1 := by
    rw [eigenmarkPhase_eval]
    cases t₁ <;> cases t₀ <;> cases hfx : f x <;> simp
  rw [h0, hphi1]
  cases t₁ <;> cases t₀ <;> cases hfx : f x <;> simp <;> ring

/-- **No-winner prefix standout** (`main.tex:519-522`): when there are no winning states,
every state with prefix `01` or `10` has `7×` the probability of prefixes `00` and `11`. -/
theorem eigenmark_no_winner_prefix_standout {n : ℕ} {f : (Fin n → Bool) → Bool}
    (h0 : ∀ x, f x = false) (x : Fin n → Bool) :
    eigenmarkProb f false true x = 7 / (16 * (2 ^ n : ℝ)) ∧
    eigenmarkProb f true false x = 7 / (16 * (2 ^ n : ℝ)) ∧
    eigenmarkProb f false false x = 1 / (16 * (2 ^ n : ℝ)) ∧
    eigenmarkProb f true true x = 1 / (16 * (2 ^ n : ℝ)) := by
  have hlam : winFrac f = 0 := (winFrac_eq_zero_iff f).mpr h0
  simp [eigenmarkProb_eq, h0 x, hlam]

/-- **Global dominance of winning states under Eigenmarking** (`main.tex:808-809, 869`):
whenever `f x = true`, the marked state `(0, 1, x)` has strictly greater probability than every
state `(t₁, t₀, x')` that is not a marked winner. -/
theorem eigenmark_winner_strictly_dominates {n : ℕ} {f : (Fin n → Bool) → Bool}
    {x : Fin n → Bool} (hx : f x = true)
    (t₁ t₀ : Bool) (x' : Fin n → Bool) (hnot : ¬(t₁ = false ∧ t₀ = true ∧ f x' = true)) :
    eigenmarkProb f t₁ t₀ x' < eigenmarkProb f false true x := by
  have hpos : (0 : ℝ) < 16 * (2 ^ n : ℝ) := by positivity
  have hlam0 : 0 ≤ winFrac f := winFrac_nonneg f
  have hlam1 : winFrac f ≤ 1 := winFrac_le_one f
  rw [eigenmarkProb_eq f false true x, eigenmarkProb_eq f t₁ t₀ x', hx]
  cases t₁ <;> cases t₀ <;> cases hfx' : f x'
  · simp only; exact div_lt_div_of_pos_right (by linarith) hpos
  · simp only; exact div_lt_div_of_pos_right (by linarith) hpos
  · simp only; exact div_lt_div_of_pos_right (by linarith) hpos
  · exact absurd ⟨rfl, rfl, hfx'⟩ hnot
  · simp only; exact div_lt_div_of_pos_right (by linarith) hpos
  · simp only; exact div_lt_div_of_pos_right (by linarith) hpos
  · simp only; exact div_lt_div_of_pos_right (by linarith) hpos
  · simp only; exact div_lt_div_of_pos_right (by linarith) hpos

/-! ### Eigenmarking Marking Factor (`main.tex:595-634`) -/

/-- `w = max C_01` for Eigenmarking on Born probabilities (`main.tex:604`). -/
noncomputable def eigenmarkMax01 {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x => eigenmarkProb f false true x)

/-- `w₀ = max C_10` for Eigenmarking on Born probabilities (`main.tex:605`). -/
noncomputable def eigenmarkMax10 {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x => eigenmarkProb f true false x)

/-- Exact theoretical Eigenmarking factor `M = (w - w₀) / (w + w₀)` (`main.tex:596, 603-609`). -/
noncomputable def eigenmarkFactor {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  markingFactor (eigenmarkMax01 f) (eigenmarkMax10 f)

theorem eigenmarkMax01_of_no_winner {n : ℕ} {f : (Fin n → Bool) → Bool}
    (h0 : ∀ x, f x = false) :
    eigenmarkMax01 f = 7 / (16 * (2 ^ n : ℝ)) := by
  unfold eigenmarkMax01
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro x _
    exact (eigenmark_no_winner_prefix_standout h0 x).1.le
  · exact (eigenmark_no_winner_prefix_standout h0 (allOnes n)).1.ge.trans
      (Finset.le_sup' (fun x => eigenmarkProb f false true x) (Finset.mem_univ _))

theorem eigenmarkMax10_of_no_winner {n : ℕ} {f : (Fin n → Bool) → Bool}
    (h0 : ∀ x, f x = false) :
    eigenmarkMax10 f = 7 / (16 * (2 ^ n : ℝ)) := by
  unfold eigenmarkMax10
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro x _
    exact (eigenmark_no_winner_prefix_standout h0 x).2.1.le
  · exact (eigenmark_no_winner_prefix_standout h0 (allOnes n)).2.1.ge.trans
      (Finset.le_sup' (fun x => eigenmarkProb f true false x) (Finset.mem_univ _))

theorem eigenmarkMax01_of_has_winner {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hW : ∃ x, f x = true) :
    eigenmarkMax01 f = (13 - 6 * winFrac f + 2 * winFrac f ^ 2) / (16 * (2 ^ n : ℝ)) := by
  obtain ⟨x₀, hx₀⟩ := hW
  unfold eigenmarkMax01
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro x _
    by_cases hfx : f x = true
    · simp [eigenmarkProb_eq, hfx]
    · have hlt := eigenmark_winner_strictly_dominates hx₀ false true x (by simp [hfx])
      rw [eigenmarkProb_eq f false true x₀, hx₀] at hlt
      exact hlt.le
  · have hEq : eigenmarkProb f false true x₀ =
        (13 - 6 * winFrac f + 2 * winFrac f ^ 2) / (16 * (2 ^ n : ℝ)) := by
      simp [eigenmarkProb_eq, hx₀]
    exact hEq.ge.trans (Finset.le_sup' (fun x => eigenmarkProb f false true x) (Finset.mem_univ _))

theorem eigenmarkMax10_of_has_nonwinner {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hNW : ∃ x, f x = false) :
    eigenmarkMax10 f = (7 - 2 * winFrac f + 2 * winFrac f ^ 2) / (16 * (2 ^ n : ℝ)) := by
  obtain ⟨x₀, hx₀⟩ := hNW
  have hpos : (0 : ℝ) < 16 * (2 ^ n : ℝ) := by positivity
  unfold eigenmarkMax10
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro x _
    rw [eigenmarkProb_eq]
    cases hfx : f x
    · rfl
    · exact div_le_div_of_nonneg_right (by linarith) hpos.le
  · have hEq : eigenmarkProb f true false x₀ =
        (7 - 2 * winFrac f + 2 * winFrac f ^ 2) / (16 * (2 ^ n : ℝ)) := by
      simp [eigenmarkProb_eq, hx₀]
    exact hEq.ge.trans (Finset.le_sup' (fun x => eigenmarkProb f true false x) (Finset.mem_univ _))

theorem eigenmarkMax10_of_all_winner {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hAll : ∀ x, f x = true) :
    eigenmarkMax10 f = 1 / (16 * (2 ^ n : ℝ)) := by
  have hlam : winFrac f = 1 := (winFrac_eq_one_iff f).mpr hAll
  unfold eigenmarkMax10
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro x _
    rw [eigenmarkProb_eq, hAll x, hlam]
    norm_num
  · have hEq : eigenmarkProb f true false (allOnes n) = 1 / (16 * (2 ^ n : ℝ)) := by
      rw [eigenmarkProb_eq, hAll _, hlam]
      norm_num
    exact hEq.ge.trans (Finset.le_sup' (fun x => eigenmarkProb f true false x) (Finset.mem_univ _))

/-- **No-winner marking factor**: `M = 0` whenever there are no winners (`main.tex:665`). -/
theorem eigenmarkFactor_no_winner {n : ℕ} {f : (Fin n → Bool) → Bool}
    (h0 : ∀ x, f x = false) :
    eigenmarkFactor f = 0 := by
  rw [eigenmarkFactor, eigenmarkMax01_of_no_winner h0, eigenmarkMax10_of_no_winner h0,
    markingFactor_eq]
  simp

/-- **Partial-winner marking factor**: for `1 ≤ m < 2^n`,
`M = (3 - 2λ) / (10 - 4λ + 2λ²)`. -/
theorem eigenmarkFactor_some_winner {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hW : ∃ x, f x = true) (hNW : ∃ x, f x = false) :
    eigenmarkFactor f =
      (3 - 2 * winFrac f) / (10 - 4 * winFrac f + 2 * winFrac f ^ 2) := by
  have hpos : (0 : ℝ) < 16 * (2 ^ n : ℝ) := by positivity
  rw [eigenmarkFactor, eigenmarkMax01_of_has_winner hW, eigenmarkMax10_of_has_nonwinner hNW,
    markingFactor_eq]
  have h1 : (13 - 6 * winFrac f + 2 * winFrac f ^ 2) / (16 * (2 ^ n : ℝ)) -
      (7 - 2 * winFrac f + 2 * winFrac f ^ 2) / (16 * (2 ^ n : ℝ)) =
      (6 - 4 * winFrac f) / (16 * (2 ^ n : ℝ)) := by ring
  have h2 : (13 - 6 * winFrac f + 2 * winFrac f ^ 2) / (16 * (2 ^ n : ℝ)) +
      (7 - 2 * winFrac f + 2 * winFrac f ^ 2) / (16 * (2 ^ n : ℝ)) =
      (20 - 8 * winFrac f + 4 * winFrac f ^ 2) / (16 * (2 ^ n : ℝ)) := by ring
  rw [h1, h2, div_div_div_cancel_right₀ hpos.ne']
  rw [div_eq_div_iff (by nlinarith [sq_nonneg (winFrac f - 1)])
    (by nlinarith [sq_nonneg (winFrac f - 1)])]
  ring

/-- **All-winner marking factor**: `M = 4 / 5` when every state is a winner (`main.tex:665`). -/
theorem eigenmarkFactor_all_winner {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hAll : ∀ x, f x = true) :
    eigenmarkFactor f = 4 / 5 := by
  have hlam : winFrac f = 1 := (winFrac_eq_one_iff f).mpr hAll
  have hpos : (0 : ℝ) < 16 * (2 ^ n : ℝ) := by positivity
  rw [eigenmarkFactor, eigenmarkMax01_of_has_winner ⟨allOnes n, hAll _⟩,
    eigenmarkMax10_of_all_winner hAll, hlam, markingFactor_eq]
  field_simp [hpos.ne']
  norm_num

/-- Whenever at least one winner exists, the Eigenmarking factor is strictly positive
(in fact `≥ 1 / 8`). -/
theorem eigenmarkFactor_ge_one_eighth_of_has_winner {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hW : ∃ x, f x = true) :
    (1 / 8 : ℝ) < eigenmarkFactor f := by
  by_cases hNW : ∃ x, f x = false
  · rw [eigenmarkFactor_some_winner hW hNW]
    have hlam1 : winFrac f < 1 := (winFrac_lt_one_iff f).mpr hNW
    have hlam0 : 0 ≤ winFrac f := winFrac_nonneg f
    have hden : 0 < 10 - 4 * winFrac f + 2 * winFrac f ^ 2 := by
      nlinarith [sq_nonneg (winFrac f - 1)]
    rw [div_lt_div_iff₀ (by norm_num) hden]
    nlinarith [sq_nonneg (1 - winFrac f)]
  · push Not at hNW
    have hAll : ∀ x, f x = true := fun x => Bool.eq_true_of_not_eq_false (hNW x)
    rw [eigenmarkFactor_all_winner hAll]
    norm_num

/-- **Exact no-winner characterization for Eigenmarking**: `M = 0 ↔ ∀ x, f x = false`. -/
theorem eigenmarkFactor_eq_zero_iff_no_winner {n : ℕ} (f : (Fin n → Bool) → Bool) :
    eigenmarkFactor f = 0 ↔ ∀ x : Fin n → Bool, f x = false := by
  constructor
  · intro hM x
    by_contra hne
    have hgt := eigenmarkFactor_ge_one_eighth_of_has_winner ⟨x, Bool.eq_true_of_not_eq_false hne⟩
    linarith
  · exact eigenmarkFactor_no_winner

/-- **Exact positive-winner characterization for Eigenmarking**: `M > 0 ↔ ∃ x, f x = true`. -/
theorem eigenmarkFactor_pos_iff_has_winner {n : ℕ} (f : (Fin n → Bool) → Bool) :
    0 < eigenmarkFactor f ↔ ∃ x : Fin n → Bool, f x = true := by
  constructor
  · intro hpos
    by_contra hno
    push Not at hno
    have h0 : ∀ x, f x = false := fun x => Bool.eq_false_iff.mpr (hno x)
    linarith [eigenmarkFactor_no_winner h0]
  · intro hW
    linarith [eigenmarkFactor_ge_one_eighth_of_has_winner hW]

/-- **Entailment checking via Eigenmarking** (`main.tex:140-146, 486-522`):
`α ⊨ β` holds if and only if the Eigenmarking factor of `entailmentViolation α β` vanishes. -/
theorem eigenmarkFactor_entailment_iff {n : ℕ} (α β : Proposition (Fin n)) :
    eigenmarkFactor (entailmentViolation α β) = 0 ↔ Entails α β := by
  rw [eigenmarkFactor_eq_zero_iff_no_winner, entails_iff_no_winner]

/-! ### Global and Local Winning Margins (`main.tex:681-705, 808-809`) -/

/-- Minimum winning probability `c = min_{x ∈ Ω_w} P(0, 1, x)` (`main.tex:692`). -/
noncomputable def eigenmarkMinWin {n : ℕ} (f : (Fin n → Bool) → Bool)
    (hW : ∃ x, f x = true) : ℝ :=
  (Finset.univ.filter fun x => f x = true).inf'
    (Finset.filter_nonempty_iff.mpr (let ⟨x, hx⟩ := hW; ⟨x, Finset.mem_univ x, hx⟩))
    (fun x => eigenmarkProb f false true x)

/-- Maximum global non-winning probability `c' = max_{(t₁,t₀,x) ∉ Ω_w} P(t₁, t₀, x)`
(`main.tex:695`). -/
noncomputable def eigenmarkMaxGlobalNonWin {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  (Finset.univ.filter fun p : Bool × Bool × (Fin n → Bool) =>
      ¬(p.1 = false ∧ p.2.1 = true ∧ f p.2.2 = true)).sup'
    (Finset.filter_nonempty_iff.mpr ⟨(false, false, allOnes n), Finset.mem_univ _, by simp⟩)
    (fun p => eigenmarkProb f p.1 p.2.1 p.2.2)

/-- Maximum local non-winning probability `c' = max_{x ∉ Ω_w} P(0, 1, x)` within prefix `01`
(`main.tex:698-701`). -/
noncomputable def eigenmarkMaxLocalNonWin {n : ℕ} (f : (Fin n → Bool) → Bool)
    (hNW : ∃ x, f x = false) : ℝ :=
  (Finset.univ.filter fun x => f x = false).sup'
    (Finset.filter_nonempty_iff.mpr (let ⟨x, hx⟩ := hNW; ⟨x, Finset.mem_univ x, hx⟩))
    (fun x => eigenmarkProb f false true x)

/-- Global relative winning margin for Eigenmarking (`main.tex:688-696`). -/
noncomputable def eigenmarkGlobalMargin {n : ℕ} (f : (Fin n → Bool) → Bool)
    (hW : ∃ x, f x = true) : ℝ :=
  winningMargin (eigenmarkMinWin f hW) (eigenmarkMaxGlobalNonWin f)

/-- Local relative winning margin within prefix `01` for Eigenmarking (`main.tex:688-701`). -/
noncomputable def eigenmarkLocalMargin {n : ℕ} (f : (Fin n → Bool) → Bool)
    (hW : ∃ x, f x = true) (hNW : ∃ x, f x = false) : ℝ :=
  winningMargin (eigenmarkMinWin f hW) (eigenmarkMaxLocalNonWin f hNW)

theorem eigenmarkMinWin_eq {n : ℕ} {f : (Fin n → Bool) → Bool} (hW : ∃ x, f x = true) :
    eigenmarkMinWin f hW =
      (13 - 6 * winFrac f + 2 * winFrac f ^ 2) / (16 * (2 ^ n : ℝ)) := by
  obtain ⟨x₀, hx₀⟩ := hW
  unfold eigenmarkMinWin
  apply le_antisymm
  · have hmem : x₀ ∈ Finset.univ.filter fun x => f x = true := by simp [hx₀]
    exact (Finset.inf'_le (fun x => eigenmarkProb f false true x) hmem).trans
      (by simp [eigenmarkProb_eq, hx₀])
  · rw [Finset.le_inf'_iff]
    intro x hx
    have hfx : f x = true := (Finset.mem_filter.mp hx).2
    simp [eigenmarkProb_eq, hfx]

theorem eigenmarkMaxGlobalNonWin_eq {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hNW : ∃ x, f x = false) :
    eigenmarkMaxGlobalNonWin f =
      (7 - 2 * winFrac f + 2 * winFrac f ^ 2) / (16 * (2 ^ n : ℝ)) := by
  obtain ⟨x₀, hx₀⟩ := hNW
  have hpos : (0 : ℝ) < 16 * (2 ^ n : ℝ) := by positivity
  have hlam0 : 0 ≤ winFrac f := winFrac_nonneg f
  unfold eigenmarkMaxGlobalNonWin
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    rintro ⟨t₁, t₀, x⟩ hp
    have hnot : ¬(t₁ = false ∧ t₀ = true ∧ f x = true) := (Finset.mem_filter.mp hp).2
    rw [eigenmarkProb_eq]
    cases t₁ <;> cases t₀ <;> cases hfx : f x
    · exact div_le_div_of_nonneg_right (by linarith) hpos.le
    · exact div_le_div_of_nonneg_right (by linarith) hpos.le
    · exact div_le_div_of_nonneg_right (by linarith) hpos.le
    · exact absurd ⟨rfl, rfl, hfx⟩ hnot
    · exact le_rfl
    · exact div_le_div_of_nonneg_right (by linarith) hpos.le
    · exact div_le_div_of_nonneg_right (by linarith) hpos.le
    · exact div_le_div_of_nonneg_right (by linarith) hpos.le
  · have hmem : (true, false, x₀) ∈
        Finset.univ.filter (fun p : Bool × Bool × (Fin n → Bool) =>
          ¬(p.1 = false ∧ p.2.1 = true ∧ f p.2.2 = true)) := by
      simp
    have hEq : eigenmarkProb f true false x₀ =
        (7 - 2 * winFrac f + 2 * winFrac f ^ 2) / (16 * (2 ^ n : ℝ)) := by
      simp [eigenmarkProb_eq, hx₀]
    exact hEq.ge.trans (Finset.le_sup' (fun p : Bool × Bool × (Fin n → Bool) =>
      eigenmarkProb f p.1 p.2.1 p.2.2) hmem)

theorem eigenmarkMaxLocalNonWin_eq {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hNW : ∃ x, f x = false) :
    eigenmarkMaxLocalNonWin f hNW =
      (7 - 6 * winFrac f + 2 * winFrac f ^ 2) / (16 * (2 ^ n : ℝ)) := by
  obtain ⟨x₀, hx₀⟩ := hNW
  unfold eigenmarkMaxLocalNonWin
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro x hx
    have hfx : f x = false := (Finset.mem_filter.mp hx).2
    simp [eigenmarkProb_eq, hfx]
  · have hmem : x₀ ∈ Finset.univ.filter fun x => f x = false := by simp [hx₀]
    have hEq : eigenmarkProb f false true x₀ =
        (7 - 6 * winFrac f + 2 * winFrac f ^ 2) / (16 * (2 ^ n : ℝ)) := by
      simp [eigenmarkProb_eq, hx₀]
    exact hEq.ge.trans (Finset.le_sup' (fun x => eigenmarkProb f false true x) hmem)

/-- Exact closed form of the Eigenmarking global winning margin for `1 ≤ m < 2^n`. -/
theorem eigenmarkGlobalMargin_eq {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hW : ∃ x, f x = true) (hNW : ∃ x, f x = false) :
    eigenmarkGlobalMargin f hW =
      (6 - 4 * winFrac f) / (7 - 2 * winFrac f + 2 * winFrac f ^ 2) := by
  have hpos : (0 : ℝ) < 16 * (2 ^ n : ℝ) := by positivity
  have hden : 7 - 2 * winFrac f + 2 * winFrac f ^ 2 ≠ 0 := by
    nlinarith [sq_nonneg (winFrac f - 1 / 2)]
  rw [eigenmarkGlobalMargin, eigenmarkMinWin_eq hW, eigenmarkMaxGlobalNonWin_eq hNW,
    winningMargin_eq]
  field_simp [hpos.ne', hden]
  ring

/-- **Strictly positive global winning margin for Eigenmarking** (`main.tex:808-809`):
for every `n` and every nontrivial winning set (`1 ≤ m < 2^n`), `W_global > 0`. -/
theorem eigenmarkGlobalMargin_pos {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hW : ∃ x, f x = true) (hNW : ∃ x, f x = false) :
    0 < eigenmarkGlobalMargin f hW := by
  rw [eigenmarkGlobalMargin_eq hW hNW]
  have hlam1 : winFrac f ≤ 1 := winFrac_le_one f
  apply div_pos
  · linarith
  · nlinarith [sq_nonneg (winFrac f - 1 / 2)]

/-- Exact closed form of the Eigenmarking local winning margin for `1 ≤ m < 2^n`. -/
theorem eigenmarkLocalMargin_eq {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hW : ∃ x, f x = true) (hNW : ∃ x, f x = false) :
    eigenmarkLocalMargin f hW hNW =
      6 / (7 - 6 * winFrac f + 2 * winFrac f ^ 2) := by
  have hpos : (0 : ℝ) < 16 * (2 ^ n : ℝ) := by positivity
  have hden : 7 - 6 * winFrac f + 2 * winFrac f ^ 2 ≠ 0 := by
    nlinarith [sq_nonneg (winFrac f - 3 / 2)]
  rw [eigenmarkLocalMargin, eigenmarkMinWin_eq hW, eigenmarkMaxLocalNonWin_eq hNW,
    winningMargin_eq]
  field_simp [hpos.ne', hden]
  ring

/-- **Strictly positive local winning margin for Eigenmarking** (`main.tex:728, 803-804`). -/
theorem eigenmarkLocalMargin_pos {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hW : ∃ x, f x = true) (hNW : ∃ x, f x = false) :
    0 < eigenmarkLocalMargin f hW hNW := by
  rw [eigenmarkLocalMargin_eq hW hNW]
  apply div_pos (by norm_num)
  nlinarith [sq_nonneg (winFrac f - 3 / 2)]

/-- Worked numerical illustration from `main.tex:610-634`: for `C_01 = [84, 192, 71, 69]`,
`max C_01 = 192`. -/
theorem eigenmark_example_max_c01 :
    (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 4 =>
      match i with | 0 => (84 : ℝ) | 1 => 192 | 2 => 71 | 3 => 69)) = 192 := by
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro i _
    fin_cases i <;> norm_num
  · exact Finset.le_sup' (fun i : Fin 4 =>
      match i with | 0 => (84 : ℝ) | 1 => 192 | 2 => 71 | 3 => 69) (Finset.mem_univ (1 : Fin 4))

end Papers.arxiv_2506_03771
