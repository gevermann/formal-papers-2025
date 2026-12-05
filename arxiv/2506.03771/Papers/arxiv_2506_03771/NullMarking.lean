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
# Eigenmarking with Null Marking (Section 4, Section 5 & Appendix)

Formalization of the **Null marking** scheme (`main.tex:530-540, 636-640, 901-931`) of Tatpong
Katanyukul, *"Toward Entailment Checking: Explore Eigenmarking Search"* (`arXiv:2506.03771`).

## Main definitions

- `NullMarkReg n`: the `(n + 3)`-qubit computational basis `((t₁, t₀, x), y)` (`main.tex:532`).
- `nullmarkPreDiff` and `nullmarkState`: the state before and after `2A - I`, using `U_{f, π/2}`,
  `CR(π/2)` on `(t₀, y)`, and a multi-controlled `π`-phase rotation selecting the null state
  `|1, 0, 1…1⟩` (`main.tex:530-534`).
- `nullmarkProb`, `nullmarkFactor`, `nullmarkGlobalMargin`, `nullmarkLocalMargin`:
  Born-rule marginal probabilities, marking factor (`w = max C_01`, `w₀ = C_{101…1}`), and
  global/local winning margins (`main.tex:636-640, 681-705`).

## Main results

- `nullmarkProb_prefix11_eq_prefix01`: states with prefix `11` identically mirror states with
  prefix `01` (`main.tex:903-904`).
- `nullmark_no_winner_null_dominates` and `nullmarkFactor_no_winner`: in the no-winner case,
  `|1, 0, 1…1⟩` strictly stands out over every other state (`main.tex:908-909`) and
  `M = -(4 N² - N) / (10 N² - 5 N + 1) < 0` (giving `-20 / 47 ≈ -0.4255` at `n = 2`).
- `nullmark_null_suppressed_of_allOnes_win` and `nullmarkFactor_pos_of_allOnes_win`: when
  `1…1` is a winner, the null state `|1, 0, 1…1⟩` is strictly suppressed below every winning
  state in prefix `01` (`main.tex:915-917`).
- `nullmarkFactor_neg_iff_no_winner` and `nullmarkFactor_entailment_iff`:
  `M < 0 ↔ α ⊨ β` for every `n`.
- `nullmarkLocalMargin_pos` and `nullmarkGlobalMargin_eq_zero`: the local winning margin is
  strictly positive for every nontrivial winning set, while the global winning margin vanishes
  identically due to prefix-`11` mirroring (`main.tex:729, 808-809`).
-/

public section

namespace Papers.arxiv_2506_03771

open Complex Finset Matrix Real Cslib.Quantum Cslib.Logic.PL

/-- Computational basis `((t₁, t₀, x), y)` of the `(n + 3)`-qubit register for Null marking
(`main.tex:532`). -/
abbrev NullMarkReg (n : ℕ) := (Bool × Bool × (Fin n → Bool)) × Bool

theorem card_nullMarkReg (n : ℕ) : Fintype.card (NullMarkReg n) = 8 * 2 ^ n := by
  simp [NullMarkReg, Fintype.card_fin, Fintype.card_bool]
  ring

/-! ### Circuit Evolution of Null Marking (`main.tex:530-534`) -/

/-- Phase factor `φ(t₁, t₀, x, y)` imparted by `U_{f, π/2}`, `CR(π/2)` on `(t₀, y)`, and the
multi-controlled `π`-phase rotation on `|1, 0, 1…1⟩` (`main.tex:530-534`). -/
noncomputable def nullmarkPhase {n : ℕ} (f : (Fin n → Bool) → Bool) (p : NullMarkReg n) : ℂ :=
  let t₁ := p.1.1
  let t₀ := p.1.2.1
  let x := p.1.2.2
  let y := p.2
  (if f x && y then phaseRotMatrix (Real.pi / 2) true true else 1) *
    ctrlPhaseRot (Real.pi / 2) (t₀, y) (t₀, y) *
    (if (t₁, t₀, x) = (true, false, allOnes n) ∧ y = true then
      phaseRotMatrix Real.pi true true
    else 1)

theorem nullmarkPhase_norm {n : ℕ} (f : (Fin n → Bool) → Bool) (p : NullMarkReg n) :
    ‖nullmarkPhase f p‖ = 1 := by
  rcases p with ⟨⟨t₁, t₀, x⟩, y⟩
  unfold nullmarkPhase
  rw [norm_mul, norm_mul, norm_ctrlPhaseRot_diag, mul_one]
  have h1 : ‖if f x && y then phaseRotMatrix (Real.pi / 2) true true else 1‖ = 1 := by
    split_ifs
    · rw [phaseRotMatrix_pi_div_two_true_true, Complex.norm_I]
    · exact norm_one
  have h3 : ‖if (t₁, t₀, x) = (true, false, allOnes n) ∧ y = true then
      phaseRotMatrix Real.pi true true else 1‖ = 1 := by
    split_ifs
    · rw [phaseRotMatrix_true_true, Complex.exp_pi_mul_I, norm_neg, norm_one]
    · exact norm_one
  rw [h1, h3, one_mul]

theorem nullmarkPhase_eval {n : ℕ} (f : (Fin n → Bool) → Bool)
    (t₁ t₀ : Bool) (x : Fin n → Bool) (y : Bool) :
    nullmarkPhase f ((t₁, t₀, x), y) =
      if y = false then 1
      else (if f x then Complex.I else 1) *
        (if t₀ then Complex.I else 1) *
        (if t₁ = true ∧ t₀ = false ∧ x = allOnes n then -1 else 1) := by
  have hpi : Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I := by
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have hpiFull : phaseRotMatrix Real.pi true true = -1 := by
    rw [phaseRotMatrix_true_true, Complex.exp_pi_mul_I]
  unfold nullmarkPhase
  cases y
  · simp [ctrlPhaseRot_apply]
  · simp only [Bool.true_eq_false, ite_false, Bool.and_true, phaseRotMatrix_pi_div_two_true_true,
      ctrlPhaseRot_apply, ite_true, hpi, hpiFull, Prod.mk.injEq, and_true]

/-- State before inversion about the mean in Null marking. -/
noncomputable def nullmarkPreDiff {n : ℕ} (f : (Fin n → Bool) → Bool) :
    EuclideanSpace ℂ (NullMarkReg n) :=
  WithLp.toLp 2 fun p => nullmarkPhase f p * (uniformState (NullMarkReg n)).ofLp p

/-- Final Null marking state `|ψ_final⟩ = (2A - I)|ψ_pre⟩` before measurement. -/
noncomputable def nullmarkState {n : ℕ} (f : (Fin n → Bool) → Bool) :
    EuclideanSpace ℂ (NullMarkReg n) :=
  inversionAboutMean (NullMarkReg n) (nullmarkPreDiff f)

theorem norm_nullmarkPreDiff {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ‖nullmarkPreDiff f‖ = 1 := by
  have hsq : ‖nullmarkPreDiff f‖ ^ 2 = ‖uniformState (NullMarkReg n)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun p _ => ?_
    change ‖nullmarkPhase f p * (uniformState (NullMarkReg n)).ofLp p‖ ^ 2 = _
    rw [norm_mul, nullmarkPhase_norm, one_mul]
  rw [norm_uniformState] at hsq
  nlinarith [norm_nonneg (nullmarkPreDiff f)]

theorem norm_nullmarkState {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ‖nullmarkState f‖ = 1 := by
  rw [nullmarkState, norm_inversionAboutMean, norm_nullmarkPreDiff]

/-- Real indicator `b = 1` if `f(1…1) = true`, else `0`. -/
def allOnesWinBit {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  if f (allOnes n) then 1 else 0

/-- Real part `x_r = (3N - 2m - (1 - b)) / (2N)` of `2μ` for Null marking. -/
noncomputable def nullmarkTwoMuRe {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  (3 * (2 ^ n : ℝ) - 2 * (winCount f : ℝ) - (1 - allOnesWinBit f)) / (2 * (2 ^ n : ℝ))

/-- Imaginary part `y_i = (N - b) / (2N)` of `2μ` for Null marking. -/
noncomputable def nullmarkTwoMuIm {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  ((2 ^ n : ℝ) - allOnesWinBit f) / (2 * (2 ^ n : ℝ))

/-- Sum of all `8 · 2^n` Null marking phases equals
`(6N - 4m - 2(1 - b)) + (2N - 2b) i`. -/
theorem sum_nullmarkPhase {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∑ p : NullMarkReg n, nullmarkPhase f p =
      ((6 * (2 ^ n : ℝ) - 4 * (winCount f : ℝ) - 2 * (1 - allOnesWinBit f) : ℝ) : ℂ) +
        ((2 * (2 ^ n : ℝ) - 2 * allOnesWinBit f : ℝ) : ℂ) * Complex.I := by
  rw [Fintype.sum_prod_type]
  have hy : ∀ a : Bool × Bool × (Fin n → Bool),
      ∑ y : Bool, nullmarkPhase f (a, y) =
        nullmarkPhase f (a, false) + nullmarkPhase f (a, true) := fun a => by
    rw [Fintype.sum_bool, add_comm]
  simp_rw [hy, Finset.sum_add_distrib]
  have h0 : ∑ a : Bool × Bool × (Fin n → Bool), nullmarkPhase f (a, false) =
      4 * (2 ^ n : ℂ) := by
    have hconst : ∀ a : Bool × Bool × (Fin n → Bool), nullmarkPhase f (a, false) = 1 := by
      rintro ⟨t₁, t₀, x⟩
      simp [nullmarkPhase_eval]
    simp [hconst, Fintype.card_fin, Fintype.card_bool]
    ring
  have h1 : ∑ a : Bool × Bool × (Fin n → Bool), nullmarkPhase f (a, true) =
      ((2 * (2 ^ n : ℝ) - 4 * (winCount f : ℝ) - 2 * (1 - allOnesWinBit f) : ℝ) : ℂ) +
        ((2 * (2 ^ n : ℝ) - 2 * allOnesWinBit f : ℝ) : ℂ) * Complex.I := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, nullmarkPhase_eval, Bool.true_eq_false, Bool.false_eq_true,
      ite_false, ite_true, true_and, false_and, mul_one]
    have h10 : ∑ x : Fin n → Bool,
        (if f x then Complex.I else 1) * (if x = allOnes n then (-1 : ℂ) else 1) =
        (∑ x : Fin n → Bool, (if f x then Complex.I else 1)) -
          2 * (if f (allOnes n) then Complex.I else 1) := by
      have hdiff : ∀ x : Fin n → Bool,
          (if f x then Complex.I else 1) * (if x = allOnes n then (-1 : ℂ) else 1) =
            (if f x then Complex.I else 1) -
              if x = allOnes n then 2 * (if f (allOnes n) then Complex.I else 1) else 0 := by
        intro x
        by_cases hx : x = allOnes n
        · subst hx
          cases f (allOnes n) <;> simp <;> ring
        · simp [hx]
      simp_rw [hdiff, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hpair : ∀ x : Fin n → Bool,
        (if f x then Complex.I else 1) * Complex.I = if f x then (-1 : ℂ) else Complex.I := by
      intro x
      cases f x <;> simp
    simp_rw [h10, hpair]
    rw [sum_if_win f (-1) Complex.I, sum_if_win f Complex.I 1, Nat.cast_sub (winCount_le f)]
    unfold allOnesWinBit
    cases f (allOnes n) <;> push_cast <;> simp <;> ring
  rw [h0, h1]
  push_cast
  ring

/-- Exact amplitude of `nullmarkState f` on every basis state `p`. -/
theorem nullmarkState_apply {n : ℕ} (f : (Fin n → Bool) → Bool) (p : NullMarkReg n) :
    (nullmarkState f).ofLp p =
      (((nullmarkTwoMuRe f : ℂ) + (nullmarkTwoMuIm f : ℂ) * Complex.I) -
        nullmarkPhase f p) * (((Real.sqrt (8 * 2 ^ n))⁻¹ : ℝ) : ℂ) := by
  have hN0 : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  rw [nullmarkState, inversionAboutMean_apply, card_nullMarkReg]
  change 2 * (((8 * 2 ^ n : ℕ) : ℂ)⁻¹ *
      ∑ q : NullMarkReg n, nullmarkPhase f q * (uniformState (NullMarkReg n)).ofLp q) -
      nullmarkPhase f p * (uniformState (NullMarkReg n)).ofLp p = _
  simp only [uniformState_apply, card_nullMarkReg, ← Finset.sum_mul, sum_nullmarkPhase]
  have hscale :
      2 * (((8 * 2 ^ n : ℕ) : ℂ)⁻¹ *
        (((6 * (2 ^ n : ℝ) - 4 * (winCount f : ℝ) - 2 * (1 - allOnesWinBit f) : ℝ) : ℂ) +
          ((2 * (2 ^ n : ℝ) - 2 * allOnesWinBit f : ℝ) : ℂ) * Complex.I)) =
      (nullmarkTwoMuRe f : ℂ) + (nullmarkTwoMuIm f : ℂ) * Complex.I := by
    unfold nullmarkTwoMuRe nullmarkTwoMuIm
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
        ((((6 * (2 ^ n : ℝ) - 4 * (winCount f : ℝ) - 2 * (1 - allOnesWinBit f) : ℝ) : ℂ) +
          ((2 * (2 ^ n : ℝ) - 2 * allOnesWinBit f : ℝ) : ℂ) * Complex.I) *
          (((Real.sqrt (8 * 2 ^ n))⁻¹ : ℝ) : ℂ))) -
        nullmarkPhase f p * (((Real.sqrt (8 * 2 ^ n))⁻¹ : ℝ) : ℂ)
      = (2 * (((8 * 2 ^ n : ℕ) : ℂ)⁻¹ *
          (((6 * (2 ^ n : ℝ) - 4 * (winCount f : ℝ) - 2 * (1 - allOnesWinBit f) : ℝ) : ℂ) +
            ((2 * (2 ^ n : ℝ) - 2 * allOnesWinBit f : ℝ) : ℂ) * Complex.I))) *
          (((Real.sqrt (8 * 2 ^ n))⁻¹ : ℝ) : ℂ) -
        nullmarkPhase f p * (((Real.sqrt (8 * 2 ^ n))⁻¹ : ℝ) : ℂ) := by ring
    _ = (((nullmarkTwoMuRe f : ℂ) + (nullmarkTwoMuIm f : ℂ) * Complex.I) -
          nullmarkPhase f p) * (((Real.sqrt (8 * 2 ^ n))⁻¹ : ℝ) : ℂ) := by
        rw [hscale, sub_mul]

/-! ### Marginal Probabilities, Mirroring, and Exact Analysis (`main.tex:636-640, 901-931`) -/

/-- Marginal Born probability `P(t₁, t₀, x)` under Null marking. -/
noncomputable def nullmarkProb {n : ℕ} (f : (Fin n → Bool) → Bool)
    (t₁ t₀ : Bool) (x : Fin n → Bool) : ℝ :=
  ancillaMarginalProb (nullmarkState f) (t₁, t₀, x)

theorem nullmarkProb_nonneg {n : ℕ} (f : (Fin n → Bool) → Bool)
    (t₁ t₀ : Bool) (x : Fin n → Bool) :
    0 ≤ nullmarkProb f t₁ t₀ x :=
  ancillaMarginalProb_nonneg _ _

private theorem norm_sq_nullmark_term (n : ℕ) (xr yi a b : ℝ) :
    ‖(((xr : ℂ) + (yi : ℂ) * Complex.I) - ((a : ℂ) + (b : ℂ) * Complex.I)) *
      (((Real.sqrt (8 * 2 ^ n))⁻¹ : ℝ) : ℂ)‖ ^ 2 =
      ((xr - a) ^ 2 + (yi - b) ^ 2) / (8 * (2 ^ n : ℝ)) := by
  have hpos : (0 : ℝ) < 8 * (2 ^ n : ℝ) := by positivity
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt hpos.le, Complex.sq_norm, Complex.normSq_apply]
  have hre : (((xr : ℂ) + (yi : ℂ) * Complex.I) - ((a : ℂ) + (b : ℂ) * Complex.I)).re =
      xr - a := by
    simp
  have him : (((xr : ℂ) + (yi : ℂ) * Complex.I) - ((a : ℂ) + (b : ℂ) * Complex.I)).im =
      yi - b := by
    simp
  rw [hre, him, div_eq_mul_inv]
  ring

/-- General marginal probability formula for Null marking in terms of `x_r`, `y_i`, and the
`y = 1` phase `a + b i`. -/
private theorem nullmarkProb_of_phase {n : ℕ} (f : (Fin n → Bool) → Bool)
    (t₁ t₀ : Bool) (x : Fin n → Bool) (a b : ℝ)
    (hph : nullmarkPhase f ((t₁, t₀, x), true) = (a : ℂ) + (b : ℂ) * Complex.I) :
    nullmarkProb f t₁ t₀ x =
      ((nullmarkTwoMuRe f - 1) ^ 2 + nullmarkTwoMuIm f ^ 2 +
        (nullmarkTwoMuRe f - a) ^ 2 + (nullmarkTwoMuIm f - b) ^ 2) / (8 * (2 ^ n : ℝ)) := by
  have h1 : (1 : ℂ) = ((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I := by simp
  unfold nullmarkProb
  rw [ancillaMarginalProb_eq, nullmarkState_apply, nullmarkState_apply]
  have h0 : nullmarkPhase f ((t₁, t₀, x), false) = 1 := by simp [nullmarkPhase_eval]
  rw [h0, h1, hph, norm_sq_nullmark_term, norm_sq_nullmark_term]
  ring

/-- **Prefix-`11` mirrors prefix-`01`** (`main.tex:903-904`): for every `n`, every oracle `f`,
and every input `x`, `P(1, 1, x) = P(0, 1, x)`. -/
theorem nullmarkProb_prefix11_eq_prefix01 {n : ℕ} (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) :
    nullmarkProb f true true x = nullmarkProb f false true x := by
  unfold nullmarkProb
  rw [ancillaMarginalProb_eq, ancillaMarginalProb_eq, nullmarkState_apply, nullmarkState_apply,
    nullmarkState_apply, nullmarkState_apply]
  have h0 : nullmarkPhase f ((true, true, x), false) =
      nullmarkPhase f ((false, true, x), false) := by
    simp [nullmarkPhase_eval]
  have h1 : nullmarkPhase f ((true, true, x), true) =
      nullmarkPhase f ((false, true, x), true) := by
    simp [nullmarkPhase_eval]
  rw [h0, h1]

theorem nullmarkProb_01_win {n : ℕ} {f : (Fin n → Bool) → Bool} {x : Fin n → Bool}
    (hx : f x = true) :
    nullmarkProb f false true x =
      ((nullmarkTwoMuRe f - 1) ^ 2 + nullmarkTwoMuIm f ^ 2 +
        (nullmarkTwoMuRe f + 1) ^ 2 + nullmarkTwoMuIm f ^ 2) / (8 * (2 ^ n : ℝ)) := by
  have hph : nullmarkPhase f ((false, true, x), true) =
      ((-1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I := by
    simp [nullmarkPhase_eval, hx]
  simpa [sub_neg_eq_add] using nullmarkProb_of_phase f false true x (-1) 0 hph

theorem nullmarkProb_01_nonwin {n : ℕ} {f : (Fin n → Bool) → Bool} {x : Fin n → Bool}
    (hx : f x = false) :
    nullmarkProb f false true x =
      ((nullmarkTwoMuRe f - 1) ^ 2 + nullmarkTwoMuIm f ^ 2 +
        nullmarkTwoMuRe f ^ 2 + (nullmarkTwoMuIm f - 1) ^ 2) / (8 * (2 ^ n : ℝ)) := by
  have hph : nullmarkPhase f ((false, true, x), true) =
      ((0 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I := by
    simp [nullmarkPhase_eval, hx]
  simpa using nullmarkProb_of_phase f false true x 0 1 hph

theorem nullmarkProb_nullState_of_false {n : ℕ} {f : (Fin n → Bool) → Bool}
    (h1 : f (allOnes n) = false) :
    nullmarkProb f true false (allOnes n) =
      ((nullmarkTwoMuRe f - 1) ^ 2 + nullmarkTwoMuIm f ^ 2 +
        (nullmarkTwoMuRe f + 1) ^ 2 + nullmarkTwoMuIm f ^ 2) / (8 * (2 ^ n : ℝ)) := by
  have hph : nullmarkPhase f ((true, false, allOnes n), true) =
      ((-1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I := by
    simp [nullmarkPhase_eval, h1]
  simpa [sub_neg_eq_add] using nullmarkProb_of_phase f true false (allOnes n) (-1) 0 hph

theorem nullmarkProb_nullState_of_true {n : ℕ} {f : (Fin n → Bool) → Bool}
    (h1 : f (allOnes n) = true) :
    nullmarkProb f true false (allOnes n) =
      ((nullmarkTwoMuRe f - 1) ^ 2 + nullmarkTwoMuIm f ^ 2 +
        nullmarkTwoMuRe f ^ 2 + (nullmarkTwoMuIm f + 1) ^ 2) / (8 * (2 ^ n : ℝ)) := by
  have hph : nullmarkPhase f ((true, false, allOnes n), true) =
      ((0 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I := by
    simp [nullmarkPhase_eval, h1]
  simpa [sub_neg_eq_add] using nullmarkProb_of_phase f true false (allOnes n) 0 (-1) hph

theorem nullmarkProb_nonnull_00_or_10 {n : ℕ} (f : (Fin n → Bool) → Bool)
    (t₁ : Bool) (x : Fin n → Bool) (hne : ¬(t₁ = true ∧ x = allOnes n)) :
    nullmarkProb f t₁ false x =
      if f x then
        ((nullmarkTwoMuRe f - 1) ^ 2 + nullmarkTwoMuIm f ^ 2 +
          nullmarkTwoMuRe f ^ 2 + (nullmarkTwoMuIm f - 1) ^ 2) / (8 * (2 ^ n : ℝ))
      else
        (2 * (nullmarkTwoMuRe f - 1) ^ 2 + 2 * nullmarkTwoMuIm f ^ 2) / (8 * (2 ^ n : ℝ)) := by
  cases hfx : f x
  · have hph : nullmarkPhase f ((t₁, false, x), true) =
        ((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I := by
      simp [nullmarkPhase_eval, hfx, hne]
    have h := nullmarkProb_of_phase f t₁ false x 1 0 hph
    simp only [Bool.false_eq_true, ite_false]
    rw [h]
    ring
  · have hph : nullmarkPhase f ((t₁, false, x), true) =
        ((0 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I := by
      simp [nullmarkPhase_eval, hfx, hne]
    simpa using nullmarkProb_of_phase f t₁ false x 0 1 hph

/-- Fundamental positivity of `x_r + y_i = (4N - 2m - 1) / (2N) > 0` for all `n` and `f`. -/
private theorem nullmarkTwoMu_sum_pos {n : ℕ} (f : (Fin n → Bool) → Bool) :
    0 < nullmarkTwoMuRe f + nullmarkTwoMuIm f := by
  unfold nullmarkTwoMuRe nullmarkTwoMuIm
  have hNpos : (0 : ℝ) < 2 ^ n := by positivity
  have hm : (winCount f : ℝ) ≤ 2 ^ n := by exact_mod_cast winCount_le f
  have hN1 : (1 : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.one_le_pow n 2 (by norm_num)
  rw [← add_div]
  apply div_pos _ (by positivity)
  linarith

/-- Fundamental positivity of `x_r - y_i = (2N - 2m + 1) / (2N) > 0` when `f(1…1) = true`. -/
private theorem nullmarkTwoMu_sub_pos_of_true {n : ℕ} {f : (Fin n → Bool) → Bool}
    (h1 : f (allOnes n) = true) :
    0 < nullmarkTwoMuRe f - nullmarkTwoMuIm f := by
  unfold nullmarkTwoMuRe nullmarkTwoMuIm allOnesWinBit
  simp only [h1, ite_true]
  have hm : (winCount f : ℝ) ≤ 2 ^ n := by exact_mod_cast winCount_le f
  rw [← sub_div]
  apply div_pos _ (by positivity)
  linarith

/-- Fundamental positivity of `x_r > 0` for Null marking. -/
private theorem nullmarkTwoMuRe_pos {n : ℕ} (f : (Fin n → Bool) → Bool) :
    0 < nullmarkTwoMuRe f := by
  unfold nullmarkTwoMuRe allOnesWinBit
  have hm : (winCount f : ℝ) ≤ 2 ^ n := by exact_mod_cast winCount_le f
  have hN1 : (1 : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.one_le_pow n 2 (by norm_num)
  apply div_pos _ (by positivity)
  cases h : f (allOnes n)
  · have hlt : (winCount f : ℝ) ≤ (2 ^ n : ℝ) - 1 := by
      have hnat : winCount f < 2 ^ n := (winCount_lt_pow_iff f).mpr ⟨allOnes n, h⟩
      have hle : winCount f + 1 ≤ 2 ^ n := hnat
      have hcast : (winCount f : ℝ) + 1 ≤ (2 ^ n : ℝ) := by exact_mod_cast hle
      linarith
    simp only [Bool.false_eq_true, ite_false]
    linarith
  · simp only [ite_true]
    linarith

/-- Every winning state in prefix `01` has strictly higher probability than every non-winning
state in prefix `01`. -/
theorem nullmarkProb_01_win_gt_nonwin {n : ℕ} {f : (Fin n → Bool) → Bool}
    {x x' : Fin n → Bool} (hx : f x = true) (hx' : f x' = false) :
    nullmarkProb f false true x' < nullmarkProb f false true x := by
  rw [nullmarkProb_01_win hx, nullmarkProb_01_nonwin hx']
  apply div_lt_div_of_pos_right _ (by positivity)
  have hpos := nullmarkTwoMu_sum_pos f
  linarith

/-- **Null-state suppression when `1…1` is a winner** (`main.tex:915-917`): if `f(1…1) = true`,
every winning state in prefix `01` strictly exceeds the null state `|1, 0, 1…1⟩`. -/
theorem nullmark_null_suppressed_of_allOnes_win {n : ℕ} {f : (Fin n → Bool) → Bool}
    (h1 : f (allOnes n) = true) {x : Fin n → Bool} (hx : f x = true) :
    nullmarkProb f true false (allOnes n) < nullmarkProb f false true x := by
  rw [nullmarkProb_01_win hx, nullmarkProb_nullState_of_true h1]
  apply div_lt_div_of_pos_right _ (by positivity)
  have hpos := nullmarkTwoMu_sub_pos_of_true h1
  linarith

/-- Every state in the register has probability `≤` a winning state in prefix `01`. -/
theorem nullmarkProb_le_win {n : ℕ} {f : (Fin n → Bool) → Bool}
    {x : Fin n → Bool} (hx : f x = true) (t₁ t₀ : Bool) (x' : Fin n → Bool) :
    nullmarkProb f t₁ t₀ x' ≤ nullmarkProb f false true x := by
  have hpos : (0 : ℝ) < 8 * (2 ^ n : ℝ) := by positivity
  cases t₀
  · by_cases hnull : t₁ = true ∧ x' = allOnes n
    · obtain ⟨rfl, rfl⟩ := hnull
      cases h1 : f (allOnes n)
      · rw [nullmarkProb_nullState_of_false h1, nullmarkProb_01_win hx]
      · exact (nullmark_null_suppressed_of_allOnes_win h1 hx).le
    · rw [nullmarkProb_nonnull_00_or_10 f t₁ x' hnull, nullmarkProb_01_win hx]
      cases f x'
      · simp only [Bool.false_eq_true, ite_false]
        apply div_le_div_of_nonneg_right _ hpos.le
        have hre := nullmarkTwoMuRe_pos f
        nlinarith
      · simp only [ite_true]
        apply div_le_div_of_nonneg_right _ hpos.le
        have hsum := nullmarkTwoMu_sum_pos f
        linarith
  · cases t₁
    · cases hx' : f x'
      · exact (nullmarkProb_01_win_gt_nonwin hx hx').le
      · rw [nullmarkProb_01_win hx, nullmarkProb_01_win hx']
    · rw [nullmarkProb_prefix11_eq_prefix01]
      cases hx' : f x'
      · exact (nullmarkProb_01_win_gt_nonwin hx hx').le
      · rw [nullmarkProb_01_win hx, nullmarkProb_01_win hx']

/-- **No-winner null-state dominance** (`main.tex:908-909`): when there are no winners,
the null state `|1, 0, 1…1⟩` has strictly higher probability than every other state. -/
theorem nullmark_no_winner_null_dominates {n : ℕ} {f : (Fin n → Bool) → Bool}
    (h0 : ∀ x, f x = false) (t₁ t₀ : Bool) (x : Fin n → Bool)
    (hne : (t₁, t₀, x) ≠ (true, false, allOnes n)) :
    nullmarkProb f t₁ t₀ x < nullmarkProb f true false (allOnes n) := by
  have hpos : (0 : ℝ) < 8 * (2 ^ n : ℝ) := by positivity
  rw [nullmarkProb_nullState_of_false (h0 (allOnes n))]
  cases t₀
  · have hne' : ¬(t₁ = true ∧ x = allOnes n) := by
      rintro ⟨rfl, rfl⟩
      exact hne rfl
    rw [nullmarkProb_nonnull_00_or_10 f t₁ x hne', h0 x]
    simp only [Bool.false_eq_true, ite_false]
    apply div_lt_div_of_pos_right _ hpos
    have hre := nullmarkTwoMuRe_pos f
    nlinarith
  · have h01 : nullmarkProb f t₁ true x = nullmarkProb f false true x := by
      cases t₁
      · rfl
      · exact nullmarkProb_prefix11_eq_prefix01 f x
    rw [h01, nullmarkProb_01_nonwin (h0 x)]
    apply div_lt_div_of_pos_right _ hpos
    have hsum := nullmarkTwoMu_sum_pos f
    linarith

/-! ### Null Marking Factor and Winning Margins (`main.tex:636-640, 681-705`) -/

/-- `w = max C_01` for Null marking (`main.tex:637`). -/
noncomputable def nullmarkMax01 {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x => nullmarkProb f false true x)

/-- Exact theoretical Null marking factor `M = (w - w₀) / (w + w₀)` with
`w = max C_01` and `w₀ = C_{101…1}` (`main.tex:636-640`). -/
noncomputable def nullmarkFactor {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  markingFactor (nullmarkMax01 f) (nullmarkProb f true false (allOnes n))

theorem nullmarkMax01_of_no_winner {n : ℕ} {f : (Fin n → Bool) → Bool}
    (h0 : ∀ x, f x = false) :
    nullmarkMax01 f =
      ((nullmarkTwoMuRe f - 1) ^ 2 + nullmarkTwoMuIm f ^ 2 +
        nullmarkTwoMuRe f ^ 2 + (nullmarkTwoMuIm f - 1) ^ 2) / (8 * (2 ^ n : ℝ)) := by
  unfold nullmarkMax01
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro x _
    rw [nullmarkProb_01_nonwin (h0 x)]
  · exact (nullmarkProb_01_nonwin (h0 (allOnes n))).ge.trans
      (Finset.le_sup' (fun x => nullmarkProb f false true x) (Finset.mem_univ _))

theorem nullmarkMax01_of_has_winner {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hW : ∃ x, f x = true) :
    nullmarkMax01 f =
      ((nullmarkTwoMuRe f - 1) ^ 2 + nullmarkTwoMuIm f ^ 2 +
        (nullmarkTwoMuRe f + 1) ^ 2 + nullmarkTwoMuIm f ^ 2) / (8 * (2 ^ n : ℝ)) := by
  obtain ⟨x₀, hx₀⟩ := hW
  unfold nullmarkMax01
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro x _
    exact (nullmarkProb_le_win hx₀ false true x).trans (nullmarkProb_01_win hx₀).le
  · exact (nullmarkProb_01_win hx₀).ge.trans
      (Finset.le_sup' (fun x => nullmarkProb f false true x) (Finset.mem_univ _))

/-- **Exact closed form of Null marking factor in the no-winner case** (`main.tex:666`):
`M = -(4N² - N) / (10N² - 5N + 1) < 0` with `N = 2^n`. -/
theorem nullmarkFactor_no_winner {n : ℕ} {f : (Fin n → Bool) → Bool}
    (h0 : ∀ x, f x = false) :
    nullmarkFactor f =
      -((4 * ((2 ^ n : ℝ) ^ 2) - (2 ^ n : ℝ)) /
        (10 * ((2 ^ n : ℝ) ^ 2) - 5 * (2 ^ n : ℝ) + 1)) := by
  have hNpos : (0 : ℝ) < 2 ^ n := by positivity
  have hN1 : (1 : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.one_le_pow n 2 (by norm_num)
  set N : ℝ := (2 ^ n : ℝ)
  have hm : winCount f = 0 := (winCount_eq_zero_iff f).mpr h0
  have hb : allOnesWinBit f = 0 := by simp [allOnesWinBit, h0 (allOnes n)]
  have hxr : nullmarkTwoMuRe f = (3 * N - 1) / (2 * N) := by
    unfold nullmarkTwoMuRe
    rw [hm, hb]
    simp [N]
  have hyi : nullmarkTwoMuIm f = 1 / 2 := by
    unfold nullmarkTwoMuIm
    rw [hb]
    field_simp [hNpos.ne']
    ring
  have hmax : nullmarkMax01 f = (6 * N ^ 2 - 4 * N + 1) / (16 * N ^ 3) := by
    rw [nullmarkMax01_of_no_winner h0, hxr, hyi]
    field_simp [hNpos.ne']
    ring
  have hnull : nullmarkProb f true false (allOnes n) = (14 * N ^ 2 - 6 * N + 1) / (16 * N ^ 3) := by
    rw [nullmarkProb_nullState_of_false (h0 (allOnes n)), hxr, hyi]
    field_simp [hNpos.ne']
    ring
  rw [nullmarkFactor, hmax, hnull, markingFactor_eq]
  have hsub : (6 * N ^ 2 - 4 * N + 1) / (16 * N ^ 3) - (14 * N ^ 2 - 6 * N + 1) / (16 * N ^ 3) =
      -(8 * N ^ 2 - 2 * N) / (16 * N ^ 3) := by ring
  have hadd : (6 * N ^ 2 - 4 * N + 1) / (16 * N ^ 3) + (14 * N ^ 2 - 6 * N + 1) / (16 * N ^ 3) =
      (20 * N ^ 2 - 10 * N + 2) / (16 * N ^ 3) := by ring
  rw [hsub, hadd, div_div_div_cancel_right₀ (by positivity), neg_div]
  congr 1
  rw [div_eq_div_iff (by nlinarith) (by nlinarith)]
  ring

theorem nullmarkFactor_no_winner_neg {n : ℕ} {f : (Fin n → Bool) → Bool}
    (h0 : ∀ x, f x = false) :
    nullmarkFactor f < 0 := by
  rw [nullmarkFactor_no_winner h0, neg_lt_zero]
  have hN1 : (1 : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.one_le_pow n 2 (by norm_num)
  apply div_pos <;> nlinarith

/-- When at least one winner exists and `1…1` is not a winner, `M = 0`. -/
theorem nullmarkFactor_of_has_winner_not_allOnes {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hW : ∃ x, f x = true) (h1 : f (allOnes n) = false) :
    nullmarkFactor f = 0 := by
  rw [nullmarkFactor, nullmarkMax01_of_has_winner hW, nullmarkProb_nullState_of_false h1,
    markingFactor_eq]
  simp

/-- When `1…1` is a winner, the Null marking factor is strictly positive (`main.tex:915-917`). -/
theorem nullmarkFactor_pos_of_allOnes_win {n : ℕ} {f : (Fin n → Bool) → Bool}
    (h1 : f (allOnes n) = true) :
    0 < nullmarkFactor f := by
  have hW : ∃ x, f x = true := ⟨allOnes n, h1⟩
  have hlt : nullmarkProb f true false (allOnes n) < nullmarkMax01 f := by
    have hsup := nullmark_null_suppressed_of_allOnes_win h1 h1
    rw [nullmarkMax01_of_has_winner hW, ← nullmarkProb_01_win h1]
    exact hsup
  have hsum : 0 < nullmarkMax01 f + nullmarkProb f true false (allOnes n) := by
    have hnn := nullmarkProb_nonneg f true false (allOnes n)
    linarith
  exact (markingFactor_pos_iff hsum).mpr hlt

theorem nullmarkFactor_nonneg_of_has_winner {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hW : ∃ x, f x = true) :
    0 ≤ nullmarkFactor f := by
  cases h1 : f (allOnes n)
  · rw [nullmarkFactor_of_has_winner_not_allOnes hW h1]
  · exact (nullmarkFactor_pos_of_allOnes_win h1).le

/-- **Exact no-winner characterization for Null marking**: `M < 0 ↔ ∀ x, f x = false`. -/
theorem nullmarkFactor_neg_iff_no_winner {n : ℕ} (f : (Fin n → Bool) → Bool) :
    nullmarkFactor f < 0 ↔ ∀ x : Fin n → Bool, f x = false := by
  constructor
  · intro hneg x
    by_contra hne
    have hnn := nullmarkFactor_nonneg_of_has_winner ⟨x, Bool.eq_true_of_not_eq_false hne⟩
    linarith
  · exact nullmarkFactor_no_winner_neg

/-- **Entailment checking via Null marking** (`main.tex:140-146, 530-534, 636-640`):
`α ⊨ β` holds if and only if the Null marking factor of `entailmentViolation α β` is negative. -/
theorem nullmarkFactor_entailment_iff {n : ℕ} (α β : Proposition (Fin n)) :
    nullmarkFactor (entailmentViolation α β) < 0 ↔ Entails α β := by
  rw [nullmarkFactor_neg_iff_no_winner, entails_iff_no_winner]

/-- Minimum winning probability `c = min_{x ∈ Ω_w} P(0, 1, x)` for Null marking (`main.tex:692`). -/
noncomputable def nullmarkMinWin {n : ℕ} (f : (Fin n → Bool) → Bool)
    (hW : ∃ x, f x = true) : ℝ :=
  (Finset.univ.filter fun x => f x = true).inf'
    (Finset.filter_nonempty_iff.mpr (let ⟨x, hx⟩ := hW; ⟨x, Finset.mem_univ x, hx⟩))
    (fun x => nullmarkProb f false true x)

/-- Maximum global non-winning probability `c'` for Null marking (`main.tex:695`). -/
noncomputable def nullmarkMaxGlobalNonWin {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  (Finset.univ.filter fun p : Bool × Bool × (Fin n → Bool) =>
      ¬(p.1 = false ∧ p.2.1 = true ∧ f p.2.2 = true)).sup'
    (Finset.filter_nonempty_iff.mpr ⟨(false, false, allOnes n), Finset.mem_univ _, by simp⟩)
    (fun p => nullmarkProb f p.1 p.2.1 p.2.2)

/-- Maximum local non-winning probability `c'` within prefix `01` for Null marking
(`main.tex:698-701`). -/
noncomputable def nullmarkMaxLocalNonWin {n : ℕ} (f : (Fin n → Bool) → Bool)
    (hNW : ∃ x, f x = false) : ℝ :=
  (Finset.univ.filter fun x => f x = false).sup'
    (Finset.filter_nonempty_iff.mpr (let ⟨x, hx⟩ := hNW; ⟨x, Finset.mem_univ x, hx⟩))
    (fun x => nullmarkProb f false true x)

/-- Global relative winning margin for Null marking (`main.tex:688-696`). -/
noncomputable def nullmarkGlobalMargin {n : ℕ} (f : (Fin n → Bool) → Bool)
    (hW : ∃ x, f x = true) : ℝ :=
  winningMargin (nullmarkMinWin f hW) (nullmarkMaxGlobalNonWin f)

/-- Local relative winning margin within prefix `01` for Null marking (`main.tex:688-701`). -/
noncomputable def nullmarkLocalMargin {n : ℕ} (f : (Fin n → Bool) → Bool)
    (hW : ∃ x, f x = true) (hNW : ∃ x, f x = false) : ℝ :=
  winningMargin (nullmarkMinWin f hW) (nullmarkMaxLocalNonWin f hNW)

theorem nullmarkMinWin_eq {n : ℕ} {f : (Fin n → Bool) → Bool} (hW : ∃ x, f x = true) :
    nullmarkMinWin f hW =
      ((nullmarkTwoMuRe f - 1) ^ 2 + nullmarkTwoMuIm f ^ 2 +
        (nullmarkTwoMuRe f + 1) ^ 2 + nullmarkTwoMuIm f ^ 2) / (8 * (2 ^ n : ℝ)) := by
  obtain ⟨x₀, hx₀⟩ := hW
  unfold nullmarkMinWin
  apply le_antisymm
  · have hmem : x₀ ∈ Finset.univ.filter fun x => f x = true := by simp [hx₀]
    exact (Finset.inf'_le (fun x => nullmarkProb f false true x) hmem).trans
      (nullmarkProb_01_win hx₀).le
  · rw [Finset.le_inf'_iff]
    intro x hx
    exact (nullmarkProb_01_win (Finset.mem_filter.mp hx).2).ge

/-- **Global winning margin of Null marking vanishes identically** (`main.tex:729, 808-809, 903`):
because prefix `11` mirrors prefix `01`, `c' = c` whenever `∃ x, f x = true`, so `W_global = 0`. -/
theorem nullmarkGlobalMargin_eq_zero {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hW : ∃ x, f x = true) :
    nullmarkGlobalMargin f hW = 0 := by
  obtain ⟨x₀, hx₀⟩ := hW
  have hEq : nullmarkMaxGlobalNonWin f = nullmarkMinWin f ⟨x₀, hx₀⟩ := by
    rw [nullmarkMinWin_eq ⟨x₀, hx₀⟩, ← nullmarkProb_01_win hx₀]
    unfold nullmarkMaxGlobalNonWin
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      rintro ⟨t₁, t₀, x⟩ _
      exact nullmarkProb_le_win hx₀ t₁ t₀ x
    · have hmem : (true, true, x₀) ∈
          Finset.univ.filter (fun p : Bool × Bool × (Fin n → Bool) =>
            ¬(p.1 = false ∧ p.2.1 = true ∧ f p.2.2 = true)) := by
        simp
      have hmir : nullmarkProb f true true x₀ = nullmarkProb f false true x₀ :=
        nullmarkProb_prefix11_eq_prefix01 f x₀
      exact hmir.ge.trans (Finset.le_sup' (fun p : Bool × Bool × (Fin n → Bool) =>
        nullmarkProb f p.1 p.2.1 p.2.2) hmem)
  rw [nullmarkGlobalMargin, hEq, winningMargin_eq, sub_self, zero_div]

/-- **Strictly positive local winning margin for Null marking** (`main.tex:729, 803-804`):
within prefix `01`, every winning state strictly dominates every non-winning state. -/
theorem nullmarkLocalMargin_pos {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hW : ∃ x, f x = true) (hNW : ∃ x, f x = false) :
    0 < nullmarkLocalMargin f hW hNW := by
  obtain ⟨x₀, hx₀⟩ := hW
  obtain ⟨y₀, hy₀⟩ := hNW
  have hmax : nullmarkMaxLocalNonWin f ⟨y₀, hy₀⟩ = nullmarkProb f false true y₀ := by
    unfold nullmarkMaxLocalNonWin
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro y hy
      rw [nullmarkProb_01_nonwin (Finset.mem_filter.mp hy).2, nullmarkProb_01_nonwin hy₀]
    · have hmem : y₀ ∈ Finset.univ.filter fun x => f x = false := by simp [hy₀]
      exact Finset.le_sup' (fun x => nullmarkProb f false true x) hmem
  have hmin : nullmarkMinWin f ⟨x₀, hx₀⟩ = nullmarkProb f false true x₀ := by
    rw [nullmarkMinWin_eq ⟨x₀, hx₀⟩, nullmarkProb_01_win hx₀]
  have hc'pos : 0 < nullmarkProb f false true y₀ := by
    rw [nullmarkProb_01_nonwin hy₀]
    apply div_pos _ (by positivity)
    have hre := nullmarkTwoMuRe_pos f
    nlinarith [sq_nonneg (nullmarkTwoMuRe f - 1), sq_nonneg (nullmarkTwoMuIm f),
      sq_nonneg (nullmarkTwoMuIm f - 1)]
  rw [nullmarkLocalMargin, hmin, hmax, winningMargin_pos_iff hc'pos]
  exact nullmarkProb_01_win_gt_nonwin hx₀ hy₀

/-- Exact two-qubit (`n = 2`) no-winner Null marking factor: `-20 / 47 ≈ -0.4255`
(matching Table 1's `-0.42(0.04)`, `main.tex:666`). -/
theorem nullmarkFactor_two_qubit_no_winner :
    nullmarkFactor (fun _ : Fin 2 → Bool => false) = -(20 / 47 : ℝ) := by
  rw [nullmarkFactor_no_winner (fun _ => rfl)]
  norm_num

end Papers.arxiv_2506_03771
