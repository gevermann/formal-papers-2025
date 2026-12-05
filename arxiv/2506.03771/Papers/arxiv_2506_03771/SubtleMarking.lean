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
# Eigenmarking with Subtle Marking (Section 4, Section 5 & Appendix)

Formalization of the **Subtle marking** scheme (`main.tex:542-575, 642-648, 813-820, 933-960`)
of Tatpong Katanyukul, *"Toward Entailment Checking: Explore Eigenmarking Search"*
(`arXiv:2506.03771`).

## Main definitions

- `OneTagReg n`: the `(n + 2)`-qubit computational basis `((t₀, x), y)` (`main.tex:551`).
- `subtlemarkPreDiff` and `subtlemarkState`: the state `|ψ₃⟩ = MCR(π)(I ⊗ U_f)H^{⊗(n+2)}|0⟩`
  and `|ψ₄⟩ = (2A - I)|ψ₃⟩` (`main.tex:550-557`).
- `subtlemarkProb`, `subtlemarkFactor`, `subtlemarkGlobalMargin`, `subtlemarkLocalMargin`:
  Born-rule marginal probabilities, marking factor (`w = max C_0`, `w₀ = C_{11…1}`), and
  global/local winning margins (`main.tex:642-648, 681-705`).

## Main results

- `subtlemarkState_apply` and `subtlemarkProb_eq`: every resulting amplitude is real and takes
  only two values (`(2μ ± 1) / √(4 · 2^n)`), formally establishing the paper's two-set
  amplitude property (`main.tex:816`).
- `subtlemarkFactor_no_winner`: when there are no winners, `|1, 1…1⟩` is the unique peak state
  and `M = -(2 N² - N) / (3 N² - 3 N + 1) < 0` (`-28 / 37 ≈ -0.7568` at `n = 2`).
- `subtlemarkFactor_neg_iff_no_winner` and `subtlemarkFactor_entailment_iff`:
  `M < 0 ↔ α ⊨ β` for every `n`.
- `subtlemarkLocalMargin_pos` and `subtlemarkGlobalMargin_eq_zero_of_exists_other_winner`:
  for every `n ≥ 1`, the local winning margin is strictly positive across all nontrivial winning
  sets, whereas the global winning margin vanishes whenever any `x ≠ 1…1` is a winner and is
  strictly positive strictly in the unique singleton case `W = {1…1}` (`main.tex:730, 808-809`).
-/

public section

namespace Papers.arxiv_2506_03771

open Complex Finset Matrix Real Cslib.Quantum Cslib.Logic.PL

/-- Computational basis `((t₀, x), y)` of the `(n + 2)`-qubit register for Subtle marking
(`main.tex:551`). -/
abbrev OneTagReg (n : ℕ) := (Bool × (Fin n → Bool)) × Bool

theorem card_oneTagReg (n : ℕ) : Fintype.card (OneTagReg n) = 4 * 2 ^ n := by
  simp [OneTagReg, Fintype.card_fin, Fintype.card_bool]
  ring

/-! ### Circuit Evolution of Subtle Marking (`main.tex:550-557`) -/

/-- Boolean indicator of whether `(t₀, x)` receives a net `-1` phase on `y = 1`:
`f(x) ⊕ (t₀ = 1 ∧ x = 1…1)`. -/
def subtlemarkMarked {n : ℕ} (f : (Fin n → Bool) → Bool) (t₀ : Bool) (x : Fin n → Bool) : Bool :=
  f x ^^ (t₀ && decide (x = allOnes n))

/-- Step (3)–(4) unitary composition `MCR(π) ∘ (I ⊗ U_{f, π})` on `OneTagReg n`
(`main.tex:553-555`). -/
noncomputable def subtlemarkPreDiff {n : ℕ} (f : (Fin n → Bool) → Bool) :
    EuclideanSpace ℂ (OneTagReg n) :=
  multiCtrlPhaseRot (true, allOnes n) Real.pi
    (phaseOracleOp (fun p : Bool × (Fin n → Bool) => f p.2) Real.pi
      (uniformState (OneTagReg n)))

/-- Final Subtle marking state `|ψ₄⟩ = (2A - I)|ψ₃⟩` before measurement (`main.tex:556`). -/
noncomputable def subtlemarkState {n : ℕ} (f : (Fin n → Bool) → Bool) :
    EuclideanSpace ℂ (OneTagReg n) :=
  inversionAboutMean (OneTagReg n) (subtlemarkPreDiff f)

/-- `|ψ₃⟩` is a unit quantum state. -/
theorem norm_subtlemarkPreDiff {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ‖subtlemarkPreDiff f‖ = 1 := by
  rw [subtlemarkPreDiff, norm_multiCtrlPhaseRot, norm_phaseOracleOp, norm_uniformState]

/-- `|ψ₄⟩ = (2A - I)|ψ₃⟩` is a unit quantum state. -/
theorem norm_subtlemarkState {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ‖subtlemarkState f‖ = 1 := by
  rw [subtlemarkState, norm_inversionAboutMean, norm_subtlemarkPreDiff]

/-- Explicit real phase `±1` of `|ψ₃⟩` before `2A - I`. -/
theorem subtlemarkPreDiff_apply {n : ℕ} (f : (Fin n → Bool) → Bool)
    (t₀ : Bool) (x : Fin n → Bool) (y : Bool) :
    (subtlemarkPreDiff f).ofLp ((t₀, x), y) =
      (if subtlemarkMarked f t₀ x && y then (-1 : ℂ) else 1) *
        (((Real.sqrt (4 * 2 ^ n))⁻¹ : ℝ) : ℂ) := by
  have hcast : (((Real.sqrt ((4 * 2 ^ n : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) =
      (((Real.sqrt (4 * 2 ^ n))⁻¹ : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [subtlemarkPreDiff, multiCtrlPhaseRot_apply, phaseOracleOp_apply, uniformState_apply,
    card_oneTagReg, hcast, ← mul_assoc]
  congr 1
  unfold subtlemarkMarked
  cases y
  · simp
  · cases hfx : f x <;> cases t₀ <;> by_cases hx : x = allOnes n <;>
      simp [hx, Complex.exp_pi_mul_I]

/-- Mean real phase `μ = (2N - 2m + 2b - 1) / (2N)` for Subtle marking, where `N = 2^n`,
`m = winCount f`, and `b = 1` iff `f(1…1) = true`. -/
noncomputable def subtlemarkMu {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  (2 * (2 ^ n : ℝ) - 2 * (winCount f : ℝ) + 2 * (if f (allOnes n) then 1 else 0) - 1) /
    (2 * (2 ^ n : ℝ))

/-- Positivity `0 < μ` for every `n` and every oracle `f`. -/
theorem subtlemarkMu_pos {n : ℕ} (f : (Fin n → Bool) → Bool) :
    0 < subtlemarkMu f := by
  unfold subtlemarkMu
  apply div_pos _ (by positivity)
  cases h1 : f (allOnes n)
  · have hlt : winCount f < 2 ^ n := (winCount_lt_pow_iff f).mpr ⟨allOnes n, h1⟩
    have hle : (winCount f : ℝ) + 1 ≤ (2 ^ n : ℝ) := by exact_mod_cast hlt
    simp only [Bool.false_eq_true, ite_false]
    linarith
  · have hm : (winCount f : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast winCount_le f
    simp only [ite_true]
    linarith

/-- Parity non-vanishing: for every `n ≥ 1`, `2μ - 1 ≠ 0` because `2^n - 2m + 2b - 1` is odd. -/
theorem two_mul_subtlemarkMu_sub_one_ne_zero {n : ℕ} (hn : 1 ≤ n)
    (f : (Fin n → Bool) → Bool) :
    2 * subtlemarkMu f - 1 ≠ 0 := by
  have hNpos : (0 : ℝ) < 2 ^ n := by positivity
  unfold subtlemarkMu
  intro heq
  have hnum : (2 ^ n : ℝ) - 2 * (winCount f : ℝ) +
      2 * (if f (allOnes n) then (1 : ℝ) else 0) - 1 = 0 := by
    have hmul := congrArg (· * (2 ^ n : ℝ)) heq
    field_simp [hNpos.ne'] at hmul
    linarith
  have h2pow : ∃ k : ℕ, (2 ^ n : ℕ) = 2 * k := by
    cases n with
    | zero => omega
    | succ k => exact ⟨2 ^ k, by ring⟩
  obtain ⟨k, hk⟩ := h2pow
  set bInt : ℤ := if f (allOnes n) then 1 else 0
  have hint : ((2 * k : ℤ) - 2 * (winCount f : ℤ) + 2 * bInt - 1 : ℤ) = 0 := by
    have hcast : (((2 * k : ℤ) - 2 * (winCount f : ℤ) + 2 * bInt - 1 : ℤ) : ℝ) = 0 := by
      push_cast [bInt]
      rw [← show ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) by push_cast; rfl, ← hk]
      cases h1 : f (allOnes n) <;> simpa [h1] using hnum
    exact_mod_cast hcast
  omega

/-- Sum of all `4 · 2^n` Subtle marking phases equals `4N - 4m + 4b - 2`. -/
theorem sum_subtlemarkPhase {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∑ p : OneTagReg n, (if subtlemarkMarked f p.1.1 p.1.2 && p.2 then (-1 : ℂ) else 1) =
      ((4 * (2 ^ n : ℝ) - 4 * (winCount f : ℝ) +
        4 * (if f (allOnes n) then (1 : ℝ) else 0) - 2 : ℝ) : ℂ) := by
  rw [Fintype.sum_prod_type]
  have hy : ∀ a : Bool × (Fin n → Bool),
      ∑ y : Bool, (if subtlemarkMarked f a.1 a.2 && y then (-1 : ℂ) else 1) =
        1 + if subtlemarkMarked f a.1 a.2 then (-1 : ℂ) else 1 := fun a => by
    rw [Fintype.sum_bool, add_comm]
    simp
  simp_rw [hy, Finset.sum_add_distrib]
  have h0 : ∑ _ : Bool × (Fin n → Bool), (1 : ℂ) = 2 * (2 ^ n : ℂ) := by
    simp [Fintype.card_fin, Fintype.card_bool]
  have h1 : ∑ a : Bool × (Fin n → Bool), (if subtlemarkMarked f a.1 a.2 then (-1 : ℂ) else 1) =
      ((2 * (2 ^ n : ℝ) - 4 * (winCount f : ℝ) +
        4 * (if f (allOnes n) then (1 : ℝ) else 0) - 2 : ℝ) : ℂ) := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have ht0f : ∀ x : Fin n → Bool, subtlemarkMarked f false x = f x := fun x => by
      simp [subtlemarkMarked]
    have ht0t : ∀ x : Fin n → Bool,
        (if subtlemarkMarked f true x then (-1 : ℂ) else 1) =
          (if f x then (-1 : ℂ) else 1) +
            if x = allOnes n then (if f (allOnes n) then (2 : ℂ) else -2) else 0 := by
      intro x
      by_cases hx : x = allOnes n
      · subst hx
        cases hfx : f (allOnes n) <;> simp [subtlemarkMarked, hfx] <;> norm_num
      · simp [subtlemarkMarked, hx]
    simp_rw [ht0f, ht0t, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [sum_if_win f (-1) 1, Nat.cast_sub (winCount_le f)]
    cases f (allOnes n) <;> push_cast <;> simp <;> ring
  rw [h0, h1]
  push_cast
  ring

/-- **Two-amplitude structure of Subtle marking** (`main.tex:816`): every amplitude of `|ψ₄⟩` is
real and equals `(2μ + 1) / √(4 · 2^n)` if `subtlemarkMarked f t₀ x && y` and
`(2μ - 1) / √(4 · 2^n)` otherwise. -/
theorem subtlemarkState_apply {n : ℕ} (f : (Fin n → Bool) → Bool)
    (t₀ : Bool) (x : Fin n → Bool) (y : Bool) :
    (subtlemarkState f).ofLp ((t₀, x), y) =
      ((if subtlemarkMarked f t₀ x && y then
          2 * subtlemarkMu f + 1
        else 2 * subtlemarkMu f - 1 : ℝ) : ℂ) *
        (((Real.sqrt (4 * 2 ^ n))⁻¹ : ℝ) : ℂ) := by
  have hN0 : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  rw [subtlemarkState, inversionAboutMean_apply, card_oneTagReg]
  have hpre : ∀ q : OneTagReg n, (subtlemarkPreDiff f).ofLp q =
      (if subtlemarkMarked f q.1.1 q.1.2 && q.2 then (-1 : ℂ) else 1) *
        (((Real.sqrt (4 * 2 ^ n))⁻¹ : ℝ) : ℂ) := fun ⟨⟨t, u⟩, b⟩ => subtlemarkPreDiff_apply f t u b
  simp_rw [hpre, ← Finset.sum_mul, sum_subtlemarkPhase]
  have hscale :
      2 * (((4 * 2 ^ n : ℕ) : ℂ)⁻¹ *
        ((4 * (2 ^ n : ℝ) - 4 * (winCount f : ℝ) +
          4 * (if f (allOnes n) then (1 : ℝ) else 0) - 2 : ℝ) : ℂ)) =
      ((2 * subtlemarkMu f : ℝ) : ℂ) := by
    unfold subtlemarkMu
    push_cast
    field_simp [hN0]
    ring
  calc
    2 * (((4 * 2 ^ n : ℕ) : ℂ)⁻¹ *
        (((4 * (2 ^ n : ℝ) - 4 * (winCount f : ℝ) +
          4 * (if f (allOnes n) then (1 : ℝ) else 0) - 2 : ℝ) : ℂ) *
          (((Real.sqrt (4 * 2 ^ n))⁻¹ : ℝ) : ℂ))) -
        (if subtlemarkMarked f t₀ x && y then (-1 : ℂ) else 1) *
          (((Real.sqrt (4 * 2 ^ n))⁻¹ : ℝ) : ℂ)
      = (2 * (((4 * 2 ^ n : ℕ) : ℂ)⁻¹ *
          ((4 * (2 ^ n : ℝ) - 4 * (winCount f : ℝ) +
            4 * (if f (allOnes n) then (1 : ℝ) else 0) - 2 : ℝ) : ℂ))) *
          (((Real.sqrt (4 * 2 ^ n))⁻¹ : ℝ) : ℂ) -
        (if subtlemarkMarked f t₀ x && y then (-1 : ℂ) else 1) *
          (((Real.sqrt (4 * 2 ^ n))⁻¹ : ℝ) : ℂ) := by ring
    _ = (((2 * subtlemarkMu f : ℝ) : ℂ) -
          (if subtlemarkMarked f t₀ x && y then (-1 : ℂ) else 1)) *
          (((Real.sqrt (4 * 2 ^ n))⁻¹ : ℝ) : ℂ) := by rw [hscale, sub_mul]
    _ = ((if subtlemarkMarked f t₀ x && y then
            2 * subtlemarkMu f + 1
          else 2 * subtlemarkMu f - 1 : ℝ) : ℂ) *
          (((Real.sqrt (4 * 2 ^ n))⁻¹ : ℝ) : ℂ) := by
        congr 1
        split_ifs <;> push_cast <;> ring

/-! ### Marginal Probabilities, Marking Factor, and Winning Margins (`main.tex:642-648, 933-960`) -/

/-- Marginal Born probability `P(t₀, x)` under Subtle marking. -/
noncomputable def subtlemarkProb {n : ℕ} (f : (Fin n → Bool) → Bool)
    (t₀ : Bool) (x : Fin n → Bool) : ℝ :=
  ancillaMarginalProb (subtlemarkState f) (t₀, x)

/-- Marked marginal probability `P_m = (4μ² + 1) / (2 · 2^n)`. -/
noncomputable def subtlemarkMarkedProb {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  (4 * subtlemarkMu f ^ 2 + 1) / (2 * (2 ^ n : ℝ))

/-- Unmarked marginal probability `P_u = (2μ - 1)² / (2 · 2^n)`. -/
noncomputable def subtlemarkUnmarkedProb {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  (2 * subtlemarkMu f - 1) ^ 2 / (2 * (2 ^ n : ℝ))

/-- **Two-level marginal probability formula for Subtle marking** (`main.tex:816`):
`P(t₀, x)` equals `P_m` when `subtlemarkMarked f t₀ x = true` and `P_u` otherwise. -/
theorem subtlemarkProb_eq {n : ℕ} (f : (Fin n → Bool) → Bool) (t₀ : Bool) (x : Fin n → Bool) :
    subtlemarkProb f t₀ x =
      if subtlemarkMarked f t₀ x then subtlemarkMarkedProb f else subtlemarkUnmarkedProb f := by
  have hpos : (0 : ℝ) < 4 * (2 ^ n : ℝ) := by positivity
  unfold subtlemarkProb subtlemarkMarkedProb subtlemarkUnmarkedProb
  rw [ancillaMarginalProb_eq, subtlemarkState_apply, subtlemarkState_apply]
  cases hm : subtlemarkMarked f t₀ x <;>
    simp only [Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ite_false,
      ite_true, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt hpos.le] <;>
    ring

/-- Marked states strictly dominate unmarked states for all `n` and all `f`:
`P_m - P_u = 2μ / 2^n > 0`. -/
theorem subtlemarkUnmarkedProb_lt_markedProb {n : ℕ} (f : (Fin n → Bool) → Bool) :
    subtlemarkUnmarkedProb f < subtlemarkMarkedProb f := by
  unfold subtlemarkUnmarkedProb subtlemarkMarkedProb
  apply div_lt_div_of_pos_right _ (by positivity)
  have hmu := subtlemarkMu_pos f
  nlinarith

theorem subtlemarkUnmarkedProb_pos {n : ℕ} (hn : 1 ≤ n) (f : (Fin n → Bool) → Bool) :
    0 < subtlemarkUnmarkedProb f := by
  unfold subtlemarkUnmarkedProb
  apply div_pos _ (by positivity)
  exact sq_pos_of_ne_zero (two_mul_subtlemarkMu_sub_one_ne_zero hn f)

/-- `w = max C_0` for Subtle marking (`main.tex:643-646`). -/
noncomputable def subtlemarkMax0 {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x => subtlemarkProb f false x)

/-- Exact theoretical Subtle marking factor `M = (w - w₀) / (w + w₀)` with
`w = max C_0` and `w₀ = C_{11…1}` (`main.tex:642-648`). -/
noncomputable def subtlemarkFactor {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  markingFactor (subtlemarkMax0 f) (subtlemarkProb f true (allOnes n))

theorem subtlemarkMax0_of_no_winner {n : ℕ} {f : (Fin n → Bool) → Bool}
    (h0 : ∀ x, f x = false) :
    subtlemarkMax0 f = subtlemarkUnmarkedProb f := by
  unfold subtlemarkMax0
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro x _
    simp [subtlemarkProb_eq, subtlemarkMarked, h0 x]
  · have hEq : subtlemarkProb f false (allOnes n) = subtlemarkUnmarkedProb f := by
      simp [subtlemarkProb_eq, subtlemarkMarked, h0 _]
    exact hEq.ge.trans (Finset.le_sup' (fun x => subtlemarkProb f false x) (Finset.mem_univ _))

theorem subtlemarkMax0_of_has_winner {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hW : ∃ x, f x = true) :
    subtlemarkMax0 f = subtlemarkMarkedProb f := by
  obtain ⟨x₀, hx₀⟩ := hW
  unfold subtlemarkMax0
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro x _
    rw [subtlemarkProb_eq]
    split_ifs
    · exact le_rfl
    · exact (subtlemarkUnmarkedProb_lt_markedProb f).le
  · have hEq : subtlemarkProb f false x₀ = subtlemarkMarkedProb f := by
      simp [subtlemarkProb_eq, subtlemarkMarked, hx₀]
    exact hEq.ge.trans (Finset.le_sup' (fun x => subtlemarkProb f false x) (Finset.mem_univ _))

/-- **No-winner peak state and exact marking factor for Subtle marking** (`main.tex:667, 936`):
when `∀ x, f x = false`, `|1, 1…1⟩` is the unique state of probability `P_m > P_u` and
`M = -(2 N² - N) / (3 N² - 3 N + 1) < 0` with `N = 2^n`. -/
theorem subtlemark_no_winner_null_dominates {n : ℕ} {f : (Fin n → Bool) → Bool}
    (h0 : ∀ x, f x = false) (t₀ : Bool) (x : Fin n → Bool) (hne : (t₀, x) ≠ (true, allOnes n)) :
    subtlemarkProb f t₀ x < subtlemarkProb f true (allOnes n) := by
  have h1 : subtlemarkMarked f true (allOnes n) = true := by
    simp [subtlemarkMarked, h0 _]
  have h2 : subtlemarkMarked f t₀ x = false := by
    unfold subtlemarkMarked
    rw [h0 x]
    cases t₀
    · simp
    · have hx : x ≠ allOnes n := fun h => hne (by simp [h])
      simp [hx]
  rw [subtlemarkProb_eq, subtlemarkProb_eq, h1, h2]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  exact subtlemarkUnmarkedProb_lt_markedProb f

theorem subtlemarkFactor_no_winner {n : ℕ} {f : (Fin n → Bool) → Bool}
    (h0 : ∀ x, f x = false) :
    subtlemarkFactor f =
      -((2 * ((2 ^ n : ℝ) ^ 2) - (2 ^ n : ℝ)) /
        (3 * ((2 ^ n : ℝ) ^ 2) - 3 * (2 ^ n : ℝ) + 1)) := by
  have hNpos : (0 : ℝ) < 2 ^ n := by positivity
  have hN1 : (1 : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.one_le_pow n 2 (by norm_num)
  have hm : winCount f = 0 := (winCount_eq_zero_iff f).mpr h0
  have hmu : subtlemarkMu f = (2 * (2 ^ n : ℝ) - 1) / (2 * (2 ^ n : ℝ)) := by
    unfold subtlemarkMu
    rw [hm, h0 (allOnes n)]
    simp
  have hnull : subtlemarkProb f true (allOnes n) = subtlemarkMarkedProb f := by
    simp [subtlemarkProb_eq, subtlemarkMarked, h0 _]
  have hden : 3 * ((2 ^ n : ℝ) ^ 2) - 3 * (2 ^ n : ℝ) + 1 ≠ 0 := by nlinarith
  rw [subtlemarkFactor, subtlemarkMax0_of_no_winner h0, hnull, subtlemarkUnmarkedProb,
    subtlemarkMarkedProb, hmu, markingFactor_eq]
  field_simp [hNpos.ne', hden]
  ring

theorem subtlemarkFactor_no_winner_neg {n : ℕ} {f : (Fin n → Bool) → Bool}
    (h0 : ∀ x, f x = false) :
    subtlemarkFactor f < 0 := by
  rw [subtlemarkFactor_no_winner h0, neg_lt_zero]
  have hN1 : (1 : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.one_le_pow n 2 (by norm_num)
  apply div_pos <;> nlinarith

theorem subtlemarkFactor_of_has_winner_not_allOnes {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hW : ∃ x, f x = true) (h1 : f (allOnes n) = false) :
    subtlemarkFactor f = 0 := by
  have hnull : subtlemarkProb f true (allOnes n) = subtlemarkMarkedProb f := by
    simp [subtlemarkProb_eq, subtlemarkMarked, h1]
  rw [subtlemarkFactor, subtlemarkMax0_of_has_winner hW, hnull, markingFactor_eq]
  simp

theorem subtlemarkFactor_of_allOnes_win {n : ℕ} {f : (Fin n → Bool) → Bool}
    (h1 : f (allOnes n) = true) :
    subtlemarkFactor f =
      (2 * subtlemarkMu f) / (4 * subtlemarkMu f ^ 2 - 2 * subtlemarkMu f + 1) := by
  have hNpos : (0 : ℝ) < 2 ^ n := by positivity
  have hnull : subtlemarkProb f true (allOnes n) = subtlemarkUnmarkedProb f := by
    simp [subtlemarkProb_eq, subtlemarkMarked, h1]
  have hden : 4 * subtlemarkMu f ^ 2 - 2 * subtlemarkMu f + 1 ≠ 0 := by
    nlinarith [sq_nonneg (2 * subtlemarkMu f - 1 / 2)]
  rw [subtlemarkFactor, subtlemarkMax0_of_has_winner ⟨allOnes n, h1⟩, hnull,
    subtlemarkMarkedProb, subtlemarkUnmarkedProb, markingFactor_eq]
  have hsub : (4 * subtlemarkMu f ^ 2 + 1) / (2 * (2 ^ n : ℝ)) -
      (2 * subtlemarkMu f - 1) ^ 2 / (2 * (2 ^ n : ℝ)) =
      (4 * subtlemarkMu f) / (2 * (2 ^ n : ℝ)) := by ring
  have hadd : (4 * subtlemarkMu f ^ 2 + 1) / (2 * (2 ^ n : ℝ)) +
      (2 * subtlemarkMu f - 1) ^ 2 / (2 * (2 ^ n : ℝ)) =
      (8 * subtlemarkMu f ^ 2 - 4 * subtlemarkMu f + 2) / (2 * (2 ^ n : ℝ)) := by ring
  rw [hsub, hadd, div_div_div_cancel_right₀ (by positivity)]
  rw [div_eq_div_iff (by nlinarith [sq_nonneg (2 * subtlemarkMu f - 1 / 2)]) hden]
  ring

theorem subtlemarkFactor_pos_of_allOnes_win {n : ℕ} {f : (Fin n → Bool) → Bool}
    (h1 : f (allOnes n) = true) :
    0 < subtlemarkFactor f := by
  rw [subtlemarkFactor_of_allOnes_win h1]
  apply div_pos
  · linarith [subtlemarkMu_pos f]
  · nlinarith [sq_nonneg (2 * subtlemarkMu f - 1 / 2)]

theorem subtlemarkFactor_nonneg_of_has_winner {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hW : ∃ x, f x = true) :
    0 ≤ subtlemarkFactor f := by
  cases h1 : f (allOnes n)
  · rw [subtlemarkFactor_of_has_winner_not_allOnes hW h1]
  · exact (subtlemarkFactor_pos_of_allOnes_win h1).le

/-- **Exact no-winner characterization for Subtle marking**: `M < 0 ↔ ∀ x, f x = false`. -/
theorem subtlemarkFactor_neg_iff_no_winner {n : ℕ} (f : (Fin n → Bool) → Bool) :
    subtlemarkFactor f < 0 ↔ ∀ x : Fin n → Bool, f x = false := by
  constructor
  · intro hneg x
    by_contra hne
    have hnn := subtlemarkFactor_nonneg_of_has_winner ⟨x, Bool.eq_true_of_not_eq_false hne⟩
    linarith
  · exact subtlemarkFactor_no_winner_neg

/-- **Entailment checking via Subtle marking** (`main.tex:140-146, 542-563, 642-648`):
`α ⊨ β` holds if and only if the Subtle marking factor of `entailmentViolation α β` is negative. -/
theorem subtlemarkFactor_entailment_iff {n : ℕ} (α β : Proposition (Fin n)) :
    subtlemarkFactor (entailmentViolation α β) < 0 ↔ Entails α β := by
  rw [subtlemarkFactor_neg_iff_no_winner, entails_iff_no_winner]

/-- Minimum winning probability `c = min_{x ∈ Ω_w} P(0, x)` for Subtle marking (`main.tex:692`). -/
noncomputable def subtlemarkMinWin {n : ℕ} (f : (Fin n → Bool) → Bool)
    (hW : ∃ x, f x = true) : ℝ :=
  (Finset.univ.filter fun x => f x = true).inf'
    (Finset.filter_nonempty_iff.mpr (let ⟨x, hx⟩ := hW; ⟨x, Finset.mem_univ x, hx⟩))
    (fun x => subtlemarkProb f false x)

/-- Maximum global non-winning probability `c'` for Subtle marking (`main.tex:695`). -/
noncomputable def subtlemarkMaxGlobalNonWin {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  (Finset.univ.filter fun p : Bool × (Fin n → Bool) => ¬(p.1 = false ∧ f p.2 = true)).sup'
    (Finset.filter_nonempty_iff.mpr ⟨(true, allOnes n), Finset.mem_univ _, by simp⟩)
    (fun p => subtlemarkProb f p.1 p.2)

/-- Maximum local non-winning probability `c'` within prefix `0` for Subtle marking
(`main.tex:698-702`). -/
noncomputable def subtlemarkMaxLocalNonWin {n : ℕ} (f : (Fin n → Bool) → Bool)
    (hNW : ∃ x, f x = false) : ℝ :=
  (Finset.univ.filter fun x => f x = false).sup'
    (Finset.filter_nonempty_iff.mpr (let ⟨x, hx⟩ := hNW; ⟨x, Finset.mem_univ x, hx⟩))
    (fun x => subtlemarkProb f false x)

/-- Global relative winning margin for Subtle marking (`main.tex:688-696`). -/
noncomputable def subtlemarkGlobalMargin {n : ℕ} (f : (Fin n → Bool) → Bool)
    (hW : ∃ x, f x = true) : ℝ :=
  winningMargin (subtlemarkMinWin f hW) (subtlemarkMaxGlobalNonWin f)

/-- Local relative winning margin within prefix `0` for Subtle marking (`main.tex:688-702`). -/
noncomputable def subtlemarkLocalMargin {n : ℕ} (f : (Fin n → Bool) → Bool)
    (hW : ∃ x, f x = true) (hNW : ∃ x, f x = false) : ℝ :=
  winningMargin (subtlemarkMinWin f hW) (subtlemarkMaxLocalNonWin f hNW)

theorem subtlemarkMinWin_eq {n : ℕ} {f : (Fin n → Bool) → Bool} (hW : ∃ x, f x = true) :
    subtlemarkMinWin f hW = subtlemarkMarkedProb f := by
  obtain ⟨x₀, hx₀⟩ := hW
  unfold subtlemarkMinWin
  apply le_antisymm
  · have hmem : x₀ ∈ Finset.univ.filter fun x => f x = true := by simp [hx₀]
    exact (Finset.inf'_le (fun x => subtlemarkProb f false x) hmem).trans
      (by simp [subtlemarkProb_eq, subtlemarkMarked, hx₀])
  · rw [Finset.le_inf'_iff]
    intro x hx
    simp [subtlemarkProb_eq, subtlemarkMarked, (Finset.mem_filter.mp hx).2]

theorem subtlemarkMaxLocalNonWin_eq {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hNW : ∃ x, f x = false) :
    subtlemarkMaxLocalNonWin f hNW = subtlemarkUnmarkedProb f := by
  obtain ⟨y₀, hy₀⟩ := hNW
  unfold subtlemarkMaxLocalNonWin
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro y hy
    simp [subtlemarkProb_eq, subtlemarkMarked, (Finset.mem_filter.mp hy).2]
  · have hmem : y₀ ∈ Finset.univ.filter fun x => f x = false := by simp [hy₀]
    have hEq : subtlemarkProb f false y₀ = subtlemarkUnmarkedProb f := by
      simp [subtlemarkProb_eq, subtlemarkMarked, hy₀]
    exact hEq.ge.trans (Finset.le_sup' (fun x => subtlemarkProb f false x) hmem)

/-- Exact closed form of the Subtle marking local winning margin for `n ≥ 1`, `1 ≤ m < 2^n`. -/
theorem subtlemarkLocalMargin_eq {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → Bool) → Bool}
    (hW : ∃ x, f x = true) (hNW : ∃ x, f x = false) :
    subtlemarkLocalMargin f hW hNW =
      4 * subtlemarkMu f / (2 * subtlemarkMu f - 1) ^ 2 := by
  have hNpos : (0 : ℝ) < 2 ^ n := by positivity
  have hne : 2 * subtlemarkMu f - 1 ≠ 0 := two_mul_subtlemarkMu_sub_one_ne_zero hn f
  rw [subtlemarkLocalMargin, subtlemarkMinWin_eq hW, subtlemarkMaxLocalNonWin_eq hNW,
    subtlemarkMarkedProb, subtlemarkUnmarkedProb, winningMargin_eq]
  field_simp [hNpos.ne', hne]
  ring

/-- **Strictly positive local winning margin for Subtle marking** (`main.tex:730, 803-804`). -/
theorem subtlemarkLocalMargin_pos {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → Bool) → Bool}
    (hW : ∃ x, f x = true) (hNW : ∃ x, f x = false) :
    0 < subtlemarkLocalMargin f hW hNW := by
  rw [subtlemarkLocalMargin_eq hn hW hNW]
  apply div_pos
  · linarith [subtlemarkMu_pos f]
  · exact sq_pos_of_ne_zero (two_mul_subtlemarkMu_sub_one_ne_zero hn f)

/-- Whenever any winning state `x ≠ 1…1` exists, `(1, x)` is a marked global non-winner with
probability `P_m`, forcing the Subtle global winning margin to vanish (`main.tex:730, 808-809`). -/
theorem subtlemarkGlobalMargin_eq_zero_of_exists_other_winner {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hW : ∃ x, f x = true) (hOther : ∃ x, x ≠ allOnes n ∧ f x = true) :
    subtlemarkGlobalMargin f hW = 0 := by
  obtain ⟨x₁, hx₁ne, hx₁⟩ := hOther
  have hmax : subtlemarkMaxGlobalNonWin f = subtlemarkMarkedProb f := by
    unfold subtlemarkMaxGlobalNonWin
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      rintro ⟨t₀, x⟩ _
      rw [subtlemarkProb_eq]
      split_ifs
      · exact le_rfl
      · exact (subtlemarkUnmarkedProb_lt_markedProb f).le
    · have hmem : (true, x₁) ∈
          Finset.univ.filter (fun p : Bool × (Fin n → Bool) => ¬(p.1 = false ∧ f p.2 = true)) := by
        simp
      have hEq : subtlemarkProb f true x₁ = subtlemarkMarkedProb f := by
        simp [subtlemarkProb_eq, subtlemarkMarked, hx₁, hx₁ne]
      exact hEq.ge.trans (Finset.le_sup' (fun p : Bool × (Fin n → Bool) =>
        subtlemarkProb f p.1 p.2) hmem)
  rw [subtlemarkGlobalMargin, subtlemarkMinWin_eq hW, hmax, winningMargin_eq, sub_self, zero_div]

/-- In the unique singleton case `W = {1…1}`, the global winning margin equals the strictly
positive local winning margin (`main.tex:730`). -/
theorem subtlemarkGlobalMargin_pos_of_only_allOnes {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → Bool) → Bool} (h1 : f (allOnes n) = true)
    (hOnly : ∀ x, f x = true → x = allOnes n) :
    0 < subtlemarkGlobalMargin f ⟨allOnes n, h1⟩ := by
  have hmax : subtlemarkMaxGlobalNonWin f = subtlemarkUnmarkedProb f := by
    unfold subtlemarkMaxGlobalNonWin
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      rintro ⟨t₀, x⟩ hp
      have hnot : ¬(t₀ = false ∧ f x = true) := (Finset.mem_filter.mp hp).2
      have hmark : subtlemarkMarked f t₀ x = false := by
        cases t₀
        · have hfx : f x = false := by
            cases h : f x
            · rfl
            · exact absurd ⟨rfl, h⟩ hnot
          simp [subtlemarkMarked, hfx]
        · by_cases hx : x = allOnes n
          · subst hx
            simp [subtlemarkMarked, h1]
          · have hfx : f x = false := by
              cases h : f x
              · rfl
              · exact absurd (hOnly x h) hx
            simp [subtlemarkMarked, hfx, hx]
      simp [subtlemarkProb_eq, hmark]
    · have hmem : (true, allOnes n) ∈
          Finset.univ.filter (fun p : Bool × (Fin n → Bool) => ¬(p.1 = false ∧ f p.2 = true)) := by
        simp
      have hEq : subtlemarkProb f true (allOnes n) = subtlemarkUnmarkedProb f := by
        simp [subtlemarkProb_eq, subtlemarkMarked, h1]
      exact hEq.ge.trans (Finset.le_sup' (fun p : Bool × (Fin n → Bool) =>
        subtlemarkProb f p.1 p.2) hmem)
  rw [subtlemarkGlobalMargin, subtlemarkMinWin_eq ⟨allOnes n, h1⟩, hmax,
    winningMargin_pos_iff (subtlemarkUnmarkedProb_pos hn f)]
  exact subtlemarkUnmarkedProb_lt_markedProb f

/-- Exact two-qubit (`n = 2`) no-winner Subtle marking factor: `-28 / 37 ≈ -0.7568`
(matching Table 1's `-0.73(0.02)`, `main.tex:667`). -/
theorem subtlemarkFactor_two_qubit_no_winner :
    subtlemarkFactor (fun _ : Fin 2 → Bool => false) = -(28 / 37 : ℝ) := by
  rw [subtlemarkFactor_no_winner (fun _ => rfl)]
  norm_num

/-- Exact two-qubit (`n = 2`) all-winner Subtle marking factor: `4 / 13 ≈ 0.3077`
(matching Table 1's `0.33(0.06)`, `main.tex:667`). -/
theorem subtlemarkFactor_two_qubit_all_winner :
    subtlemarkFactor (fun _ : Fin 2 → Bool => true) = (4 / 13 : ℝ) := by
  have hm : winCount (fun _ : Fin 2 → Bool => true) = 4 := by
    have h := (winCount_eq_pow_iff (fun _ : Fin 2 → Bool => true)).mpr (fun _ => rfl)
    simpa using h
  have hmu : subtlemarkMu (fun _ : Fin 2 → Bool => true) = 1 / 8 := by
    unfold subtlemarkMu
    rw [hm]
    norm_num
  rw [subtlemarkFactor_of_allOnes_win rfl, hmu]
  norm_num

end Papers.arxiv_2506_03771
