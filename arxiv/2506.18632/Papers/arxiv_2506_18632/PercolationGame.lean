module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Casse, Irène Marcovici, Maxence
   Poutrel, "Ergodicity of the hard-core PCA with a random walk method", arXiv:2506.18632,
   https://arxiv.org/abs/2506.18632v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18632.Defs
public import Papers.arxiv_2506_18632.WeakConvergence

import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.PiSystem

/-!
# Percolation Games on $\mathbb{Z}^2$ and Coupling to the Envelope PCA $\tilde{H}_n$

Formalization of Section 1 ("Percolation games and PCA") of Casse, Marcovici, and Poutrel:
the random percolation board on $\mathbb{Z}^2$ with traps, targets, and open cells, finite-horizon
backward minimax outcomes, alternating two-player strategies and finite-horizon optimal play,
the draw event, the time-reversed measure-preserving coupling between the percolation game and
the envelope PCA $\tilde{H}_n(\varepsilon_1, \varepsilon_0)$, almost-sure absence of draws when
$\mathbb{P}(X_0^{?^\mathbb{Z}}(t) = ?) \to 0$ or $\tilde{H}_n$ is ergodic, and the zero-noise
boundary case $(\varepsilon_0, \varepsilon_1) = (0, 0)$ where draws occur almost surely. Standard
Lean axioms only.
-/

public section

namespace Papers.arxiv_2506_18632

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal BoundedContinuousFunction

/-! ### Percolation Board and Product Measure -/

section BoardMeasure

/-- Configuration of traps, targets, and open cells on $\mathbb{Z}^2$. -/
abbrev PercolationBoard : Type := ℤ × ℤ → BoardCell

/-- Swapping valid noise parameters `(ε₀, ε₁)` to `(ε₁, ε₀)`. -/
theorem validNoiseParams_swap {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁) :
    ValidNoiseParams ε₁ ε₀ := by
  rw [validNoiseParams_iff] at h ⊢
  exact ⟨h.2.1, h.1, by linarith [h.2.2]⟩

private def boardCellWeight (ε₀ ε₁ : ℝ) : BoardCell → ℝ≥0∞
  | .trap => ENNReal.ofReal ε₁
  | .target => ENNReal.ofReal ε₀
  | .openCell => ENNReal.ofReal (rParam ε₀ ε₁)

private lemma sum_boardCellWeight {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁) :
    ∑ c : BoardCell, boardCellWeight ε₀ ε₁ c = 1 := by
  have hp := (validNoiseParams_iff ε₀ ε₁).mp h
  have huniv : (Finset.univ : Finset BoardCell) = {.trap, .target, .openCell} := by
    ext c; cases c <;> simp
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [boardCellWeight]
  rw [← add_assoc, ← ENNReal.ofReal_add hp.2.1 hp.1, add_comm ε₁ ε₀,
    ← ENNReal.ofReal_add (add_nonneg hp.1 hp.2.1) (rParam_nonneg h)]
  simp [add_rParam]

/-- Single-site PMF on `BoardCell`: `.trap ↦ ε₁`, `.target ↦ ε₀`, `.openCell ↦ rParam ε₀ ε₁`. -/
noncomputable def boardCellPMF (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁) : PMF BoardCell :=
  PMF.ofFintype (boardCellWeight ε₀ ε₁) (sum_boardCellWeight h)

theorem boardCellPMF_apply (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁) (c : BoardCell) :
    boardCellPMF ε₀ ε₁ h c = match c with
      | .trap => ENNReal.ofReal ε₁
      | .target => ENNReal.ofReal ε₀
      | .openCell => ENNReal.ofReal (rParam ε₀ ε₁) := by
  simp only [boardCellPMF, PMF.ofFintype_apply]; cases c <;> rfl

@[simp] theorem boardCellPMF_trap (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁) :
    boardCellPMF ε₀ ε₁ h .trap = ENNReal.ofReal ε₁ := boardCellPMF_apply ε₀ ε₁ h .trap
@[simp] theorem boardCellPMF_target (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁) :
    boardCellPMF ε₀ ε₁ h .target = ENNReal.ofReal ε₀ := boardCellPMF_apply ε₀ ε₁ h .target
@[simp] theorem boardCellPMF_openCell (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁) :
    boardCellPMF ε₀ ε₁ h .openCell = ENNReal.ofReal (rParam ε₀ ε₁) :=
  boardCellPMF_apply ε₀ ε₁ h .openCell

/-- I.i.d. product probability measure on `PercolationBoard = ℤ × ℤ → BoardCell`. -/
noncomputable def boardMeasure (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁) :
    Measure PercolationBoard :=
  Measure.infinitePi fun _ : ℤ × ℤ ↦ (boardCellPMF ε₀ ε₁ h).toMeasure

theorem boardMeasure_def (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁) :
    boardMeasure ε₀ ε₁ h = Measure.infinitePi fun _ : ℤ × ℤ ↦ (boardCellPMF ε₀ ε₁ h).toMeasure := by
  exact rfl

instance instIsProbabilityMeasureBoardMeasure (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁) :
    IsProbabilityMeasure (boardMeasure ε₀ ε₁ h) := by
  rw [boardMeasure_def]; infer_instance

/-- Single-site marginal of `boardMeasure` at any site `p : ℤ × ℤ`. -/
theorem boardMeasure_map_eval (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁) (p : ℤ × ℤ) :
    (boardMeasure ε₀ ε₁ h).map (fun b : PercolationBoard ↦ b p) =
      (boardCellPMF ε₀ ε₁ h).toMeasure := by
  rw [boardMeasure_def, Measure.infinitePi_map_eval]

end BoardMeasure

/-! ### Allowed Transitions and Finite-Horizon Minimax Outcome -/

section MinimaxOutcome

/-- Allowed destination sites `Out(p) = {(p.1 + k, p.2 + 1) : 0 ≤ k < n}` from site `p`. -/
def moveTargets (n : ℕ) (p : ℤ × ℤ) : Fin n → ℤ × ℤ :=
  fun k ↦ (p.1 + (k.1 : ℤ), p.2 + 1)

theorem moveTargets_def (n : ℕ) (p : ℤ × ℤ) :
    moveTargets n p = fun k ↦ (p.1 + (k.1 : ℤ), p.2 + 1) := by exact rfl
@[simp, grind =] theorem moveTargets_apply (n : ℕ) (p : ℤ × ℤ) (k : Fin n) :
    moveTargets n p k = (p.1 + (k.1 : ℤ), p.2 + 1) := by exact rfl

/-- Finite-horizon backward minimax game outcome at site `p` with horizon `N` for the player
about to move out of `p` (`0` = win, `1` = lose, `?` = draw within horizon `N`). -/
def gameOutcomeAt (n : ℕ) (b : PercolationBoard) : ℕ → ℤ × ℤ → EnvelopeState
  | 0 => fun _ ↦ .unknown
  | N + 1 => fun p ↦
      match b p with
      | .trap => .zero
      | .target => .one
      | .openCell =>
          if ∀ k : Fin n, gameOutcomeAt n b N (p.1 + (k.1 : ℤ), p.2 + 1) = .zero then .one
          else if ∃ k : Fin n, gameOutcomeAt n b N (p.1 + (k.1 : ℤ), p.2 + 1) = .one then .zero
          else .unknown

@[simp] theorem gameOutcomeAt_zero (n : ℕ) (b : PercolationBoard) (p : ℤ × ℤ) :
    gameOutcomeAt n b 0 p = .unknown := by exact rfl
@[simp] theorem gameOutcomeAt_succ_trap {n : ℕ} {b : PercolationBoard} {p : ℤ × ℤ}
    (hp : b p = .trap) (N : ℕ) : gameOutcomeAt n b (N + 1) p = .zero := by simp [gameOutcomeAt, hp]
@[simp] theorem gameOutcomeAt_succ_target {n : ℕ} {b : PercolationBoard} {p : ℤ × ℤ}
    (hp : b p = .target) (N : ℕ) : gameOutcomeAt n b (N + 1) p = .one := by simp [gameOutcomeAt, hp]
@[simp] theorem gameOutcomeAt_succ_openCell {n : ℕ} {b : PercolationBoard} {p : ℤ × ℤ}
    (hp : b p = .openCell) (N : ℕ) :
    gameOutcomeAt n b (N + 1) p =
      if ∀ k : Fin n, gameOutcomeAt n b N (p.1 + (k.1 : ℤ), p.2 + 1) = .zero then .one
      else if ∃ k : Fin n, gameOutcomeAt n b N (p.1 + (k.1 : ℤ), p.2 + 1) = .one then .zero
      else .unknown := by simp [gameOutcomeAt, hp]

end MinimaxOutcome

/-! ### Alternating Strategies, Trajectories, and Optimal Finite-Horizon Play -/

section Strategies

/-- Strategy selecting a move index in `Fin n` at step `t` given the `t` prior moves. -/
abbrev GameStrategy (n : ℕ) : Type := (t : ℕ) → (Fin t → Fin n) → Fin n

/-- Prefix of move indices of length `t` generated by alternating strategies `σ₀` (even steps)
and `σ₁` (odd steps). -/
def playHistory (n : ℕ) (σ₀ σ₁ : GameStrategy n) : (t : ℕ) → Fin t → Fin n
  | 0 => Fin.elim0
  | t + 1 =>
      Fin.snoc (α := fun _ ↦ Fin n) (playHistory n σ₀ σ₁ t)
        (if t % 2 = 0 then σ₀ t (playHistory n σ₀ σ₁ t) else σ₁ t (playHistory n σ₀ σ₁ t))

/-- Move index chosen at step `t` under alternating strategies `σ₀` (even `t`) and `σ₁`
(odd `t`). -/
def playChoice (n : ℕ) (σ₀ σ₁ : GameStrategy n) (t : ℕ) : Fin n :=
  if t % 2 = 0 then σ₀ t (playHistory n σ₀ σ₁ t) else σ₁ t (playHistory n σ₀ σ₁ t)

/-- Token trajectory on $\mathbb{Z}^2$ starting at `(0, 0)` under alternating strategies `σ₀`
and `σ₁`. -/
def playTrajectory (n : ℕ) (σ₀ σ₁ : GameStrategy n) : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | t + 1 =>
      let p := playTrajectory n σ₀ σ₁ t
      (p.1 + ((playChoice n σ₀ σ₁ t).1 : ℤ), p.2 + 1)

@[simp] theorem playTrajectory_zero (n : ℕ) (σ₀ σ₁ : GameStrategy n) :
    playTrajectory n σ₀ σ₁ 0 = (0, 0) := by exact rfl
@[simp] theorem playTrajectory_succ (n : ℕ) (σ₀ σ₁ : GameStrategy n) (t : ℕ) :
    playTrajectory n σ₀ σ₁ (t + 1) =
      ((playTrajectory n σ₀ σ₁ t).1 + ((playChoice n σ₀ σ₁ t).1 : ℤ),
        (playTrajectory n σ₀ σ₁ t).2 + 1) := by exact rfl

theorem playTrajectory_snd (n : ℕ) (σ₀ σ₁ : GameStrategy n) (t : ℕ) :
    (playTrajectory n σ₀ σ₁ t).2 = (t : ℤ) := by
  induction t with | zero => rfl | succ t ih => simp [ih]

theorem playTrajectory_step_mem_moveTargets (n : ℕ) (σ₀ σ₁ : GameStrategy n) (t : ℕ) :
    playTrajectory n σ₀ σ₁ (t + 1) =
      moveTargets n (playTrajectory n σ₀ σ₁ t) (playChoice n σ₀ σ₁ t) := by exact rfl

/-- Player 0 has won at step `t` and position `p`: either at player 0's turn (`t` even) on a
`.trap` (player 1 just stepped onto a trap), or at player 1's turn (`t` odd) on a `.target`
(player 0 just stepped onto a target). -/
def Player0WinsAt (b : PercolationBoard) (t : ℕ) (p : ℤ × ℤ) : Prop :=
  (t % 2 = 0 ∧ b p = .trap) ∨ (t % 2 = 1 ∧ b p = .target)

/-- Player 1 has won (equivalently, player 0 has lost) at step `t` and position `p`. -/
def Player1WinsAt (b : PercolationBoard) (t : ℕ) (p : ℤ × ℤ) : Prop :=
  (t % 2 = 1 ∧ b p = .trap) ∨ (t % 2 = 0 ∧ b p = .target)

@[simp] theorem player0WinsAt_iff (b : PercolationBoard) (t : ℕ) (p : ℤ × ℤ) :
    Player0WinsAt b t p ↔ (t % 2 = 0 ∧ b p = .trap) ∨ (t % 2 = 1 ∧ b p = .target) := Iff.rfl
@[simp] theorem player1WinsAt_iff (b : PercolationBoard) (t : ℕ) (p : ℤ × ℤ) :
    Player1WinsAt b t p ↔ (t % 2 = 1 ∧ b p = .trap) ∨ (t % 2 = 0 ∧ b p = .target) := Iff.rfl

theorem not_player0WinsAt_and_player1WinsAt (b : PercolationBoard) (t : ℕ) (p : ℤ × ℤ) :
    ¬ (Player0WinsAt b t p ∧ Player1WinsAt b t p) := by
  rintro ⟨h0, h1⟩
  rcases h0 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all

private def shiftBoard {n : ℕ} (b : PercolationBoard) (c : Fin n) : PercolationBoard :=
  fun p ↦ b (p.1 + (c.1 : ℤ), p.2 + 1)

private lemma gameOutcomeAt_shiftBoard {n : ℕ} (b : PercolationBoard) (c : Fin n)
    (N : ℕ) (p : ℤ × ℤ) :
    gameOutcomeAt n (shiftBoard b c) N p = gameOutcomeAt n b N (p.1 + (c.1 : ℤ), p.2 + 1) := by
  induction N generalizing p with
  | zero => rfl
  | succ N ih =>
    simp only [gameOutcomeAt, shiftBoard]
    cases b (p.1 + (c.1 : ℤ), p.2 + 1) with
    | trap | target => rfl
    | openCell =>
      have harg : ∀ k : Fin n, ((p.1 + (k.1 : ℤ)) + (c.1 : ℤ), (p.2 + 1) + 1) =
          ((p.1 + (c.1 : ℤ)) + (k.1 : ℤ), (p.2 + 1) + 1) := fun k ↦ by ext <;> ring
      simp only [ih, harg]

private def shiftStrategy {n : ℕ} (σ : GameStrategy n) (c : Fin n) : GameStrategy n :=
  fun t hist ↦ σ (t + 1) (Fin.cons (α := fun _ ↦ Fin n) c hist)

private lemma playHistory_succ_apply {n : ℕ} (σ₀ σ₁ : GameStrategy n) (t : ℕ) (i : Fin (t + 1)) :
    playHistory n σ₀ σ₁ (t + 1) i =
      Fin.cons (α := fun _ ↦ Fin n) (playChoice n σ₀ σ₁ 0)
        (playHistory n (shiftStrategy σ₁ (playChoice n σ₀ σ₁ 0))
          (shiftStrategy σ₀ (playChoice n σ₀ σ₁ 0)) t) i := by
  induction t with
  | zero =>
    fin_cases i; simp only [playHistory, playChoice]; exact Fin.snoc_last _ _
  | succ t ih =>
    let c := playChoice n σ₀ σ₁ 0
    have hprev : playHistory n σ₀ σ₁ (t + 1) =
        Fin.cons (α := fun _ ↦ Fin n) c
          (playHistory n (shiftStrategy σ₁ c) (shiftStrategy σ₀ c) t) := funext ih
    have hchoice : playChoice n σ₀ σ₁ (t + 1) =
        playChoice n (shiftStrategy σ₁ c) (shiftStrategy σ₀ c) t := by
      simp only [playChoice, shiftStrategy, hprev]
      by_cases ht : t % 2 = 0
      · have ht1 : ¬ (t + 1) % 2 = 0 := by omega
        simp [ht, ht1]
      · have ht1 : (t + 1) % 2 = 0 := by omega
        simp [ht, ht1]
    simp only [playHistory]
    change Fin.snoc (α := fun _ ↦ Fin n) (playHistory n σ₀ σ₁ (t + 1))
        (playChoice n σ₀ σ₁ (t + 1)) i =
      Fin.cons (α := fun _ ↦ Fin n) c (Fin.snoc (α := fun _ ↦ Fin n)
        (playHistory n (shiftStrategy σ₁ c) (shiftStrategy σ₀ c) t)
        (playChoice n (shiftStrategy σ₁ c) (shiftStrategy σ₀ c) t)) i
    cases i using Fin.lastCases with
    | last => simp [hchoice]
    | cast j =>
      simp only [Fin.snoc_castSucc, hprev]
      cases j using Fin.cases with | zero => rfl | succ k => simp [Fin.castSucc_succ]

private lemma playTrajectory_succ_eq_shift {n : ℕ} (σ₀ σ₁ : GameStrategy n) (t : ℕ) :
    let c := playChoice n σ₀ σ₁ 0
    let q := playTrajectory n (shiftStrategy σ₁ c) (shiftStrategy σ₀ c) t
    playTrajectory n σ₀ σ₁ (t + 1) = (q.1 + (c.1 : ℤ), q.2 + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    dsimp only at ih ⊢
    let c := playChoice n σ₀ σ₁ 0
    have hprev : playHistory n σ₀ σ₁ (t + 1) =
        Fin.cons (α := fun _ ↦ Fin n) c
          (playHistory n (shiftStrategy σ₁ c) (shiftStrategy σ₀ c) t) :=
      funext (playHistory_succ_apply σ₀ σ₁ t)
    have hchoice : playChoice n σ₀ σ₁ (t + 1) =
        playChoice n (shiftStrategy σ₁ c) (shiftStrategy σ₀ c) t := by
      simp only [playChoice, shiftStrategy, hprev]
      by_cases ht : t % 2 = 0
      · have ht1 : ¬ (t + 1) % 2 = 0 := by omega
        simp [ht, ht1]
      · have ht1 : (t + 1) % 2 = 0 := by omega
        simp [ht, ht1]
    rw [playTrajectory_succ, ih, hchoice, playTrajectory_succ]
    ext <;> ring

private lemma shift_win_step {n : ℕ} {b : PercolationBoard} {σ₀ σ₁ : GameStrategy n} {c : Fin n}
    (hc0 : playChoice n σ₀ σ₁ 0 = c) (s : ℕ) :
    (Player0WinsAt b (s + 1) (playTrajectory n σ₀ σ₁ (s + 1)) ↔
      Player1WinsAt (shiftBoard b c) s
        (playTrajectory n (shiftStrategy σ₁ c) (shiftStrategy σ₀ c) s)) ∧
    (Player1WinsAt b (s + 1) (playTrajectory n σ₀ σ₁ (s + 1)) ↔
      Player0WinsAt (shiftBoard b c) s
        (playTrajectory n (shiftStrategy σ₁ c) (shiftStrategy σ₀ c) s)) := by
  have htr := playTrajectory_succ_eq_shift σ₀ σ₁ s
  dsimp only at htr
  rw [hc0] at htr
  rw [htr]
  have he : (s + 1) % 2 = 0 ↔ s % 2 = 1 := by omega
  have ho : (s + 1) % 2 = 1 ↔ s % 2 = 0 := by omega
  simp only [Player0WinsAt, Player1WinsAt, shiftBoard, he, ho]
  exact ⟨trivial, trivial⟩

private theorem optimal_play_iff_aux {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    (∀ b : PercolationBoard, gameOutcomeAt n b (N + 1) (0, 0) = .zero ↔
      ∃ σ₀ : GameStrategy n, ∀ σ₁ : GameStrategy n,
        ∃ t ≤ N, Player0WinsAt b t (playTrajectory n σ₀ σ₁ t) ∧
          ∀ s ≤ t, ¬ Player1WinsAt b s (playTrajectory n σ₀ σ₁ s)) ∧
    (∀ b : PercolationBoard, gameOutcomeAt n b (N + 1) (0, 0) = .one ↔
      ∃ σ₁ : GameStrategy n, ∀ σ₀ : GameStrategy n,
        ∃ t ≤ N, Player1WinsAt b t (playTrajectory n σ₀ σ₁ t) ∧
          ∀ s ≤ t, ¬ Player0WinsAt b s (playTrajectory n σ₀ σ₁ s)) := by
  induction N with
  | zero =>
    have hnot0 : ¬ ∀ _k : Fin n, EnvelopeState.unknown = .zero :=
      fun hall ↦ absurd (hall ⟨0, hn⟩) (by decide)
    have hnot1 : ¬ ∃ _k : Fin n, EnvelopeState.unknown = .one :=
      fun ⟨_, hk⟩ ↦ absurd hk (by decide)
    refine ⟨fun b ↦ ⟨fun hb ↦ ?_, fun ⟨σ₀, hσ₀⟩ ↦ ?_⟩, fun b ↦ ⟨fun hb ↦ ?_, fun ⟨σ₁, hσ₁⟩ ↦ ?_⟩⟩
    · refine ⟨fun _ _ ↦ ⟨0, hn⟩, fun σ₁ ↦ ⟨0, le_rfl, ?_, fun s hs ↦ ?_⟩⟩
      · cases h0 : b (0, 0) with
        | trap => simp [h0]
        | target => rw [gameOutcomeAt_succ_target h0] at hb; exact absurd hb (by decide)
        | openCell =>
          rw [gameOutcomeAt_succ_openCell h0] at hb
          simp only [gameOutcomeAt_zero, hnot0, hnot1, ↓reduceIte] at hb
          exact absurd hb (by decide)
      · obtain rfl : s = 0 := Nat.le_zero.mp hs
        cases h0 : b (0, 0) with
        | trap => simp [h0]
        | target => rw [gameOutcomeAt_succ_target h0] at hb; exact absurd hb (by decide)
        | openCell =>
          rw [gameOutcomeAt_succ_openCell h0] at hb
          simp only [gameOutcomeAt_zero, hnot0, hnot1, ↓reduceIte] at hb
          exact absurd hb (by decide)
    · obtain ⟨t, ht, hwin, _⟩ := hσ₀ (fun _ _ ↦ ⟨0, hn⟩)
      obtain rfl : t = 0 := Nat.le_zero.mp ht
      simp only [playTrajectory_zero, player0WinsAt_iff, Nat.zero_mod, zero_ne_one, false_and,
        or_false, true_and] at hwin
      exact gameOutcomeAt_succ_trap hwin 0
    · refine ⟨fun _ _ ↦ ⟨0, hn⟩, fun σ₀ ↦ ⟨0, le_rfl, ?_, fun s hs ↦ ?_⟩⟩
      · cases h0 : b (0, 0) with
        | trap => rw [gameOutcomeAt_succ_trap h0] at hb; exact absurd hb (by decide)
        | target => simp [h0]
        | openCell =>
          rw [gameOutcomeAt_succ_openCell h0] at hb
          simp only [gameOutcomeAt_zero, hnot0, hnot1, ↓reduceIte] at hb
          exact absurd hb (by decide)
      · obtain rfl : s = 0 := Nat.le_zero.mp hs
        cases h0 : b (0, 0) with
        | trap => rw [gameOutcomeAt_succ_trap h0] at hb; exact absurd hb (by decide)
        | target => simp [h0]
        | openCell =>
          rw [gameOutcomeAt_succ_openCell h0] at hb
          simp only [gameOutcomeAt_zero, hnot0, hnot1, ↓reduceIte] at hb
          exact absurd hb (by decide)
    · obtain ⟨t, ht, hwin, _⟩ := hσ₁ (fun _ _ ↦ ⟨0, hn⟩)
      obtain rfl : t = 0 := Nat.le_zero.mp ht
      simp only [playTrajectory_zero, player1WinsAt_iff, Nat.zero_mod, zero_ne_one, false_and,
        false_or, true_and] at hwin
      exact gameOutcomeAt_succ_target hwin 0
  | succ N ih =>
    refine ⟨fun b ↦ ⟨fun hb ↦ ?_, fun ⟨σ₀, hσ₀⟩ ↦ ?_⟩, fun b ↦ ⟨fun hb ↦ ?_, fun ⟨σ₁, hσ₁⟩ ↦ ?_⟩⟩
    · cases h0 : b (0, 0) with
      | trap =>
        refine ⟨fun _ _ ↦ ⟨0, hn⟩, fun _ ↦ ⟨0, Nat.zero_le _, Or.inl ⟨rfl, h0⟩, fun s hs ↦ ?_⟩⟩
        obtain rfl : s = 0 := Nat.le_zero.mp hs; simp [h0]
      | target => rw [gameOutcomeAt_succ_target h0] at hb; exact absurd hb (by decide)
      | openCell =>
        rw [gameOutcomeAt_succ_openCell h0] at hb; split_ifs at hb with hall hex
        obtain ⟨c, hc⟩ := hex
        obtain ⟨τ₁, hτ₁⟩ :=
          (ih.2 (shiftBoard b c)).mp (by simpa [gameOutcomeAt_shiftBoard] using hc)
        let σ₀ : GameStrategy n := fun t hist ↦
          match t with | 0 => c | t' + 1 => τ₁ t' (Fin.tail hist)
        refine ⟨σ₀, fun σ₁ ↦ ?_⟩
        have hsh0 : shiftStrategy σ₀ c = τ₁ := by funext t hist; simp [shiftStrategy, σ₀]
        obtain ⟨t', ht'N, hwin', hsafe'⟩ := hτ₁ (shiftStrategy σ₁ c)
        refine ⟨t' + 1, Nat.succ_le_succ ht'N, ?_, fun s hs ↦ ?_⟩
        · exact ((shift_win_step (rfl : playChoice n σ₀ σ₁ 0 = c) t').1).mpr (hsh0 ▸ hwin')
        · cases s with
          | zero => simp [h0]
          | succ s' =>
            exact fun hbad ↦ hsafe' s' (Nat.succ_le_succ_iff.mp hs)
              (hsh0 ▸ ((shift_win_step (rfl : playChoice n σ₀ σ₁ 0 = c) s').2).mp hbad)
    · cases h0 : b (0, 0) with
      | trap => exact gameOutcomeAt_succ_trap h0 (N + 1)
      | target =>
        obtain ⟨t, _, _, hsafe⟩ := hσ₀ (fun _ _ ↦ ⟨0, hn⟩)
        exact absurd (Or.inr ⟨rfl, h0⟩) (hsafe 0 (Nat.zero_le t))
      | openCell =>
        let c : Fin n := σ₀ 0 Fin.elim0
        have hwin_sh : ∃ τ₁ : GameStrategy n, ∀ τ₀ : GameStrategy n,
            ∃ t' ≤ N, Player1WinsAt (shiftBoard b c) t' (playTrajectory n τ₀ τ₁ t') ∧
              ∀ s' ≤ t', ¬ Player0WinsAt (shiftBoard b c) s' (playTrajectory n τ₀ τ₁ s') := by
          refine ⟨shiftStrategy σ₀ c, fun τ₀ ↦ ?_⟩
          let σ₁ : GameStrategy n := fun t hist ↦
            match t with | 0 => ⟨0, hn⟩ | t' + 1 => τ₀ t' (Fin.tail hist)
          have hsh1 : shiftStrategy σ₁ c = τ₀ := by funext t hist; simp [shiftStrategy, σ₁]
          obtain ⟨t, ht, hwin, hsafe⟩ := hσ₀ σ₁
          cases t with
          | zero => simp [h0] at hwin
          | succ t' =>
            refine ⟨t', Nat.succ_le_succ_iff.mp ht, ?_, fun s' hs' hbad ↦ ?_⟩
            · exact hsh1 ▸ ((shift_win_step (rfl : playChoice n σ₀ σ₁ 0 = c) t').1).mp hwin
            · exact hsafe (s' + 1) (Nat.succ_le_succ hs')
                (((shift_win_step (rfl : playChoice n σ₀ σ₁ 0 = c) s').2).mpr (hsh1 ▸ hbad))
        have hc_out : gameOutcomeAt n b (N + 1) (c.1, 1) = .one := by
          simpa [gameOutcomeAt_shiftBoard] using (ih.2 (shiftBoard b c)).mpr hwin_sh
        have hnot0 : ¬ ∀ k : Fin n, gameOutcomeAt n b (N + 1) (k.1, 1) = .zero := fun hall ↦ by
          have := hall c; rw [hc_out] at this; simp at this
        rw [gameOutcomeAt_succ_openCell h0]; simp only [zero_add, hnot0, ↓reduceIte]
        exact ite_eq_left_iff.mpr fun hno ↦ absurd ⟨c, hc_out⟩ hno
    · cases h0 : b (0, 0) with
      | trap => rw [gameOutcomeAt_succ_trap h0] at hb; exact absurd hb (by decide)
      | target =>
        refine ⟨fun _ _ ↦ ⟨0, hn⟩, fun _ ↦ ⟨0, Nat.zero_le _, Or.inr ⟨rfl, h0⟩, fun s hs ↦ ?_⟩⟩
        obtain rfl : s = 0 := Nat.le_zero.mp hs; simp [h0]
      | openCell =>
        rw [gameOutcomeAt_succ_openCell h0] at hb; split_ifs at hb with hall
        choose τ₀ hτ₀ using fun c : Fin n ↦
          (ih.1 (shiftBoard b c)).mp (by simpa [gameOutcomeAt_shiftBoard] using hall c)
        let σ₁ : GameStrategy n := fun t hist ↦
          match t with | 0 => ⟨0, hn⟩ | t' + 1 => τ₀ (hist 0) t' (Fin.tail hist)
        refine ⟨σ₁, fun σ₀ ↦ ?_⟩
        let c := playChoice n σ₀ σ₁ 0
        have hsh1 : shiftStrategy σ₁ c = τ₀ c := by funext t hist; simp [shiftStrategy, σ₁]
        obtain ⟨t', ht'N, hwin', hsafe'⟩ := hτ₀ c (shiftStrategy σ₀ c)
        refine ⟨t' + 1, Nat.succ_le_succ ht'N, ?_, fun s hs ↦ ?_⟩
        · exact ((shift_win_step (rfl : playChoice n σ₀ σ₁ 0 = c) t').2).mpr (hsh1 ▸ hwin')
        · cases s with
          | zero => simp [h0]
          | succ s' =>
            exact fun hbad ↦ hsafe' s' (Nat.succ_le_succ_iff.mp hs)
              (hsh1 ▸ ((shift_win_step (rfl : playChoice n σ₀ σ₁ 0 = c) s').1).mp hbad)
    · cases h0 : b (0, 0) with
      | trap =>
        obtain ⟨t, _, _, hsafe⟩ := hσ₁ (fun _ _ ↦ ⟨0, hn⟩)
        exact absurd (Or.inl ⟨rfl, h0⟩) (hsafe 0 (Nat.zero_le t))
      | target => exact gameOutcomeAt_succ_target h0 (N + 1)
      | openCell =>
        have hall : ∀ c : Fin n, gameOutcomeAt n b (N + 1) (c.1, 1) = .zero := by
          intro c
          have hwin_sh : ∃ τ₀ : GameStrategy n, ∀ τ₁ : GameStrategy n,
              ∃ t' ≤ N, Player0WinsAt (shiftBoard b c) t' (playTrajectory n τ₀ τ₁ t') ∧
                ∀ s' ≤ t', ¬ Player1WinsAt (shiftBoard b c) s' (playTrajectory n τ₀ τ₁ s') := by
            refine ⟨shiftStrategy σ₁ c, fun τ₁ ↦ ?_⟩
            let σ₀ : GameStrategy n := fun t hist ↦
              match t with | 0 => c | t' + 1 => τ₁ t' (Fin.tail hist)
            have hsh0 : shiftStrategy σ₀ c = τ₁ := by funext t hist; simp [shiftStrategy, σ₀]
            obtain ⟨t, ht, hwin, hsafe⟩ := hσ₁ σ₀
            cases t with
            | zero => simp [h0] at hwin
            | succ t' =>
              refine ⟨t', Nat.succ_le_succ_iff.mp ht, ?_, fun s' hs' hbad ↦ ?_⟩
              · exact hsh0 ▸ ((shift_win_step (rfl : playChoice n σ₀ σ₁ 0 = c) t').2).mp hwin
              · exact hsafe (s' + 1) (Nat.succ_le_succ hs')
                  (((shift_win_step (rfl : playChoice n σ₀ σ₁ 0 = c) s').1).mpr (hsh0 ▸ hbad))
          simpa [gameOutcomeAt_shiftBoard] using (ih.1 (shiftBoard b c)).mpr hwin_sh
        rw [gameOutcomeAt_succ_openCell h0]; simp [hall]

/-- If `gameOutcomeAt n b N (0, 0) = .zero`, player 0 has a strategy guaranteeing a win within
`N` steps without ever losing first. -/
theorem exists_winning_strategy_zero_of_gameOutcomeAt {n : ℕ} (hn : 1 ≤ n)
    {b : PercolationBoard} {N : ℕ} (h : gameOutcomeAt n b N (0, 0) = .zero) :
    ∃ σ₀ : GameStrategy n, ∀ σ₁ : GameStrategy n,
      ∃ t ≤ N, Player0WinsAt b t (playTrajectory n σ₀ σ₁ t) ∧
        ∀ s ≤ t, ¬ Player1WinsAt b s (playTrajectory n σ₀ σ₁ s) := by
  cases N with
  | zero => simp at h
  | succ N =>
    obtain ⟨σ₀, hσ₀⟩ := ((optimal_play_iff_aux hn N).1 b).mp h
    exact ⟨σ₀, fun σ₁ ↦ by
      obtain ⟨t, ht, hw, hs⟩ := hσ₀ σ₁
      exact ⟨t, Nat.le_succ_of_le ht, hw, hs⟩⟩

/-- If `gameOutcomeAt n b N (0, 0) = .one`, player 1 has a strategy guaranteeing a win within
`N` steps without ever losing first. -/
theorem exists_winning_strategy_one_of_gameOutcomeAt {n : ℕ} (hn : 1 ≤ n)
    {b : PercolationBoard} {N : ℕ} (h : gameOutcomeAt n b N (0, 0) = .one) :
    ∃ σ₁ : GameStrategy n, ∀ σ₀ : GameStrategy n,
      ∃ t ≤ N, Player1WinsAt b t (playTrajectory n σ₀ σ₁ t) ∧
        ∀ s ≤ t, ¬ Player0WinsAt b s (playTrajectory n σ₀ σ₁ s) := by
  cases N with
  | zero => simp at h
  | succ N =>
    obtain ⟨σ₁, hσ₁⟩ := ((optimal_play_iff_aux hn N).2 b).mp h
    exact ⟨σ₁, fun σ₀ ↦ by
      obtain ⟨t, ht, hw, hs⟩ := hσ₁ σ₀
      exact ⟨t, Nat.le_succ_of_le ht, hw, hs⟩⟩

end Strategies

/-! ### Draw Event and Finite-Horizon Non-Winnability -/

section Draws

/-- A board `b` yields a draw under optimal finite-horizon play if `gameOutcomeAt n b N (0, 0) = ?`
for every finite horizon `N`. -/
def IsDraw (n : ℕ) (b : PercolationBoard) : Prop :=
  ∀ N : ℕ, gameOutcomeAt n b N (0, 0) = .unknown

@[simp] theorem isDraw_iff (n : ℕ) (b : PercolationBoard) :
    IsDraw n b ↔ ∀ N : ℕ, gameOutcomeAt n b N (0, 0) = .unknown := Iff.rfl

/-- When `IsDraw n b` holds, player 0 cannot force a win within any finite horizon `N`. -/
theorem not_exists_winning_strategy_zero_of_isDraw {n : ℕ} (hn : 1 ≤ n)
    {b : PercolationBoard} (hdraw : IsDraw n b) (N : ℕ) :
    ¬ ∃ σ₀ : GameStrategy n, ∀ σ₁ : GameStrategy n,
      ∃ t ≤ N, Player0WinsAt b t (playTrajectory n σ₀ σ₁ t) ∧
        ∀ s ≤ t, ¬ Player1WinsAt b s (playTrajectory n σ₀ σ₁ s) := by
  intro hwin
  have h0 := ((optimal_play_iff_aux hn N).1 b).mpr hwin
  rw [hdraw (N + 1)] at h0; exact absurd h0 (by decide)

/-- When `IsDraw n b` holds, player 1 cannot force a win within any finite horizon `N`. -/
theorem not_exists_winning_strategy_one_of_isDraw {n : ℕ} (hn : 1 ≤ n)
    {b : PercolationBoard} (hdraw : IsDraw n b) (N : ℕ) :
    ¬ ∃ σ₁ : GameStrategy n, ∀ σ₀ : GameStrategy n,
      ∃ t ≤ N, Player1WinsAt b t (playTrajectory n σ₀ σ₁ t) ∧
        ∀ s ≤ t, ¬ Player0WinsAt b s (playTrajectory n σ₀ σ₁ s) := by
  intro hwin
  have h1 := ((optimal_play_iff_aux hn N).2 b).mpr hwin
  rw [hdraw (N + 1)] at h1; exact absurd h1 (by decide)

end Draws

/-! ### Time-Reversal Coupling Between the Percolation Game and $\tilde{H}_n$ -/

section TimeReversalCoupling

private def cellToNoise : BoardCell → LocalNoise
  | .trap => .forceZero | .target => .forceOne | .openCell => .openSite

private lemma cellToNoise_pmf (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁) :
    PMF.map cellToNoise (boardCellPMF ε₀ ε₁ h) = noisePMF ε₁ ε₀ (validNoiseParams_swap h) := by
  ext u
  rw [PMF.map_apply, tsum_eq_sum (s := Finset.univ) fun c hc ↦ absurd (Finset.mem_univ c) hc]
  have huniv : (Finset.univ : Finset BoardCell) = {.trap, .target, .openCell} := by
    ext c; cases c <;> simp
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  cases u <;> simp [cellToNoise, rParam_eq, sub_sub, add_comm]

/-- Horizon-`N` time-reversal map converting a board `b : PercolationBoard` into a space-time
noise grid `NoiseGrid` by reading row `N - 1 - t` at step `t`. -/
def boardToNoiseGrid (N : ℕ) (b : PercolationBoard) : NoiseGrid :=
  fun (t : ℕ) (i : ℤ) ↦ match b (i, (N : ℤ) - 1 - (t : ℤ)) with
    | .trap => LocalNoise.forceZero | .target => LocalNoise.forceOne
    | .openCell => LocalNoise.openSite

theorem boardToNoiseGrid_def (N : ℕ) (b : PercolationBoard) :
    boardToNoiseGrid N b = fun (t : ℕ) (i : ℤ) ↦ match b (i, (N : ℤ) - 1 - (t : ℤ)) with
      | .trap => LocalNoise.forceZero | .target => LocalNoise.forceOne
      | .openCell => LocalNoise.openSite := by exact rfl

@[simp, grind =] theorem boardToNoiseGrid_apply (N : ℕ) (b : PercolationBoard) (t : ℕ) (i : ℤ) :
    boardToNoiseGrid N b t i = match b (i, (N : ℤ) - 1 - (t : ℤ)) with
      | .trap => LocalNoise.forceZero | .target => LocalNoise.forceOne
      | .openCell => LocalNoise.openSite := by exact rfl

@[fun_prop] theorem measurable_boardToNoiseGrid (N : ℕ) : Measurable (boardToNoiseGrid N) := by
  refine measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun i ↦ ?_
  have heq : (fun b : PercolationBoard ↦ boardToNoiseGrid N b t i) =
      cellToNoise ∘ (fun b : PercolationBoard ↦ b (i, (N : ℤ) - 1 - (t : ℤ))) := by
    funext b; cases b (i, (N : ℤ) - 1 - (t : ℤ)) <;> rfl
  rw [heq]; exact (measurable_of_countable _).comp (measurable_pi_apply _)

private def rectBoxSet (S : Finset ℕ) (T : Finset (S × ℤ)) (A : S × ℤ → Set LocalNoise) :
    Set (S → NoiseLayer) := {x | ∀ q ∈ T, x q.1 q.2 ∈ A q}

private def rectBoxFamily (S : Finset ℕ) : Set (Set (S → NoiseLayer)) :=
  {s | ∃ (T : Finset (S × ℤ)) (A : S × ℤ → Set LocalNoise), s = rectBoxSet S T A}

private lemma isPiSystem_rectBoxFamily (S : Finset ℕ) : IsPiSystem (rectBoxFamily S) := by
  classical
  rintro _ ⟨T₁, A₁, rfl⟩ _ ⟨T₂, A₂, rfl⟩ _
  refine ⟨T₁ ∪ T₂, fun q ↦ (if q ∈ T₁ then A₁ q else Set.univ) ∩
    (if q ∈ T₂ then A₂ q else Set.univ), ?_⟩
  ext x; simp only [Set.mem_inter_iff, rectBoxSet, Set.mem_ofPred_eq, Finset.mem_union]
  refine ⟨fun ⟨h1, h2⟩ q hq ↦ ?_, fun h ↦ ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩⟩
  · rcases hq with hq1 | hq2
    · constructor
      · simp only [hq1, ↓reduceIte]; exact h1 q hq1
      · by_cases h2' : q ∈ T₂
        · simp only [h2', ↓reduceIte]; exact h2 q h2'
        · simp only [h2', ↓reduceIte, Set.mem_univ]
    · constructor
      · by_cases h1' : q ∈ T₁
        · simp only [h1', ↓reduceIte]; exact h1 q h1'
        · simp only [h1', ↓reduceIte, Set.mem_univ]
      · simp only [hq2, ↓reduceIte]; exact h2 q hq2
  · have := h q (Or.inl hq); simp only [hq, ↓reduceIte] at this; exact this.1
  · have := h q (Or.inr hq); simp only [hq, ↓reduceIte] at this; exact this.2

private lemma generateFrom_rectBoxFamily (S : Finset ℕ) :
    MeasurableSpace.generateFrom (rectBoxFamily S) =
      (inferInstance : MeasurableSpace (S → NoiseLayer)) := by
  refine le_antisymm (MeasurableSpace.generateFrom_le ?_) ?_
  · rintro _ ⟨T, A, rfl⟩
    have heq : rectBoxSet S T A = ⋂ q ∈ T, (fun x : S → NoiseLayer ↦ x q.1 q.2) ⁻¹' A q := by
      ext x; simp [rectBoxSet]
    rw [heq]; exact MeasurableSet.biInter T.countable_toSet fun q _ ↦
      ((measurable_pi_apply q.2).comp (measurable_pi_apply q.1)) (trivial : MeasurableSet (A q))
  · refine iSup_le fun t ↦ ?_; rw [MeasurableSpace.comap_le_iff_le_map]
    refine iSup_le fun i ↦ ?_; rw [MeasurableSpace.comap_le_iff_le_map]
    intro U _
    have hmem : (fun x : S → NoiseLayer ↦ x t i) ⁻¹' U ∈ rectBoxFamily S :=
      ⟨{(t, i)}, fun _ ↦ U, by ext x; simp [rectBoxSet]⟩
    exact @MeasurableSpace.measurableSet_generateFrom _ (rectBoxFamily S) _ hmem

private lemma restrict_law_eq_pi (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁) (N : ℕ) (S : Finset ℕ) :
    (boardMeasure ε₀ ε₁ h).map (fun b : PercolationBoard ↦ fun t : S ↦ boardToNoiseGrid N b t) =
      Measure.pi (fun _ : S ↦ noiseLayerMeasure ε₁ ε₀ (validNoiseParams_swap h)) := by
  classical
  let h' := validNoiseParams_swap h
  have hmeas_res : Measurable (fun b : PercolationBoard ↦ fun t : S ↦ boardToNoiseGrid N b t) :=
    measurable_pi_iff.mpr fun t ↦ (measurable_pi_apply t.1).comp (measurable_boardToNoiseGrid N)
  refine ext_of_generate_finite (rectBoxFamily S) (generateFrom_rectBoxFamily S).symm
    (isPiSystem_rectBoxFamily S) ?_ (by simp)
  rintro _ ⟨T, A, rfl⟩
  have hset : MeasurableSet (rectBoxSet S T A) := by
    have hm := @MeasurableSpace.measurableSet_generateFrom _ (rectBoxFamily S) _ ⟨T, A, rfl⟩
    rwa [generateFrom_rectBoxFamily S] at hm
  rw [Measure.map_apply hmeas_res hset]
  let emb : S × ℤ ↪ ℤ × ℤ :=
    ⟨fun q ↦ (q.2, (N : ℤ) - 1 - (q.1.1 : ℤ)), fun q₁ q₂ heq ↦ by
      obtain ⟨hi, ht⟩ := Prod.mk.inj heq
      have h12 : (q₁.1.1 : ℤ) = (q₂.1.1 : ℤ) := by omega
      exact Prod.ext (Subtype.ext (Nat.cast_injective h12)) hi⟩
  by_cases hT : T.Nonempty
  · obtain ⟨q₀, _⟩ := hT
    let invS : ℤ × ℤ → S × ℤ :=
      fun p ↦ if hp : ∃ q : S × ℤ, emb q = p then Classical.choose hp else q₀
    have hinv_emb : ∀ q : S × ℤ, invS (emb q) = q := fun q ↦ by
      have hp : ∃ q' : S × ℤ, emb q' = emb q := ⟨q, rfl⟩
      have hd : invS (emb q) = Classical.choose hp := by dsimp only [invS]; split_ifs; rfl
      rw [hd]; exact emb.injective (Classical.choose_spec hp)
    have hpre_board :
        ((fun b : PercolationBoard ↦ fun t : S ↦ boardToNoiseGrid N b t) ⁻¹' rectBoxSet S T A) =
        ((T.image emb : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)).pi (fun p ↦ cellToNoise ⁻¹' A (invS p)) := by
      ext b
      simp only [Set.mem_preimage, rectBoxSet, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe,
        Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, hinv_emb]
      refine forall₂_congr fun q _ ↦ ?_
      cases hb : b (q.2, (N : ℤ) - 1 - (q.1.1 : ℤ)) <;> simp [cellToNoise, hb]
    rw [hpre_board, boardMeasure_def,
      Measure.infinitePi_pi (fun _ : ℤ × ℤ ↦ (boardCellPMF ε₀ ε₁ h).toMeasure) (fun _ _ ↦ trivial),
      Finset.prod_image (fun _ _ _ _ heq ↦ emb.injective heq)]
    have hbox_pi : rectBoxSet S T A = (Set.univ : Set S).pi (fun t : S ↦
        ((T.filter (fun q : S × ℤ ↦ q.1 = t)).image Prod.snd : Set ℤ).pi (fun i ↦ A (t, i))) := by
      ext x; simp only [rectBoxSet, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left,
        Finset.mem_coe, Finset.mem_image, Finset.mem_filter, forall_exists_index, and_imp]
      refine ⟨?_, fun hx ⟨t, i⟩ hq ↦ hx t i (t, i) hq rfl rfl⟩
      rintro hx t i ⟨qt, qi⟩ hq hqt rfl; dsimp only at hqt; subst hqt; exact hx (qt, qi) hq
    rw [hbox_pi, Measure.pi_pi]
    have hlayer_t : ∀ t : S,
        noiseLayerMeasure ε₁ ε₀ h'
          (((T.filter (fun q : S × ℤ ↦ q.1 = t)).image Prod.snd : Set ℤ).pi (fun i ↦ A (t, i))) =
        ∏ q ∈ T.filter (fun q : S × ℤ ↦ q.1 = t), (noisePMF ε₁ ε₀ h').toMeasure (A q) := by
      intro t
      rw [noiseLayerMeasure_def,
        Measure.infinitePi_pi (fun _ : ℤ ↦ (noisePMF ε₁ ε₀ h').toMeasure) (fun _ _ ↦ trivial),
        Finset.prod_image]
      · refine Finset.prod_congr rfl fun q hq ↦ ?_
        obtain ⟨_, rfl⟩ := Finset.mem_filter.mp hq; rfl
      · intro q₁ hq₁ q₂ hq₂ hi
        exact Prod.ext ((Finset.mem_filter.mp hq₁).2.trans (Finset.mem_filter.mp hq₂).2.symm) hi
    simp_rw [hlayer_t]
    rw [← Finset.prod_biUnion]
    · have hbi : Finset.univ.biUnion (fun t : S ↦ T.filter (fun q : S × ℤ ↦ q.1 = t)) = T := by
        ext q; simp
      rw [hbi]; refine Finset.prod_congr rfl fun q _ ↦ ?_
      rw [hinv_emb, ← Measure.map_apply (measurable_of_countable cellToNoise)
          (trivial : MeasurableSet (A q)),
        PMF.toMeasure_map _ (boardCellPMF ε₀ ε₁ h) (measurable_of_countable cellToNoise),
        cellToNoise_pmf]
    · intro t₁ _ t₂ _ hne
      change Disjoint {q ∈ T | q.1 = t₁} {q ∈ T | q.1 = t₂}
      rw [Finset.disjoint_left]; intro q hq₁ hq₂
      exact hne ((Finset.mem_filter.mp hq₁).2.symm.trans (Finset.mem_filter.mp hq₂).2)
  · rw [Finset.not_nonempty_iff_eq_empty] at hT; subst hT
    have hu1 : ((fun b : PercolationBoard ↦ fun t : S ↦ boardToNoiseGrid N b t) ⁻¹'
        rectBoxSet S ∅ A) = Set.univ := by ext b; simp [rectBoxSet]
    have hu2 : rectBoxSet S ∅ A = Set.univ := by ext x; simp [rectBoxSet]
    rw [hu1, hu2, measure_univ, measure_univ]

/-- Pushing forward `boardMeasure ε₀ ε₁ h` along the time-reversal map `boardToNoiseGrid N`
yields `noiseGridMeasure ε₁ ε₀ (validNoiseParams_swap h)` (with noise parameters swapped because
traps have probability `ε₁` and map to `.forceZero`). -/
theorem boardMeasure_map_boardToNoiseGrid (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁) (N : ℕ) :
    (boardMeasure ε₀ ε₁ h).map (boardToNoiseGrid N) =
      noiseGridMeasure ε₁ ε₀ (validNoiseParams_swap h) := by
  let h' := validNoiseParams_swap h
  rw [noiseGridMeasure_def]
  refine Measure.eq_infinitePi _ fun S E hE ↦ ?_
  rw [Measure.map_apply (measurable_boardToNoiseGrid N) (.pi S.countable_toSet fun _ _ ↦ hE _)]
  have hmeas_res : Measurable (fun b : PercolationBoard ↦ fun t : S ↦ boardToNoiseGrid N b t) :=
    measurable_pi_iff.mpr fun t ↦ (measurable_pi_apply t.1).comp (measurable_boardToNoiseGrid N)
  have hpre : (boardToNoiseGrid N ⁻¹' ((S : Set ℕ).pi E)) =
      (fun b : PercolationBoard ↦ fun t : S ↦ boardToNoiseGrid N b t) ⁻¹'
        (Set.univ : Set S).pi (fun t : S ↦ E t.1) := by ext b; simp
  rw [hpre, ← Measure.map_apply hmeas_res (.univ_pi fun t : S ↦ hE t.1),
    restrict_law_eq_pi ε₀ ε₁ h N S, Measure.pi_pi,
    Finset.prod_coe_sort S (fun i ↦ (noiseLayerMeasure ε₁ ε₀ h') (E i))]

/-- Counterexample showing that for `ε₀ ≠ ε₁`, pushing forward `boardMeasure ε₀ ε₁ h` along
`boardToNoiseGrid N` does not equal `noiseGridMeasure ε₀ ε₁ h` without swapping `(ε₀, ε₁)`. -/
theorem errata1_unswapped_noise_mismatch {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hne : ε₀ ≠ ε₁) (N : ℕ) :
    (boardMeasure ε₀ ε₁ h).map (boardToNoiseGrid N) ≠ noiseGridMeasure ε₀ ε₁ h := by
  intro heq
  have hp := (validNoiseParams_iff ε₀ ε₁).mp h
  let E : Set NoiseGrid :=
    (fun ω : NoiseGrid ↦ ω 0) ⁻¹' ((fun u : NoiseLayer ↦ u 0) ⁻¹' {.forceZero})
  have heval : ∀ a b : ℝ, ∀ hab : ValidNoiseParams a b,
      (noiseGridMeasure a b hab) E = ENNReal.ofReal a := fun a b hab ↦ by
    rw [← Measure.map_apply (measurable_pi_apply (0 : ℕ))
        ((measurableSet_singleton _).preimage (measurable_pi_apply (0 : ℤ))),
      noiseGridMeasure_map_eval,
      ← Measure.map_apply (measurable_pi_apply (0 : ℤ)) (measurableSet_singleton _),
      noiseLayerMeasure_map_eval,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), noisePMF_forceZero]
  have hval := congrArg (fun μ : Measure NoiseGrid ↦ μ E) heq
  rw [boardMeasure_map_boardToNoiseGrid, heval, heval] at hval
  exact hne ((ENNReal.ofReal_eq_ofReal_iff hp.2.1 hp.1).mp hval).symm

/-- Deterministic coupling between backward minimax game outcomes on `b` and forward updates
of the envelope PCA $\tilde{H}_n$ on `boardToNoiseGrid N b` started from `?^ℤ`. -/
theorem gameOutcomeAt_eq_graphicalEnv (n N : ℕ) (b : PercolationBoard) :
    ∀ d ≤ N, ∀ i : ℤ,
      gameOutcomeAt n b d (i, (N : ℤ) - (d : ℤ)) =
        graphicalEnv n (fun _ ↦ .unknown) (boardToNoiseGrid N b) d i := by
  intro d
  induction d with
  | zero => intro _ i; simp
  | succ d ih =>
    intro hd i
    have hrow : (N : ℤ) - 1 - (d : ℤ) = (N : ℤ) - ((d + 1 : ℕ) : ℤ) := by omega
    have hrow_next : (N : ℤ) - ((d + 1 : ℕ) : ℤ) + 1 = (N : ℤ) - (d : ℤ) := by omega
    rw [graphicalEnv_succ, graphicalStep_apply, boardToNoiseGrid_apply, hrow]
    cases hb : b (i, (N : ℤ) - ((d + 1 : ℕ) : ℤ)) with
    | trap => rw [gameOutcomeAt_succ_trap hb]; simp
    | target => rw [gameOutcomeAt_succ_target hb]; simp
    | openCell =>
      rw [gameOutcomeAt_succ_openCell hb]
      simp only [envelopeLocalFn_openSite, windowAt_apply, hrow_next, ih (Nat.le_of_succ_le hd)]

/-- At the origin `(0, 0)`, the horizon-`N` game outcome equals the time-`N` envelope PCA state
at site `0` started from `?^ℤ` under `boardToNoiseGrid N b`. -/
theorem gameOutcomeAt_origin_eq_graphicalEnv (n N : ℕ) (b : PercolationBoard) :
    gameOutcomeAt n b N (0, 0) =
      graphicalEnv n (fun _ ↦ .unknown) (boardToNoiseGrid N b) N 0 := by
  simpa using gameOutcomeAt_eq_graphicalEnv n N b N le_rfl 0

end TimeReversalCoupling

/-! ### Almost-Sure Absence of Draws and Zero-Noise Boundary -/

section DrawProbability

/-- If $\mathbb{P}(X_0^{?^\mathbb{Z}}(t) = ?) \to 0$ under noise parameters `(ε₁, ε₀)`, then the
draw event under `boardMeasure ε₀ ε₁ h` has probability zero. -/
theorem prob_isDraw_eq_zero_of_tendsto_unknown_zero (n : ℕ) (ε₀ ε₁ : ℝ)
    (h : ValidNoiseParams ε₀ ε₁)
    (hunk : Tendsto (fun t : ℕ ↦ (noiseGridMeasure ε₁ ε₀ (validNoiseParams_swap h)).real
      {ω | graphicalEnv n (fun _ ↦ .unknown) ω t 0 = .unknown}) atTop (𝓝 0)) :
    (boardMeasure ε₀ ε₁ h).real {b | IsDraw n b} = 0 := by
  refine le_antisymm (ge_of_tendsto' hunk fun N ↦ ?_) measureReal_nonneg
  have hsub : {b : PercolationBoard | IsDraw n b} ⊆
      {b : PercolationBoard | gameOutcomeAt n b N (0, 0) = .unknown} := fun _ hb ↦ hb N
  have heq : {b : PercolationBoard | gameOutcomeAt n b N (0, 0) = .unknown} =
      boardToNoiseGrid N ⁻¹'
        {ω : NoiseGrid | graphicalEnv n (fun _ ↦ .unknown) ω N 0 = .unknown} := by
    ext b; simp [gameOutcomeAt_origin_eq_graphicalEnv]
  have hmeas : MeasurableSet
      {ω : NoiseGrid | graphicalEnv n (fun _ ↦ .unknown) ω N 0 = .unknown} :=
    (measurableSet_singleton (.unknown : EnvelopeState)).preimage
      ((measurable_pi_apply (0 : ℤ)).comp (measurable_graphicalEnv n (fun _ ↦ .unknown) N))
  calc (boardMeasure ε₀ ε₁ h).real {b | IsDraw n b}
      ≤ (boardMeasure ε₀ ε₁ h).real
          {b | gameOutcomeAt n b N (0, 0) = .unknown} := measureReal_mono hsub
    _ = ((boardMeasure ε₀ ε₁ h).map (boardToNoiseGrid N)).real
          {ω | graphicalEnv n (fun _ ↦ .unknown) ω N 0 = .unknown} := by
        rw [heq, Measure.real_def, Measure.real_def,
          Measure.map_apply (measurable_boardToNoiseGrid N) hmeas]
    _ = (noiseGridMeasure ε₁ ε₀ (validNoiseParams_swap h)).real
          {ω | graphicalEnv n (fun _ ↦ .unknown) ω N 0 = .unknown} := by
        rw [boardMeasure_map_boardToNoiseGrid]

private lemma graphicalEnv_allZero_ne_unknown (n : ℕ) (ω : NoiseGrid) (t : ℕ) (i : ℤ) :
    graphicalEnv n (fun _ ↦ .zero) ω t i ≠ .unknown := by
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    simp only [graphicalEnv_succ, graphicalStep_apply]
    cases ω t i with
    | forceZero | forceOne => simp
    | openSite =>
      simp only [envelopeLocalFn_openSite, windowAt_apply]
      split_ifs with h0 h1
      · simp
      · simp
      · exfalso; apply h0; intro k
        cases hk : graphicalEnv n (fun _ ↦ .zero) ω t (i + (k.1 : ℤ)) with
        | zero => rfl
        | one => exact absurd ⟨k, hk⟩ h1
        | unknown => exact absurd hk (ih (i + (k.1 : ℤ)))

/-- If the envelope PCA $\tilde{H}_n$ with noise parameters `(ε₁, ε₀)` is ergodic, then the draw
event under `boardMeasure ε₀ ε₁ h` has probability zero. -/
theorem prob_isDraw_eq_zero_of_isErgodicPCA_envelope (n : ℕ) (ε₀ ε₁ : ℝ)
    (h : ValidNoiseParams ε₀ ε₁)
    (herg : IsErgodicPCA (envelopeKernel n ε₁ ε₀ (validNoiseParams_swap h))) :
    (boardMeasure ε₀ ε₁ h).real {b | IsDraw n b} = 0 := by
  let h' := validNoiseParams_swap h
  rw [isErgodicPCA_iff] at herg
  rcases herg with ⟨μ_inf, hlim, _⟩
  let E₀ : Set (ℤ → EnvelopeState) := {x | x 0 = .unknown}
  have hclopen : IsClopen E₀ :=
    (isClopen_discrete ({.unknown} : Set EnvelopeState)).preimage (continuous_apply (0 : ℤ))
  let f : (ℤ → EnvelopeState) →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨E₀.indicator (fun _ ↦ 1), continuous_const.indicator fun x hx ↦ by
      rw [hclopen.frontier_eq] at hx; exact hx.elim⟩
  let μ_zero : ProbabilityMeasure (ℤ → EnvelopeState) :=
    ⟨Measure.dirac (fun _ ↦ .zero), inferInstance⟩
  let μ_unk : ProbabilityMeasure (ℤ → EnvelopeState) :=
    ⟨Measure.dirac (fun _ ↦ .unknown), inferInstance⟩
  have hint_real : ∀ ν : Measure (ℤ → EnvelopeState), ∫ x, f x ∂ν = ν.real E₀ := fun ν ↦ by
    change ∫ x, E₀.indicator (fun _ ↦ (1 : ℝ)) x ∂ν = ν.real E₀
    rw [integral_indicator hclopen.isOpen.measurableSet, integral_const]; simp [Measure.real_def]
  have hlim_zero := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hlim μ_zero)) f
  have hlim_unk := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hlim μ_unk)) f
  have hzero_fn : (fun t : ℕ ↦ ∫ x, f x ∂(((envelopeKernel n ε₁ ε₀ h' ^ t :
      Kernel (ℤ → EnvelopeState) (ℤ → EnvelopeState)) ∘ₘ
        (μ_zero : Measure (ℤ → EnvelopeState))).toProbabilityMeasure :
      Measure (ℤ → EnvelopeState))) = fun _ ↦ 0 := by
    funext t
    rw [hint_real, Measure.coe_toProbabilityMeasure]
    change (((envelopeKernel n ε₁ ε₀ h' ^ t) ∘ₘ Measure.dirac (fun _ ↦ .zero)).real) E₀ = 0
    rw [← graphicalEnv_map_eq_pow_dirac, Measure.real_def,
      Measure.map_apply (measurable_graphicalEnv n (fun _ ↦ .zero) t) hclopen.isOpen.measurableSet]
    have hemp : ((fun ω ↦ graphicalEnv n (fun _ ↦ .zero) ω t) ⁻¹' E₀) = ∅ := by
      ext ω; simp [E₀, graphicalEnv_allZero_ne_unknown n ω t 0]
    simp [hemp]
  rw [hzero_fn] at hlim_zero
  rw [tendsto_nhds_unique hlim_zero tendsto_const_nhds] at hlim_unk
  refine prob_isDraw_eq_zero_of_tendsto_unknown_zero n ε₀ ε₁ h ?_
  have heq : (fun t : ℕ ↦ (noiseGridMeasure ε₁ ε₀ h').real
      {ω | graphicalEnv n (fun _ ↦ .unknown) ω t 0 = .unknown}) =
    fun t : ℕ ↦ ∫ x, f x ∂(((envelopeKernel n ε₁ ε₀ h' ^ t :
      Kernel (ℤ → EnvelopeState) (ℤ → EnvelopeState)) ∘ₘ
        (μ_unk : Measure (ℤ → EnvelopeState))).toProbabilityMeasure :
        Measure (ℤ → EnvelopeState)) := by
    funext t
    rw [hint_real, Measure.coe_toProbabilityMeasure]
    change (noiseGridMeasure ε₁ ε₀ h').real
        {ω | graphicalEnv n (fun _ ↦ .unknown) ω t 0 = .unknown} =
      (((envelopeKernel n ε₁ ε₀ h' ^ t) ∘ₘ Measure.dirac (fun _ ↦ .unknown)).real) E₀
    rw [← graphicalEnv_map_eq_pow_dirac, Measure.real_def, Measure.real_def,
      Measure.map_apply (measurable_graphicalEnv n (fun _ ↦ .unknown) t)
        hclopen.isOpen.measurableSet]
    rfl
  rw [heq]; exact hlim_unk

/-- At zero noise `(ε₀, ε₁) = (0, 0)`, for every `n ≥ 1`, every site is almost surely open
and the percolation game ends in a draw almost surely. -/
theorem prob_isDraw_eq_one_at_zero_noise {n : ℕ} (hn : 1 ≤ n) :
    (boardMeasure 0 0 ((validNoiseParams_iff 0 0).mpr ⟨le_rfl, le_rfl, by norm_num⟩)).real
      {b | IsDraw n b} = 1 := by
  let h0 : ValidNoiseParams 0 0 := (validNoiseParams_iff 0 0).mpr ⟨le_rfl, le_rfl, by norm_num⟩
  have hae_open : ∀ᵐ b ∂boardMeasure 0 0 h0, ∀ p : ℤ × ℤ, b p = .openCell := by
    rw [ae_all_iff]; intro p; rw [ae_iff]
    have heq : {b : PercolationBoard | ¬ b p = .openCell} =
        ((fun b : PercolationBoard ↦ b p) ⁻¹' {.trap}) ∪
          ((fun b : PercolationBoard ↦ b p) ⁻¹' {.target}) := by
      ext b; cases hbp : b p <;> simp [hbp]
    rw [heq]; refine measure_union_null ?_ ?_
    · rw [← Measure.map_apply (measurable_pi_apply p) (measurableSet_singleton _),
        boardMeasure_map_eval, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        boardCellPMF_trap, ENNReal.ofReal_zero]
    · rw [← Measure.map_apply (measurable_pi_apply p) (measurableSet_singleton _),
        boardMeasure_map_eval, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        boardCellPMF_target, ENNReal.ofReal_zero]
  have hae_draw : ∀ᵐ b ∂boardMeasure 0 0 h0, b ∈ {b | IsDraw n b} := by
    filter_upwards [hae_open] with b hb
    intro N
    suffices ∀ p : ℤ × ℤ, gameOutcomeAt n b N p = .unknown from this (0, 0)
    induction N with
    | zero => intro p; exact gameOutcomeAt_zero n b p
    | succ N ih =>
      intro p; rw [gameOutcomeAt_succ_openCell (hb p)]
      have hnot0 : ¬ ∀ k : Fin n, gameOutcomeAt n b N (p.1 + (k.1 : ℤ), p.2 + 1) = .zero :=
        fun hall ↦ by have := hall ⟨0, hn⟩; rw [ih] at this; exact absurd this (by decide)
      have hnot1 : ¬ ∃ k : Fin n, gameOutcomeAt n b N (p.1 + (k.1 : ℤ), p.2 + 1) = .one := by
        rintro ⟨k, hk⟩; rw [ih] at hk; exact absurd hk (by decide)
      simp [hnot0, hnot1]
  have hmeas_draw : MeasurableSet {b : PercolationBoard | IsDraw n b} := by
    have heq : {b : PercolationBoard | IsDraw n b} =
        ⋂ N : ℕ, {b : PercolationBoard | gameOutcomeAt n b N (0, 0) = .unknown} := by
      ext b; simp [IsDraw]
    rw [heq]; refine MeasurableSet.iInter fun N ↦ ?_
    have heqN : {b : PercolationBoard | gameOutcomeAt n b N (0, 0) = .unknown} =
        boardToNoiseGrid N ⁻¹'
          {ω : NoiseGrid | graphicalEnv n (fun _ ↦ .unknown) ω N 0 = .unknown} := by
      ext b; simp [gameOutcomeAt_origin_eq_graphicalEnv]
    rw [heqN]
    exact ((measurableSet_singleton (.unknown : EnvelopeState)).preimage
      ((measurable_pi_apply (0 : ℤ)).comp
        (measurable_graphicalEnv n (fun _ ↦ .unknown) N))).preimage
      (measurable_boardToNoiseGrid N)
  rw [Measure.real_def]
  have h1 : (boardMeasure 0 0 h0) {b | IsDraw n b} = 1 := by
    have hu := measure_add_measure_compl (μ := boardMeasure 0 0 h0) hmeas_draw
    have hc : (boardMeasure 0 0 h0) {b | IsDraw n b}ᶜ = 0 := ae_iff.mp hae_draw
    rw [hc, add_zero, measure_univ] at hu; exact hu
  change ((boardMeasure 0 0 h0) {b | IsDraw n b}).toReal = 1
  rw [h1, ENNReal.toReal_one]

end DrawProbability

end Papers.arxiv_2506_18632
