module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apostolos I. Rikos, Wei Jiang, Themistoklis
   Charalambous, Karl H. Johansson, "Distributed Optimization with Efficient Communication,
   Event-Triggered Solution Enhancement, and Operation Stopping", arXiv:2504.16477 (v1),
   https://arxiv.org/abs/2504.16477. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16477.QuantizedConsensusReach

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Distributed Quantized Optimization Algorithms (Algorithms 1, 3, and 4)

Formalizes the state-transition executions of the three distributed optimization algorithms from
`arXiv:2504.16477v1` invoking Algorithm 2 (`QuantizedConsensusOutputs`) as their inner coordination
subroutine:

- **Algorithm 1 (`algorithm_1`)**: Quantized Averaged Gradient Descent (`main.tex:886-898`) with
  fixed quantization level `Δ`.
- **Algorithm 3 (`algorithm_2`)**: Quantized Averaged Gradient Descent with event-triggered
  quantization refinement `Δ ↦ Δ / c_r` and distributed stopping (`main.tex:1088-1111`).
- **Algorithm 4 (`algor_4`)**: Quantized Averaged Gradient Descent with $N$-bit finite-range
  adaptive quantization, base shifting `b_q`, zoom-out `Δ ↦ c^{out} Δ`, zoom-in `Δ ↦ Δ / c^{in}`,
  and distributed max-consensus stopping (`main.tex:1195-1239`).

## Main declarations

- `Papers.arxiv_2504_16477.alg1GradStep`, `Alg1Exec`, `exists_alg1Exec`
- `Papers.arxiv_2504_16477.Alg3State`, `initAlg3State`, `Alg3Step`, `Alg3Exec`, `exists_alg3Exec`
- `Papers.arxiv_2504_16477.alg4Quant`, `Alg4State`, `initAlg4State`, `Alg4Step`, `Alg4Exec`

## Source correspondence

- `main.tex` (`arXiv:2504.16477v1`):
  - Algorithm `\ref{algorithm_1}` (`main.tex:886-898`,
    `\eqref{x_medium_update}`--`\eqref{x_final_update}`):
    `alg1GradStep`, `Alg1Exec`, `exists_alg1Exec`.
  - Algorithm `\ref{algorithm_2}` (`main.tex:1088-1111`): `Alg3State`, `Alg3Step`, `Alg3Exec`.
  - Algorithm `\ref{algor_4}` (`main.tex:1195-1239`):
    `alg4Quant`, `Alg4State`, `Alg4Step`, `Alg4Exec`.
-/

public section

namespace Papers.arxiv_2504_16477

open Finset

/-! ### Algorithm 1: Quantized Averaged Gradient Descent (`algorithm_1`) -/

section Algorithm1

/-- Local gradient descent step `z_i^{[k+1]} = x_i^{[k]} - α * g_i(x_i^{[k]})`
(`main.tex:893, 1096, 1203`). -/
def alg1GradStep {V : Type*} (α : ℝ) (g : V → ℝ → ℝ) (x : V → ℝ) (i : V) : ℝ :=
  x i - α * g i (x i)

/-- Definitional unfolding of `alg1GradStep`. -/
theorem alg1GradStep_def {V : Type*} (α : ℝ) (g : V → ℝ → ℝ) (x : V → ℝ) (i : V) :
    alg1GradStep α g x i = x i - α * g i (x i) := by
  unfold alg1GradStep; rfl

/-- Evaluation formula for `alg1GradStep`. -/
@[simp, grind =]
theorem alg1GradStep_apply {V : Type*} (α : ℝ) (g : V → ℝ → ℝ) (x : V → ℝ) (i : V) :
    alg1GradStep α g x i = x i - α * g i (x i) :=
  alg1GradStep_def α g x i

/-- Valid execution trace of Algorithm 1 (`algorithm_1`, `main.tex:886-898`) on digraph `G`
with diameter bound `D`, stepsize `α`, quantization level `Δ`, local gradients `g`, and initial
values `x₀`. -/
structure Alg1Exec {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (D : ℕ) (α Δ : ℝ) (g : V → ℝ → ℝ) (x₀ : V → ℝ) where
  /-- Node iterates `x_i^{[k]}` for `k ≥ 0`. -/
  x : ℕ → V → ℝ
  /-- Initial condition at `k = 0`. -/
  init_eq : x 0 = x₀
  /-- Each step applies local gradient descent followed by a terminating Algorithm 2 run. -/
  step_valid : ∀ k : ℕ,
    QuantizedConsensusOutputs G D Δ
      (fun i ↦ symMidRiseQuant Δ (alg1GradStep α g (x k) i) / Δ) (x (k + 1))

/-- Intermediate gradient-step iterate `z_i^{[k]}` (`z_i^{[k+1]} = x_i^{[k]} - α g_i(x_i^{[k]})`
for `k ≥ 0`, with `z_i^{[0]} = x_i^{[0]}`). -/
def Alg1Exec.z {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {D : ℕ} {α Δ : ℝ} {g : V → ℝ → ℝ} {x₀ : V → ℝ}
    (e : Alg1Exec G D α Δ g x₀) (k : ℕ) (i : V) : ℝ :=
  match k with
  | 0 => e.x 0 i
  | k' + 1 => alg1GradStep α g (e.x k') i

/-- Definitional unfolding of `Alg1Exec.z`. -/
theorem Alg1Exec.z_def {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {D : ℕ} {α Δ : ℝ} {g : V → ℝ → ℝ} {x₀ : V → ℝ}
    (e : Alg1Exec G D α Δ g x₀) (k : ℕ) (i : V) :
    e.z k i = match k with | 0 => e.x 0 i | k' + 1 => alg1GradStep α g (e.x k') i := by
  unfold Alg1Exec.z; rfl

/-- Evaluation of `Alg1Exec.z` at `0`. -/
@[simp, grind =]
theorem Alg1Exec.z_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {D : ℕ} {α Δ : ℝ} {g : V → ℝ → ℝ} {x₀ : V → ℝ}
    (e : Alg1Exec G D α Δ g x₀) (i : V) :
    e.z 0 i = e.x 0 i := by
  rw [Alg1Exec.z_def]

/-- Evaluation of `Alg1Exec.z` at `k + 1`. -/
@[simp, grind =]
theorem Alg1Exec.z_succ {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {D : ℕ} {α Δ : ℝ} {g : V → ℝ → ℝ} {x₀ : V → ℝ}
    (e : Alg1Exec G D α Δ g x₀) (k : ℕ) (i : V) :
    e.z (k + 1) i = alg1GradStep α g (e.x k) i := by
  rw [Alg1Exec.z_def]

/-- Network average `\hat{x}^{[k]} = (1 / n) ∑_i x_i^{[k]}` (`main.tex:1002`). -/
noncomputable def Alg1Exec.xHat {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {D : ℕ} {α Δ : ℝ} {g : V → ℝ → ℝ} {x₀ : V → ℝ}
    (e : Alg1Exec G D α Δ g x₀) (k : ℕ) : ℝ :=
  (1 / (Fintype.card V : ℝ)) * ∑ i : V, e.x k i

/-- Definitional unfolding of `Alg1Exec.xHat`. -/
theorem Alg1Exec.xHat_def {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {D : ℕ} {α Δ : ℝ} {g : V → ℝ → ℝ} {x₀ : V → ℝ}
    (e : Alg1Exec G D α Δ g x₀) (k : ℕ) :
    e.xHat k = (1 / (Fintype.card V : ℝ)) * ∑ i : V, e.x k i := by
  unfold Alg1Exec.xHat; rfl

/-- Evaluation formula for `Alg1Exec.xHat`. -/
@[simp, grind =]
theorem Alg1Exec.xHat_apply {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {D : ℕ} {α Δ : ℝ} {g : V → ℝ → ℝ} {x₀ : V → ℝ}
    (e : Alg1Exec G D α Δ g x₀) (k : ℕ) :
    e.xHat k = (1 / (Fintype.card V : ℝ)) * ∑ i : V, e.x k i :=
  e.xHat_def k

/-- Network average `\hat{z}^{[k]} = (1 / n) ∑_i z_i^{[k]}` (`main.tex:1002`). -/
noncomputable def Alg1Exec.zHat {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {D : ℕ} {α Δ : ℝ} {g : V → ℝ → ℝ} {x₀ : V → ℝ}
    (e : Alg1Exec G D α Δ g x₀) (k : ℕ) : ℝ :=
  (1 / (Fintype.card V : ℝ)) * ∑ i : V, e.z k i

/-- Definitional unfolding of `Alg1Exec.zHat`. -/
theorem Alg1Exec.zHat_def {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {D : ℕ} {α Δ : ℝ} {g : V → ℝ → ℝ} {x₀ : V → ℝ}
    (e : Alg1Exec G D α Δ g x₀) (k : ℕ) :
    e.zHat k = (1 / (Fintype.card V : ℝ)) * ∑ i : V, e.z k i := by
  unfold Alg1Exec.zHat; rfl

/-- Evaluation formula for `Alg1Exec.zHat`. -/
@[simp, grind =]
theorem Alg1Exec.zHat_apply {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {D : ℕ} {α Δ : ℝ} {g : V → ℝ → ℝ} {x₀ : V → ℝ}
    (e : Alg1Exec G D α Δ g x₀) (k : ℕ) :
    e.zHat k = (1 / (Fintype.card V : ℝ)) * ∑ i : V, e.z k i :=
  e.zHat_def k

/-- For `k ≥ 1`, all nodes agree at step `k` along any Algorithm 1 execution when `G` is strongly
connected with `0 < D` and `G.diam ≤ D`. -/
theorem Alg1Exec.x_eq_of_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hG : G.IsStronglyConnected) {D : ℕ} (hD : 0 < D) (hDiam : G.diam ≤ D)
    {α Δ : ℝ} {g : V → ℝ → ℝ} {x₀ : V → ℝ} (e : Alg1Exec G D α Δ g x₀)
    {k : ℕ} (hk : 1 ≤ k) (i j : V) :
    e.x k i = e.x k j := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hout := e.step_valid m
  rw [QuantizedConsensusOutputs_def] at hout
  obtain ⟨r, hr⟩ := hout
  rw [hr]
  exact r.out_eq hG hD hDiam i j

/-- For `k ≥ 1`, every node's iterate `e.x k i` equals the network average `e.xHat k`. -/
theorem Alg1Exec.x_eq_xHat_of_pos {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} (hG : G.IsStronglyConnected) {D : ℕ} (hD : 0 < D) (hDiam : G.diam ≤ D)
    {α Δ : ℝ} {g : V → ℝ → ℝ} {x₀ : V → ℝ} (e : Alg1Exec G D α Δ g x₀)
    {k : ℕ} (hk : 1 ≤ k) (i : V) :
    e.x k i = e.xHat k := by
  rw [Alg1Exec.xHat_apply]
  have hconst : ∀ j : V, e.x k j = e.x k i := fun j ↦ e.x_eq_of_pos hG hD hDiam hk j i
  simp_rw [hconst]
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div,
    inv_mul_cancel_left₀ hn]

/-- **Existence of Algorithm 1 executions**: on any nonempty finite strongly connected digraph `G`
with `0 < D`, `G.diam ≤ D`, and `Δ ≠ 0`, an infinite Algorithm 1 trajectory always exists. -/
theorem exists_alg1Exec {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} (hG : G.IsStronglyConnected) {D : ℕ} (hD : 0 < D) (hDiam : G.diam ≤ D)
    (α : ℝ) {Δ : ℝ} (hΔ : Δ ≠ 0) (g : V → ℝ → ℝ) (x₀ : V → ℝ) :
    Nonempty (Alg1Exec G D α Δ g x₀) := by
  let nextFn : (V → ℝ) → V → ℝ := fun x ↦
    (Classical.choice (exists_quantizedConsensusRun_of_symMidRiseQuant hG hD hDiam hΔ
      (alg1GradStep α g x))).out
  let xSeq : ℕ → V → ℝ := Nat.rec x₀ fun _ prev ↦ nextFn prev
  refine ⟨⟨xSeq, rfl, fun k ↦ ?_⟩⟩
  rw [QuantizedConsensusOutputs_def]
  exact ⟨Classical.choice (exists_quantizedConsensusRun_of_symMidRiseQuant hG hD hDiam hΔ
    (alg1GradStep α g (xSeq k))), rfl⟩

end Algorithm1

/-! ### Algorithm 3: Event-Triggered Zooming & Distributed Stopping (`algorithm_2`) -/

section Algorithm3

/-- Operational state of Algorithm 3 (`algorithm_2`, `main.tex:1088-1111`) at step `k`. -/
structure Alg3State (V : Type*) where
  /-- Current iterate `x_i^{[k]}`. -/
  x : V → ℝ
  /-- Active quantization level `Δ`. -/
  Δ : ℝ
  /-- Total number of convergence-trigger events `ν_total`. -/
  nuTotal : ℕ
  /-- Value `x_i^{[γ_β]}` at the most recent convergence point (initially `x₀`). -/
  prevConv : V → ℝ
  /-- Whether max-consensus termination has occurred. -/
  terminated : Bool

/-- Initial state of Algorithm 3 (`main.tex:1093`): `ν_total = 0`, `γ_0 = 0`, `terminated = false`.
-/
def initAlg3State {V : Type*} (x₀ : V → ℝ) (Δ₀ : ℝ) : Alg3State V where
  x := x₀
  Δ := Δ₀
  nuTotal := 0
  prevConv := x₀
  terminated := false

/-- Definitional unfolding of `initAlg3State`. -/
theorem initAlg3State_def {V : Type*} (x₀ : V → ℝ) (Δ₀ : ℝ) :
    initAlg3State x₀ Δ₀ = ⟨x₀, Δ₀, 0, x₀, false⟩ := by
  unfold initAlg3State; rfl

/-- Single iteration transition of Algorithm 3 (`algorithm_2`, `main.tex:1094-1108`).
When `¬ s.terminated`, nodes perform local gradient descent, run Algorithm 2 at the current
quantization level `s.Δ`, check convergence `∀ i, xNext i = s.x i`, and either terminate (if all
nodes pass the `(εs1, εs2)` stopping criteria) or refine `s.Δ ↦ s.Δ / cr`. -/
def Alg3Step {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) (D : ℕ)
    (α : ℝ) (f g : V → ℝ → ℝ) (εs1 εs2 : ℝ) (cr : ℕ) (s s' : Alg3State V) : Prop :=
  if s.terminated then s' = s
  else
    ∃ xNext : V → ℝ,
      QuantizedConsensusOutputs G D s.Δ
        (fun i ↦ symMidRiseQuant s.Δ (alg1GradStep α g s.x i) / s.Δ) xNext ∧
      if ∀ i : V, xNext i = s.x i then
        if ∀ i : V, |f i (s.prevConv i) - f i (xNext i)| ≤ εs1 ∧ |g i (xNext i)| ≤ εs2 then
          s' = ⟨xNext, s.Δ, s.nuTotal + 1, xNext, true⟩
        else
          s' = ⟨xNext, s.Δ / (cr : ℝ), s.nuTotal + 1, xNext, false⟩
      else
        s' = ⟨xNext, s.Δ, s.nuTotal, s.prevConv, false⟩

/-- Definitional unfolding of `Alg3Step`. -/
theorem Alg3Step_def {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) (D : ℕ)
    (α : ℝ) (f g : V → ℝ → ℝ) (εs1 εs2 : ℝ) (cr : ℕ) (s s' : Alg3State V) :
    Alg3Step G D α f g εs1 εs2 cr s s' =
      (if s.terminated then s' = s
       else
         ∃ xNext : V → ℝ,
           QuantizedConsensusOutputs G D s.Δ
             (fun i ↦ symMidRiseQuant s.Δ (alg1GradStep α g s.x i) / s.Δ) xNext ∧
           if ∀ i : V, xNext i = s.x i then
             if ∀ i : V, |f i (s.prevConv i) - f i (xNext i)| ≤ εs1 ∧ |g i (xNext i)| ≤ εs2 then
               s' = ⟨xNext, s.Δ, s.nuTotal + 1, xNext, true⟩
             else
               s' = ⟨xNext, s.Δ / (cr : ℝ), s.nuTotal + 1, xNext, false⟩
           else
             s' = ⟨xNext, s.Δ, s.nuTotal, s.prevConv, false⟩) := by
  unfold Alg3Step; rfl

/-- Characterization of an active (`¬ s.terminated`) step of Algorithm 3. -/
theorem Alg3Step_iff_of_not_terminated {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {D : ℕ} {α : ℝ} {f g : V → ℝ → ℝ} {εs1 εs2 : ℝ} {cr : ℕ}
    {s s' : Alg3State V} (hterm : s.terminated = false) :
    Alg3Step G D α f g εs1 εs2 cr s s' ↔
      ∃ xNext : V → ℝ,
        QuantizedConsensusOutputs G D s.Δ
          (fun i ↦ symMidRiseQuant s.Δ (alg1GradStep α g s.x i) / s.Δ) xNext ∧
        (if ∀ i : V, xNext i = s.x i then
          if ∀ i : V, |f i (s.prevConv i) - f i (xNext i)| ≤ εs1 ∧ |g i (xNext i)| ≤ εs2 then
            s' = ⟨xNext, s.Δ, s.nuTotal + 1, xNext, true⟩
          else
            s' = ⟨xNext, s.Δ / (cr : ℝ), s.nuTotal + 1, xNext, false⟩
        else
          s' = ⟨xNext, s.Δ, s.nuTotal, s.prevConv, false⟩) := by
  rw [Alg3Step_def, hterm]
  rfl

/-- Characterization of a terminated step of Algorithm 3. -/
theorem Alg3Step_iff_of_terminated {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {D : ℕ} {α : ℝ} {f g : V → ℝ → ℝ} {εs1 εs2 : ℝ} {cr : ℕ}
    {s s' : Alg3State V} (hterm : s.terminated = true) :
    Alg3Step G D α f g εs1 εs2 cr s s' ↔ s' = s := by
  rw [Alg3Step_def, hterm]
  rfl

/-- Valid execution trace of Algorithm 3 (`algorithm_2`, `main.tex:1088-1111`). -/
structure Alg3Exec {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (D : ℕ) (α Δ₀ : ℝ) (f g : V → ℝ → ℝ) (εs1 εs2 : ℝ) (cr : ℕ)
    (x₀ : V → ℝ) where
  /-- State trajectory `s_0, s_1, ...`. -/
  state : ℕ → Alg3State V
  /-- Initial state at `k = 0`. -/
  init_eq : state 0 = initAlg3State x₀ Δ₀
  /-- Valid Algorithm 3 transition at every `k`. -/
  step_valid : ∀ k : ℕ, Alg3Step G D α f g εs1 εs2 cr (state k) (state (k + 1))

/-- Node iterates `x_i^{[k]}` along an Algorithm 3 execution. -/
def Alg3Exec.x {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {D : ℕ} {α Δ₀ : ℝ} {f g : V → ℝ → ℝ} {εs1 εs2 : ℝ} {cr : ℕ}
    {x₀ : V → ℝ} (e : Alg3Exec G D α Δ₀ f g εs1 εs2 cr x₀) (k : ℕ) (i : V) : ℝ :=
  (e.state k).x i

/-- Definitional unfolding of `Alg3Exec.x`. -/
theorem Alg3Exec.x_def {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {D : ℕ} {α Δ₀ : ℝ} {f g : V → ℝ → ℝ} {εs1 εs2 : ℝ} {cr : ℕ}
    {x₀ : V → ℝ} (e : Alg3Exec G D α Δ₀ f g εs1 εs2 cr x₀) (k : ℕ) (i : V) :
    e.x k i = (e.state k).x i := by
  unfold Alg3Exec.x; rfl

/-- Evaluation formula for `Alg3Exec.x`. -/
@[simp, grind =]
theorem Alg3Exec.x_apply {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {D : ℕ} {α Δ₀ : ℝ} {f g : V → ℝ → ℝ} {εs1 εs2 : ℝ} {cr : ℕ}
    {x₀ : V → ℝ} (e : Alg3Exec G D α Δ₀ f g εs1 εs2 cr x₀) (k : ℕ) (i : V) :
    e.x k i = (e.state k).x i :=
  e.x_def k i

/-- Active quantization level `Δ` at the start of iteration `k` in Algorithm 3. -/
def Alg3Exec.Δ {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {D : ℕ} {α Δ₀ : ℝ} {f g : V → ℝ → ℝ} {εs1 εs2 : ℝ} {cr : ℕ}
    {x₀ : V → ℝ} (e : Alg3Exec G D α Δ₀ f g εs1 εs2 cr x₀) (k : ℕ) : ℝ :=
  (e.state k).Δ

/-- Definitional unfolding of `Alg3Exec.Δ`. -/
theorem Alg3Exec.Δ_def {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {D : ℕ} {α Δ₀ : ℝ} {f g : V → ℝ → ℝ} {εs1 εs2 : ℝ} {cr : ℕ}
    {x₀ : V → ℝ} (e : Alg3Exec G D α Δ₀ f g εs1 εs2 cr x₀) (k : ℕ) :
    e.Δ k = (e.state k).Δ := by
  unfold Alg3Exec.Δ; rfl

/-- Evaluation formula for `Alg3Exec.Δ`. -/
@[simp, grind =]
theorem Alg3Exec.Δ_apply {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {D : ℕ} {α Δ₀ : ℝ} {f g : V → ℝ → ℝ} {εs1 εs2 : ℝ} {cr : ℕ}
    {x₀ : V → ℝ} (e : Alg3Exec G D α Δ₀ f g εs1 εs2 cr x₀) (k : ℕ) :
    e.Δ k = (e.state k).Δ :=
  e.Δ_def k

/-- Intermediate gradient iterate `z_i^{[k]}` along an Algorithm 3 execution. -/
def Alg3Exec.z {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {D : ℕ} {α Δ₀ : ℝ} {f g : V → ℝ → ℝ} {εs1 εs2 : ℝ} {cr : ℕ}
    {x₀ : V → ℝ} (e : Alg3Exec G D α Δ₀ f g εs1 εs2 cr x₀) (k : ℕ) (i : V) : ℝ :=
  match k with
  | 0 => e.x 0 i
  | k' + 1 => alg1GradStep α g (e.x k') i

/-- Definitional unfolding of `Alg3Exec.z`. -/
theorem Alg3Exec.z_def {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {D : ℕ} {α Δ₀ : ℝ} {f g : V → ℝ → ℝ} {εs1 εs2 : ℝ} {cr : ℕ}
    {x₀ : V → ℝ} (e : Alg3Exec G D α Δ₀ f g εs1 εs2 cr x₀) (k : ℕ) (i : V) :
    e.z k i = match k with | 0 => e.x 0 i | k' + 1 => alg1GradStep α g (e.x k') i := by
  unfold Alg3Exec.z; rfl

/-- Evaluation of `Alg3Exec.z` at `0`. -/
@[simp, grind =]
theorem Alg3Exec.z_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {D : ℕ} {α Δ₀ : ℝ} {f g : V → ℝ → ℝ} {εs1 εs2 : ℝ} {cr : ℕ}
    {x₀ : V → ℝ} (e : Alg3Exec G D α Δ₀ f g εs1 εs2 cr x₀) (i : V) :
    e.z 0 i = e.x 0 i := by
  rw [Alg3Exec.z_def]

/-- Evaluation of `Alg3Exec.z` at `k + 1`. -/
@[simp, grind =]
theorem Alg3Exec.z_succ {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {D : ℕ} {α Δ₀ : ℝ} {f g : V → ℝ → ℝ} {εs1 εs2 : ℝ} {cr : ℕ}
    {x₀ : V → ℝ} (e : Alg3Exec G D α Δ₀ f g εs1 εs2 cr x₀) (k : ℕ) (i : V) :
    e.z (k + 1) i = alg1GradStep α g (e.x k) i := by
  rw [Alg3Exec.z_def]

/-- Network average `\hat{x}^{[k]}` along an Algorithm 3 execution. -/
noncomputable def Alg3Exec.xHat {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {D : ℕ} {α Δ₀ : ℝ} {f g : V → ℝ → ℝ} {εs1 εs2 : ℝ} {cr : ℕ}
    {x₀ : V → ℝ} (e : Alg3Exec G D α Δ₀ f g εs1 εs2 cr x₀) (k : ℕ) : ℝ :=
  (1 / (Fintype.card V : ℝ)) * ∑ i : V, e.x k i

/-- Definitional unfolding of `Alg3Exec.xHat`. -/
theorem Alg3Exec.xHat_def {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {D : ℕ} {α Δ₀ : ℝ} {f g : V → ℝ → ℝ} {εs1 εs2 : ℝ} {cr : ℕ}
    {x₀ : V → ℝ} (e : Alg3Exec G D α Δ₀ f g εs1 εs2 cr x₀) (k : ℕ) :
    e.xHat k = (1 / (Fintype.card V : ℝ)) * ∑ i : V, e.x k i := by
  unfold Alg3Exec.xHat; rfl

/-- Evaluation formula for `Alg3Exec.xHat`. -/
@[simp, grind =]
theorem Alg3Exec.xHat_apply {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {D : ℕ} {α Δ₀ : ℝ} {f g : V → ℝ → ℝ} {εs1 εs2 : ℝ} {cr : ℕ}
    {x₀ : V → ℝ} (e : Alg3Exec G D α Δ₀ f g εs1 εs2 cr x₀) (k : ℕ) :
    e.xHat k = (1 / (Fintype.card V : ℝ)) * ∑ i : V, e.x k i :=
  e.xHat_def k

/-- Network average `\hat{z}^{[k]}` along an Algorithm 3 execution. -/
noncomputable def Alg3Exec.zHat {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {D : ℕ} {α Δ₀ : ℝ} {f g : V → ℝ → ℝ} {εs1 εs2 : ℝ} {cr : ℕ}
    {x₀ : V → ℝ} (e : Alg3Exec G D α Δ₀ f g εs1 εs2 cr x₀) (k : ℕ) : ℝ :=
  (1 / (Fintype.card V : ℝ)) * ∑ i : V, e.z k i

/-- Definitional unfolding of `Alg3Exec.zHat`. -/
theorem Alg3Exec.zHat_def {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {D : ℕ} {α Δ₀ : ℝ} {f g : V → ℝ → ℝ} {εs1 εs2 : ℝ} {cr : ℕ}
    {x₀ : V → ℝ} (e : Alg3Exec G D α Δ₀ f g εs1 εs2 cr x₀) (k : ℕ) :
    e.zHat k = (1 / (Fintype.card V : ℝ)) * ∑ i : V, e.z k i := by
  unfold Alg3Exec.zHat; rfl

/-- Evaluation formula for `Alg3Exec.zHat`. -/
@[simp, grind =]
theorem Alg3Exec.zHat_apply {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {D : ℕ} {α Δ₀ : ℝ} {f g : V → ℝ → ℝ} {εs1 εs2 : ℝ} {cr : ℕ}
    {x₀ : V → ℝ} (e : Alg3Exec G D α Δ₀ f g εs1 εs2 cr x₀) (k : ℕ) :
    e.zHat k = (1 / (Fintype.card V : ℝ)) * ∑ i : V, e.z k i :=
  e.zHat_def k

/-- Positivity of the active quantization level `e.Δ k` across all steps of Algorithm 3
whenever `0 < Δ₀` and `0 < cr`. -/
theorem Alg3Exec.Δ_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {D : ℕ} {α Δ₀ : ℝ} (hΔ₀ : 0 < Δ₀)
    {f g : V → ℝ → ℝ} {εs1 εs2 : ℝ} {cr : ℕ} (hcr : 0 < cr) {x₀ : V → ℝ}
    (e : Alg3Exec G D α Δ₀ f g εs1 εs2 cr x₀) (k : ℕ) :
    0 < e.Δ k := by
  induction k with
  | zero =>
    rw [Alg3Exec.Δ_apply, e.init_eq, initAlg3State_def]
    exact hΔ₀
  | succ k ih =>
    rw [Alg3Exec.Δ_apply] at ih ⊢
    have hstep := e.step_valid k
    cases hterm : (e.state k).terminated
    · rw [Alg3Step_iff_of_not_terminated hterm] at hstep
      rcases hstep with ⟨xNext, _, hbr⟩
      split_ifs at hbr
      · rw [hbr]; exact ih
      · rw [hbr]; exact div_pos ih (Nat.cast_pos.mpr hcr)
      · rw [hbr]; exact ih
    · rw [Alg3Step_iff_of_terminated hterm] at hstep
      rw [hstep]; exact ih

/-- All nodes agree on `e.x k i = e.x k j` at every active step `k ≥ 1` (and at the termination
transition step) of Algorithm 3. -/
theorem Alg3Exec.x_eq_of_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hG : G.IsStronglyConnected) {D : ℕ} (hD : 0 < D) (hDiam : G.diam ≤ D)
    {α Δ₀ : ℝ} {f g : V → ℝ → ℝ} {εs1 εs2 : ℝ} {cr : ℕ} {x₀ : V → ℝ}
    (e : Alg3Exec G D α Δ₀ f g εs1 εs2 cr x₀) {k : ℕ} (hk : 1 ≤ k)
    (hact : (e.state (k - 1)).terminated = false) (i j : V) :
    e.x k i = e.x k j := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hstep := e.step_valid m
  simp only [Nat.add_sub_cancel] at hact
  rw [Alg3Step_iff_of_not_terminated hact] at hstep
  rcases hstep with ⟨xNext, hout, hbr⟩
  rw [QuantizedConsensusOutputs_def] at hout
  obtain ⟨r, rfl⟩ := hout
  have hxeq : (e.state (m + 1)).x = r.out := by
    split_ifs at hbr <;> rw [hbr]
  rw [Alg3Exec.x_apply, Alg3Exec.x_apply, hxeq]
  exact r.out_eq hG hD hDiam i j

/-- At any active step `k ≥ 1` of Algorithm 3, `e.x k i = e.xHat k`. -/
theorem Alg3Exec.x_eq_xHat_of_pos {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} (hG : G.IsStronglyConnected) {D : ℕ} (hD : 0 < D) (hDiam : G.diam ≤ D)
    {α Δ₀ : ℝ} {f g : V → ℝ → ℝ} {εs1 εs2 : ℝ} {cr : ℕ} {x₀ : V → ℝ}
    (e : Alg3Exec G D α Δ₀ f g εs1 εs2 cr x₀) {k : ℕ} (hk : 1 ≤ k)
    (hact : (e.state (k - 1)).terminated = false) (i : V) :
    e.x k i = e.xHat k := by
  rw [Alg3Exec.xHat_apply]
  have hconst : ∀ j : V, e.x k j = e.x k i :=
    fun j ↦ e.x_eq_of_pos hG hD hDiam hk hact j i
  simp_rw [hconst]
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div,
    inv_mul_cancel_left₀ hn]

/-- **Existence of Algorithm 3 executions**: for `0 < Δ₀` and `0 < cr` on a nonempty finite
strongly connected digraph `G` with `0 < D` and `G.diam ≤ D`, a valid trajectory always exists. -/
theorem exists_alg3Exec {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} (hG : G.IsStronglyConnected) {D : ℕ} (hD : 0 < D) (hDiam : G.diam ≤ D)
    (α : ℝ) {Δ₀ : ℝ} (hΔ₀ : 0 < Δ₀) (f g : V → ℝ → ℝ) (εs1 εs2 : ℝ)
    {cr : ℕ} (hcr : 0 < cr) (x₀ : V → ℝ) :
    Nonempty (Alg3Exec G D α Δ₀ f g εs1 εs2 cr x₀) := by
  let stepPair : (s : Alg3State V) → 0 < s.Δ → { s' : Alg3State V //
      0 < s'.Δ ∧ Alg3Step G D α f g εs1 εs2 cr s s' } := by
    intro s hsΔ
    classical
    by_cases hterm : s.terminated = true
    · refine ⟨s, hsΔ, ?_⟩
      rw [Alg3Step_iff_of_terminated hterm]
    · have hfalse : s.terminated = false := Bool.eq_false_iff.mpr hterm
      let r := Classical.choice (exists_quantizedConsensusRun_of_symMidRiseQuant hG hD hDiam
        hsΔ.ne' (alg1GradStep α g s.x))
      let xNext := r.out
      have hout : QuantizedConsensusOutputs G D s.Δ
          (fun i ↦ symMidRiseQuant s.Δ (alg1GradStep α g s.x i) / s.Δ) xNext :=
        (QuantizedConsensusOutputs_def G D s.Δ
          (fun i ↦ symMidRiseQuant s.Δ (alg1GradStep α g s.x i) / s.Δ) xNext).mpr ⟨r, rfl⟩
      by_cases hconv : ∀ i : V, xNext i = s.x i
      · have hxEq : xNext = s.x := funext hconv
        by_cases hstop : ∀ i : V,
            |f i (s.prevConv i) - f i (xNext i)| ≤ εs1 ∧ |g i (xNext i)| ≤ εs2
        · refine ⟨⟨xNext, s.Δ, s.nuTotal + 1, xNext, true⟩, hsΔ, ?_⟩
          rw [Alg3Step_iff_of_not_terminated hfalse]
          refine ⟨xNext, hout, ?_⟩
          have hstop' := hstop
          simp only [hxEq] at hstop' ⊢
          simp [hstop']
        · refine ⟨⟨xNext, s.Δ / (cr : ℝ), s.nuTotal + 1, xNext, false⟩,
            div_pos hsΔ (Nat.cast_pos.mpr hcr), ?_⟩
          rw [Alg3Step_iff_of_not_terminated hfalse]
          refine ⟨xNext, hout, ?_⟩
          have hstop' := hstop
          simp only [hxEq] at hstop' ⊢
          simp [hstop']
      · refine ⟨⟨xNext, s.Δ, s.nuTotal, s.prevConv, false⟩, hsΔ, ?_⟩
        rw [Alg3Step_iff_of_not_terminated hfalse]
        exact ⟨xNext, hout, by simp [hconv]⟩
  let seq : ℕ → { s : Alg3State V // 0 < s.Δ } :=
    Nat.rec ⟨initAlg3State x₀ Δ₀, by rw [initAlg3State_def]; exact hΔ₀⟩
      fun _ p ↦ ⟨(stepPair p.1 p.2).1, (stepPair p.1 p.2).2.1⟩
  refine ⟨⟨fun k ↦ (seq k).1, rfl, fun k ↦ (stepPair (seq k).1 (seq k).2).2.2⟩⟩

end Algorithm3

/-! ### Algorithm 4: $N$-Bit Finite-Range Adaptive Quantization (`algor_4`) -/

section Algorithm4

/-- Choice between the base-shifted $N$-bit mid-rise uniform quantizer `shiftedMidRiseQuant`
(`useShifted = true`, matching `Q^{3MRU}` and Fig. 1 at `main.tex:624-699`) and the literal formula
`finiteMidRiseQuant` (`useShifted = false`, `main.tex:614-617`). -/
noncomputable def alg4Quant (useShifted : Bool) (N : ℕ) (b_q ξ Δ : ℝ) : ℝ :=
  if useShifted then shiftedMidRiseQuant N b_q ξ Δ else finiteMidRiseQuant (N : ℤ) b_q ξ Δ

/-- Definitional unfolding of `alg4Quant`. -/
theorem alg4Quant_def (useShifted : Bool) (N : ℕ) (b_q ξ Δ : ℝ) :
    alg4Quant useShifted N b_q ξ Δ =
      if useShifted then shiftedMidRiseQuant N b_q ξ Δ
      else finiteMidRiseQuant (N : ℤ) b_q ξ Δ := by
  unfold alg4Quant; rfl

/-- Evaluation of `alg4Quant` for `useShifted = true`. -/
@[simp, grind =]
theorem alg4Quant_true (N : ℕ) (b_q ξ Δ : ℝ) :
    alg4Quant true N b_q ξ Δ = shiftedMidRiseQuant N b_q ξ Δ := by
  rw [alg4Quant_def]; simp

/-- Evaluation of `alg4Quant` for `useShifted = false`. -/
@[simp, grind =]
theorem alg4Quant_false (N : ℕ) (b_q ξ Δ : ℝ) :
    alg4Quant false N b_q ξ Δ = finiteMidRiseQuant (N : ℤ) b_q ξ Δ := by
  rw [alg4Quant_def]; simp

/-- Operational state of Algorithm 4 (`algor_4`, `main.tex:1195-1239`) at step `k`. -/
structure Alg4State (V : Type*) where
  /-- Current iterate `x_i^{[k]}`. -/
  x : V → ℝ
  /-- Current quantizer base `b_q`. -/
  b_q : ℝ
  /-- Active quantization level `Δ^{[ν_total]}`. -/
  Δ : ℝ
  /-- Zoom-in counter `ν_in`. -/
  nuIn : ℕ
  /-- Zoom-out counter `ν_out`. -/
  nuOut : ℕ
  /-- Total trigger counter `ν_total`. -/
  nuTotal : ℕ
  /-- Value `x_i^{[γ_β]}` at the most recent convergence point (initially `x₀`). -/
  prevConv : V → ℝ
  /-- Whether max-consensus termination has occurred. -/
  terminated : Bool

/-- Initial state of Algorithm 4 (`main.tex:1200`): `b_q = 0`, `ν_in = ν_out = ν_total = 0`,
`terminated = false`. -/
def initAlg4State {V : Type*} (x₀ : V → ℝ) (Δ₀ : ℝ) : Alg4State V where
  x := x₀
  b_q := 0
  Δ := Δ₀
  nuIn := 0
  nuOut := 0
  nuTotal := 0
  prevConv := x₀
  terminated := false

/-- Definitional unfolding of `initAlg4State`. -/
theorem initAlg4State_def {V : Type*} (x₀ : V → ℝ) (Δ₀ : ℝ) :
    initAlg4State x₀ Δ₀ = ⟨x₀, 0, Δ₀, 0, 0, 0, x₀, false⟩ := by
  unfold initAlg4State; rfl

/-- Single iteration transition of Algorithm 4 (`algor_4`, `main.tex:1201-1236`).
When `¬ s.terminated`, nodes perform local gradient descent, run Algorithm 2 on the bounded $N$-bit
quantized values `alg4Quant useShifted N s.b_q zNext s.Δ / s.Δ`, check convergence
`∀ i, xNext i = s.x i`, and either terminate, zoom out (`Δ ↦ cout * Δ`, `b_q ↦ xNext`), or
zoom in (`Δ ↦ Δ / cin`, `b_q ↦ xNext`). -/
def Alg4Step {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) (D N : ℕ) (useShifted : Bool)
    (α : ℝ) (f g : V → ℝ → ℝ) (εs1 εs2 cin cout : ℝ) (s s' : Alg4State V) : Prop :=
  if s.terminated then s' = s
  else
    let v₀ : V := Classical.arbitrary V
    ∃ xNext : V → ℝ,
      QuantizedConsensusOutputs G D s.Δ
        (fun i ↦ alg4Quant useShifted N s.b_q (alg1GradStep α g s.x i) s.Δ / s.Δ) xNext ∧
      if ∀ i : V, xNext i = s.x i then
        if ∀ i : V, |f i (s.prevConv i) - f i (xNext i)| ≤ εs1 ∧ |g i (xNext i)| ≤ εs2 then
          s' = ⟨xNext, s.b_q, s.Δ, s.nuIn, s.nuOut, s.nuTotal + 1, xNext, true⟩
        else if xNext v₀ ≥ s.b_q + (N : ℝ) * s.Δ ∨ xNext v₀ < s.b_q - (N : ℝ) * s.Δ then
          s' = ⟨xNext, xNext v₀, cout * s.Δ, s.nuIn, s.nuOut + 1, s.nuTotal + 1, xNext, false⟩
        else
          s' = ⟨xNext, xNext v₀, s.Δ / cin, s.nuIn + 1, s.nuOut, s.nuTotal + 1, xNext, false⟩
      else
        s' = ⟨xNext, s.b_q, s.Δ, s.nuIn, s.nuOut, s.nuTotal, s.prevConv, false⟩

/-- Definitional unfolding of `Alg4Step`. -/
theorem Alg4Step_def {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) (D N : ℕ) (useShifted : Bool)
    (α : ℝ) (f g : V → ℝ → ℝ) (εs1 εs2 cin cout : ℝ) (s s' : Alg4State V) :
    Alg4Step G D N useShifted α f g εs1 εs2 cin cout s s' =
      (if s.terminated then s' = s
       else
         let v₀ : V := Classical.arbitrary V
         ∃ xNext : V → ℝ,
           QuantizedConsensusOutputs G D s.Δ
             (fun i ↦ alg4Quant useShifted N s.b_q (alg1GradStep α g s.x i) s.Δ / s.Δ) xNext ∧
           if ∀ i : V, xNext i = s.x i then
             if ∀ i : V, |f i (s.prevConv i) - f i (xNext i)| ≤ εs1 ∧
                 |g i (xNext i)| ≤ εs2 then
               s' = ⟨xNext, s.b_q, s.Δ, s.nuIn, s.nuOut, s.nuTotal + 1, xNext, true⟩
             else if xNext v₀ ≥ s.b_q + (N : ℝ) * s.Δ ∨ xNext v₀ < s.b_q - (N : ℝ) * s.Δ then
               s' = ⟨xNext, xNext v₀, cout * s.Δ, s.nuIn, s.nuOut + 1,
                 s.nuTotal + 1, xNext, false⟩
             else
               s' = ⟨xNext, xNext v₀, s.Δ / cin, s.nuIn + 1, s.nuOut,
                 s.nuTotal + 1, xNext, false⟩
           else
             s' = ⟨xNext, s.b_q, s.Δ, s.nuIn, s.nuOut, s.nuTotal, s.prevConv, false⟩) := by
  unfold Alg4Step; rfl

/-- Characterization of an active (`¬ s.terminated`) step of Algorithm 4. -/
theorem Alg4Step_iff_of_not_terminated {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {D N : ℕ} {useShifted : Bool}
    {α : ℝ} {f g : V → ℝ → ℝ} {εs1 εs2 cin cout : ℝ} {s s' : Alg4State V}
    (hterm : s.terminated = false) :
    Alg4Step G D N useShifted α f g εs1 εs2 cin cout s s' ↔
      let v₀ : V := Classical.arbitrary V
      ∃ xNext : V → ℝ,
        QuantizedConsensusOutputs G D s.Δ
          (fun i ↦ alg4Quant useShifted N s.b_q (alg1GradStep α g s.x i) s.Δ / s.Δ) xNext ∧
        (if ∀ i : V, xNext i = s.x i then
          if ∀ i : V, |f i (s.prevConv i) - f i (xNext i)| ≤ εs1 ∧
              |g i (xNext i)| ≤ εs2 then
            s' = ⟨xNext, s.b_q, s.Δ, s.nuIn, s.nuOut, s.nuTotal + 1, xNext, true⟩
          else if xNext v₀ ≥ s.b_q + (N : ℝ) * s.Δ ∨ xNext v₀ < s.b_q - (N : ℝ) * s.Δ then
            s' = ⟨xNext, xNext v₀, cout * s.Δ, s.nuIn, s.nuOut + 1,
              s.nuTotal + 1, xNext, false⟩
          else
            s' = ⟨xNext, xNext v₀, s.Δ / cin, s.nuIn + 1, s.nuOut,
              s.nuTotal + 1, xNext, false⟩
        else
          s' = ⟨xNext, s.b_q, s.Δ, s.nuIn, s.nuOut, s.nuTotal, s.prevConv, false⟩) := by
  rw [Alg4Step_def, hterm]
  rfl

/-- Characterization of a terminated step of Algorithm 4. -/
theorem Alg4Step_iff_of_terminated {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {D N : ℕ} {useShifted : Bool}
    {α : ℝ} {f g : V → ℝ → ℝ} {εs1 εs2 cin cout : ℝ} {s s' : Alg4State V}
    (hterm : s.terminated = true) :
    Alg4Step G D N useShifted α f g εs1 εs2 cin cout s s' ↔ s' = s := by
  rw [Alg4Step_def, hterm]
  rfl

/-- Valid execution trace of Algorithm 4 (`algor_4`, `main.tex:1195-1239`). -/
structure Alg4Exec {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) (D N : ℕ) (useShifted : Bool)
    (α Δ₀ : ℝ) (f g : V → ℝ → ℝ) (εs1 εs2 cin cout : ℝ) (x₀ : V → ℝ) where
  /-- State trajectory `s_0, s_1, ...`. -/
  state : ℕ → Alg4State V
  /-- Initial state at `k = 0`. -/
  init_eq : state 0 = initAlg4State x₀ Δ₀
  /-- Valid Algorithm 4 transition at every `k`. -/
  step_valid : ∀ k : ℕ, Alg4Step G D N useShifted α f g εs1 εs2 cin cout (state k) (state (k + 1))

/-- Node iterates `x_i^{[k]}` along an Algorithm 4 execution. -/
def Alg4Exec.x {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {D N : ℕ} {useShifted : Bool}
    {α Δ₀ : ℝ} {f g : V → ℝ → ℝ} {εs1 εs2 cin cout : ℝ} {x₀ : V → ℝ}
    (e : Alg4Exec G D N useShifted α Δ₀ f g εs1 εs2 cin cout x₀) (k : ℕ) (i : V) : ℝ :=
  (e.state k).x i

/-- Definitional unfolding of `Alg4Exec.x`. -/
theorem Alg4Exec.x_def {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {D N : ℕ} {useShifted : Bool}
    {α Δ₀ : ℝ} {f g : V → ℝ → ℝ} {εs1 εs2 cin cout : ℝ} {x₀ : V → ℝ}
    (e : Alg4Exec G D N useShifted α Δ₀ f g εs1 εs2 cin cout x₀) (k : ℕ) (i : V) :
    e.x k i = (e.state k).x i := by
  unfold Alg4Exec.x; rfl

/-- Evaluation formula for `Alg4Exec.x`. -/
@[simp, grind =]
theorem Alg4Exec.x_apply {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {D N : ℕ} {useShifted : Bool}
    {α Δ₀ : ℝ} {f g : V → ℝ → ℝ} {εs1 εs2 cin cout : ℝ} {x₀ : V → ℝ}
    (e : Alg4Exec G D N useShifted α Δ₀ f g εs1 εs2 cin cout x₀) (k : ℕ) (i : V) :
    e.x k i = (e.state k).x i :=
  e.x_def k i

/-- Quantizer basis `b_q` at step `k` along an Algorithm 4 execution. -/
def Alg4Exec.bq {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {D N : ℕ} {useShifted : Bool}
    {α Δ₀ : ℝ} {f g : V → ℝ → ℝ} {εs1 εs2 cin cout : ℝ} {x₀ : V → ℝ}
    (e : Alg4Exec G D N useShifted α Δ₀ f g εs1 εs2 cin cout x₀) (k : ℕ) : ℝ :=
  (e.state k).b_q

/-- Definitional unfolding of `Alg4Exec.bq`. -/
theorem Alg4Exec.bq_def {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {D N : ℕ} {useShifted : Bool}
    {α Δ₀ : ℝ} {f g : V → ℝ → ℝ} {εs1 εs2 cin cout : ℝ} {x₀ : V → ℝ}
    (e : Alg4Exec G D N useShifted α Δ₀ f g εs1 εs2 cin cout x₀) (k : ℕ) :
    e.bq k = (e.state k).b_q := by
  unfold Alg4Exec.bq; rfl

/-- Evaluation formula for `Alg4Exec.bq`. -/
@[simp, grind =]
theorem Alg4Exec.bq_apply {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {D N : ℕ} {useShifted : Bool}
    {α Δ₀ : ℝ} {f g : V → ℝ → ℝ} {εs1 εs2 cin cout : ℝ} {x₀ : V → ℝ}
    (e : Alg4Exec G D N useShifted α Δ₀ f g εs1 εs2 cin cout x₀) (k : ℕ) :
    e.bq k = (e.state k).b_q :=
  e.bq_def k

/-- Active quantization level `Δ^{[ν_total]}` at step `k` along an Algorithm 4 execution. -/
def Alg4Exec.Δ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {D N : ℕ} {useShifted : Bool}
    {α Δ₀ : ℝ} {f g : V → ℝ → ℝ} {εs1 εs2 cin cout : ℝ} {x₀ : V → ℝ}
    (e : Alg4Exec G D N useShifted α Δ₀ f g εs1 εs2 cin cout x₀) (k : ℕ) : ℝ :=
  (e.state k).Δ

/-- Definitional unfolding of `Alg4Exec.Δ`. -/
theorem Alg4Exec.Δ_def {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {D N : ℕ} {useShifted : Bool}
    {α Δ₀ : ℝ} {f g : V → ℝ → ℝ} {εs1 εs2 cin cout : ℝ} {x₀ : V → ℝ}
    (e : Alg4Exec G D N useShifted α Δ₀ f g εs1 εs2 cin cout x₀) (k : ℕ) :
    e.Δ k = (e.state k).Δ := by
  unfold Alg4Exec.Δ; rfl

/-- Evaluation formula for `Alg4Exec.Δ`. -/
@[simp, grind =]
theorem Alg4Exec.Δ_apply {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {D N : ℕ} {useShifted : Bool}
    {α Δ₀ : ℝ} {f g : V → ℝ → ℝ} {εs1 εs2 cin cout : ℝ} {x₀ : V → ℝ}
    (e : Alg4Exec G D N useShifted α Δ₀ f g εs1 εs2 cin cout x₀) (k : ℕ) :
    e.Δ k = (e.state k).Δ :=
  e.Δ_def k

/-- Network average `\hat{x}^{[k]}` along an Algorithm 4 execution. -/
noncomputable def Alg4Exec.xHat {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {D N : ℕ} {useShifted : Bool}
    {α Δ₀ : ℝ} {f g : V → ℝ → ℝ} {εs1 εs2 cin cout : ℝ} {x₀ : V → ℝ}
    (e : Alg4Exec G D N useShifted α Δ₀ f g εs1 εs2 cin cout x₀) (k : ℕ) : ℝ :=
  (1 / (Fintype.card V : ℝ)) * ∑ i : V, e.x k i

/-- Definitional unfolding of `Alg4Exec.xHat`. -/
theorem Alg4Exec.xHat_def {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {D N : ℕ} {useShifted : Bool}
    {α Δ₀ : ℝ} {f g : V → ℝ → ℝ} {εs1 εs2 cin cout : ℝ} {x₀ : V → ℝ}
    (e : Alg4Exec G D N useShifted α Δ₀ f g εs1 εs2 cin cout x₀) (k : ℕ) :
    e.xHat k = (1 / (Fintype.card V : ℝ)) * ∑ i : V, e.x k i := by
  unfold Alg4Exec.xHat; rfl

/-- Evaluation formula for `Alg4Exec.xHat`. -/
@[simp, grind =]
theorem Alg4Exec.xHat_apply {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {D N : ℕ} {useShifted : Bool}
    {α Δ₀ : ℝ} {f g : V → ℝ → ℝ} {εs1 εs2 cin cout : ℝ} {x₀ : V → ℝ}
    (e : Alg4Exec G D N useShifted α Δ₀ f g εs1 εs2 cin cout x₀) (k : ℕ) :
    e.xHat k = (1 / (Fintype.card V : ℝ)) * ∑ i : V, e.x k i :=
  e.xHat_def k

end Algorithm4

end Papers.arxiv_2504_16477
