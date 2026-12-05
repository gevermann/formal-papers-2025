module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darshan Gadginmath, Fabio Pasqualetti,
   "Dynamics-aware Diffusion Models for Planning and Control", arXiv:2504.00236 (v1),
   https://arxiv.org/abs/2504.00236. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Stochastic Discrete-Time LTI Trajectories, Response Matrices, and Behavior Subspace

This module formalizes the state-space trajectory representation and behavioral matrix
formulation from Sections II and III.A of Gadginmath and Pasqualetti (`arXiv:2504.00236v1`):

1. **Stochastic discrete-time LTI evolution**: recursive state evolution
   $x(t+1) = A x(t) + B u(t) + w(t)$ (`noisyStateTrajectory`), coinciding with
   `Matrix.controlTrajectory` when $w = 0$, and its explicit variation-of-constants expansion.
2. **Free and forced response matrices**: the free-response matrix $\mathcal{A}$, control
   forced-response matrix $\mathcal{C}_T$, noise forced-response matrix $\mathcal{C}_T^w$, and
   block behavior matrices $\mathcal{F} = \begin{bmatrix} \mathcal{A} & \mathcal{C}_T \\ 0 & I
   \end{bmatrix}$ and $\mathcal{F}^w = \begin{bmatrix} \mathcal{C}_T^w \\ 0 \end{bmatrix}$.
3. **Behavioral representation and admissibility**: exact identity
   $\tau = \mathcal{F} [x(0); u(0:T-1)] + \mathcal{F}^w w(0:T-1)$, injectivity of $\mathcal{F}$,
   and equivalence between $\tau \in \mathrm{range}(\mathcal{F})$ and noiseless LTI
   admissibility $x(t+1) = A x(t) + B u(t)$ for all $t < T$.

## Main declarations

- `Papers.arxiv_2504_00236.StateSeqIdx`, `Papers.arxiv_2504_00236.ControlSeqIdx`,
  `Papers.arxiv_2504_00236.NoiseSeqIdx`, `Papers.arxiv_2504_00236.TrajIdx`,
  `Papers.arxiv_2504_00236.ParamIdx`
- `Papers.arxiv_2504_00236.noisyStateTrajectory`
- `Papers.arxiv_2504_00236.noisyStateTrajectory_eq_pow_add_sum`
- `Papers.arxiv_2504_00236.freeResponseMat`, `Papers.arxiv_2504_00236.forcedResponseMat`,
  `Papers.arxiv_2504_00236.noiseResponseMat`, `Papers.arxiv_2504_00236.behaviorMat`,
  `Papers.arxiv_2504_00236.noiseBehaviorMat`
- `Papers.arxiv_2504_00236.packTrajectory`, `Papers.arxiv_2504_00236.packParam`
- `Papers.arxiv_2504_00236.packTrajectory_noisyStateTrajectory`
- `Papers.arxiv_2504_00236.mem_range_behaviorMat_iff`
- `Papers.arxiv_2504_00236.injective_behaviorMat_mulVec`

## Source correspondence

- `main.tex`:
  - Equation (1) ($x(t+1) = A x(t) + B u(t) + w(t)$):
    `noisyStateTrajectory`, `noisyStateTrajectory_zero_noise`,
    `noisyStateTrajectory_eq_pow_add_sum`.
  - Free and forced response matrices $\mathcal{A}, \mathcal{C}_T, \mathcal{C}_T^w$ (Section III.A):
    `freeResponseMat`, `forcedResponseMat`, `noiseResponseMat`.
  - Equation (5) ($\tau = \mathcal{F} [x(0); u] + \mathcal{F}^w w$):
    `behaviorMat`, `noiseBehaviorMat`, `packTrajectory_noisyStateTrajectory`,
    `mem_range_behaviorMat_iff`, `injective_behaviorMat_mulVec`.
-/

@[expose] public section

namespace Papers.arxiv_2504_00236

open scoped Matrix

/-! ### Canonical trajectory and parameter index types -/

/-- Index type for concatenated state sequences $x(0:T) \in \mathbb{R}^{n(T+1)}$. -/
abbrev StateSeqIdx (T n : ℕ) : Type := Fin (T + 1) × Fin n

/-- Index type for concatenated control input sequences $u(0:T-1) \in \mathbb{R}^{mT}$. -/
abbrev ControlSeqIdx (T m : ℕ) : Type := Fin T × Fin m

/-- Index type for concatenated process noise sequences $w(0:T-1) \in \mathbb{R}^{nT}$. -/
abbrev NoiseSeqIdx (T n : ℕ) : Type := Fin T × Fin n

/-- Index type for stacked state-control trajectories
$\tau = [x(0:T)^\top \ u(0:T-1)^\top]^\top \in \mathbb{R}^{n(T+1) + mT}$. -/
abbrev TrajIdx (T n m : ℕ) : Type := StateSeqIdx T n ⊕ ControlSeqIdx T m

/-- Index type for initial-state and control input parameters
$[x(0)^\top \ u(0:T-1)^\top]^\top \in \mathbb{R}^{n + mT}$. -/
abbrev ParamIdx (T n m : ℕ) : Type := Fin n ⊕ ControlSeqIdx T m

/-! ### Stochastic discrete-time LTI state trajectory -/

section Trajectory

variable {n m : ℕ}

/-- Recursive state trajectory of the stochastic discrete-time LTI system
$x(0) = x_0$, $x(t + 1) = A x(t) + B u(t) + w(t)$ (Equation (1)). -/
def noisyStateTrajectory (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (w : ℕ → Fin n → ℝ) (t : ℕ) : Fin n → ℝ :=
  Nat.rec x₀ (fun k xk ↦ A *ᵥ xk + B *ᵥ u k + w k) t

/-- At $t = 0$, `noisyStateTrajectory` equals $x_0$. -/
@[simp, grind =]
lemma noisyStateTrajectory_zero (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (w : ℕ → Fin n → ℝ) :
    noisyStateTrajectory A B x₀ u w 0 = x₀ := rfl

/-- One-step transition identity for `noisyStateTrajectory`. -/
@[simp, grind =]
lemma noisyStateTrajectory_succ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (w : ℕ → Fin n → ℝ) (t : ℕ) :
    noisyStateTrajectory A B x₀ u w (t + 1) =
      A *ᵥ noisyStateTrajectory A B x₀ u w t + B *ᵥ u t + w t := rfl

/-- When process noise vanishes ($w = 0$), `noisyStateTrajectory` coincides with
`Matrix.controlTrajectory`. -/
@[simp]
theorem noisyStateTrajectory_zero_noise (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) :
    noisyStateTrajectory A B x₀ u 0 = Matrix.controlTrajectory A B x₀ u := by
  funext t
  induction t with
  | zero => rfl
  | succ k ih => simp [ih]

/-- Variation-of-constants expansion for `noisyStateTrajectory`:
$$x(t) = A^t x_0 + \sum_{s < t} A^{t - 1 - s} B u(s) + \sum_{s < t} A^{t - 1 - s} w(s).$$ -/
theorem noisyStateTrajectory_eq_pow_add_sum (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ)
    (w : ℕ → Fin n → ℝ) (t : ℕ) :
    noisyStateTrajectory A B x₀ u w t =
      (A ^ t) *ᵥ x₀ +
        (∑ s ∈ Finset.range t, (A ^ (t - 1 - s) * B) *ᵥ u s) +
        (∑ s ∈ Finset.range t, (A ^ (t - 1 - s)) *ᵥ w s) := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [noisyStateTrajectory_succ, ih, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, ← pow_succ', Matrix.mulVec_sum, Matrix.mulVec_sum,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have hpow_u :
        ∑ x ∈ Finset.range k, A *ᵥ ((A ^ (k - 1 - x) * B) *ᵥ u x) =
          ∑ x ∈ Finset.range k, (A ^ (k - x) * B) *ᵥ u x := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsk : 1 ≤ k - s := Nat.sub_pos_of_lt (Finset.mem_range.mp hs)
      have hexp : k - 1 - s + 1 = k - s := by omega
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ', hexp]
    have hpow_w :
        ∑ x ∈ Finset.range k, A *ᵥ ((A ^ (k - 1 - x)) *ᵥ w x) =
          ∑ x ∈ Finset.range k, (A ^ (k - x)) *ᵥ w x := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsk : 1 ≤ k - s := Nat.sub_pos_of_lt (Finset.mem_range.mp hs)
      have hexp : k - 1 - s + 1 = k - s := by omega
      rw [Matrix.mulVec_mulVec, ← pow_succ', hexp]
    rw [hpow_u, hpow_w]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mul, Matrix.one_mulVec]
    abel

end Trajectory

/-! ### Free response, forced response, and block behavior matrices -/

section BehaviorMatrices

variable {n m : ℕ}

/-- Free-response matrix $\mathcal{A} = [I^\top \ A^\top \ \dots \ (A^T)^\top]^\top$
mapping initial state $x(0)$ to the unforced state trajectory $x(0:T)$. -/
def freeResponseMat (A : Matrix (Fin n) (Fin n) ℝ) (T : ℕ) :
    Matrix (StateSeqIdx T n) (Fin n) ℝ :=
  Matrix.of fun (t, i) j ↦ (A ^ (t : ℕ)) i j

/-- Entrywise formula for `freeResponseMat`. -/
@[simp, grind =]
lemma freeResponseMat_apply (A : Matrix (Fin n) (Fin n) ℝ) (T : ℕ)
    (t : Fin (T + 1)) (i j : Fin n) :
    freeResponseMat A T (t, i) j = (A ^ (t : ℕ)) i j := rfl

/-- Forced-response matrix $\mathcal{C}_T$ mapping control sequence $u(0:T-1)$ to the
zero-initial-state forced response over $[0, T]$. -/
def forcedResponseMat (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (T : ℕ) :
    Matrix (StateSeqIdx T n) (ControlSeqIdx T m) ℝ :=
  Matrix.of fun (t, i) (s, k) ↦
    if (s : ℕ) < (t : ℕ) then (A ^ ((t : ℕ) - 1 - (s : ℕ)) * B) i k else 0

/-- Entrywise formula for `forcedResponseMat`. -/
@[simp, grind =]
lemma forcedResponseMat_apply (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℕ) (t : Fin (T + 1)) (i : Fin n) (s : Fin T) (k : Fin m) :
    forcedResponseMat A B T (t, i) (s, k) =
      if (s : ℕ) < (t : ℕ) then (A ^ ((t : ℕ) - 1 - (s : ℕ)) * B) i k else 0 := rfl

/-- Noise forced-response matrix $\mathcal{C}_T^w$ obtained by replacing $B$ with $I_n$ in
$\mathcal{C}_T$. -/
def noiseResponseMat (A : Matrix (Fin n) (Fin n) ℝ) (T : ℕ) :
    Matrix (StateSeqIdx T n) (NoiseSeqIdx T n) ℝ :=
  forcedResponseMat A (1 : Matrix (Fin n) (Fin n) ℝ) T

/-- Entrywise formula for `noiseResponseMat`. -/
@[simp, grind =]
lemma noiseResponseMat_apply (A : Matrix (Fin n) (Fin n) ℝ) (T : ℕ)
    (t : Fin (T + 1)) (i : Fin n) (s : Fin T) (j : Fin n) :
    noiseResponseMat A T (t, i) (s, j) =
      if (s : ℕ) < (t : ℕ) then (A ^ ((t : ℕ) - 1 - (s : ℕ))) i j else 0 := by
  simp [noiseResponseMat]

/-- Behavior matrix $\mathcal{F} = \begin{bmatrix} \mathcal{A} & \mathcal{C}_T \\ 0 & I
\end{bmatrix}$ from Equation (5). -/
def behaviorMat (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (T : ℕ) :
    Matrix (TrajIdx T n m) (ParamIdx T n m) ℝ :=
  Matrix.fromBlocks (freeResponseMat A T) (forcedResponseMat A B T) 0 1

/-- Noise behavior matrix $\mathcal{F}^w = \begin{bmatrix} \mathcal{C}_T^w \\ 0 \end{bmatrix}$
from Equation (5). -/
def noiseBehaviorMat (A : Matrix (Fin n) (Fin n) ℝ) (T : ℕ) :
    Matrix (TrajIdx T n m) (NoiseSeqIdx T n) ℝ :=
  Matrix.of fun idx c ↦
    match idx with
    | Sum.inl r => noiseResponseMat A T r c
    | Sum.inr _ => 0

/-! ### Packing, unpacking, and exact behavioral representation -/

/-- Packs a state sequence $x : \text{Fin }(T+1) \to \mathbb{R}^n$ and control sequence
$u : \text{Fin } T \to \mathbb{R}^m$ into a stacked trajectory vector $\tau$. -/
def packTrajectory {T : ℕ} (x : Fin (T + 1) → Fin n → ℝ) (u : Fin T → Fin m → ℝ) :
    TrajIdx T n m → ℝ
  | Sum.inl (t, i) => x t i
  | Sum.inr (t, k) => u t k

/-- Extracts the state sequence $x(0:T)$ from a stacked trajectory vector $\tau$. -/
def unpackState {T : ℕ} (τ : TrajIdx T n m → ℝ) (t : Fin (T + 1)) (i : Fin n) : ℝ :=
  τ (Sum.inl (t, i))

/-- Extracts the control sequence $u(0:T-1)$ from a stacked trajectory vector $\tau$. -/
def unpackControl {T : ℕ} (τ : TrajIdx T n m → ℝ) (t : Fin T) (k : Fin m) : ℝ :=
  τ (Sum.inr (t, k))

/-- Packs an initial state $x_0 \in \mathbb{R}^n$ and control sequence $u : \text{Fin } T \to
\mathbb{R}^m$ into the parameter vector $[x_0^\top \ u(0:T-1)^\top]^\top$. -/
def packParam {T : ℕ} (x₀ : Fin n → ℝ) (u : Fin T → Fin m → ℝ) : ParamIdx T n m → ℝ
  | Sum.inl i => x₀ i
  | Sum.inr (t, k) => u t k

@[simp]
lemma unpackState_packTrajectory {T : ℕ} (x : Fin (T + 1) → Fin n → ℝ)
    (u : Fin T → Fin m → ℝ) :
    unpackState (packTrajectory x u) = x := rfl

@[simp]
lemma unpackControl_packTrajectory {T : ℕ} (x : Fin (T + 1) → Fin n → ℝ)
    (u : Fin T → Fin m → ℝ) :
    unpackControl (packTrajectory x u) = u := rfl

@[simp]
lemma packTrajectory_unpack {T : ℕ} (τ : TrajIdx T n m → ℝ) :
    packTrajectory (unpackState τ) (unpackControl τ) = τ := by
  funext idx
  rcases idx with (⟨t, i⟩ | ⟨t, k⟩) <;> rfl

/-- Multiplication of `freeResponseMat` by $x_0$ yields $(A^t x_0)_{t=0}^T$. -/
theorem freeResponseMat_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (T : ℕ)
    (x₀ : Fin n → ℝ) (t : Fin (T + 1)) (i : Fin n) :
    (freeResponseMat A T *ᵥ x₀) (t, i) = ((A ^ (t : ℕ)) *ᵥ x₀) i := by
  simp [Matrix.mulVec, dotProduct]

/-- Multiplication of `forcedResponseMat` by packed controls yields the convolution sum. -/
theorem forcedResponseMat_mulVec (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℕ) (u : Fin T → Fin m → ℝ)
    (t : Fin (T + 1)) (i : Fin n) :
    (forcedResponseMat A B T *ᵥ fun p : ControlSeqIdx T m ↦ u p.1 p.2) (t, i) =
      (∑ s ∈ Finset.range (t : ℕ),
        (A ^ ((t : ℕ) - 1 - s) * B) *ᵥ
          (if hs : s < T then u ⟨s, hs⟩ else 0)) i := by
  simp only [Matrix.mulVec, dotProduct, forcedResponseMat_apply, Fintype.sum_prod_type]
  have hsum_t :
      (∑ s : Fin T, ∑ k : Fin m,
          (if (s : ℕ) < (t : ℕ) then (A ^ ((t : ℕ) - 1 - (s : ℕ)) * B) i k else 0) * u s k) =
        ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < (t : ℕ)),
          ∑ k : Fin m, (A ^ ((t : ℕ) - 1 - (s : ℕ)) * B) i k * u s k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs <;> simp
  rw [hsum_t]
  have hbij :
      (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < (t : ℕ)),
          ∑ k : Fin m, (A ^ ((t : ℕ) - 1 - (s : ℕ)) * B) i k * u s k) =
        ∑ s ∈ Finset.range (t : ℕ),
          ∑ k : Fin m, (A ^ ((t : ℕ) - 1 - s) * B) i k *
            (if hs : s < T then u ⟨s, hs⟩ else 0) k := by
    refine Finset.sum_nbij (fun s : Fin T ↦ (s : ℕ)) ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_filter] at hs
      exact Finset.mem_range.mpr hs.2
    · intro s₁ _ s₂ _ h
      exact Fin.ext h
    · intro s hs
      have hst : s < (t : ℕ) := Finset.mem_range.mp hs
      have hsT : s < T := Nat.lt_of_lt_of_le hst (Nat.le_of_lt_succ t.2)
      refine ⟨⟨s, hsT⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst⟩
    · intro s _
      simp [s.2]
  rw [hbij, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp [Matrix.mulVec, dotProduct]

/-- **Behavioral trajectory representation (Equation (5))**: for any initial state $x_0$,
control sequence $u$, and noise sequence $w$, the trajectory generated by
$x(t+1) = A x(t) + B u(t) + w(t)$ satisfies
$$\tau = \mathcal{F} \begin{bmatrix} x(0) \\ u(0:T-1) \end{bmatrix} + \mathcal{F}^w w(0:T-1).$$ -/
theorem packTrajectory_noisyStateTrajectory (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℕ) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (w : ℕ → Fin n → ℝ) :
    packTrajectory
        (fun t : Fin (T + 1) ↦ noisyStateTrajectory A B x₀ u w t)
        (fun t : Fin T ↦ u t) =
      behaviorMat A B T *ᵥ packParam x₀ (fun t : Fin T ↦ u t) +
        noiseBehaviorMat A T *ᵥ (fun p : NoiseSeqIdx T n ↦ w p.1 p.2) := by
  funext idx
  rcases idx with (⟨t, i⟩ | ⟨t, k⟩)
  · have hstate := congrFun
      (noisyStateTrajectory_eq_pow_add_sum A B x₀ u w (t : ℕ)) i
    have hfree := freeResponseMat_mulVec A T x₀ t i
    have hforced := forcedResponseMat_mulVec A B T (fun s : Fin T ↦ u s) t i
    have hnoise := forcedResponseMat_mulVec A (1 : Matrix (Fin n) (Fin n) ℝ) T
      (fun s : Fin T ↦ w s) t i
    simp only [Matrix.mul_one] at hnoise
    have hforced' :
        (∑ s ∈ Finset.range (t : ℕ),
          (A ^ ((t : ℕ) - 1 - s) * B) *ᵥ
            (if hs : s < T then u s else (0 : Fin m → ℝ))) i =
        (∑ s ∈ Finset.range (t : ℕ), (A ^ ((t : ℕ) - 1 - s) * B) *ᵥ u s) i := by
      refine congrFun (Finset.sum_congr rfl fun s hs ↦ ?_) i
      have hsT : s < T := Nat.lt_of_lt_of_le (Finset.mem_range.mp hs) (Nat.le_of_lt_succ t.2)
      simp [hsT]
    have hnoise' :
        (∑ s ∈ Finset.range (t : ℕ),
          (A ^ ((t : ℕ) - 1 - s)) *ᵥ
            (if hs : s < T then w s else (0 : Fin n → ℝ))) i =
        (∑ s ∈ Finset.range (t : ℕ), (A ^ ((t : ℕ) - 1 - s)) *ᵥ w s) i := by
      refine congrFun (Finset.sum_congr rfl fun s hs ↦ ?_) i
      have hsT : s < T := Nat.lt_of_lt_of_le (Finset.mem_range.mp hs) (Nat.le_of_lt_succ t.2)
      simp [hsT]
    have hnb :
        (noiseBehaviorMat A T (m := m) *ᵥ fun p : NoiseSeqIdx T n ↦ w p.1 p.2) (Sum.inl (t, i)) =
          (noiseResponseMat A T *ᵥ fun p : NoiseSeqIdx T n ↦ w p.1 p.2) (t, i) := by
      simp [noiseBehaviorMat, Matrix.mulVec, dotProduct]
    simp only [packTrajectory, Pi.add_apply, behaviorMat, Matrix.fromBlocks_mulVec,
      Sum.elim_inl]
    rw [hstate, Pi.add_apply, Pi.add_apply, hnb, noiseResponseMat]
    change (A ^ (t : ℕ) *ᵥ x₀) i +
        (∑ s ∈ Finset.range (t : ℕ), (A ^ ((t : ℕ) - 1 - s) * B) *ᵥ u s) i +
        (∑ s ∈ Finset.range (t : ℕ), (A ^ ((t : ℕ) - 1 - s)) *ᵥ w s) i =
      (freeResponseMat A T *ᵥ x₀) (t, i) +
        (forcedResponseMat A B T *ᵥ fun p : ControlSeqIdx T m ↦ u p.1 p.2) (t, i) +
        (forcedResponseMat A (1 : Matrix (Fin n) (Fin n) ℝ) T *ᵥ
          fun p : NoiseSeqIdx T n ↦ w p.1 p.2) (t, i)
    rw [hfree, hforced, hforced', hnoise, hnoise']
  · simp [packTrajectory, behaviorMat, noiseBehaviorMat, Matrix.fromBlocks_mulVec,
      Matrix.zero_mulVec, Matrix.one_mulVec, Matrix.mulVec, dotProduct, packParam]

/-- **Admissibility characterization of $\mathrm{range}(\mathcal{F})$**: a stacked
trajectory $\tau = [x(0:T)^\top \ u(0:T-1)^\top]^\top$ lies in the image of $\mathcal{F}$
if and only if it satisfies the noiseless LTI dynamics $x(t+1) = A x(t) + B u(t)$ for every
$t \in \{0, \dots, T-1\}$. -/
theorem mem_range_behaviorMat_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℕ) (τ : TrajIdx T n m → ℝ) :
    τ ∈ LinearMap.range (behaviorMat A B T).mulVecLin ↔
      ∀ t : Fin T,
        unpackState τ t.succ = A *ᵥ unpackState τ t.castSucc + B *ᵥ unpackControl τ t := by
  have hnb0 :
      noiseBehaviorMat A T (m := m) *ᵥ
        (fun p : NoiseSeqIdx T n ↦ (0 : ℕ → Fin n → ℝ) p.1 p.2) = 0 := by
    ext idx
    simp [noiseBehaviorMat, Matrix.mulVec, dotProduct]
  constructor
  · rintro ⟨z, rfl⟩ t
    let x₀ : Fin n → ℝ := fun i ↦ z (Sum.inl i)
    let uNat : ℕ → Fin m → ℝ :=
      fun s ↦ if hs : s < T then fun k ↦ z (Sum.inr (⟨s, hs⟩, k)) else 0
    have hz : z = packParam x₀ (fun s : Fin T ↦ uNat s) := by
      funext idx
      rcases idx with (i | ⟨s, k⟩)
      · rfl
      · simp [packParam, uNat, s.2]
    have hpack := packTrajectory_noisyStateTrajectory A B T x₀ uNat 0
    rw [hnb0, add_zero, ← hz] at hpack
    have hcoeff : ((behaviorMat A B T).mulVecLin z) = behaviorMat A B T *ᵥ z := rfl
    rw [hcoeff, ← hpack]
    simp only [unpackState_packTrajectory, unpackControl_packTrajectory,
      noisyStateTrajectory_zero_noise, Matrix.controlTrajectory_succ, Fin.val_succ,
      Fin.val_castSucc, uNat, t.2, ↓reduceDIte]
  · intro hdyn
    let x₀ : Fin n → ℝ := unpackState τ 0
    let uNat : ℕ → Fin m → ℝ := fun s ↦ if hs : s < T then unpackControl τ ⟨s, hs⟩ else 0
    have hmatch : ∀ (k : ℕ) (hk : k < T + 1),
        unpackState τ ⟨k, hk⟩ = Matrix.controlTrajectory A B x₀ uNat k := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ s ih =>
        intro hs
        have hsT : s < T := Nat.succ_lt_succ_iff.mp hs
        have hstep := hdyn ⟨s, hsT⟩
        have hsucc : (⟨s, hsT⟩ : Fin T).succ = ⟨s + 1, hs⟩ := rfl
        have hcast :
            (⟨s, hsT⟩ : Fin T).castSucc = ⟨s, Nat.lt_of_lt_of_le hsT (Nat.le_succ T)⟩ := rfl
        rw [← hsucc, hstep, hcast, ih (Nat.lt_of_lt_of_le hsT (Nat.le_succ T)),
          Matrix.controlTrajectory_succ]
        simp [uNat, hsT]
    refine ⟨packParam x₀ (fun s : Fin T ↦ unpackControl τ s), ?_⟩
    have hpack := packTrajectory_noisyStateTrajectory A B T x₀ uNat 0
    rw [hnb0, add_zero, noisyStateTrajectory_zero_noise] at hpack
    have hu_eq : (fun s : Fin T ↦ uNat s) = fun s : Fin T ↦ unpackControl τ s := by
      funext s
      simp [uNat, s.2]
    rw [hu_eq] at hpack
    have hcoeff : ((behaviorMat A B T).mulVecLin
        (packParam x₀ (fun s : Fin T ↦ unpackControl τ s))) =
        behaviorMat A B T *ᵥ packParam x₀ (fun s : Fin T ↦ unpackControl τ s) := rfl
    rw [hcoeff, ← hpack]
    funext idx
    rcases idx with (⟨t, i⟩ | ⟨t, k⟩)
    · simp only [packTrajectory]
      exact congrFun (hmatch t.1 t.2).symm i
    · rfl

/-- Injectivity of the behavior matrix $\mathcal{F}$: distinct pairs $(x_0, u(0:T-1))$
produce distinct noiseless state-control trajectories. -/
theorem injective_behaviorMat_mulVec (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℕ) :
    Function.Injective (behaviorMat A B T).mulVecLin := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro z hz
  rw [LinearMap.mem_ker] at hz
  have hz' : behaviorMat A B T *ᵥ z = 0 := hz
  funext idx
  rcases idx with (i | ⟨t, k⟩)
  · have h0 := congrFun hz' (Sum.inl ((0 : Fin (T + 1)), i))
    simp only [behaviorMat, Matrix.fromBlocks_mulVec, Sum.elim_inl, Pi.add_apply,
      Function.comp_apply, freeResponseMat_mulVec, Fin.val_zero, pow_zero, Matrix.one_mulVec,
      Pi.zero_apply] at h0
    have hforced0 : (forcedResponseMat A B T *ᵥ z ∘ Sum.inr) ((0 : Fin (T + 1)), i) = 0 := by
      simp [forcedResponseMat, Matrix.mulVec, dotProduct]
    rw [Pi.zero_apply]
    linarith
  · have hu := congrFun hz' (Sum.inr (t, k))
    simp only [behaviorMat, Matrix.fromBlocks_mulVec, Sum.elim_inr,
      Matrix.zero_mulVec, zero_add, Matrix.one_mulVec, Pi.zero_apply] at hu
    exact hu

end BehaviorMatrices

end Papers.arxiv_2504_00236
