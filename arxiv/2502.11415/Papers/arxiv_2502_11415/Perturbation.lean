module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Sun, Xianping Wu, Xun Li, "Weak
   Closed-loop Solvability for Discrete-time Linear-Quadratic Optimal Control",
   arXiv:2502.11415, https://arxiv.org/abs/2502.11415. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11415.Coercivity

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Perturbation Method for Open-Loop Solvability of Discrete-Time LQ Control

Tikhonov-style quadratic control regularization $J_\varepsilon(x_0, u) = J(x_0, u) +
\varepsilon \sum_{t=0}^{N-1} |u_t|^2$ ($\varepsilon > 0$) for discrete-time indefinite
linear-quadratic optimal control problems (`arXiv:2502.11415v1`, Section III):

- Perturbed system `LQSystem.perturbedSys`, perturbed cost `LQSystem.perturbedCost`, and
  perturbed value functions `LQSystem.perturbedValueFn`, `LQSystem.perturbedValueFnEReal`.
- Unique regular Riccati solvability, canonical closed-loop optimal strategy existence, and unique
  open-loop solvability of Problem `(LQ)_ε`
  (`LQSystem.perturbed_unique_closedLoop_solvable`, Theorem 2).
- Value function convergence $\lim_{\varepsilon \to 0^+} V_\varepsilon(x_0) = V(x_0)$
  (`LQSystem.tendsto_perturbedValueFn` for finite $V(x_0)$, and
  `LQSystem.tendsto_perturbedValueFnEReal` unconditionally in `EReal`, Lemma 4).
- Necessary and sufficient perturbation criteria for open-loop solvability
  (`LQSystem.openLoopSolvable_tfae_perturbed`, Theorem 3, and
  `LQSystem.tendsto_perturbedControl_of_openLoopSolvable`, Corollary 1).

## Main declarations

- `LQSystem.perturbedSys`, `LQSystem.perturbedCost`, `LQSystem.perturbedValueFn`,
  `LQSystem.valueFnEReal`, `LQSystem.perturbedValueFnEReal`.
- `LQSystem.perturbedRiccatiSeq`, `LQSystem.perturbedGain`, `LQSystem.perturbedState`,
  `LQSystem.perturbedControl`.
- `LQSystem.perturbed_unique_closedLoop_solvable`: Theorem 2.
- `LQSystem.tendsto_perturbedValueFn`, `LQSystem.tendsto_perturbedValueFnEReal`: Lemma 4.
- `LQSystem.openLoopSolvable_tfae_perturbed`: Theorem 3.
- `LQSystem.tendsto_perturbedControl_of_openLoopSolvable`: Corollary 1.

## Source correspondence

Compiled source `main.tex` (`arXiv:2502.11415v1`), Section III (`main.tex:681-917`):
- Problem `(LQ)_ε` (Eq. `(30)`): `LQSystem.perturbedSys`, `LQSystem.perturbedCost`,
  `LQSystem.perturbedValueFn`, `LQSystem.perturbedValueFnEReal`.
- Theorem 2 (`main.tex:703-730`, Eqs. `(31)`–`(35)`):
  `LQSystem.perturbed_unique_closedLoop_solvable`.
- Lemma 4 (`main.tex:742-749`): `LQSystem.tendsto_perturbedValueFn`,
  `LQSystem.tendsto_perturbedValueFnEReal`.
- Theorem 3 (`main.tex:780-794`): `LQSystem.openLoopSolvable_tfae_perturbed`.
- Corollary 1 (`main.tex:911-913`): `LQSystem.tendsto_perturbedControl_of_openLoopSolvable`.

## Formalization notes

In Theorem 2 and Theorem 3, the coercivity bound
$J_\varepsilon(0, u) \ge \varepsilon \sum_{t=0}^{N-1} |u_t|^2$ requires $J(0, u) \ge 0$ for all
$u$ (guaranteed under open-loop solvability at $0$ by Lemma 3 (1)). In Theorem 2, the strict
positive-definiteness lower bound holds for the shifted Riccati Hessian
$R_t + B_t^\top P^\varepsilon_{t+1} B_t + \varepsilon I \ge \varepsilon I$ (while
$R_t + B_t^\top P^\varepsilon_{t+1} B_t$ is positive semidefinite), and discrete-time closed-loop
optimal gains $K^\varepsilon$ need not be unique. In Lemma 4, `Real.sInf` totalizes
unbounded-below sets to `0`, so `tendsto_perturbedValueFn` requires
`BddBelow (Set.range (sys.cost x₀))` (i.e. $V(x_0) > -\infty$), whereas
`tendsto_perturbedValueFnEReal` holds unconditionally in `EReal` even when $V(x_0) = -\infty$.
See `README.md#formalization-notes` and `Papers/arxiv_2502_11415/Examples.lean`.
-/

public section

open Filter Finset Topology
open scoped Matrix

namespace Papers.arxiv_2502_11415

namespace LQSystem

variable {n m : Type*} [Fintype n] [Fintype m] {N : ℕ}

/-- Perturbed discrete-time LQ system `(LQ)_ε` obtained by replacing $R_t$ with
$R_t + \varepsilon I$ (Eq. `(30)`). -/
@[expose]
def perturbedSys [DecidableEq m] (sys : LQSystem n m N) (ε : ℝ) : LQSystem n m N where
  A := sys.A
  B := sys.B
  Q := sys.Q
  R := fun t ↦ sys.R t + ε • (1 : Matrix m m ℝ)
  S := sys.S
  H := sys.H
  hQ := sys.hQ
  hR := fun t ht ↦ (sys.hR t ht).add (Matrix.isSymm_one.smul ε)
  hH := sys.hH

@[simp] theorem perturbedSys_A [DecidableEq m] (sys : LQSystem n m N) (ε : ℝ) :
    (sys.perturbedSys ε).A = sys.A := rfl

@[simp] theorem perturbedSys_B [DecidableEq m] (sys : LQSystem n m N) (ε : ℝ) :
    (sys.perturbedSys ε).B = sys.B := rfl

@[simp] theorem perturbedSys_Q [DecidableEq m] (sys : LQSystem n m N) (ε : ℝ) :
    (sys.perturbedSys ε).Q = sys.Q := rfl

@[simp] theorem perturbedSys_R [DecidableEq m] (sys : LQSystem n m N) (ε : ℝ) (t : ℕ) :
    (sys.perturbedSys ε).R t = sys.R t + ε • (1 : Matrix m m ℝ) := rfl

@[simp] theorem perturbedSys_S [DecidableEq m] (sys : LQSystem n m N) (ε : ℝ) :
    (sys.perturbedSys ε).S = sys.S := rfl

@[simp] theorem perturbedSys_H [DecidableEq m] (sys : LQSystem n m N) (ε : ℝ) :
    (sys.perturbedSys ε).H = sys.H := rfl

/-- State trajectories of `perturbedSys sys ε` coincide identically with those of `sys`. -/
@[simp]
theorem perturbedSys_stateTraj [DecidableEq m] (sys : LQSystem n m N) (ε : ℝ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    (sys.perturbedSys ε).stateTraj x₀ u = sys.stateTraj x₀ u := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [(sys.perturbedSys ε).stateTraj_succ, sys.stateTraj_succ, ih]
    rfl

/-- Perturbed cost functional $J_\varepsilon(x_0, u) = J(x_0, u) +
\varepsilon \sum_{t=0}^{N-1} |u_t|^2$ (Eq. `(30)`). -/
@[expose]
def perturbedCost [DecidableEq m] (sys : LQSystem n m N) (ε : ℝ) (x₀ : n → ℝ)
    (u : ℕ → m → ℝ) : ℝ :=
  (sys.perturbedSys ε).cost x₀ u

/-- Expansion $J_\varepsilon(x_0, u) = J(x_0, u) + \varepsilon \sum_{t=0}^{N-1} |u_t|^2$. -/
theorem perturbedCost_eq [DecidableEq m] (sys : LQSystem n m N) (ε : ℝ) (x₀ : n → ℝ)
    (u : ℕ → m → ℝ) :
    sys.perturbedCost ε x₀ u =
      sys.cost x₀ u + ε * ∑ t ∈ Finset.range N, u t ⬝ᵥ u t := by
  simp only [perturbedCost, cost_def, stageCost_def, perturbedSys_stateTraj]
  simp only [perturbedSys, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
  ring

/-- Perturbed value function $V_\varepsilon(x_0) = \inf_u J_\varepsilon(x_0, u)$. -/
@[expose]
noncomputable def perturbedValueFn [DecidableEq m] (sys : LQSystem n m N) (ε : ℝ)
    (x₀ : n → ℝ) : ℝ :=
  (sys.perturbedSys ε).valueFn x₀

/-- Perturbed backward Riccati sequence $P^\varepsilon_t$ solving Eq. `(35)` with
$P^\varepsilon_N = H$. -/
@[expose]
noncomputable def perturbedRiccatiSeq [DecidableEq m] (sys : LQSystem n m N) (ε : ℝ) :
    ℕ → Matrix n n ℝ :=
  (sys.perturbedSys ε).riccatiBackwardSeq

/-- Definitional unfolding of `LQSystem.perturbedRiccatiSeq`. -/
theorem perturbedRiccatiSeq_def [DecidableEq m] (sys : LQSystem n m N) (ε : ℝ) :
    sys.perturbedRiccatiSeq ε = (sys.perturbedSys ε).riccatiBackwardSeq := rfl

/-- Perturbed closed-loop feedback gain
$K^\varepsilon_t = -(R_t + B_t^\top P^\varepsilon_{t+1} B_t + \varepsilon I)^{-1}
(B_t^\top P^\varepsilon_{t+1} A_t + S_t)$ (Eq. `(31)`). -/
@[expose]
noncomputable def perturbedGain [DecidableEq m] (sys : LQSystem n m N) (ε : ℝ) (t : ℕ) :
    Matrix m n ℝ :=
  -(sys.riccatiRhat (sys.perturbedRiccatiSeq ε) t + ε • (1 : Matrix m m ℝ))⁻¹ *
    sys.riccatiCross (sys.perturbedRiccatiSeq ε) t

/-- Definitional unfolding of `LQSystem.perturbedGain`. -/
theorem perturbedGain_def [DecidableEq m] (sys : LQSystem n m N) (ε : ℝ) (t : ℕ) :
    sys.perturbedGain ε t =
      -(sys.riccatiRhat (sys.perturbedRiccatiSeq ε) t + ε • (1 : Matrix m m ℝ))⁻¹ *
        sys.riccatiCross (sys.perturbedRiccatiSeq ε) t := rfl

/-- Perturbed closed-loop state trajectory $x^\varepsilon_{t+1} = (A_t + B_t K^\varepsilon_t)
x^\varepsilon_t$ with $x^\varepsilon_0 = x_0$ (Eq. `(34)`). -/
@[expose]
noncomputable def perturbedState [DecidableEq m] (sys : LQSystem n m N) (ε : ℝ) (x₀ : n → ℝ) :
    ℕ → n → ℝ :=
  (sys.perturbedSys ε).closedLoopTraj (sys.perturbedGain ε) 0 x₀

/-- Perturbed open-loop optimal control $u^\varepsilon_t = K^\varepsilon_t x^\varepsilon_t$
(Eq. `(33)`). -/
@[expose]
noncomputable def perturbedControl [DecidableEq m] (sys : LQSystem n m N) (ε : ℝ) (x₀ : n → ℝ)
    (t : ℕ) : m → ℝ :=
  (sys.perturbedSys ε).closedLoopControl (sys.perturbedGain ε) 0 x₀ t

theorem perturbedGain_eq_riccatiRhat [DecidableEq m] (sys : LQSystem n m N) (ε : ℝ) (t : ℕ) :
    (sys.perturbedSys ε).riccatiRhat (sys.perturbedRiccatiSeq ε) t =
      sys.riccatiRhat (sys.perturbedRiccatiSeq ε) t + ε • (1 : Matrix m m ℝ) := by
  simp only [riccatiRhat_def, perturbedSys_R, perturbedSys_B]
  abel

/-- **Theorem 2**: Assume $J(0, u) \ge 0$ for all $u$ (automatic when Problem (LQ) is open-loop
solvable at $0$) and $\varepsilon > 0$. Then $P^\varepsilon_t$ is the unique regular Riccati
solution of Problem `(LQ)_ε` satisfying $R_t + B_t^\top P^\varepsilon_{t+1} B_t \succeq 0$ and
$R_t + B_t^\top P^\varepsilon_{t+1} B_t + \varepsilon I > 0$, the canonical feedback pair
$(K^\varepsilon, 0)$ is closed-loop optimal for Problem `(LQ)_ε`, and Problem `(LQ)_ε` is uniquely
open-loop solvable with unique open-loop optimal control
$u^\varepsilon_t = K^\varepsilon_t x^\varepsilon_t$. (In discrete time, the closed-loop optimal
gain $K^\varepsilon$ itself need not be unique; see `coercNonUniqueSys` in `Examples.lean`.) -/
theorem perturbed_unique_closedLoop_solvable [DecidableEq m] (sys : LQSystem n m N)
    (hnonneg : ∀ u : ℕ → m → ℝ, 0 ≤ sys.cost 0 u) {ε : ℝ} (hε : 0 < ε) :
    (sys.perturbedSys ε).IsRegularRiccatiSol (sys.perturbedRiccatiSeq ε) ∧
    (∀ t < N,
      (sys.riccatiRhat (sys.perturbedRiccatiSeq ε) t).PosSemidef ∧
      (sys.riccatiRhat (sys.perturbedRiccatiSeq ε) t + ε • (1 : Matrix m m ℝ)).PosDef) ∧
    (sys.perturbedSys ε).IsClosedLoopOptimal (sys.perturbedGain ε) 0 ∧
    (sys.perturbedSys ε).IsUniquelyOpenLoopSolvable ∧
    ∀ x₀ : n → ℝ, (sys.perturbedSys ε).IsOpenLoopOptimal x₀ (sys.perturbedControl ε x₀) := by
  have hcoerc : ∀ u : ℕ → m → ℝ,
      ε * (∑ t ∈ Finset.range N, u t ⬝ᵥ u t) ≤ (sys.perturbedSys ε).cost 0 u := by
    intro u
    have h1 : sys.perturbedCost ε 0 u =
        sys.cost 0 u + ε * ∑ t ∈ Finset.range N, u t ⬝ᵥ u t :=
      sys.perturbedCost_eq ε 0 u
    have h0 := hnonneg u
    change sys.perturbedCost ε 0 u ≥ _
    linarith
  rcases (sys.perturbedSys ε).coercive_riccati_unique_solvable hε hcoerc with
    ⟨hreg, hRhat_eps, _, hcl, huniq, hop⟩
  have hK_eq : sys.perturbedGain ε = fun t ↦
      -((sys.perturbedSys ε).riccatiRhat (sys.perturbedRiccatiSeq ε) t)⁻¹ *
        (sys.perturbedSys ε).riccatiCross (sys.perturbedRiccatiSeq ε) t := by
    funext t
    rw [sys.perturbedGain_eq_riccatiRhat ε t]
    rfl
  have hR_info : ∀ t < N,
      (sys.riccatiRhat (sys.perturbedRiccatiSeq ε) t).PosSemidef ∧
      (sys.riccatiRhat (sys.perturbedRiccatiSeq ε) t + ε • (1 : Matrix m m ℝ)).PosDef := by
    intro t ht
    rcases hRhat_eps t ht with ⟨hpsd, hpd⟩
    change ((sys.perturbedSys ε).riccatiRhat (sys.perturbedRiccatiSeq ε) t -
      ε • (1 : Matrix m m ℝ)).PosSemidef at hpsd
    change ((sys.perturbedSys ε).riccatiRhat (sys.perturbedRiccatiSeq ε) t).PosDef at hpd
    rw [sys.perturbedGain_eq_riccatiRhat ε t] at hpsd hpd
    refine ⟨?_, hpd⟩
    simpa only [add_sub_cancel_right] using hpsd
  have hcl' : (sys.perturbedSys ε).IsClosedLoopOptimal
      (fun t ↦ -((sys.perturbedSys ε).riccatiRhat (sys.perturbedRiccatiSeq ε) t)⁻¹ *
        (sys.perturbedSys ε).riccatiCross (sys.perturbedRiccatiSeq ε) t) 0 := hcl
  rw [← hK_eq] at hcl'
  refine ⟨hreg, hR_info, hcl', huniq, fun x₀ ↦ ?_⟩
  have hop' : (sys.perturbedSys ε).IsOpenLoopOptimal x₀
      ((sys.perturbedSys ε).closedLoopControl
        (fun t ↦ -((sys.perturbedSys ε).riccatiRhat (sys.perturbedRiccatiSeq ε) t)⁻¹ *
          (sys.perturbedSys ε).riccatiCross (sys.perturbedRiccatiSeq ε) t) 0 x₀) := hop x₀
  rw [← hK_eq] at hop'
  exact hop'

/-- **Lemma 4**: Whenever $V(x_0)$ is finite (i.e. $J(x_0, \cdot)$ is bounded below),
the perturbed value function converges to the unperturbed value function as $\varepsilon \to 0^+$:
$\lim_{\varepsilon \to 0^+} V_\varepsilon(x_0) = V(x_0)$. -/
theorem tendsto_perturbedValueFn [DecidableEq m] (sys : LQSystem n m N) (x₀ : n → ℝ)
    (hbdd : BddBelow (Set.range (sys.cost x₀))) :
    Tendsto (fun ε ↦ sys.perturbedValueFn ε x₀)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (sys.valueFn x₀)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  have hδ : 0 < η / 2 := half_pos hη
  have hlt : sys.valueFn x₀ < sys.valueFn x₀ + η / 2 := lt_add_of_pos_right _ hδ
  rcases exists_lt_of_csInf_lt (Set.range_nonempty _) hlt with ⟨_, ⟨uδ, rfl⟩, huδ⟩
  set M : ℝ := ∑ t ∈ Finset.range N, uδ t ⬝ᵥ uδ t
  have hM : 0 ≤ M := Finset.sum_nonneg fun t _ ↦ dotProduct_self_star_nonneg (uδ t)
  refine ⟨(η / 2) / (M + 1), by positivity, fun {ε} hε_pos hε_dist ↦ ?_⟩
  have hε0 : 0 < ε := hε_pos
  have hε_lt : ε < (η / 2) / (M + 1) := by
    simpa [Real.dist_eq, abs_of_pos hε0] using hε_dist
  have hlow : sys.valueFn x₀ ≤ sys.perturbedValueFn ε x₀ := by
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨u, rfl⟩
    have hcost_le : sys.cost x₀ u ≤ sys.perturbedCost ε x₀ u := by
      rw [sys.perturbedCost_eq]
      have hsum_nn : 0 ≤ ∑ t ∈ Finset.range N, u t ⬝ᵥ u t :=
        Finset.sum_nonneg fun t _ ↦ dotProduct_self_star_nonneg (u t)
      nlinarith
    exact le_trans (sys.valueFn_le_cost x₀ hbdd u) hcost_le
  have hhigh : sys.perturbedValueFn ε x₀ ≤ sys.valueFn x₀ + η / 2 + ε * M := by
    have hbdd_eps : BddBelow (Set.range ((sys.perturbedSys ε).cost x₀)) :=
      ⟨sys.valueFn x₀, by
        rintro _ ⟨u, rfl⟩
        have hcost_le : sys.cost x₀ u ≤ sys.perturbedCost ε x₀ u := by
          rw [sys.perturbedCost_eq]
          have hsum_nn : 0 ≤ ∑ t ∈ Finset.range N, u t ⬝ᵥ u t :=
            Finset.sum_nonneg fun t _ ↦ dotProduct_self_star_nonneg (u t)
          nlinarith
        exact le_trans (sys.valueFn_le_cost x₀ hbdd u) hcost_le⟩
    have hle_uδ := (sys.perturbedSys ε).valueFn_le_cost x₀ hbdd_eps uδ
    change sys.perturbedValueFn ε x₀ ≤ sys.perturbedCost ε x₀ uδ at hle_uδ
    rw [sys.perturbedCost_eq] at hle_uδ
    linarith
  have hεM : ε * M < η / 2 := by
    have h1 : ε * (M + 1) < η / 2 := (lt_div_iff₀ (by positivity)).mp hε_lt
    nlinarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Extended-real value function $V(x_0) = \inf_u J(x_0, u) \in [-\infty, +\infty]$ without
real-valued `sInf` totalization on unbounded-below costs. -/
@[expose]
noncomputable def valueFnEReal (sys : LQSystem n m N) (x₀ : n → ℝ) : EReal :=
  ⨅ u : ℕ → m → ℝ, (sys.cost x₀ u : EReal)

/-- Extended-real perturbed value function $V_\varepsilon(x_0) = \inf_u J_\varepsilon(x_0, u)
\in [-\infty, +\infty]$. -/
@[expose]
noncomputable def perturbedValueFnEReal [DecidableEq m] (sys : LQSystem n m N) (ε : ℝ)
    (x₀ : n → ℝ) : EReal :=
  (sys.perturbedSys ε).valueFnEReal x₀

private lemma iInf_coe_eq_coe_sInf {α : Type*} [Nonempty α] (f : α → ℝ)
    (hbdd : BddBelow (Set.range f)) :
    (⨅ a : α, (f a : EReal)) = ((sInf (Set.range f) : ℝ) : EReal) := by
  let z : EReal := ⨅ a : α, (f a : EReal)
  have hne_top : z ≠ ⊤ := by
    intro htop
    have hle : z ≤ (f (Classical.arbitrary α) : EReal) := iInf_le _ _
    rw [htop] at hle
    exact not_le_of_gt (EReal.coe_lt_top _) hle
  have hne_bot : z ≠ ⊥ := by
    rcases hbdd with ⟨m₀, hm₀⟩
    have hle : (m₀ : EReal) ≤ z := le_iInf fun a ↦ EReal.coe_le_coe_iff.mpr (hm₀ ⟨a, rfl⟩)
    intro hbot
    rw [hbot] at hle
    exact not_le_of_gt (EReal.bot_lt_coe _) hle
  have hz : z = (z.toReal : EReal) := (EReal.coe_toReal hne_top hne_bot).symm
  refine le_antisymm ?_ ?_
  · change z ≤ ((sInf (Set.range f) : ℝ) : EReal)
    rw [hz, EReal.coe_le_coe_iff]
    refine le_csInf (Set.range_nonempty f) ?_
    rintro _ ⟨a, rfl⟩
    rw [← EReal.coe_le_coe_iff, ← hz]
    exact iInf_le _ a
  · exact le_iInf fun a ↦ EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨a, rfl⟩)

/-- **Lemma 4 (extended-real, unconditional)**: Without any `BddBelow` assumption, the extended-real
perturbed value function converges to the extended-real value function as $\varepsilon \to 0^+$:
$\lim_{\varepsilon \to 0^+} V_\varepsilon(x_0) = V(x_0)$ in `EReal` (including when
$V(x_0) = -\infty$). -/
theorem tendsto_perturbedValueFnEReal [DecidableEq m] (sys : LQSystem n m N) (x₀ : n → ℝ) :
    Tendsto (fun ε ↦ sys.perturbedValueFnEReal ε x₀)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (sys.valueFnEReal x₀)) := by
  by_cases hbdd : BddBelow (Set.range (sys.cost x₀))
  · have hval : sys.valueFnEReal x₀ = (sys.valueFn x₀ : EReal) :=
      iInf_coe_eq_coe_sInf (sys.cost x₀) hbdd
    have hval_ev : (fun ε ↦ sys.perturbedValueFnEReal ε x₀) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun ε ↦ (sys.perturbedValueFn ε x₀ : EReal) := by
      filter_upwards [self_mem_nhdsWithin] with ε (_ : 0 < ε)
      have hbdd_eps : BddBelow (Set.range ((sys.perturbedSys ε).cost x₀)) := by
        rcases hbdd with ⟨m₀, hm₀⟩
        refine ⟨m₀, ?_⟩
        rintro _ ⟨u, rfl⟩
        have hcost_le : sys.cost x₀ u ≤ sys.perturbedCost ε x₀ u := by
          rw [sys.perturbedCost_eq]
          have hsum_nn : 0 ≤ ∑ t ∈ Finset.range N, u t ⬝ᵥ u t :=
            Finset.sum_nonneg fun t _ ↦ dotProduct_self_star_nonneg (u t)
          nlinarith
        exact le_trans (hm₀ ⟨u, rfl⟩) hcost_le
      exact iInf_coe_eq_coe_sInf ((sys.perturbedSys ε).cost x₀) hbdd_eps
    rw [hval]
    exact (EReal.tendsto_coe.mpr (sys.tendsto_perturbedValueFn x₀ hbdd)).congr' hval_ev.symm
  · have hbot : sys.valueFnEReal x₀ = ⊥ := by
      by_contra hne_bot
      have hne_top : sys.valueFnEReal x₀ ≠ ⊤ := by
        intro htop
        have hle : sys.valueFnEReal x₀ ≤ (sys.cost x₀ 0 : EReal) := iInf_le _ 0
        rw [htop] at hle
        exact not_le_of_gt (EReal.coe_lt_top _) hle
      have hz : sys.valueFnEReal x₀ = ((sys.valueFnEReal x₀).toReal : EReal) :=
        (EReal.coe_toReal hne_top hne_bot).symm
      rw [not_bddBelow_iff] at hbdd
      rcases hbdd (sys.valueFnEReal x₀).toReal with ⟨_, ⟨u, rfl⟩, hu⟩
      have hle : ((sys.valueFnEReal x₀).toReal : EReal) ≤ (sys.cost x₀ u : EReal) := by
        rw [← hz]
        exact iInf_le _ u
      rw [EReal.coe_le_coe_iff] at hle
      linarith
    rw [hbot, tendsto_order]
    refine ⟨fun _ ha ↦ absurd ha not_lt_bot, fun b hb ↦ ?_⟩
    by_cases hbtop : b = ⊤
    · subst hbtop
      exact Eventually.of_forall fun ε ↦
        lt_of_le_of_lt (iInf_le _ 0) (EReal.coe_lt_top _)
    · have hb_coe : b = (b.toReal : EReal) := (EReal.coe_toReal hbtop hb.ne').symm
      rw [hb_coe]
      rw [not_bddBelow_iff] at hbdd
      rcases hbdd b.toReal with ⟨_, ⟨uM, rfl⟩, huM⟩
      set K : ℝ := ∑ t ∈ Finset.range N, uM t ⬝ᵥ uM t
      have hK : 0 ≤ K := Finset.sum_nonneg fun t _ ↦ dotProduct_self_star_nonneg (uM t)
      set δ : ℝ := (b.toReal - sys.cost x₀ uM) / (K + 1)
      have hδ : 0 < δ := div_pos (sub_pos.mpr huM) (by linarith)
      filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
      have hcost : sys.perturbedCost ε x₀ uM < b.toReal := by
        rw [sys.perturbedCost_eq]
        have hmul : ε * (K + 1) < b.toReal - sys.cost x₀ uM :=
          (lt_div_iff₀ (by linarith)).mp hε.2
        nlinarith [hε.1]
      have hle : sys.perturbedValueFnEReal ε x₀ ≤ (sys.perturbedCost ε x₀ uM : EReal) :=
        iInf_le _ uM
      exact lt_of_le_of_lt hle (EReal.coe_lt_coe_iff.mpr hcost)

private lemma continuous_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_cost_finProd (sys : LQSystem n m N) (x₀ : n → ℝ) :
    Continuous fun w : Fin N → m → ℝ ↦
      sys.cost x₀ (fun t ↦ if ht : t < N then w ⟨t, ht⟩ else 0) := by
  have htraj : ∀ t ≤ N, Continuous fun w : Fin N → m → ℝ ↦
      sys.stateTraj x₀ (fun s ↦ if hs : s < N then w ⟨s, hs⟩ else 0) t := by
    intro t ht
    induction t with
    | zero => exact continuous_const
    | succ t ih =>
      have htN : t < N := by omega
      simp only [stateTraj_succ, htN, dite_true]
      refine Continuous.add ?_ ?_
      · exact continuous_pi fun i ↦ continuous_sum Finset.univ
          (fun j (w : Fin N → m → ℝ) ↦ sys.A t i j *
            sys.stateTraj x₀ (fun s ↦ if hs : s < N then w ⟨s, hs⟩ else 0) t j)
          fun j _ ↦ continuous_const.mul ((continuous_apply j).comp (ih (by omega)))
      · exact continuous_pi fun i ↦ continuous_sum Finset.univ
          (fun j (w : Fin N → m → ℝ) ↦ sys.B t i j * w ⟨t, htN⟩ j)
          fun j _ ↦ continuous_const.mul
            ((continuous_apply j).comp ((continuous_apply (⟨t, htN⟩ : Fin N)).comp continuous_id))
  simp only [cost_def, stageCost_def, dotProduct, Matrix.mulVec]
  refine Continuous.add ?_ ?_
  · refine continuous_sum (Finset.range N) _ fun t ht ↦ ?_
    have htN : t < N := Finset.mem_range.mp ht
    have hxt := htraj t (by omega)
    have hwt : Continuous fun w : Fin N → m → ℝ ↦ w ⟨t, htN⟩ :=
      continuous_apply (⟨t, htN⟩ : Fin N)
    simp only [htN, dite_true]
    refine Continuous.add (Continuous.add ?_ ?_) ?_
    · exact continuous_sum Finset.univ _ fun i _ ↦
        ((continuous_apply i).comp hxt).mul
          (continuous_sum Finset.univ _ fun j _ ↦
            continuous_const.mul ((continuous_apply j).comp hxt))
    · refine continuous_const.mul (continuous_sum Finset.univ _ fun i _ ↦ ?_)
      exact ((continuous_apply i).comp hwt).mul
        (continuous_sum Finset.univ _ fun j _ ↦
          continuous_const.mul ((continuous_apply j).comp hxt))
    · exact continuous_sum Finset.univ _ fun i _ ↦
        ((continuous_apply i).comp hwt).mul
          (continuous_sum Finset.univ _ fun j _ ↦
            continuous_const.mul ((continuous_apply j).comp hwt))
  · have hxN := htraj N (le_refl N)
    exact continuous_sum Finset.univ _ fun i _ ↦
      ((continuous_apply i).comp hxN).mul
        (continuous_sum Finset.univ _ fun j _ ↦
          continuous_const.mul ((continuous_apply j).comp hxN))

private lemma tendsto_cost_of_tendsto_finProd (sys : LQSystem n m N) (x₀ : n → ℝ)
    {uk : ℕ → ℕ → m → ℝ} {ustar : ℕ → m → ℝ}
    (hlim : Tendsto (fun k (p : Fin N) ↦ uk k p.1) atTop (nhds fun p : Fin N ↦ ustar p.1)) :
    Tendsto (fun k ↦ sys.cost x₀ (uk k)) atTop (nhds (sys.cost x₀ ustar)) := by
  have hcont := ((sys.continuous_cost_finProd x₀).continuousAt
    (x := fun p : Fin N ↦ ustar p.1)).tendsto.comp hlim
  have h1 : ((fun w : Fin N → m → ℝ ↦
      sys.cost x₀ (fun t ↦ if ht : t < N then w ⟨t, ht⟩ else 0)) ∘
      fun k (p : Fin N) ↦ uk k p.1) = fun k ↦ sys.cost x₀ (uk k) := by
    funext k
    exact sys.cost_congr x₀ fun t ht ↦ by simp [ht]
  have h2 : sys.cost x₀ (fun t ↦ if ht : t < N then (fun p : Fin N ↦ ustar p.1) ⟨t, ht⟩ else 0) =
      sys.cost x₀ ustar :=
    sys.cost_congr x₀ fun t ht ↦ by simp [ht]
  rwa [h1, h2] at hcont

private lemma tendsto_sum {ι α : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (a : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

-- Three-way TFAE equivalence via sequential compactness on closed balls in Fin N → m → ℝ
/-- **Theorem 3 & Corollary 1**: Assume $J(0, u) \ge 0$ for all $u$ (automatic
when Problem (LQ) is open-loop solvable at $0$). For any initial state $x_0$, the following are
equivalent:
1. Problem (LQ) is open-loop solvable at $x_0$;
2. $\{u^\varepsilon\}_{\varepsilon > 0}$ is bounded in $L^2(\mathbb{N}; \mathbb{R}^m)$
   ($\sup_{\varepsilon > 0} \sum_{t=0}^{N-1} |u^\varepsilon_t|^2 < \infty$);
3. $\{u^\varepsilon\}_{\varepsilon > 0}$ converges strongly in $L^2(\mathbb{N}; \mathbb{R}^m)$ as
   $\varepsilon \to 0^+$.
Moreover, when any of `(1)`–`(3)` holds, the strong limit $u^*$ is open-loop optimal at $x_0$. -/
theorem openLoopSolvable_tfae_perturbed [DecidableEq m] (sys : LQSystem n m N)
    (hnonneg : ∀ u : ℕ → m → ℝ, 0 ≤ sys.cost 0 u) (x₀ : n → ℝ) :
    List.TFAE [
      sys.IsOpenLoopSolvableAt x₀,
      ∃ M : ℝ, ∀ ε : ℝ, 0 < ε →
        ∑ t ∈ Finset.range N, sys.perturbedControl ε x₀ t ⬝ᵥ sys.perturbedControl ε x₀ t ≤ M,
      ∃ ustar : ℕ → m → ℝ,
        Tendsto (fun ε ↦ ∑ t ∈ Finset.range N,
          (sys.perturbedControl ε x₀ t - ustar t) ⬝ᵥ (sys.perturbedControl ε x₀ t - ustar t))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
    ] := by
  classical
  have h12_bound : ∀ {ubar : ℕ → m → ℝ}, sys.IsOpenLoopOptimal x₀ ubar →
      ∀ {ε : ℝ}, 0 < ε →
        ∑ t ∈ Finset.range N, sys.perturbedControl ε x₀ t ⬝ᵥ sys.perturbedControl ε x₀ t ≤
          ∑ t ∈ Finset.range N, ubar t ⬝ᵥ ubar t := by
    intro ubar hubar ε hε
    have hop_eps := (sys.perturbed_unique_closedLoop_solvable hnonneg hε).2.2.2.2 x₀
    have hle1 : sys.cost x₀ ubar +
        ε * ∑ t ∈ Finset.range N, sys.perturbedControl ε x₀ t ⬝ᵥ sys.perturbedControl ε x₀ t ≤
        sys.perturbedCost ε x₀ (sys.perturbedControl ε x₀) := by
      rw [sys.perturbedCost_eq]
      have hmin := hubar (sys.perturbedControl ε x₀)
      linarith
    have hle2 : sys.perturbedCost ε x₀ (sys.perturbedControl ε x₀) ≤
        sys.cost x₀ ubar + ε * ∑ t ∈ Finset.range N, ubar t ⬝ᵥ ubar t := by
      have hmin := hop_eps ubar
      change sys.perturbedCost ε x₀ (sys.perturbedControl ε x₀) ≤
        sys.perturbedCost ε x₀ ubar at hmin
      rw [sys.perturbedCost_eq ε x₀ ubar] at hmin
      exact hmin
    have hmul : ε * ∑ t ∈ Finset.range N,
        sys.perturbedControl ε x₀ t ⬝ᵥ sys.perturbedControl ε x₀ t ≤
        ε * ∑ t ∈ Finset.range N, ubar t ⬝ᵥ ubar t := by linarith
    exact le_of_mul_le_mul_left hmul hε
  have hsubseq_opt : ∀ (εseq : ℕ → ℝ) (wstar : Fin N → m → ℝ),
      (∀ k, 0 < εseq k) →
      Tendsto εseq atTop (nhds 0) →
      Tendsto (fun k (p : Fin N) ↦ sys.perturbedControl (εseq k) x₀ p.1) atTop (nhds wstar) →
      sys.IsOpenLoopOptimal x₀ (fun t ↦ if ht : t < N then wstar ⟨t, ht⟩ else 0) := by
    intro εseq wstar hε_pos hε_lim hw_lim u
    let ustar : ℕ → m → ℝ := fun t ↦ if ht : t < N then wstar ⟨t, ht⟩ else 0
    let uk : ℕ → ℕ → m → ℝ := fun k t ↦
      if ht : t < N then sys.perturbedControl (εseq k) x₀ t else 0
    have hw_lim' : Tendsto (fun k (p : Fin N) ↦ uk k p.1) atTop
        (nhds fun p : Fin N ↦ ustar p.1) := by
      have h1 : (fun k (p : Fin N) ↦ uk k p.1) =
          fun k (p : Fin N) ↦ sys.perturbedControl (εseq k) x₀ p.1 := by
        funext k p
        simp [uk, p.2]
      have h2 : (fun p : Fin N ↦ ustar p.1) = wstar := by
        funext p
        simp [ustar, p.2]
      rwa [h1, h2]
    have hcost_lim : Tendsto (fun k ↦ sys.cost x₀ (uk k)) atTop (nhds (sys.cost x₀ ustar)) :=
      sys.tendsto_cost_of_tendsto_finProd x₀ hw_lim'
    have hupper_lim : Tendsto
        (fun k ↦ sys.cost x₀ u + εseq k * ∑ t ∈ Finset.range N, u t ⬝ᵥ u t)
        atTop (nhds (sys.cost x₀ u)) := by
      simpa using tendsto_const_nhds.add (hε_lim.mul tendsto_const_nhds)
    have hle_k : ∀ k, sys.cost x₀ (uk k) ≤
        sys.cost x₀ u + εseq k * ∑ t ∈ Finset.range N, u t ⬝ᵥ u t := by
      intro k
      have hcongr : sys.cost x₀ (uk k) = sys.cost x₀ (sys.perturbedControl (εseq k) x₀) := by
        refine sys.cost_congr x₀ fun t ht ↦ ?_
        simp [uk, ht]
      rw [hcongr]
      have hop_k := (sys.perturbed_unique_closedLoop_solvable hnonneg (hε_pos k)).2.2.2.2 x₀ u
      change sys.perturbedCost (εseq k) x₀ (sys.perturbedControl (εseq k) x₀) ≤
        sys.perturbedCost (εseq k) x₀ u at hop_k
      rw [sys.perturbedCost_eq, sys.perturbedCost_eq] at hop_k
      have hsum_nn : 0 ≤ ∑ t ∈ Finset.range N,
          sys.perturbedControl (εseq k) x₀ t ⬝ᵥ sys.perturbedControl (εseq k) x₀ t :=
        Finset.sum_nonneg fun t _ ↦ dotProduct_self_star_nonneg _
      nlinarith [hε_pos k]
    exact le_of_tendsto_of_tendsto hcost_lim hupper_lim (Eventually.of_forall hle_k)
  have hlocal_to_open : ∀ {ε₀ M : ℝ}, 0 < ε₀ →
      (∀ ε, 0 < ε → ε < ε₀ →
        ∑ t ∈ Finset.range N, sys.perturbedControl ε x₀ t ⬝ᵥ sys.perturbedControl ε x₀ t ≤ M) →
      sys.IsOpenLoopSolvableAt x₀ := by
    intro ε₀ M hε₀ hM
    let εseq : ℕ → ℝ := fun k ↦ ε₀ / (k + 2 : ℝ)
    have hε_pos : ∀ k, 0 < εseq k := fun k ↦ by positivity
    have hε_lt : ∀ k, εseq k < ε₀ := fun k ↦ by
      rw [div_lt_iff₀ (by positivity)]
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    have hε_lim : Tendsto εseq atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    let R : ℝ := Real.sqrt (max M 0)
    have hball : ∀ k, (fun p : Fin N ↦ sys.perturbedControl (εseq k) x₀ p.1) ∈
        Metric.closedBall (0 : Fin N → m → ℝ) R := by
      intro k
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro p
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro j
      rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), sq_abs,
        Real.sq_sqrt (le_max_right M 0)]
      have h1 : (sys.perturbedControl (εseq k) x₀ p.1 j) ^ 2 ≤
          sys.perturbedControl (εseq k) x₀ p.1 ⬝ᵥ sys.perturbedControl (εseq k) x₀ p.1 := by
        have hle := Finset.single_le_sum
          (f := fun i ↦ sys.perturbedControl (εseq k) x₀ p.1 i *
            sys.perturbedControl (εseq k) x₀ p.1 i)
          (fun i _ ↦ mul_self_nonneg _) (Finset.mem_univ j)
        simpa [dotProduct, sq] using hle
      have h2 : sys.perturbedControl (εseq k) x₀ p.1 ⬝ᵥ sys.perturbedControl (εseq k) x₀ p.1 ≤
          ∑ t ∈ Finset.range N,
            sys.perturbedControl (εseq k) x₀ t ⬝ᵥ sys.perturbedControl (εseq k) x₀ t :=
        Finset.single_le_sum
          (f := fun t ↦ sys.perturbedControl (εseq k) x₀ t ⬝ᵥ sys.perturbedControl (εseq k) x₀ t)
          (fun t _ ↦ dotProduct_self_star_nonneg _)
          (Finset.mem_range.mpr p.2)
      exact le_trans h1
        (le_trans h2 (le_trans (hM (εseq k) (hε_pos k) (hε_lt k)) (le_max_left M 0)))
    rcases (isCompact_closedBall (0 : Fin N → m → ℝ) R).tendsto_subseq hball with
      ⟨wstar, _, φ, hφ_mono, hφ_lim⟩
    exact ⟨fun t ↦ if ht : t < N then wstar ⟨t, ht⟩ else 0,
      hsubseq_opt (εseq ∘ φ) wstar (fun k ↦ hε_pos (φ k)) (hε_lim.comp hφ_mono.tendsto_atTop)
        hφ_lim⟩
  tfae_have 1 → 2 := by
    rintro ⟨ubar, hubar⟩
    exact ⟨∑ t ∈ Finset.range N, ubar t ⬝ᵥ ubar t, fun ε hε ↦ h12_bound hubar hε⟩
  tfae_have 2 → 1 := by
    rintro ⟨M, hM⟩
    exact hlocal_to_open zero_lt_one fun ε hε _ ↦ hM ε hε
  tfae_have 3 → 2 := by
    rintro ⟨ustar, hlim⟩
    rw [Metric.tendsto_nhdsWithin_nhds] at hlim
    rcases hlim 1 zero_lt_one with ⟨ε₀, hε₀, hclose⟩
    let U : ℝ := ∑ t ∈ Finset.range N, ustar t ⬝ᵥ ustar t
    have hlocal : ∀ ε, 0 < ε → ε < ε₀ →
        ∑ t ∈ Finset.range N, sys.perturbedControl ε x₀ t ⬝ᵥ sys.perturbedControl ε x₀ t ≤
          2 + 2 * U := by
      intro ε hε hε_lt
      have hd := hclose hε (by simpa [Real.dist_eq, abs_of_pos hε] using hε_lt)
      have hdiff_nn : 0 ≤ ∑ t ∈ Finset.range N,
          (sys.perturbedControl ε x₀ t - ustar t) ⬝ᵥ (sys.perturbedControl ε x₀ t - ustar t) :=
        Finset.sum_nonneg fun t _ ↦ dotProduct_self_star_nonneg _
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hdiff_nn] at hd
      have hquad : ∀ t ∈ Finset.range N,
          sys.perturbedControl ε x₀ t ⬝ᵥ sys.perturbedControl ε x₀ t ≤
            2 * ((sys.perturbedControl ε x₀ t - ustar t) ⬝ᵥ
              (sys.perturbedControl ε x₀ t - ustar t)) + 2 * (ustar t ⬝ᵥ ustar t) := by
        intro t _
        simp only [dotProduct]
        have hterm : ∀ j : m,
            sys.perturbedControl ε x₀ t j * sys.perturbedControl ε x₀ t j ≤
              2 * ((sys.perturbedControl ε x₀ t j - ustar t j) *
                (sys.perturbedControl ε x₀ t j - ustar t j)) +
              2 * (ustar t j * ustar t j) := by
          intro j
          nlinarith [sq_nonneg (sys.perturbedControl ε x₀ t j - 2 * ustar t j)]
        calc ∑ j : m, sys.perturbedControl ε x₀ t j * sys.perturbedControl ε x₀ t j
            ≤ ∑ j : m, (2 * ((sys.perturbedControl ε x₀ t j - ustar t j) *
                (sys.perturbedControl ε x₀ t j - ustar t j)) + 2 * (ustar t j * ustar t j)) :=
              Finset.sum_le_sum fun j _ ↦ hterm j
          _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum]
      have hsum := Finset.sum_le_sum hquad
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
      linarith
    rcases hlocal_to_open hε₀ hlocal with ⟨ubar, hubar⟩
    exact ⟨∑ t ∈ Finset.range N, ubar t ⬝ᵥ ubar t, fun ε hε ↦ h12_bound hubar hε⟩
  tfae_have 1 → 3 := by
    rintro ⟨ubar, hubar⟩
    -- Uniqueness of subsequential limits via strict convexity of the L² norm
    have huniq_sub : ∀ (ε₁ ε₂ : ℕ → ℝ) (w₁ w₂ : Fin N → m → ℝ),
        (∀ k, 0 < ε₁ k) → Tendsto ε₁ atTop (nhds 0) →
        Tendsto (fun k (p : Fin N) ↦ sys.perturbedControl (ε₁ k) x₀ p.1) atTop (nhds w₁) →
        (∀ k, 0 < ε₂ k) → Tendsto ε₂ atTop (nhds 0) →
        Tendsto (fun k (p : Fin N) ↦ sys.perturbedControl (ε₂ k) x₀ p.1) atTop (nhds w₂) →
        w₁ = w₂ := by
      intro ε₁ ε₂ w₁ w₂ hε₁_pos hε₁_lim hw₁ hε₂_pos hε₂_lim hw₂
      let u₁ : ℕ → m → ℝ := fun t ↦ if ht : t < N then w₁ ⟨t, ht⟩ else 0
      let u₂ : ℕ → m → ℝ := fun t ↦ if ht : t < N then w₂ ⟨t, ht⟩ else 0
      have hop₁ : sys.IsOpenLoopOptimal x₀ u₁ :=
        hsubseq_opt ε₁ w₁ hε₁_pos hε₁_lim hw₁
      have hop₂ : sys.IsOpenLoopOptimal x₀ u₂ :=
        hsubseq_opt ε₂ w₂ hε₂_pos hε₂_lim hw₂
      have hop_mid : sys.IsOpenLoopOptimal x₀ ((1 / 2 : ℝ) • (u₁ + u₂)) := by
        intro u
        have hconv := (sys.convexOn_cost_of_zeroInit_nonneg hnonneg x₀).2
          (Set.mem_univ u₁) (Set.mem_univ u₂)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simp only [smul_eq_mul] at hconv
        rw [← smul_add] at hconv
        have h1 := hop₁ u
        have h2 := hop₂ u
        linarith
      have hnorm_lim : ∀ (εseq : ℕ → ℝ) (w : Fin N → m → ℝ),
          Tendsto (fun k (p : Fin N) ↦ sys.perturbedControl (εseq k) x₀ p.1) atTop (nhds w) →
          Tendsto (fun k ↦ ∑ t ∈ Finset.range N,
            sys.perturbedControl (εseq k) x₀ t ⬝ᵥ sys.perturbedControl (εseq k) x₀ t)
            atTop (nhds (∑ t ∈ Finset.range N,
              (if ht : t < N then w ⟨t, ht⟩ else 0) ⬝ᵥ
              (if ht : t < N then w ⟨t, ht⟩ else 0))) := by
        intro εseq w hw
        refine tendsto_sum (Finset.range N) _ _ fun t ht ↦ ?_
        have htN : t < N := Finset.mem_range.mp ht
        simp only [htN, dite_true, dotProduct]
        refine tendsto_sum Finset.univ _ _ fun j _ ↦ ?_
        have hj := ((continuous_apply j).comp (continuous_apply ⟨t, htN⟩)).continuousAt.tendsto.comp
          hw
        exact hj.mul hj
      have hle_mid₁ : ∑ t ∈ Finset.range N, u₁ t ⬝ᵥ u₁ t ≤
          ∑ t ∈ Finset.range N, ((1 / 2 : ℝ) • (u₁ + u₂)) t ⬝ᵥ ((1 / 2 : ℝ) • (u₁ + u₂)) t :=
        le_of_tendsto (hnorm_lim ε₁ w₁ hw₁)
          (Eventually.of_forall fun k ↦ h12_bound hop_mid (hε₁_pos k))
      have hle_mid₂ : ∑ t ∈ Finset.range N, u₂ t ⬝ᵥ u₂ t ≤
          ∑ t ∈ Finset.range N, ((1 / 2 : ℝ) • (u₁ + u₂)) t ⬝ᵥ ((1 / 2 : ℝ) • (u₁ + u₂)) t :=
        le_of_tendsto (hnorm_lim ε₂ w₂ hw₂)
          (Eventually.of_forall fun k ↦ h12_bound hop_mid (hε₂_pos k))
      have hdiff_sum : ∑ t ∈ Finset.range N, (u₁ t - u₂ t) ⬝ᵥ (u₁ t - u₂ t) ≤ 0 := by
        have hpar : ∀ t ∈ Finset.range N,
            (u₁ t - u₂ t) ⬝ᵥ (u₁ t - u₂ t) =
              2 * (u₁ t ⬝ᵥ u₁ t) + 2 * (u₂ t ⬝ᵥ u₂ t) -
                4 * (((1 / 2 : ℝ) • (u₁ + u₂)) t ⬝ᵥ ((1 / 2 : ℝ) • (u₁ + u₂)) t) := by
          intro t _
          simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
            Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [Finset.sum_congr rfl hpar, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        linarith
      ext ⟨t, htN⟩ j
      have hmem : t ∈ Finset.range N := Finset.mem_range.mpr htN
      have hterm0 : (u₁ t - u₂ t) ⬝ᵥ (u₁ t - u₂ t) = 0 :=
        le_antisymm
          (le_trans
            (Finset.single_le_sum (f := fun s ↦ (u₁ s - u₂ s) ⬝ᵥ (u₁ s - u₂ s))
              (fun s _ ↦ dotProduct_self_star_nonneg _) hmem)
            hdiff_sum)
          (dotProduct_self_star_nonneg _)
      have hv0 : u₁ t - u₂ t = 0 := (dotProduct_self_eq_zero).mp hterm0
      have hj0 := congrFun (sub_eq_zero.mp hv0) j
      simpa [u₁, u₂, htN] using hj0
    -- Extract one limit wstar from 0 < ε < 1 and upgrade to full filter convergence
    let M : ℝ := ∑ t ∈ Finset.range N, ubar t ⬝ᵥ ubar t
    let R : ℝ := Real.sqrt (max M 0)
    have hball_all : ∀ ε, 0 < ε → (fun p : Fin N ↦ sys.perturbedControl ε x₀ p.1) ∈
        Metric.closedBall (0 : Fin N → m → ℝ) R := by
      intro ε hε
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro p
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro j
      rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), sq_abs,
        Real.sq_sqrt (le_max_right M 0)]
      have h1 : (sys.perturbedControl ε x₀ p.1 j) ^ 2 ≤
          sys.perturbedControl ε x₀ p.1 ⬝ᵥ sys.perturbedControl ε x₀ p.1 := by
        have hle := Finset.single_le_sum
          (f := fun i ↦ sys.perturbedControl ε x₀ p.1 i * sys.perturbedControl ε x₀ p.1 i)
          (fun i _ ↦ mul_self_nonneg _) (Finset.mem_univ j)
        simpa [dotProduct, sq] using hle
      have h2 : sys.perturbedControl ε x₀ p.1 ⬝ᵥ sys.perturbedControl ε x₀ p.1 ≤
          ∑ t ∈ Finset.range N, sys.perturbedControl ε x₀ t ⬝ᵥ sys.perturbedControl ε x₀ t :=
        Finset.single_le_sum
          (f := fun t ↦ sys.perturbedControl ε x₀ t ⬝ᵥ sys.perturbedControl ε x₀ t)
          (fun t _ ↦ dotProduct_self_star_nonneg _)
          (Finset.mem_range.mpr p.2)
      exact le_trans h1 (le_trans h2 (le_trans (h12_bound hubar hε) (le_max_left M 0)))
    let ε₀seq : ℕ → ℝ := fun k ↦ 1 / (k + 1 : ℝ)
    have hε₀_pos : ∀ k, 0 < ε₀seq k := fun k ↦ by positivity
    have hε₀_lim : Tendsto ε₀seq atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    rcases (isCompact_closedBall (0 : Fin N → m → ℝ) R).tendsto_subseq
      (fun k ↦ hball_all (ε₀seq k) (hε₀_pos k)) with ⟨wstar, _, φ₀, hφ₀_mono, hwstar_lim⟩
    have hw_nhds : Tendsto (fun ε (p : Fin N) ↦ sys.perturbedControl ε x₀ p.1)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds wstar) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨η, hη, hbad⟩
      choose εseq hεseq_pos hεseq_lt hεseq_far using fun k : ℕ ↦
        hbad (1 / (k + 1 : ℝ)) (by positivity)
      have hεseq_lim : Tendsto εseq atTop (nhds 0) := by
        rw [Metric.tendsto_atTop]
        intro r hr
        rcases exists_nat_gt (1 / r) with ⟨K, hK⟩
        refine ⟨K, fun k hk ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_pos (hεseq_pos k)]
        have hlt1 : εseq k < 1 / (k + 1 : ℝ) := by
          simpa [Real.dist_eq, abs_of_pos (hεseq_pos k)] using hεseq_lt k
        have hK_le : (K : ℝ) ≤ k := Nat.cast_le.mpr hk
        have hlt2 : 1 / (k + 1 : ℝ) < r := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 : 1 < (K : ℝ) * r := (div_lt_iff₀ hr).mp hK
          nlinarith
        linarith
      rcases (isCompact_closedBall (0 : Fin N → m → ℝ) R).tendsto_subseq
        (fun k ↦ hball_all (εseq k) (hεseq_pos k)) with ⟨w', _, ψ, hψ_mono, hw'_lim⟩
      have hw'_eq : w' = wstar :=
        huniq_sub (εseq ∘ ψ) (ε₀seq ∘ φ₀) w' wstar
          (fun k ↦ hεseq_pos (ψ k)) (hεseq_lim.comp hψ_mono.tendsto_atTop) hw'_lim
          (fun k ↦ hε₀_pos (φ₀ k)) (hε₀_lim.comp hφ₀_mono.tendsto_atTop) hwstar_lim
      rw [hw'_eq, Metric.tendsto_atTop] at hw'_lim
      rcases hw'_lim η hη with ⟨K, hK⟩
      exact absurd (hK K (le_refl K)) (not_lt.mpr (hεseq_far (ψ K)))
    let ustar : ℕ → m → ℝ := fun t ↦ if ht : t < N then wstar ⟨t, ht⟩ else 0
    refine ⟨ustar, ?_⟩
    have hzero_sum : (0 : ℝ) =
        ∑ t ∈ Finset.range N, (ustar t - ustar t) ⬝ᵥ (ustar t - ustar t) := by
      simp
    conv_rhs => rw [hzero_sum]
    refine tendsto_sum (Finset.range N) _ _ fun t ht ↦ ?_
    have htN : t < N := Finset.mem_range.mp ht
    simp only [ustar, htN, dite_true, dotProduct]
    refine tendsto_sum Finset.univ _ _ fun j _ ↦ ?_
    have hj := ((continuous_apply j).comp (continuous_apply ⟨t, htN⟩)).continuousAt.tendsto.comp
      hw_nhds
    have hdiff := hj.sub (tendsto_const_nhds (x := wstar ⟨t, htN⟩ j))
    exact hdiff.mul hdiff
  tfae_finish

/-- **Corollary 1**: Whenever any of the equivalent conditions `(1)`–`(3)` of Theorem 3 holds,
the perturbed optimal control $u^\varepsilon$ converges strongly as $\varepsilon \to 0^+$ to an
open-loop optimal control $u^*$ of Problem (LQ) at $x_0$. -/
theorem tendsto_perturbedControl_of_openLoopSolvable [DecidableEq m] (sys : LQSystem n m N)
    (hnonneg : ∀ u : ℕ → m → ℝ, 0 ≤ sys.cost 0 u) (x₀ : n → ℝ)
    (hsol : sys.IsOpenLoopSolvableAt x₀) :
    ∃ ustar : ℕ → m → ℝ,
      sys.IsOpenLoopOptimal x₀ ustar ∧
      Tendsto (fun ε ↦ ∑ t ∈ Finset.range N,
        (sys.perturbedControl ε x₀ t - ustar t) ⬝ᵥ (sys.perturbedControl ε x₀ t - ustar t))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have htfae := sys.openLoopSolvable_tfae_perturbed hnonneg x₀
  rcases (htfae.out 1 3).mp hsol with ⟨ustar, hlim⟩
  refine ⟨ustar, fun u ↦ ?_, hlim⟩
  let εseq : ℕ → ℝ := fun k ↦ 1 / (k + 1 : ℝ)
  have hε_pos : ∀ k, 0 < εseq k := fun k ↦ by positivity
  have hε_lim : Tendsto εseq atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hwithin : Tendsto εseq atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_lim
      (Eventually.of_forall fun k ↦ Set.mem_Ioi.mpr (hε_pos k))
  have hsum_lim : Tendsto (fun k ↦ ∑ t ∈ Finset.range N,
      (sys.perturbedControl (εseq k) x₀ t - ustar t) ⬝ᵥ
        (sys.perturbedControl (εseq k) x₀ t - ustar t))
      atTop (nhds 0) :=
    hlim.comp hwithin
  have hu_lim : ∀ t < N, ∀ j : m,
      Tendsto (fun k ↦ sys.perturbedControl (εseq k) x₀ t j) atTop (nhds (ustar t j)) := by
    intro t htN j
    rw [Metric.tendsto_atTop] at hsum_lim ⊢
    intro r hr
    rcases hsum_lim (r ^ 2) (sq_pos_of_pos hr) with ⟨K, hK⟩
    refine ⟨K, fun k hk ↦ ?_⟩
    have hdiff_nn : 0 ≤ ∑ s ∈ Finset.range N,
        (sys.perturbedControl (εseq k) x₀ s - ustar s) ⬝ᵥ
          (sys.perturbedControl (εseq k) x₀ s - ustar s) :=
      Finset.sum_nonneg fun s _ ↦ dotProduct_self_star_nonneg _
    have hle_sum := hK k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hdiff_nn] at hle_sum
    have hsq : (sys.perturbedControl (εseq k) x₀ t j - ustar t j) ^ 2 ≤
        ∑ s ∈ Finset.range N,
          (sys.perturbedControl (εseq k) x₀ s - ustar s) ⬝ᵥ
            (sys.perturbedControl (εseq k) x₀ s - ustar s) := by
      have h1 : (sys.perturbedControl (εseq k) x₀ t j - ustar t j) ^ 2 ≤
          (sys.perturbedControl (εseq k) x₀ t - ustar t) ⬝ᵥ
            (sys.perturbedControl (εseq k) x₀ t - ustar t) := by
        have hle := Finset.single_le_sum
          (f := fun i ↦ (sys.perturbedControl (εseq k) x₀ t i - ustar t i) *
            (sys.perturbedControl (εseq k) x₀ t i - ustar t i))
          (fun i _ ↦ mul_self_nonneg _) (Finset.mem_univ j)
        simpa [dotProduct, sq] using hle
      exact le_trans h1
        (Finset.single_le_sum
          (f := fun s ↦ (sys.perturbedControl (εseq k) x₀ s - ustar s) ⬝ᵥ
            (sys.perturbedControl (εseq k) x₀ s - ustar s))
          (fun s _ ↦ dotProduct_self_star_nonneg _)
          (Finset.mem_range.mpr htN))
    rw [Real.dist_eq, ← sq_lt_sq₀ (abs_nonneg _) hr.le, sq_abs]
    exact lt_of_le_of_lt hsq hle_sum
  have hw_lim : Tendsto (fun k (p : Fin N) ↦ sys.perturbedControl (εseq k) x₀ p.1)
      atTop (nhds fun p : Fin N ↦ ustar p.1) :=
    tendsto_pi_nhds.mpr fun p ↦ tendsto_pi_nhds.mpr fun j ↦ hu_lim p.1 p.2 j
  have hcost_lim : Tendsto (fun k ↦ sys.cost x₀ (sys.perturbedControl (εseq k) x₀))
      atTop (nhds (sys.cost x₀ ustar)) :=
    sys.tendsto_cost_of_tendsto_finProd x₀ hw_lim
  have hupper_lim : Tendsto
      (fun k ↦ sys.cost x₀ u + εseq k * ∑ t ∈ Finset.range N, u t ⬝ᵥ u t)
      atTop (nhds (sys.cost x₀ u)) := by
    simpa using tendsto_const_nhds.add (hε_lim.mul tendsto_const_nhds)
  have hle_k : ∀ k, sys.cost x₀ (sys.perturbedControl (εseq k) x₀) ≤
      sys.cost x₀ u + εseq k * ∑ t ∈ Finset.range N, u t ⬝ᵥ u t := by
    intro k
    have hop_k := (sys.perturbed_unique_closedLoop_solvable hnonneg (hε_pos k)).2.2.2.2 x₀ u
    change sys.perturbedCost (εseq k) x₀ (sys.perturbedControl (εseq k) x₀) ≤
      sys.perturbedCost (εseq k) x₀ u at hop_k
    rw [sys.perturbedCost_eq, sys.perturbedCost_eq] at hop_k
    have hsum_nn : 0 ≤ ∑ t ∈ Finset.range N,
        sys.perturbedControl (εseq k) x₀ t ⬝ᵥ sys.perturbedControl (εseq k) x₀ t :=
      Finset.sum_nonneg fun t _ ↦ dotProduct_self_star_nonneg _
    nlinarith [hε_pos k]
  exact le_of_tendsto_of_tendsto hcost_lim hupper_lim (Eventually.of_forall hle_k)

end LQSystem

end Papers.arxiv_2502_11415
