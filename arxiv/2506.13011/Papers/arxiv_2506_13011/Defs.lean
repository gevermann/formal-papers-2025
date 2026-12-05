module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erfan Shakhesi, Alexander Katriniok, W. P.
   M. H. Heemels, "Counterexample-Guided Synthesis of Robust Discrete-Time Control Barrier
   Functions", arXiv:2506.13011 (v1), https://arxiv.org/abs/2506.13011, DOI:
   https://doi.org/10.1109/LCSYS.2025.3578971. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Topology.Order.Basic

/-!
# Core Definitions for Robust Discrete-Time Control Barrier Functions

This module defines the foundational mathematical structures and predicates for
counterexample-guided synthesis of robust discrete-time control barrier functions (R-DTCBFs)
on Euclidean state and input spaces `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m)`.

## Main declarations
- `IsClassKInfty`, `IsClassKInftyLeId`: class-$\mathcal{K}_\infty$ and sub-identity
  class-$\mathcal{K}_\infty^{\le \mathrm{id}}$ comparison functions on $[0, \infty)$.
- `zeroSuperlevelSet`, `safeSet`, `fattening`, `boxSet`: zero-superlevel sets, inequality-defined
  safe sets, metric $r$-fattenings, and coordinate box sets.
- `closedLoopTraj`, `IsRobustControlledInvariant`, `IsRobustlySafe`: closed-loop trajectories,
  robust controlled invariance, and $(\mathcal{S}, X_0)$-robust safety.
- `IsRDTCBFFor`, `IsRDTCBF`, `IsFriend`, `rdtcbfOperator`: robust discrete-time control barrier
  functions, friend policies, and the nominal R-DTCBF operator $\mathcal{H}(x, u)$.
- `IsSafeOnlineControl`, `IsValidSynthesisSolution`: online controller synthesis optimization
  and overall R-DTCBF synthesis problem.
- `SafeSetBounded`, `DynamicsAndSafeContinuous`, `ControlAdmissibleBox`: standing assumptions.

## Source correspondence
- `Sections/Introduction.tex:36-39`: Euclidean norms, zero-superlevel set $\mathcal{C}$,
  $\mathcal{K}_\infty$, $\mathcal{K}_\infty^{\le \mathrm{id}}$, and Lipschitz continuity on sets.
- `Sections/Definition-DTCBFs.tex:4-32` (`eq:discrete-time-dynamical-system`, `eq:safe-set`,
  `def:safety`, `def:DTCBF`, `eq:DTCBF-constraint-initial`): discrete-time disturbed system,
  robust controlled invariance, $(\mathcal{S}, X_0)$-safety, R-DTCBF, and friend policy.
- `Sections/Definition-DTCBFs.tex:52-54` (`eq:DTCBF-constraint`): operator $\mathcal{H}(x, u)$.
- `Sections/Definition-DTCBFs.tex:75-110` (`eq:online-optimization`, `problem:synthesis`,
  `assumption:safe-set`, `assumption:diff`, `assumption:control-admissible`): online synthesis
  problem, synthesis specification, and standing assumptions.

## Formalization Notes
- `Sections/Definition-DTCBFs.tex:47-73` (`lemma:sufficient-RDTCBF`): assuming Lipschitz
  continuity of $h$ solely on $\mathcal{C} = \{x \mid h(x) \ge 0\}$ does not control
  $|h(f(x,u)) - h(f(x,u)+w)|$ when $f(x,u) + w \notin \mathcal{C}$; `fattening` provides the
  sharp domain $\{y \mid \exists z \in \mathcal{C}, \|y - z\| \le w_{\max}\}$ used in
  `BarrierSafety.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2506_13011

open Filter Set
open scoped NNReal

/-! ### Comparison Functions -/

/-- A function $\gamma : \mathbb{R} \to \mathbb{R}$ is of class $\mathcal{K}_\infty$ on
$[0, \infty)$ if it is continuous and strictly increasing on $[0, \infty)$, vanishes at $0$, and
tends to $+\infty$ as $r \to +\infty$. -/
def IsClassKInfty (γ : ℝ → ℝ) : Prop :=
  ContinuousOn γ (Ici 0) ∧ StrictMonoOn γ (Ici 0) ∧ γ 0 = 0 ∧ Tendsto γ atTop atTop

lemma isClassKInfty_def (γ : ℝ → ℝ) :
    IsClassKInfty γ ↔
      ContinuousOn γ (Ici 0) ∧ StrictMonoOn γ (Ici 0) ∧ γ 0 = 0 ∧ Tendsto γ atTop atTop :=
  Iff.rfl

/-- A function $\gamma : \mathbb{R} \to \mathbb{R}$ belongs to
$\mathcal{K}_\infty^{\le \mathrm{id}}$ if $\gamma \in \mathcal{K}_\infty$ and $\gamma(r) \le r$ for
all $r \ge 0$. -/
def IsClassKInftyLeId (γ : ℝ → ℝ) : Prop :=
  IsClassKInfty γ ∧ ∀ r : ℝ, 0 ≤ r → γ r ≤ r

lemma isClassKInftyLeId_def (γ : ℝ → ℝ) :
    IsClassKInftyLeId γ ↔ IsClassKInfty γ ∧ ∀ r : ℝ, 0 ≤ r → γ r ≤ r :=
  Iff.rfl

theorem IsClassKInfty.nonneg {γ : ℝ → ℝ} (hγ : IsClassKInfty γ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ γ r := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · exact le_of_eq hγ.2.2.1.symm
  · rw [← hγ.2.2.1]
    exact le_of_lt (hγ.2.1 (by simp) hr hpos)

theorem IsClassKInftyLeId.nonneg {γ : ℝ → ℝ} (hγ : IsClassKInftyLeId γ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ γ r :=
  hγ.1.nonneg hr

theorem IsClassKInftyLeId.le_self {γ : ℝ → ℝ} (hγ : IsClassKInftyLeId γ) {r : ℝ} (hr : 0 ≤ r) :
    γ r ≤ r :=
  hγ.2 r hr

/-- Linear comparison function $\gamma(r) = \gamma_0 r$. -/
def linearClassK (γ₀ : ℝ) (r : ℝ) : ℝ := γ₀ * r

@[simp]
lemma linearClassK_apply (γ₀ r : ℝ) : linearClassK γ₀ r = γ₀ * r := rfl

theorem isClassKInfty_linearClassK {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    IsClassKInfty (linearClassK γ₀) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (continuous_const.mul continuous_id').continuousOn
  · intro a _ b _ hab
    exact mul_lt_mul_of_pos_left hab hγ₀
  · simp [linearClassK]
  · exact Tendsto.const_mul_atTop hγ₀ tendsto_id

theorem isClassKInftyLeId_linearClassK {γ₀ : ℝ} (hpos : 0 < γ₀) (hle : γ₀ ≤ 1) :
    IsClassKInftyLeId (linearClassK γ₀) := by
  refine ⟨isClassKInfty_linearClassK hpos, fun r hr ↦ ?_⟩
  simpa [linearClassK] using mul_le_mul_of_nonneg_right hle hr

/-! ### Sets, Lipschitz Bounds, and Closed-Loop Trajectories -/

/-- The zero-superlevel set $\mathcal{C} = \{x \in \mathbb{R}^n \mid h(x) \ge 0\}$. -/
def zeroSuperlevelSet {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | 0 ≤ h x}

@[simp]
lemma mem_zeroSuperlevelSet {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ zeroSuperlevelSet h ↔ 0 ≤ h x :=
  Iff.rfl

/-- Safe set $\mathcal{S} = \{x \in \mathbb{R}^n \mid \forall i, s_i(x) \ge 0\}$. -/
def safeSet {n n_s : ℕ} (s : Fin n_s → EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n_s, 0 ≤ s i x}

@[simp]
lemma mem_safeSet {n n_s : ℕ} {s : Fin n_s → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ safeSet s ↔ ∀ i : Fin n_s, 0 ≤ s i x :=
  Iff.rfl

/-- Closed metric $r$-fattening $\{y \in \mathbb{R}^n \mid \exists z \in C, \|y - z\| \le r\}$ of a
set $C \subseteq \mathbb{R}^n$. -/
def fattening {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∃ z ∈ C, ‖y - z‖ ≤ r}

@[simp]
lemma mem_fattening {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {r : ℝ}
    {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ fattening C r ↔ ∃ z ∈ C, ‖y - z‖ ≤ r :=
  Iff.rfl

lemma subset_fattening {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {r : ℝ} (hr : 0 ≤ r) :
    C ⊆ fattening C r := by
  intro x hx
  exact ⟨x, hx, by simpa using hr⟩

/-- Coordinate box $\{u \in \mathbb{R}^m \mid \forall i, u_{\min, i} \le u_i \le u_{\max, i}\}$. -/
def boxSet {m : ℕ} (u_min u_max : EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {u | ∀ i : Fin m, u_min i ≤ u i ∧ u i ≤ u_max i}

@[simp]
lemma mem_boxSet {m : ℕ} {u_min u_max u : EuclideanSpace ℝ (Fin m)} :
    u ∈ boxSet u_min u_max ↔ ∀ i : Fin m, u_min i ≤ u i ∧ u i ≤ u_max i :=
  Iff.rfl

/-- Boundedness of the disturbance set $\mathbb{W}$ by $w_{\max} \ge 0$. -/
def IsBoundedDisturbanceSet {n : ℕ} (W : Set (EuclideanSpace ℝ (Fin n))) (w_max : ℝ) : Prop :=
  0 ≤ w_max ∧ ∀ w ∈ W, ‖w‖ ≤ w_max

lemma isBoundedDisturbanceSet_def {n : ℕ} (W : Set (EuclideanSpace ℝ (Fin n))) (w_max : ℝ) :
    IsBoundedDisturbanceSet W w_max ↔ 0 ≤ w_max ∧ ∀ w ∈ W, ‖w‖ ≤ w_max :=
  Iff.rfl

/-- Lipschitz continuity of $h$ on $C$ with constant $L_h \ge 0$, stated in real norm form. -/
def IsLipschitzOnReal {n : ℕ} (L_h : ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  0 ≤ L_h ∧ ∀ x ∈ C, ∀ y ∈ C, |h x - h y| ≤ L_h * ‖x - y‖

theorem isLipschitzOnReal_iff_lipschitzOnWith {n : ℕ} (L_h : ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (C : Set (EuclideanSpace ℝ (Fin n))) :
    IsLipschitzOnReal L_h h C ↔
      ∃ hL : 0 ≤ L_h, LipschitzOnWith ⟨L_h, hL⟩ h C := by
  constructor
  · rintro ⟨hL, hlip⟩
    refine ⟨hL, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_⟩
    rw [Real.dist_eq, dist_eq_norm]
    exact hlip x hx y hy
  · rintro ⟨hL, hlip⟩
    refine ⟨hL, fun x hx y hy ↦ ?_⟩
    have h1 := lipschitzOnWith_iff_dist_le_mul.mp hlip x hx y hy
    rwa [Real.dist_eq, dist_eq_norm] at h1

/-- Closed-loop trajectory $x_{t+1} = f(x_t, \mu(x_t)) + w_t$ starting from $x_0$ under
feedback policy $\mu$ and disturbance sequence $w : \mathbb{N} \to \mathbb{R}^n$. -/
def closedLoopTraj {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (w : ℕ → EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | t + 1 => f (closedLoopTraj f μ x₀ w t, μ (closedLoopTraj f μ x₀ w t)) + w t

@[simp]
lemma closedLoopTraj_zero {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (w : ℕ → EuclideanSpace ℝ (Fin n)) :
    closedLoopTraj f μ x₀ w 0 = x₀ := rfl

@[simp]
lemma closedLoopTraj_succ {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (w : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    closedLoopTraj f μ x₀ w (t + 1) =
      f (closedLoopTraj f μ x₀ w t, μ (closedLoopTraj f μ x₀ w t)) + w t := rfl

/-! ### Robust Invariance, Robust Safety, and R-DTCBFs -/

/-- A set $\mathcal{C} \subseteq \mathbb{R}^n$ is robust controlled invariant for $(f, \mathbb{U},
\mathbb{W})$ if for every $x \in \mathcal{C}$ there exists $u \in \mathbb{U}$ such that
$f(x, u) + w \in \mathcal{C}$ for all $w \in \mathbb{W}$. -/
def IsRobustControlledInvariant {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (W : Set (EuclideanSpace ℝ (Fin n)))
    (C : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ C, ∃ u ∈ U, ∀ w ∈ W, f (x, u) + w ∈ C

/-- The discrete-time system $(f, \mathbb{U}, \mathbb{W})$ is $(\mathcal{S}, X_0)$-safe if there
exists an admissible feedback policy $\mu : \mathcal{S} \to \mathbb{U}$ keeping all closed-loop
trajectories initialized in $X_0$ inside $\mathcal{S}$ for all $t \in \mathbb{N}$ and all
disturbance sequences $w_t \in \mathbb{W}$. -/
def IsRobustlySafe {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (W : Set (EuclideanSpace ℝ (Fin n)))
    (S X₀ : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ μ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
    (∀ x ∈ S, μ x ∈ U) ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (w : ℕ → EuclideanSpace ℝ (Fin n)),
        x₀ ∈ X₀ → (∀ t : ℕ, w t ∈ W) → ∀ t : ℕ, closedLoopTraj f μ x₀ w t ∈ S

/-- Equivalence between totalized policy $\mu : \mathbb{R}^n \to \mathbb{R}^m$ and subtype policy
$\mu : \mathcal{S} \to \mathbb{U}$ in `IsRobustlySafe` when $\mathbb{U}$ is nonempty. -/
theorem isRobustlySafe_iff_subtypePolicy {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (W : Set (EuclideanSpace ℝ (Fin n)))
    (S X₀ : Set (EuclideanSpace ℝ (Fin n)))
    [DecidablePred (· ∈ S)]
    (hU : U.Nonempty) :
    IsRobustlySafe f U W S X₀ ↔
      ∃ μ : S → U, ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (w : ℕ → EuclideanSpace ℝ (Fin n)),
        x₀ ∈ X₀ → (∀ t : ℕ, w t ∈ W) →
          ∀ t : ℕ,
            closedLoopTraj f (fun x ↦ if hx : x ∈ S then (μ ⟨x, hx⟩).1 else hU.some)
              x₀ w t ∈ S := by
  constructor
  · rintro ⟨μ, hμU, hsafe⟩
    refine ⟨fun x ↦ ⟨μ x.1, hμU x.1 x.2⟩, fun x₀ w hx₀ hw t ↦ ?_⟩
    have htraj : ∀ k : ℕ,
        closedLoopTraj f (fun x ↦ if hx : x ∈ S then μ x else hU.some) x₀ w k =
          closedLoopTraj f μ x₀ w k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [closedLoopTraj_succ, ih]
        have hkS : closedLoopTraj f μ x₀ w k ∈ S := hsafe x₀ w hx₀ hw k
        simp [hkS]
    rw [htraj t]
    exact hsafe x₀ w hx₀ hw t
  · rintro ⟨μ, hsafe⟩
    let μ' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
      fun x ↦ if hx : x ∈ S then (μ ⟨x, hx⟩).1 else hU.some
    refine ⟨μ', fun x hx ↦ ?_, hsafe⟩
    simp only [μ', dite_eq_left hx]
    exact (μ ⟨x, hx⟩).2

/-- A pair $(h, \gamma)$ makes $h$ a robust discrete-time control barrier function (R-DTCBF)
for $(f, \mathbb{U}, \mathbb{W})$ if $\gamma \in \mathcal{K}_\infty^{\le \mathrm{id}}$ and for every
$x \in \mathcal{C} = \{x \mid h(x) \ge 0\}$ there exists $u \in \mathbb{U}$ such that
$h(f(x,u) + w) - h(x) + \gamma(h(x)) \ge 0$ for all $w \in \mathbb{W}$. -/
def IsRDTCBFFor {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (W : Set (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : ℝ → ℝ) : Prop :=
  IsClassKInftyLeId γ ∧
    ∀ x ∈ zeroSuperlevelSet h, ∃ u ∈ U, ∀ w ∈ W, 0 ≤ h (f (x, u) + w) - h x + γ (h x)

lemma isRDTCBFFor_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (W : Set (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : ℝ → ℝ) :
    IsRDTCBFFor f U W h γ ↔
      IsClassKInftyLeId γ ∧
        ∀ x ∈ zeroSuperlevelSet h, ∃ u ∈ U, ∀ w ∈ W, 0 ≤ h (f (x, u) + w) - h x + γ (h x) :=
  Iff.rfl

/-- $h$ is an R-DTCBF if there exists $\gamma \in \mathcal{K}_\infty^{\le \mathrm{id}}$ witnessing
`IsRDTCBFFor f U W h γ`. -/
def IsRDTCBF {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (W : Set (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ γ : ℝ → ℝ, IsRDTCBFFor f U W h γ

lemma isRDTCBF_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (W : Set (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsRDTCBF f U W h ↔ ∃ γ : ℝ → ℝ, IsRDTCBFFor f U W h γ :=
  Iff.rfl

/-- A policy $\pi : \mathbb{R}^n \to \mathbb{R}^m$ is a friend of an R-DTCBF pair $(h, \gamma)$ if
for all $x \in \mathcal{C}$, $\pi(x) \in \mathbb{U}$ and
$h(f(x, \pi(x)) + w) - h(x) + \gamma(h(x)) \ge 0$ for all $w \in \mathbb{W}$. -/
def IsFriend {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (W : Set (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : ℝ → ℝ)
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ x ∈ zeroSuperlevelSet h, π x ∈ U ∧ ∀ w ∈ W, 0 ≤ h (f (x, π x) + w) - h x + γ (h x)

lemma isFriend_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (W : Set (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : ℝ → ℝ)
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    IsFriend f U W h γ π ↔
      ∀ x ∈ zeroSuperlevelSet h, π x ∈ U ∧ ∀ w ∈ W, 0 ≤ h (f (x, π x) + w) - h x + γ (h x) :=
  Iff.rfl

/-- The nominal R-DTCBF operator $\mathcal{H}(x, u) = h(f(x, u)) - h(x) + \gamma(h(x))$. -/
def rdtcbfOperator {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  h (f (x, u)) - h x + γ (h x)

lemma rdtcbfOperator_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    rdtcbfOperator f h γ x u = h (f (x, u)) - h x + γ (h x) :=
  rfl

/-! ### Online Controller Synthesis, Synthesis Problem, and Standing Assumptions -/

/-- Online safe controller synthesis condition: $u \in \mathbb{U}$ satisfies
$\mathcal{H}(x, u) \ge L_h w_{\max}$ and minimizes $\|u - \pi_{\mathrm{nom}}(x)\|^2$ over all
admissible inputs satisfying the R-DTCBF margin constraint. -/
def IsSafeOnlineControl {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : ℝ → ℝ)
    (L_h w_max : ℝ)
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (π_nom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) : Prop :=
  u ∈ U ∧ L_h * w_max ≤ rdtcbfOperator f h γ x u ∧
    ∀ v ∈ U, L_h * w_max ≤ rdtcbfOperator f h γ x v →
      ‖u - π_nom x‖ ^ 2 ≤ ‖v - π_nom x‖ ^ 2

lemma isSafeOnlineControl_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : ℝ → ℝ)
    (L_h w_max : ℝ)
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (π_nom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) :
    IsSafeOnlineControl f h γ L_h w_max U π_nom x u ↔
      u ∈ U ∧ L_h * w_max ≤ rdtcbfOperator f h γ x u ∧
        ∀ v ∈ U, L_h * w_max ≤ rdtcbfOperator f h γ x v →
          ‖u - π_nom x‖ ^ 2 ≤ ‖v - π_nom x‖ ^ 2 :=
  Iff.rfl

/-- Valid solution $(h, \gamma)$ with Lipschitz constant $L_h \ge 0$ to the R-DTCBF synthesis
problem: $(h, \gamma)$ satisfies the Lipschitz-margin R-DTCBF condition on the $w_{\max}$-fattening
of $\mathcal{C}$ and $\mathcal{C} \subseteq \mathcal{S}$. -/
def IsValidSynthesisSolution {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (w_max : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : ℝ → ℝ)
    (L_h : ℝ) : Prop :=
  IsClassKInftyLeId γ ∧
    IsLipschitzOnReal L_h h (fattening (zeroSuperlevelSet h) w_max) ∧
    (∀ x ∈ zeroSuperlevelSet h, ∃ u ∈ U, L_h * w_max ≤ rdtcbfOperator f h γ x u) ∧
    zeroSuperlevelSet h ⊆ S

lemma isValidSynthesisSolution_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (w_max : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : ℝ → ℝ)
    (L_h : ℝ) :
    IsValidSynthesisSolution f U w_max S h γ L_h ↔
      IsClassKInftyLeId γ ∧
        IsLipschitzOnReal L_h h (fattening (zeroSuperlevelSet h) w_max) ∧
        (∀ x ∈ zeroSuperlevelSet h, ∃ u ∈ U, L_h * w_max ≤ rdtcbfOperator f h γ x u) ∧
        zeroSuperlevelSet h ⊆ S :=
  Iff.rfl

/-- Standing Assumption 1: the safe set $\mathcal{S}$ is bounded. -/
def SafeSetBounded {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  Bornology.IsBounded S

lemma safeSetBounded_def {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) :
    SafeSetBounded S ↔ Bornology.IsBounded S :=
  Iff.rfl

/-- Standing Assumption 2: the unperturbed dynamics $f$ and safe-set defining maps $s_i$ are
continuous. -/
def DynamicsAndSafeContinuous {n m n_s : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (s : Fin n_s → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  Continuous f ∧ ∀ i : Fin n_s, Continuous (s i)

lemma dynamicsAndSafeContinuous_def {n m n_s : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (s : Fin n_s → EuclideanSpace ℝ (Fin n) → ℝ) :
    DynamicsAndSafeContinuous f s ↔ Continuous f ∧ ∀ i : Fin n_s, Continuous (s i) :=
  Iff.rfl

/-- Standing Assumption 3: the admissible control set $\mathbb{U}$ is a nonempty coordinate box
$[u_{\min}, u_{\max}]$. -/
def ControlAdmissibleBox {m : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (u_min u_max : EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ i : Fin m, u_min i ≤ u_max i) ∧ U = boxSet u_min u_max

lemma controlAdmissibleBox_def {m : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (u_min u_max : EuclideanSpace ℝ (Fin m)) :
    ControlAdmissibleBox U u_min u_max ↔
      (∀ i : Fin m, u_min i ≤ u_max i) ∧ U = boxSet u_min u_max :=
  Iff.rfl

theorem boxSet_nonempty {m : ℕ} {u_min u_max : EuclideanSpace ℝ (Fin m)}
    (hle : ∀ i : Fin m, u_min i ≤ u_max i) :
    (boxSet u_min u_max).Nonempty :=
  ⟨u_min, fun i ↦ ⟨le_rfl, hle i⟩⟩

theorem isCompact_boxSet {m : ℕ} (u_min u_max : EuclideanSpace ℝ (Fin m)) :
    IsCompact (boxSet u_min u_max) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)
  have heq : boxSet u_min u_max =
      e ⁻¹' (Set.pi univ fun i ↦ Icc (u_min i) (u_max i)) := by
    ext u
    simp [boxSet, e, Pi.le_def, forall_and]
  rw [heq]
  exact e.toHomeomorph.isCompact_preimage.mpr (isCompact_univ_pi fun i ↦ isCompact_Icc)

end Papers.arxiv_2506_13011
