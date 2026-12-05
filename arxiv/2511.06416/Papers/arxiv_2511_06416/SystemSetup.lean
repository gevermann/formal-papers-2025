module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dian Jin, Jeremy Coulson, "Online Subspace
   Learning on Flag Manifolds for System Identification", arXiv:2511.06416,
   https://arxiv.org/abs/2511.06416. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2511_06416.SubspaceGeometry

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Section 3: Problem Setup, Motivation, and LTV Restricted Behavior

Formalizes Section 3 of Jin and Coulson, *Online Subspace Learning on Flag Manifolds for System
Identification* (`arXiv:2511.06416`), under standard Lean axioms inside
`namespace Papers.«arxiv-2511.06416»`.

## Source correspondence

- `\label{sec:problem-setup}` (`v2/paper_v2.tex`, lines 60–70):
  `SubspaceTrackingProblem`, `measurement`, `dim_le_maxDim`, `dim_eq_of_d_eq_one`,
  `IsToleranceTracking`, `IsFlagToleranceTracking`, and
  `exists_subspaceTrackingProblem_lt_maxDim`.
- `\label{sec:motivation}` and `\eqref{eq:LTV}` (`v2/paper_v2.tex`, lines 73–114):
  `LTVSystem`, `ltvStateFrom`, `ltvState`, `ltvOutput`, `IsLTVTrajectory`, `ltvStateTransition`,
  `ltvObsMatrix`, `ltvMarkovMatrix`, `ltvBehaviorMatrix`, `trajWindowLen`,
  `ltv_trajWindowLen_eq_behaviorMatrix_mulVec`, `ltv_traj_eq_behaviorMatrix_mulVec`,
  `ltv_traj_eq_behaviorMatrix_mulVec_of_end`, `ltvRestrictedBehavior`,
  `trajWindow_mem_ltvRestrictedBehavior`, `rank_ltvBehaviorMatrix`,
  `finrank_ltvRestrictedBehavior`, `le_finrank_ltvRestrictedBehavior`,
  `finrank_ltvRestrictedBehavior_le`, `timeVaryingRankSystem`, and `timeVaryingTrackingProblem`.
-/

public section

namespace Papers.arxiv_2511_06416

noncomputable section

open Module Set
open scoped InnerProductSpace Matrix RealInnerProductSpace

/-! ### 1. Online Subspace Learning and Tracking Problem -/

section ProblemSetup

/-- Data of an online time-varying subspace tracking problem with true subspaces
$\bm{U}^t \in \bigcup_{j=1}^d \mathrm{Gr}(p, q_j)$ and noisy measurements
$w_t = v_t + \eta_t$ where $v_t \in \bm{U}^t$. -/
structure SubspaceTrackingProblem (p d : ℕ) where
  /-- Dimension profile `0 < q₀ < ⋯ < q_{d-1} < p`. -/
  q : Fin d → ℕ
  /-- Validity of the flag signature `(p, q)`. -/
  validSig : IsValidFlagSignature p q
  /-- True time-varying subspace `U^t ⊆ ℝ^p`. -/
  trueSubspace : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin p))
  /-- At every time `t`, `dim U^t` belongs to `{q₀, ..., q_{d-1}}`. -/
  dimInProfile : ∀ t : ℕ, ∃ j : Fin d, Module.finrank ℝ (trueSubspace t) = q j
  /-- Clean signal vector `v_t` at time `t`. -/
  signal : ℕ → EuclideanSpace ℝ (Fin p)
  /-- Measurement noise vector `η_t` at time `t`. -/
  noise : ℕ → EuclideanSpace ℝ (Fin p)
  /-- Clean signal lies in the true subspace `U^t` at each time `t`. -/
  signal_mem : ∀ t : ℕ, signal t ∈ trueSubspace t

theorem SubspaceTrackingProblem.pos_dim_count {p d : ℕ}
    (P : SubspaceTrackingProblem p d) : 0 < d := by
  obtain ⟨j, _⟩ := P.dimInProfile 0
  exact Fin.pos j

theorem SubspaceTrackingProblem.dim_pos {p d : ℕ}
    (P : SubspaceTrackingProblem p d) (t : ℕ) :
    0 < Module.finrank ℝ (P.trueSubspace t) := by
  obtain ⟨j, hj⟩ := P.dimInProfile t
  rw [hj]
  exact ((isValidFlagSignature_iff p P.q).mp P.validSig).2.2 j |>.1

theorem SubspaceTrackingProblem.dim_lt_ambient {p d : ℕ}
    (P : SubspaceTrackingProblem p d) (t : ℕ) :
    Module.finrank ℝ (P.trueSubspace t) < p := by
  obtain ⟨j, hj⟩ := P.dimInProfile t
  rw [hj]
  exact ((isValidFlagSignature_iff p P.q).mp P.validSig).2.2 j |>.2

/-- At every time step `t`, `P.trueSubspace t` represents a point of `Gr(p, q_j)` for some
`j : Fin d`. -/
theorem SubspaceTrackingProblem.exists_grassmannian {p d : ℕ}
    (P : SubspaceTrackingProblem p d) (t : ℕ) :
    ∃ j : Fin d, ∃ G : Manifold.RealGrassmannian p (P.q j), G.submodule = P.trueSubspace t := by
  obtain ⟨j, hj⟩ := P.dimInProfile t
  let W := P.trueSubspace t
  let V : TauCeti.finiteGrassmannian ℝ (P.q j) p :=
    ⟨W.map (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).toLinearMap, by
      rw [LinearEquiv.finrank_map_eq, hj]⟩
  refine ⟨j, ⟨V⟩, ?_⟩
  rw [Manifold.RealGrassmannian.submodule_def]
  ext x
  rw [TauCeti.finiteGrassmannian.mem_toEuclidean]
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ ((WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).injective hxy) ▸ hy,
    fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- Noisy measurement stream `w_t = v_t + η_t`. -/
def measurement {p d : ℕ} (P : SubspaceTrackingProblem p d) (t : ℕ) :
    EuclideanSpace ℝ (Fin p) :=
  P.signal t + P.noise t

theorem measurement_def {p d : ℕ} (P : SubspaceTrackingProblem p d) :
    measurement P = fun t ↦ P.signal t + P.noise t := by rfl

@[simp]
theorem measurement_apply {p d : ℕ} (P : SubspaceTrackingProblem p d) (t : ℕ) :
    measurement P t = P.signal t + P.noise t := by rfl

/-- The largest profile entry `q_{d-1}` bounds `dim U^t` at every time step. -/
theorem dim_le_maxDim {p d : ℕ} (P : SubspaceTrackingProblem p d) (hd : 0 < d) (t : ℕ) :
    Module.finrank ℝ (P.trueSubspace t) ≤ P.q ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := by
  obtain ⟨j, hj⟩ := P.dimInProfile t
  rw [hj]
  exact P.validSig.monotone (Nat.le_sub_one_of_lt j.isLt)

/-- When `d = 1`, the true subspace dimension is constant and equal to `q 0`. -/
theorem dim_eq_of_d_eq_one {p : ℕ} (P : SubspaceTrackingProblem p 1) (t : ℕ) :
    Module.finrank ℝ (P.trueSubspace t) = P.q 0 := by
  obtain ⟨j, hj⟩ := P.dimInProfile t
  simpa [Subsingleton.elim j 0] using hj

/-- Tolerance tracking criterion: `0 < epsTol` and `d(est t, U^t) ≤ epsTol` for all `t`. -/
def IsToleranceTracking {p d : ℕ} (P : SubspaceTrackingProblem p d)
    (est : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin p))) (epsTol : ℝ) : Prop :=
  0 < epsTol ∧ ∀ t : ℕ, subspaceChordalDist (est t) (P.trueSubspace t) ≤ epsTol

@[simp]
theorem isToleranceTracking_iff {p d : ℕ} (P : SubspaceTrackingProblem p d)
    (est : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin p))) (epsTol : ℝ) :
    IsToleranceTracking P est epsTol ↔
      0 < epsTol ∧ ∀ t : ℕ, subspaceChordalDist (est t) (P.trueSubspace t) ≤ epsTol := by rfl

theorem IsToleranceTracking.pos {p d : ℕ} {P : SubspaceTrackingProblem p d}
    {est : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin p))} {epsTol : ℝ}
    (h : IsToleranceTracking P est epsTol) : 0 < epsTol := h.1

theorem IsToleranceTracking.dist_le {p d : ℕ} {P : SubspaceTrackingProblem p d}
    {est : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin p))} {epsTol : ℝ}
    (h : IsToleranceTracking P est epsTol) (t : ℕ) :
    subspaceChordalDist (est t) (P.trueSubspace t) ≤ epsTol := h.2 t

theorem isToleranceTracking_self {p d : ℕ} (P : SubspaceTrackingProblem p d)
    {epsTol : ℝ} (heps : 0 < epsTol) :
    IsToleranceTracking P P.trueSubspace epsTol :=
  ⟨heps, fun t ↦ by simp [heps.le]⟩

/-- Tolerance tracking using a rank-selection index `k : ℕ → Fin d` along a sequence of
flags `F : ℕ → RealFlagManifold p P.q`. -/
def IsFlagToleranceTracking {p d : ℕ} (P : SubspaceTrackingProblem p d)
    (F : ℕ → Manifold.RealFlagManifold p P.q) (k : ℕ → Fin d) (epsTol : ℝ) : Prop :=
  IsToleranceTracking P (fun t ↦ (F t).subspace (k t)) epsTol

@[simp]
theorem isFlagToleranceTracking_iff {p d : ℕ} (P : SubspaceTrackingProblem p d)
    (F : ℕ → Manifold.RealFlagManifold p P.q) (k : ℕ → Fin d) (epsTol : ℝ) :
    IsFlagToleranceTracking P F k epsTol ↔
      0 < epsTol ∧
        ∀ t : ℕ, subspaceChordalDist ((F t).subspace (k t)) (P.trueSubspace t) ≤ epsTol := by
  rfl

theorem IsFlagToleranceTracking.isToleranceTracking {p d : ℕ} {P : SubspaceTrackingProblem p d}
    {F : ℕ → Manifold.RealFlagManifold p P.q} {k : ℕ → Fin d} {epsTol : ℝ}
    (h : IsFlagToleranceTracking P F k epsTol) :
    IsToleranceTracking P (fun t ↦ (F t).subspace (k t)) epsTol := h

/-- Whenever `(F t).subspace (k t)` and `P.trueSubspace t` are nested (in either order) at every
time step, the unequal-dimension chordal distance vanishes and tolerance tracking holds for every
positive tolerance. -/
theorem isFlagToleranceTracking_of_comparable {p d : ℕ} (P : SubspaceTrackingProblem p d)
    (F : ℕ → Manifold.RealFlagManifold p P.q) (k : ℕ → Fin d)
    {epsTol : ℝ} (heps : 0 < epsTol)
    (hcomp : ∀ t : ℕ, (F t).subspace (k t) ≤ P.trueSubspace t ∨
      P.trueSubspace t ≤ (F t).subspace (k t)) :
    IsFlagToleranceTracking P F k epsTol := by
  refine ⟨heps, fun t ↦ ?_⟩
  rw [(subspaceChordalDist_eq_zero_iff _ _).mpr (hcomp t)]
  exact heps.le

/-- The upper bound `q_{d-1}` on subspace dimensions need not be attained at any time step. -/
theorem exists_subspaceTrackingProblem_lt_maxDim :
    ∃ P : SubspaceTrackingProblem 3 2,
      (∀ t : ℕ, Module.finrank ℝ (P.trueSubspace t) < P.q ⟨1, by decide⟩) ∧
        P.q ⟨1, by decide⟩ = 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he₀ : e₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp (0 : Fin 3)) h
    simp [e₀, EuclideanSpace.single] at h0
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ {e₀}
  have hW : Module.finrank ℝ W = 1 := finrank_span_singleton he₀
  have hsig : IsValidFlagSignature 3 ![1, 2] := by
    rw [isValidFlagSignature_iff]
    refine ⟨by norm_num, fun i j hij ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all
    · fin_cases j <;> simp
  let P : SubspaceTrackingProblem 3 2 :=
    { q := ![1, 2]
      validSig := hsig
      trueSubspace := fun _ ↦ W
      dimInProfile := fun _ ↦ ⟨0, by simpa using hW⟩
      signal := fun _ ↦ 0
      noise := fun _ ↦ 0
      signal_mem := fun _ ↦ Submodule.zero_mem W }
  exact ⟨P, fun _ ↦ by simpa [P] using hW.trans_lt (by norm_num : 1 < 2), rfl⟩

end ProblemSetup

/-! ### 2. LTV Dynamical System and Stacked Trajectory Factorization -/

section LTVModel

/-- Discrete-time linear time-varying (LTV) dynamical system
`x(t + 1) = A_t x(t) + B_t u(t)`, `y(t) = C_t x(t) + D_t u(t)`. -/
structure LTVSystem (n m r : ℕ) where
  /-- State transition matrices `A_t ∈ ℝ^{n × n}`. -/
  A : ℕ → Matrix (Fin n) (Fin n) ℝ
  /-- Input matrices `B_t ∈ ℝ^{n × m}`. -/
  B : ℕ → Matrix (Fin n) (Fin m) ℝ
  /-- Output matrices `C_t ∈ ℝ^{r × n}`. -/
  C : ℕ → Matrix (Fin r) (Fin n) ℝ
  /-- Feedthrough matrices `D_t ∈ ℝ^{r × m}`. -/
  D : ℕ → Matrix (Fin r) (Fin m) ℝ

/-- LTV state evolution starting at time `t₀` from `x₀`, evaluated at `t₀ + k`. -/
def ltvStateFrom {n m r : ℕ} (sys : LTVSystem n m r) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (t₀ : ℕ) : ℕ → Fin n → ℝ :=
  Nat.rec x₀ fun k acc ↦ sys.A (t₀ + k) *ᵥ acc + sys.B (t₀ + k) *ᵥ u (t₀ + k)

theorem ltvStateFrom_def {n m r : ℕ} (sys : LTVSystem n m r) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (t₀ : ℕ) :
    ltvStateFrom sys x₀ u t₀ =
      Nat.rec x₀ fun k acc ↦ sys.A (t₀ + k) *ᵥ acc + sys.B (t₀ + k) *ᵥ u (t₀ + k) := by
  rfl

@[simp]
theorem ltvStateFrom_zero {n m r : ℕ} (sys : LTVSystem n m r) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (t₀ : ℕ) :
    ltvStateFrom sys x₀ u t₀ 0 = x₀ := by rfl

@[simp]
theorem ltvStateFrom_succ {n m r : ℕ} (sys : LTVSystem n m r) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (t₀ k : ℕ) :
    ltvStateFrom sys x₀ u t₀ (k + 1) =
      sys.A (t₀ + k) *ᵥ ltvStateFrom sys x₀ u t₀ k + sys.B (t₀ + k) *ᵥ u (t₀ + k) := by
  rfl

/-- LTV state trajectory starting at `t = 0` from initial state `x₀`. -/
def ltvState {n m r : ℕ} (sys : LTVSystem n m r) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) : ℕ → Fin n → ℝ :=
  ltvStateFrom sys x₀ u 0

theorem ltvState_def {n m r : ℕ} (sys : LTVSystem n m r) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) :
    ltvState sys x₀ u = ltvStateFrom sys x₀ u 0 := by rfl

@[simp]
theorem ltvState_zero {n m r : ℕ} (sys : LTVSystem n m r) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) :
    ltvState sys x₀ u 0 = x₀ := by rfl

theorem ltvState_succ {n m r : ℕ} (sys : LTVSystem n m r) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (t : ℕ) :
    ltvState sys x₀ u (t + 1) =
      sys.A t *ᵥ ltvState sys x₀ u t + sys.B t *ᵥ u t := by
  rw [ltvState_def, ltvStateFrom_succ, Nat.zero_add]

theorem ltvState_add {n m r : ℕ} (sys : LTVSystem n m r) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (t₀ k : ℕ) :
    ltvState sys x₀ u (t₀ + k) = ltvStateFrom sys (ltvState sys x₀ u t₀) u t₀ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, ltvState_succ, ltvStateFrom_succ, ih]

/-- LTV output map `y(t) = C_t x(t) + D_t u(t)`. -/
def ltvOutput {n m r : ℕ} (sys : LTVSystem n m r) (x : ℕ → Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (t : ℕ) : Fin r → ℝ :=
  sys.C t *ᵥ x t + sys.D t *ᵥ u t

theorem ltvOutput_def {n m r : ℕ} (sys : LTVSystem n m r) (x : ℕ → Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) :
    ltvOutput sys x u = fun t ↦ sys.C t *ᵥ x t + sys.D t *ᵥ u t := by rfl

@[simp]
theorem ltvOutput_apply {n m r : ℕ} (sys : LTVSystem n m r) (x : ℕ → Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (t : ℕ) :
    ltvOutput sys x u t = sys.C t *ᵥ x t + sys.D t *ᵥ u t := by rfl

/-- Predicate expressing that `(x, u, y)` satisfies the LTV state-space equations for all
`t : ℕ`. -/
def IsLTVTrajectory {n m r : ℕ} (sys : LTVSystem n m r) (x : ℕ → Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (y : ℕ → Fin r → ℝ) : Prop :=
  (∀ t : ℕ, x (t + 1) = sys.A t *ᵥ x t + sys.B t *ᵥ u t) ∧
    ∀ t : ℕ, y t = sys.C t *ᵥ x t + sys.D t *ᵥ u t

@[simp]
theorem isLTVTrajectory_iff {n m r : ℕ} (sys : LTVSystem n m r) (x : ℕ → Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (y : ℕ → Fin r → ℝ) :
    IsLTVTrajectory sys x u y ↔
      (∀ t : ℕ, x (t + 1) = sys.A t *ᵥ x t + sys.B t *ᵥ u t) ∧
        ∀ t : ℕ, y t = sys.C t *ᵥ x t + sys.D t *ᵥ u t := by rfl

theorem isLTVTrajectory_ltvState {n m r : ℕ} (sys : LTVSystem n m r) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) :
    IsLTVTrajectory sys (ltvState sys x₀ u) u (ltvOutput sys (ltvState sys x₀ u) u) :=
  ⟨fun t ↦ ltvState_succ sys x₀ u t, fun t ↦ ltvOutput_apply sys _ u t⟩

/-- State transition matrix $\Phi(b, a) = A_{b-1} \cdots A_a$ (`1` when `b ≤ a`). -/
def ltvStateTransition {n m r : ℕ} (sys : LTVSystem n m r) (a : ℕ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ :=
  Nat.rec 1 fun b acc ↦ if a ≤ b then sys.A b * acc else 1

theorem ltvStateTransition_def {n m r : ℕ} (sys : LTVSystem n m r) (a : ℕ) :
    ltvStateTransition sys a =
      Nat.rec 1 fun b acc ↦ if a ≤ b then sys.A b * acc else 1 := by rfl

theorem ltvStateTransition_zero {n m r : ℕ} (sys : LTVSystem n m r) (a : ℕ) :
    ltvStateTransition sys a 0 = 1 := by rfl

theorem ltvStateTransition_succ {n m r : ℕ} (sys : LTVSystem n m r) (a b : ℕ) :
    ltvStateTransition sys a (b + 1) =
      if a ≤ b then sys.A b * ltvStateTransition sys a b else 1 := by rfl

@[simp]
theorem ltvStateTransition_of_le {n m r : ℕ} (sys : LTVSystem n m r) {a b : ℕ}
    (h : b ≤ a) : ltvStateTransition sys a b = 1 := by
  cases b with
  | zero => rfl
  | succ b =>
    rw [ltvStateTransition_succ]
    have hnot : ¬ a ≤ b := by omega
    simp [hnot]

theorem ltvStateTransition_self {n m r : ℕ} (sys : LTVSystem n m r) (a : ℕ) :
    ltvStateTransition sys a a = 1 :=
  ltvStateTransition_of_le sys le_rfl

theorem ltvStateTransition_succ_of_le {n m r : ℕ} (sys : LTVSystem n m r) {a b : ℕ}
    (h : a ≤ b) :
    ltvStateTransition sys a (b + 1) = sys.A b * ltvStateTransition sys a b := by
  rw [ltvStateTransition_succ]
  simp [h]

/-- Multiplicative cocycle property $\Phi(c, b) \Phi(b, a) = \Phi(c, a)$ for `a ≤ b ≤ c`. -/
theorem ltvStateTransition_mul_ltvStateTransition {n m r : ℕ} (sys : LTVSystem n m r)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    ltvStateTransition sys b c * ltvStateTransition sys a b = ltvStateTransition sys a c := by
  induction c with
  | zero =>
    have hb0 : b = 0 := Nat.le_zero.mp hbc
    have ha0 : a = 0 := Nat.le_zero.mp (hab.trans hbc)
    subst hb0 ha0
    simp
  | succ c ih =>
    rcases Nat.eq_or_lt_of_le hbc with rfl | hlt
    · simp
    · have hbc' : b ≤ c := Nat.le_of_lt_succ hlt
      have hac' : a ≤ c := hab.trans hbc'
      rw [ltvStateTransition_succ_of_le sys hbc', ltvStateTransition_succ_of_le sys hac',
        Matrix.mul_assoc, ih hbc']

theorem ltvStateTransition_succ_right {n m r : ℕ} (sys : LTVSystem n m r) {a b : ℕ}
    (hab : a ≤ b) :
    ltvStateTransition sys a (b + 1) =
      ltvStateTransition sys (a + 1) (b + 1) * sys.A a := by
  have h1 : ltvStateTransition sys a (a + 1) = sys.A a := by
    rw [ltvStateTransition_succ_of_le sys le_rfl, ltvStateTransition_self, Matrix.mul_one]
  calc
    ltvStateTransition sys a (b + 1)
        = ltvStateTransition sys (a + 1) (b + 1) * ltvStateTransition sys a (a + 1) :=
          (ltvStateTransition_mul_ltvStateTransition sys (Nat.le_succ a)
            (Nat.succ_le_succ hab)).symm
    _ = ltvStateTransition sys (a + 1) (b + 1) * sys.A a := by rw [h1]

/-- LTV observability matrix $\mathcal{O}_{[t_0, t_0 + L - 1]} \in \mathbb{R}^{Lr \times n}$.
-/
def ltvObsMatrix {n m r : ℕ} (sys : LTVSystem n m r) (L t₀ : ℕ) :
    Matrix (Fin (L * r)) (Fin n) ℝ :=
  Matrix.of fun row col ↦
    let ia := finProdFinEquiv.symm row
    (sys.C (t₀ + ia.1.1) * ltvStateTransition sys t₀ (t₀ + ia.1.1)) ia.2 col

theorem ltvObsMatrix_def {n m r : ℕ} (sys : LTVSystem n m r) (L t₀ : ℕ) :
    ltvObsMatrix sys L t₀ =
      Matrix.of fun row col ↦
        let ia := finProdFinEquiv.symm row
        (sys.C (t₀ + ia.1.1) * ltvStateTransition sys t₀ (t₀ + ia.1.1)) ia.2 col := by
  rfl

@[simp]
theorem ltvObsMatrix_apply {n m r : ℕ} (sys : LTVSystem n m r) (L t₀ : ℕ)
    (i : Fin L) (a : Fin r) (col : Fin n) :
    ltvObsMatrix sys L t₀ (finProdFinEquiv (i, a)) col =
      (sys.C (t₀ + i.1) * ltvStateTransition sys t₀ (t₀ + i.1)) a col := by
  rw [ltvObsMatrix_def, Matrix.of_apply, Equiv.symm_apply_apply]

theorem ltvObsMatrix_apply_of_end {n m r : ℕ} (sys : LTVSystem n m r) {L t : ℕ}
    (hL : 1 ≤ L) (ht : L - 1 ≤ t) (i : Fin L) (a : Fin r) (col : Fin n) :
    ltvObsMatrix sys L (t + 1 - L) (finProdFinEquiv (i, a)) col =
      (sys.C (t + 1 + i.1 - L) *
        ltvStateTransition sys (t + 1 - L) (t + 1 + i.1 - L)) a col := by
  have hadd : t + 1 - L + i.1 = t + 1 + i.1 - L := by omega
  rw [ltvObsMatrix_apply, hadd]

theorem ltvObsMatrix_apply_last_of_end {n m r : ℕ} (sys : LTVSystem n m r) {L t : ℕ}
    (hL : 1 ≤ L) (ht : L - 1 ≤ t) (a : Fin r) (col : Fin n) :
    ltvObsMatrix sys L (t + 1 - L)
        (finProdFinEquiv (⟨L - 1, Nat.sub_lt hL zero_lt_one⟩, a)) col =
      (sys.C t * ltvStateTransition sys (t + 1 - L) t) a col := by
  have hlast : t + 1 - L + (L - 1) = t := by omega
  rw [ltvObsMatrix_apply, hlast]

/-- Block lower-triangular LTV Toeplitz / Markov parameter matrix
$\mathcal{T}_{[t_0, t_0 + L - 1]} \in \mathbb{R}^{Lr \times Lm}$. -/
def ltvMarkovMatrix {n m r : ℕ} (sys : LTVSystem n m r) (L t₀ : ℕ) :
    Matrix (Fin (L * r)) (Fin (L * m)) ℝ :=
  Matrix.of fun row col ↦
    let ia := finProdFinEquiv.symm row
    let jb := finProdFinEquiv.symm col
    if ia.1.1 < jb.1.1 then 0
    else if ia.1.1 = jb.1.1 then sys.D (t₀ + ia.1.1) ia.2 jb.2
    else
      (sys.C (t₀ + ia.1.1) *
        ltvStateTransition sys (t₀ + jb.1.1 + 1) (t₀ + ia.1.1) *
        sys.B (t₀ + jb.1.1)) ia.2 jb.2

theorem ltvMarkovMatrix_def {n m r : ℕ} (sys : LTVSystem n m r) (L t₀ : ℕ) :
    ltvMarkovMatrix sys L t₀ =
      Matrix.of fun row col ↦
        let ia := finProdFinEquiv.symm row
        let jb := finProdFinEquiv.symm col
        if ia.1.1 < jb.1.1 then 0
        else if ia.1.1 = jb.1.1 then sys.D (t₀ + ia.1.1) ia.2 jb.2
        else
          (sys.C (t₀ + ia.1.1) *
            ltvStateTransition sys (t₀ + jb.1.1 + 1) (t₀ + ia.1.1) *
            sys.B (t₀ + jb.1.1)) ia.2 jb.2 := by
  rfl

@[simp]
theorem ltvMarkovMatrix_apply {n m r : ℕ} (sys : LTVSystem n m r) (L t₀ : ℕ)
    (i : Fin L) (a : Fin r) (j : Fin L) (b : Fin m) :
    ltvMarkovMatrix sys L t₀ (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) =
      if i.1 < j.1 then 0
      else if i.1 = j.1 then sys.D (t₀ + i.1) a b
      else
        (sys.C (t₀ + i.1) *
          ltvStateTransition sys (t₀ + j.1 + 1) (t₀ + i.1) *
          sys.B (t₀ + j.1)) a b := by
  rw [ltvMarkovMatrix_def, Matrix.of_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem ltvMarkovMatrix_apply_of_lt {n m r : ℕ} (sys : LTVSystem n m r) (L t₀ : ℕ)
    {i j : Fin L} (hij : i.1 < j.1) (a : Fin r) (b : Fin m) :
    ltvMarkovMatrix sys L t₀ (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) = 0 := by
  simp [hij]

theorem ltvMarkovMatrix_apply_of_eq {n m r : ℕ} (sys : LTVSystem n m r) (L t₀ : ℕ)
    {i j : Fin L} (hij : i.1 = j.1) (a : Fin r) (b : Fin m) :
    ltvMarkovMatrix sys L t₀ (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) =
      sys.D (t₀ + i.1) a b := by
  simp [hij]

theorem ltvMarkovMatrix_apply_of_gt {n m r : ℕ} (sys : LTVSystem n m r) (L t₀ : ℕ)
    {i j : Fin L} (hji : j.1 < i.1) (a : Fin r) (b : Fin m) :
    ltvMarkovMatrix sys L t₀ (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) =
      (sys.C (t₀ + i.1) *
        ltvStateTransition sys (t₀ + j.1 + 1) (t₀ + i.1) *
        sys.B (t₀ + j.1)) a b := by
  have h1 : ¬ i.1 < j.1 := by omega
  have h2 : i.1 ≠ j.1 := by omega
  simp [h1, h2]

/-- Stacked behavior matrix $U^{t} = \begin{bmatrix} 0 & I_{mL} \\ \mathcal{O} & \mathcal{T}
\end{bmatrix}$ over the window `[t₀, t₀ + L - 1]`. -/
def ltvBehaviorMatrix {n m r : ℕ} (sys : LTVSystem n m r) (L t₀ : ℕ) :
    Matrix (Fin (L * m + L * r)) (Fin (n + L * m)) ℝ :=
  (Matrix.fromBlocks (0 : Matrix (Fin (L * m)) (Fin n) ℝ)
    (1 : Matrix (Fin (L * m)) (Fin (L * m)) ℝ)
    (ltvObsMatrix sys L t₀) (ltvMarkovMatrix sys L t₀)).reindex
    finSumFinEquiv finSumFinEquiv

theorem ltvBehaviorMatrix_def {n m r : ℕ} (sys : LTVSystem n m r) (L t₀ : ℕ) :
    ltvBehaviorMatrix sys L t₀ =
      (Matrix.fromBlocks (0 : Matrix (Fin (L * m)) (Fin n) ℝ)
        (1 : Matrix (Fin (L * m)) (Fin (L * m)) ℝ)
        (ltvObsMatrix sys L t₀) (ltvMarkovMatrix sys L t₀)).reindex
        finSumFinEquiv finSumFinEquiv := by
  rfl

@[simp]
theorem ltvBehaviorMatrix_apply_castAdd_castAdd {n m r : ℕ} (sys : LTVSystem n m r)
    (L t₀ : ℕ) (i : Fin (L * m)) (j : Fin n) :
    ltvBehaviorMatrix sys L t₀ (Fin.castAdd (L * r) i) (Fin.castAdd (L * m) j) = 0 := by
  rw [ltvBehaviorMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_castAdd]
  simp

@[simp]
theorem ltvBehaviorMatrix_apply_castAdd_natAdd {n m r : ℕ} (sys : LTVSystem n m r)
    (L t₀ : ℕ) (i j : Fin (L * m)) :
    ltvBehaviorMatrix sys L t₀ (Fin.castAdd (L * r) i) (Fin.natAdd n j) =
      (1 : Matrix (Fin (L * m)) (Fin (L * m)) ℝ) i j := by
  rw [ltvBehaviorMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
  simp

@[simp]
theorem ltvBehaviorMatrix_apply_natAdd_castAdd {n m r : ℕ} (sys : LTVSystem n m r)
    (L t₀ : ℕ) (i : Fin (L * r)) (j : Fin n) :
    ltvBehaviorMatrix sys L t₀ (Fin.natAdd (L * m) i) (Fin.castAdd (L * m) j) =
      ltvObsMatrix sys L t₀ i j := by
  rw [ltvBehaviorMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_castAdd]
  simp

@[simp]
theorem ltvBehaviorMatrix_apply_natAdd_natAdd {n m r : ℕ} (sys : LTVSystem n m r)
    (L t₀ : ℕ) (i : Fin (L * r)) (j : Fin (L * m)) :
    ltvBehaviorMatrix sys L t₀ (Fin.natAdd (L * m) i) (Fin.natAdd n j) =
      ltvMarkovMatrix sys L t₀ i j := by
  rw [ltvBehaviorMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_natAdd]
  simp

theorem ltvBehaviorMatrix_apply_inl_inl {n m r : ℕ} (sys : LTVSystem n m r) (L t₀ : ℕ)
    (i : Fin (L * m)) (j : Fin n) :
    ltvBehaviorMatrix sys L t₀ (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j)) =
      0 := by
  simp

theorem ltvBehaviorMatrix_apply_inl_inr {n m r : ℕ} (sys : LTVSystem n m r) (L t₀ : ℕ)
    (i j : Fin (L * m)) :
    ltvBehaviorMatrix sys L t₀ (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) =
      (1 : Matrix (Fin (L * m)) (Fin (L * m)) ℝ) i j := by
  simp

theorem ltvBehaviorMatrix_apply_inr_inl {n m r : ℕ} (sys : LTVSystem n m r) (L t₀ : ℕ)
    (i : Fin (L * r)) (j : Fin n) :
    ltvBehaviorMatrix sys L t₀ (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)) =
      ltvObsMatrix sys L t₀ i j := by
  simp

theorem ltvBehaviorMatrix_apply_inr_inr {n m r : ℕ} (sys : LTVSystem n m r) (L t₀ : ℕ)
    (i : Fin (L * r)) (j : Fin (L * m)) :
    ltvBehaviorMatrix sys L t₀ (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j)) =
      ltvMarkovMatrix sys L t₀ i j := by
  simp

private lemma reindex_fromBlocks_mulVec_append {m₁ m₂ n₁ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (B : Matrix (Fin m₁) (Fin n₂) ℝ)
    (C : Matrix (Fin m₂) (Fin n₁) ℝ) (D : Matrix (Fin m₂) (Fin n₂) ℝ)
    (x : Fin n₁ → ℝ) (u : Fin n₂ → ℝ) :
    (Matrix.fromBlocks A B C D).reindex finSumFinEquiv finSumFinEquiv *ᵥ Fin.append x u =
      Fin.append (A *ᵥ x + B *ᵥ u) (C *ᵥ x + D *ᵥ u) := by
  ext row
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective row
  rw [Matrix.mulVec, dotProduct]
  change (∑ col : Fin (n₁ + n₂),
    ((Matrix.fromBlocks A B C D).reindex finSumFinEquiv finSumFinEquiv)
      (finSumFinEquiv s) col * Fin.append x u col) = _
  rw [← Equiv.sum_comp finSumFinEquiv]
  have hsum :
      (∑ k : Fin n₁ ⊕ Fin n₂,
        ((Matrix.fromBlocks A B C D).reindex finSumFinEquiv finSumFinEquiv)
          (finSumFinEquiv s) (finSumFinEquiv k) * Fin.append x u (finSumFinEquiv k)) =
      (Matrix.fromBlocks A B C D *ᵥ Sum.elim x u) s := by
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    cases k with
    | inl i => simp [finSumFinEquiv_apply_left]
    | inr j => simp [finSumFinEquiv_apply_right]
  rw [hsum, Matrix.fromBlocks_mulVec]
  cases s with
  | inl i => simp [finSumFinEquiv_apply_left]
  | inr j => simp [finSumFinEquiv_apply_right]

@[simp]
theorem ltvBehaviorMatrix_mulVec_append {n m r : ℕ} (sys : LTVSystem n m r) (L t₀ : ℕ)
    (x₀ : Fin n → ℝ) (uWin : Fin (L * m) → ℝ) :
    ltvBehaviorMatrix sys L t₀ *ᵥ Fin.append x₀ uWin =
      Fin.append uWin (ltvObsMatrix sys L t₀ *ᵥ x₀ + ltvMarkovMatrix sys L t₀ *ᵥ uWin) := by
  rw [ltvBehaviorMatrix_def, reindex_fromBlocks_mulVec_append,
    Matrix.zero_mulVec, Matrix.one_mulVec, zero_add]

/-- Length-indexed stacked trajectory window `(v(t₀), …, v(t₀ + L - 1)) ∈ ℝ^{Lq}`. -/
def trajWindowLen {q : ℕ} (v : ℕ → Fin q → ℝ) (t₀ L : ℕ) : Fin (L * q) → ℝ :=
  fun idx ↦ let kr := finProdFinEquiv.symm idx; v (t₀ + kr.1.1) kr.2

theorem trajWindowLen_def {q : ℕ} (v : ℕ → Fin q → ℝ) (t₀ L : ℕ) :
    trajWindowLen v t₀ L =
      fun idx ↦ v (t₀ + (finProdFinEquiv.symm idx).1.1) (finProdFinEquiv.symm idx).2 := by
  rfl

@[simp]
theorem trajWindowLen_apply {q : ℕ} (v : ℕ → Fin q → ℝ) (t₀ L : ℕ)
    (k : Fin L) (a : Fin q) :
    trajWindowLen v t₀ L (finProdFinEquiv (k, a)) = v (t₀ + k.1) a := by
  rw [trajWindowLen_def]
  dsimp only
  rw [Equiv.symm_apply_apply]

theorem trajWindowLen_eq_trajWindow_comp_cast {q : ℕ} (v : ℕ → Fin q → ℝ)
    {t₀ L : ℕ} (hL : 1 ≤ L) :
    trajWindowLen v t₀ L =
      trajWindow v t₀ (t₀ + L - 1) ∘ Fin.cast (by congr 1; omega) := by
  ext idx
  obtain ⟨⟨k, a⟩, rfl⟩ := finProdFinEquiv.surjective idx
  have hlen : L = t₀ + L - 1 - t₀ + 1 := by omega
  have hcast :
      Fin.cast (congrArg (· * q) hlen) (finProdFinEquiv (k, a)) =
        finProdFinEquiv (Fin.cast hlen k, a) := by
    ext
    simp [finProdFinEquiv]
  change trajWindowLen v t₀ L (finProdFinEquiv (k, a)) =
    trajWindow v t₀ (t₀ + L - 1) (Fin.cast (congrArg (· * q) hlen) (finProdFinEquiv (k, a)))
  rw [hcast, trajWindowLen_apply, trajWindow_block]
  rfl

theorem trajWindowLen_eq_trajWindow_interval_comp_cast {q : ℕ} (v : ℕ → Fin q → ℝ)
    {L t : ℕ} (hL : 1 ≤ L) (ht : L - 1 ≤ t) :
    trajWindowLen v (t + 1 - L) L =
      trajWindow v (t + 1 - L) t ∘ Fin.cast (by congr 1; omega) := by
  ext idx
  obtain ⟨⟨k, a⟩, rfl⟩ := finProdFinEquiv.surjective idx
  have hlen : L = t - (t + 1 - L) + 1 := by omega
  have hcast :
      Fin.cast (congrArg (· * q) hlen) (finProdFinEquiv (k, a)) =
        finProdFinEquiv (Fin.cast hlen k, a) := by
    ext
    simp [finProdFinEquiv]
  change trajWindowLen v (t + 1 - L) L (finProdFinEquiv (k, a)) =
    trajWindow v (t + 1 - L) t (Fin.cast (congrArg (· * q) hlen) (finProdFinEquiv (k, a)))
  rw [hcast, trajWindowLen_apply, trajWindow_block]
  rfl

private lemma ltvState_eq_transition_sum_of_ge {n m r : ℕ} (sys : LTVSystem n m r)
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ} {t₀ : ℕ}
    (hx : ∀ t : ℕ, t₀ ≤ t → x (t + 1) = sys.A t *ᵥ x t + sys.B t *ᵥ u t)
    (i : ℕ) :
    x (t₀ + i) =
      ltvStateTransition sys t₀ (t₀ + i) *ᵥ x t₀ +
        ∑ j ∈ Finset.range i,
          (ltvStateTransition sys (t₀ + j + 1) (t₀ + i) * sys.B (t₀ + j)) *ᵥ u (t₀ + j) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← Nat.add_assoc, hx (t₀ + i) (Nat.le_add_right _ _), ih, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, ← ltvStateTransition_succ_of_le sys (Nat.le_add_right t₀ i)]
    have hsum :
        sys.A (t₀ + i) *ᵥ
            (∑ j ∈ Finset.range i,
              (ltvStateTransition sys (t₀ + j + 1) (t₀ + i) * sys.B (t₀ + j)) *ᵥ u (t₀ + j)) =
          ∑ j ∈ Finset.range i,
            (ltvStateTransition sys (t₀ + j + 1) (t₀ + (i + 1)) * sys.B (t₀ + j)) *ᵥ
              u (t₀ + j) := by
      change (sys.A (t₀ + i)).mulVecLin _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j < i := Finset.mem_range.mp hj
      have hle : t₀ + j + 1 ≤ t₀ + i := by omega
      change sys.A (t₀ + i) *ᵥ _ = _
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        ← ltvStateTransition_succ_of_le sys hle]
      rfl
    rw [hsum, Finset.sum_range_succ, Nat.add_assoc, add_assoc]
    congr 1
    rw [ltvStateTransition_self, Matrix.one_mul]

/-- Explicit variation-of-constants expansion for the LTV state `x(t₀ + i)`. -/
theorem ltvState_eq_transition_sum {n m r : ℕ} (sys : LTVSystem n m r)
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ}
    (hx : ∀ t : ℕ, x (t + 1) = sys.A t *ᵥ x t + sys.B t *ᵥ u t)
    (t₀ i : ℕ) :
    x (t₀ + i) =
      ltvStateTransition sys t₀ (t₀ + i) *ᵥ x t₀ +
        ∑ j ∈ Finset.range i,
          (ltvStateTransition sys (t₀ + j + 1) (t₀ + i) * sys.B (t₀ + j)) *ᵥ u (t₀ + j) :=
  ltvState_eq_transition_sum_of_ge sys (fun t _ ↦ hx t) i

private lemma ltvOutput_eq_obs_add_markov_coord {n m r : ℕ} (sys : LTVSystem n m r)
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ} {y : ℕ → Fin r → ℝ} {L t₀ : ℕ}
    (hx : ∀ t : ℕ, t₀ ≤ t → x (t + 1) = sys.A t *ᵥ x t + sys.B t *ᵥ u t)
    (hy : ∀ t : ℕ, t₀ ≤ t → y t = sys.C t *ᵥ x t + sys.D t *ᵥ u t)
    (i : Fin L) (a : Fin r) :
    y (t₀ + i.1) a =
      (ltvObsMatrix sys L t₀ *ᵥ x t₀ +
        ltvMarkovMatrix sys L t₀ *ᵥ trajWindowLen u t₀ L) (finProdFinEquiv (i, a)) := by
  have hyi := congrFun (hy (t₀ + i.1) (Nat.le_add_right _ _)) a
  rw [hyi, Pi.add_apply, ltvState_eq_transition_sum_of_ge sys hx i.1, Matrix.mulVec_add,
    Pi.add_apply, Matrix.mulVec_mulVec]
  have hCsum :
      (sys.C (t₀ + i.1) *ᵥ
          ∑ j ∈ Finset.range i.1,
            (ltvStateTransition sys (t₀ + j + 1) (t₀ + i.1) * sys.B (t₀ + j)) *ᵥ
              u (t₀ + j)) a =
        ∑ j ∈ Finset.range i.1,
          ((sys.C (t₀ + i.1) * ltvStateTransition sys (t₀ + j + 1) (t₀ + i.1) *
            sys.B (t₀ + j)) *ᵥ u (t₀ + j)) a := by
    change ((sys.C (t₀ + i.1)).mulVecLin _) a = _
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (sys.C (t₀ + i.1) *ᵥ _) a = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hO :
      (ltvObsMatrix sys L t₀ *ᵥ x t₀) (finProdFinEquiv (i, a)) =
        ((sys.C (t₀ + i.1) * ltvStateTransition sys t₀ (t₀ + i.1)) *ᵥ x t₀) a := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [ltvObsMatrix_apply]
  have hT :
      (ltvMarkovMatrix sys L t₀ *ᵥ trajWindowLen u t₀ L) (finProdFinEquiv (i, a)) =
        (∑ j ∈ Finset.range i.1,
          ((sys.C (t₀ + i.1) * ltvStateTransition sys (t₀ + j + 1) (t₀ + i.1) *
            sys.B (t₀ + j)) *ᵥ u (t₀ + j)) a) +
          (sys.D (t₀ + i.1) *ᵥ u (t₀ + i.1)) a := by
    change (∑ col : Fin (L * m),
      ltvMarkovMatrix sys L t₀ (finProdFinEquiv (i, a)) col * trajWindowLen u t₀ L col) = _
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have hsplit :
        (∑ j : Fin L, ∑ b : Fin m,
          ltvMarkovMatrix sys L t₀ (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) *
            trajWindowLen u t₀ L (finProdFinEquiv (j, b))) =
          (∑ j : Fin L, if j = i then (sys.D (t₀ + i.1) *ᵥ u (t₀ + i.1)) a else 0) +
            ∑ j : Fin L, if j.1 < i.1 then
              ((sys.C (t₀ + i.1) * ltvStateTransition sys (t₀ + j.1 + 1) (t₀ + i.1) *
                sys.B (t₀ + j.1)) *ᵥ u (t₀ + j.1)) a else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases lt_trichotomy j.1 i.1 with hij | hij | hij
      · have hne : j ≠ i := fun h ↦ by subst h; exact absurd hij (lt_irrefl _)
        simp only [hne, ↓reduceIte, hij, zero_add]
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [ltvMarkovMatrix_apply_of_gt sys L t₀ hij, trajWindowLen_apply]
      · have heq : j = i := Fin.ext hij
        subst heq
        simp only [↓reduceIte, lt_irrefl, add_zero]
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [ltvMarkovMatrix_apply_of_eq sys L t₀ rfl, trajWindowLen_apply]
      · have hne : j ≠ i := fun h ↦ by subst h; exact absurd hij (lt_irrefl _)
        have hnot : ¬ j.1 < i.1 := by omega
        simp only [hne, ↓reduceIte, hnot, add_zero]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [ltvMarkovMatrix_apply_of_lt sys L t₀ hij, zero_mul]
    rw [hsplit, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, add_comm]
    congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, lt_trans (Finset.mem_range.mp hk) i.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [Pi.add_apply, hCsum, hO, hT]
  ring

theorem ltvOutput_eq_obs_add_markov {n m r : ℕ} (sys : LTVSystem n m r)
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ} {y : ℕ → Fin r → ℝ}
    (htraj : IsLTVTrajectory sys x u y) (L t₀ : ℕ) :
    trajWindowLen y t₀ L =
      ltvObsMatrix sys L t₀ *ᵥ x t₀ + ltvMarkovMatrix sys L t₀ *ᵥ trajWindowLen u t₀ L := by
  ext row
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective row
  rw [trajWindowLen_apply]
  exact ltvOutput_eq_obs_add_markov_coord sys (fun t _ ↦ htraj.1 t) (fun t _ ↦ htraj.2 t) i a

/-- Stacked trajectory factorization on `[t₀, t₀ + L - 1]` using `trajWindowLen`:
`[u_{[t₀, t₀ + L - 1]}; y_{[t₀, t₀ + L - 1]}] = U^{t₀} [x(t₀); u_{[t₀, t₀ + L - 1]}]`. -/
theorem ltv_trajWindowLen_eq_behaviorMatrix_mulVec {n m r : ℕ} (sys : LTVSystem n m r)
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ} {y : ℕ → Fin r → ℝ}
    (htraj : IsLTVTrajectory sys x u y) (L t₀ : ℕ) :
    Fin.append (trajWindowLen u t₀ L) (trajWindowLen y t₀ L) =
      ltvBehaviorMatrix sys L t₀ *ᵥ Fin.append (x t₀) (trajWindowLen u t₀ L) := by
  rw [ltvBehaviorMatrix_mulVec_append, ← ltvOutput_eq_obs_add_markov sys htraj L t₀]

/-- Stacked trajectory factorization on `[t₀, t₀ + L - 1]` using `trajWindow`. -/
theorem ltv_traj_eq_behaviorMatrix_mulVec {n m r : ℕ} (sys : LTVSystem n m r)
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ} {y : ℕ → Fin r → ℝ}
    (htraj : IsLTVTrajectory sys x u y) {L : ℕ} (hL : 1 ≤ L) (t₀ : ℕ) :
    Fin.append
        (trajWindow u t₀ (t₀ + L - 1) ∘ Fin.cast (by congr 1; omega))
        (trajWindow y t₀ (t₀ + L - 1) ∘ Fin.cast (by congr 1; omega)) =
      ltvBehaviorMatrix sys L t₀ *ᵥ
        Fin.append (x t₀) (trajWindow u t₀ (t₀ + L - 1) ∘ Fin.cast (by congr 1; omega)) := by
  rw [← trajWindowLen_eq_trajWindow_comp_cast u hL, ← trajWindowLen_eq_trajWindow_comp_cast y hL]
  exact ltv_trajWindowLen_eq_behaviorMatrix_mulVec sys htraj L t₀

/-- Stacked trajectory factorization on the backward horizon `[t - L + 1, t]` for `1 ≤ L` and
`L - 1 ≤ t`. -/
theorem ltv_traj_eq_behaviorMatrix_mulVec_of_end {n m r : ℕ} (sys : LTVSystem n m r)
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ} {y : ℕ → Fin r → ℝ}
    (htraj : IsLTVTrajectory sys x u y) {L t : ℕ} (hL : 1 ≤ L) (ht : L - 1 ≤ t) :
    Fin.append
        (trajWindow u (t + 1 - L) t ∘ Fin.cast (by congr 1; omega))
        (trajWindow y (t + 1 - L) t ∘ Fin.cast (by congr 1; omega)) =
      ltvBehaviorMatrix sys L (t + 1 - L) *ᵥ
        Fin.append (x (t + 1 - L))
          (trajWindow u (t + 1 - L) t ∘ Fin.cast (by congr 1; omega)) := by
  rw [← trajWindowLen_eq_trajWindow_interval_comp_cast u hL ht,
    ← trajWindowLen_eq_trajWindow_interval_comp_cast y hL ht]
  exact ltv_trajWindowLen_eq_behaviorMatrix_mulVec sys htraj L (t + 1 - L)

end LTVModel

/-! ### 3. Restricted Behavior Subspace and Rank Formula -/

section RestrictedBehavior

/-- Restricted behavior subspace `U^t = im(ltvBehaviorMatrix sys L t₀)` in
`ℝ^{Lm + Lr}` over `[t₀, t₀ + L - 1]`. -/
def ltvRestrictedBehavior {n m r : ℕ} (sys : LTVSystem n m r) (L t₀ : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (L * m + L * r))) :=
  LinearMap.range (ltvBehaviorMatrix sys L t₀).toEuclideanLin

theorem ltvRestrictedBehavior_def {n m r : ℕ} (sys : LTVSystem n m r) (L t₀ : ℕ) :
    ltvRestrictedBehavior sys L t₀ =
      LinearMap.range (ltvBehaviorMatrix sys L t₀).toEuclideanLin := by rfl

@[simp]
theorem mem_ltvRestrictedBehavior_iff {n m r : ℕ} (sys : LTVSystem n m r) (L t₀ : ℕ)
    (z : EuclideanSpace ℝ (Fin (L * m + L * r))) :
    z ∈ ltvRestrictedBehavior sys L t₀ ↔
      ∃ w : EuclideanSpace ℝ (Fin (n + L * m)),
        (ltvBehaviorMatrix sys L t₀).toEuclideanLin w = z :=
  Iff.rfl

theorem mem_ltvRestrictedBehavior_iff_exists_mulVec {n m r : ℕ} (sys : LTVSystem n m r)
    (L t₀ : ℕ) (z : Fin (L * m + L * r) → ℝ) :
    WithLp.toLp 2 z ∈ ltvRestrictedBehavior sys L t₀ ↔
      ∃ w : Fin (n + L * m) → ℝ, ltvBehaviorMatrix sys L t₀ *ᵥ w = z := by
  rw [mem_ltvRestrictedBehavior_iff]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w.ofLp, ?_⟩
    have hw' := congrArg WithLp.ofLp hw
    simpa [Matrix.toLpLin_apply] using hw'
  · rintro ⟨w, hw⟩
    refine ⟨WithLp.toLp 2 w, ?_⟩
    change Matrix.toLpLin 2 2 (ltvBehaviorMatrix sys L t₀) (WithLp.toLp 2 w) = WithLp.toLp 2 z
    rw [Matrix.toLpLin_apply]
    exact congrArg (WithLp.toLp 2) hw

/-- Every stacked LTV trajectory window lies in `ltvRestrictedBehavior sys L t₀`. -/
theorem trajWindowLen_mem_ltvRestrictedBehavior {n m r : ℕ} (sys : LTVSystem n m r)
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ} {y : ℕ → Fin r → ℝ}
    (htraj : IsLTVTrajectory sys x u y) (L t₀ : ℕ) :
    (WithLp.toLp 2 (Fin.append (trajWindowLen u t₀ L) (trajWindowLen y t₀ L)) :
        EuclideanSpace ℝ (Fin (L * m + L * r))) ∈
      ltvRestrictedBehavior sys L t₀ := by
  rw [mem_ltvRestrictedBehavior_iff_exists_mulVec]
  exact ⟨Fin.append (x t₀) (trajWindowLen u t₀ L),
    (ltv_trajWindowLen_eq_behaviorMatrix_mulVec sys htraj L t₀).symm⟩

theorem trajWindow_mem_ltvRestrictedBehavior {n m r : ℕ} (sys : LTVSystem n m r)
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ} {y : ℕ → Fin r → ℝ}
    (htraj : IsLTVTrajectory sys x u y) {L : ℕ} (hL : 1 ≤ L) (t₀ : ℕ) :
    (WithLp.toLp 2 (Fin.append
        (trajWindow u t₀ (t₀ + L - 1) ∘ Fin.cast (by congr 1; omega))
        (trajWindow y t₀ (t₀ + L - 1) ∘ Fin.cast (by congr 1; omega))) :
        EuclideanSpace ℝ (Fin (L * m + L * r))) ∈
      ltvRestrictedBehavior sys L t₀ := by
  rw [← trajWindowLen_eq_trajWindow_comp_cast u hL, ← trajWindowLen_eq_trajWindow_comp_cast y hL]
  exact trajWindowLen_mem_ltvRestrictedBehavior sys htraj L t₀

theorem trajWindow_interval_mem_ltvRestrictedBehavior {n m r : ℕ} (sys : LTVSystem n m r)
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ} {y : ℕ → Fin r → ℝ}
    (htraj : IsLTVTrajectory sys x u y) {L t : ℕ} (hL : 1 ≤ L) (ht : L - 1 ≤ t) :
    (WithLp.toLp 2 (Fin.append
        (trajWindow u (t + 1 - L) t ∘ Fin.cast (by congr 1; omega))
        (trajWindow y (t + 1 - L) t ∘ Fin.cast (by congr 1; omega))) :
        EuclideanSpace ℝ (Fin (L * m + L * r))) ∈
      ltvRestrictedBehavior sys L (t + 1 - L) := by
  rw [← trajWindowLen_eq_trajWindow_interval_comp_cast u hL ht,
    ← trajWindowLen_eq_trajWindow_interval_comp_cast y hL ht]
  exact trajWindowLen_mem_ltvRestrictedBehavior sys htraj L (t + 1 - L)

/-- Conversely, every element of `ltvRestrictedBehavior sys L t₀` is realized by an LTV trajectory
on `[t₀, t₀ + L - 1]` with suitable initial state `x₀` and input sequence `u`. -/
theorem exists_ltvTrajectory_of_mem_ltvRestrictedBehavior {n m r : ℕ} (sys : LTVSystem n m r)
    (L t₀ : ℕ) {z : EuclideanSpace ℝ (Fin (L * m + L * r))}
    (hz : z ∈ ltvRestrictedBehavior sys L t₀) :
    ∃ (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ),
      let x : ℕ → Fin n → ℝ := fun t ↦ if t < t₀ then 0 else ltvStateFrom sys x₀ u t₀ (t - t₀)
      let y : ℕ → Fin r → ℝ := ltvOutput sys x u
      z = WithLp.toLp 2 (Fin.append (trajWindowLen u t₀ L) (trajWindowLen y t₀ L)) := by
  have hz' : WithLp.toLp 2 z.ofLp ∈ ltvRestrictedBehavior sys L t₀ := by simpa using hz
  rw [mem_ltvRestrictedBehavior_iff_exists_mulVec] at hz'
  obtain ⟨w, hw⟩ := hz'
  let x₀ : Fin n → ℝ := fun i ↦ w (Fin.castAdd (L * m) i)
  let uWin : Fin (L * m) → ℝ := fun j ↦ w (Fin.natAdd n j)
  have hw_app : w = Fin.append x₀ uWin := (Fin.append_castAdd_natAdd (f := w)).symm
  let u : ℕ → Fin m → ℝ := fun t b ↦
    if h : t₀ ≤ t ∧ t - t₀ < L then uWin (finProdFinEquiv (⟨t - t₀, h.2⟩, b)) else 0
  let x : ℕ → Fin n → ℝ := fun t ↦ if t < t₀ then 0 else ltvStateFrom sys x₀ u t₀ (t - t₀)
  let y : ℕ → Fin r → ℝ := ltvOutput sys x u
  refine ⟨x₀, u, ?_⟩
  have huWin : trajWindowLen u t₀ L = uWin := by
    ext idx
    obtain ⟨⟨k, b⟩, rfl⟩ := finProdFinEquiv.surjective idx
    rw [trajWindowLen_apply]
    have h1 : t₀ ≤ t₀ + k.1 := Nat.le_add_right _ _
    simp [u, h1]
  have hx_ge : ∀ t, t₀ ≤ t → x (t + 1) = sys.A t *ᵥ x t + sys.B t *ᵥ u t := by
    intro t ht
    have hnot1 : ¬ t + 1 < t₀ := by omega
    have hnot2 : ¬ t < t₀ := by omega
    have hsub : t + 1 - t₀ = (t - t₀) + 1 := by omega
    simp only [x, hnot1, hnot2, ↓reduceIte, hsub, ltvStateFrom_succ]
    rw [Nat.add_sub_of_le ht]
  have hy_ge : ∀ t, t₀ ≤ t → y t = sys.C t *ᵥ x t + sys.D t *ᵥ u t := fun _ _ ↦ rfl
  have hx_t0 : x t₀ = x₀ := by simp [x]
  have hy_eq : trajWindowLen y t₀ L =
      ltvObsMatrix sys L t₀ *ᵥ x₀ + ltvMarkovMatrix sys L t₀ *ᵥ uWin := by
    rw [← huWin, ← hx_t0]
    ext row
    obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective row
    rw [trajWindowLen_apply]
    exact ltvOutput_eq_obs_add_markov_coord sys hx_ge hy_ge i a
  have hz_eq : z.ofLp = Fin.append (trajWindowLen u t₀ L) (trajWindowLen y t₀ L) := by
    rw [← hw, hw_app, ltvBehaviorMatrix_mulVec_append, huWin, hy_eq]
  exact (WithLp.ofLp_injective 2) hz_eq

/-- Invertible block lower-triangular shear eliminating the lower-right Toeplitz block
$\mathcal{T}$ of the behavior matrix. -/
theorem blockLowerShear_mul_behaviorBlocks {n m r : ℕ} (sys : LTVSystem n m r) (L t₀ : ℕ) :
    Matrix.blockLowerShear (-(ltvMarkovMatrix sys L t₀)) *
        Matrix.fromBlocks (0 : Matrix (Fin (L * m)) (Fin n) ℝ)
          (1 : Matrix (Fin (L * m)) (Fin (L * m)) ℝ)
          (ltvObsMatrix sys L t₀) (ltvMarkovMatrix sys L t₀) =
      Matrix.fromBlocks (0 : Matrix (Fin (L * m)) (Fin n) ℝ)
        (1 : Matrix (Fin (L * m)) (Fin (L * m)) ℝ)
        (ltvObsMatrix sys L t₀) 0 := by
  rw [Matrix.blockLowerShear_def, Matrix.fromBlocks_multiply]
  simp

/-- Matrix rank of `ltvBehaviorMatrix sys L t₀`:
`rank U^{t₀} = L * m + rank O_{[t₀, t₀ + L - 1]}`. -/
theorem rank_ltvBehaviorMatrix {n m r : ℕ} (sys : LTVSystem n m r) (L t₀ : ℕ) :
    (ltvBehaviorMatrix sys L t₀).rank = L * m + (ltvObsMatrix sys L t₀).rank := by
  rw [ltvBehaviorMatrix_def, Matrix.rank_reindex]
  have hswap :
      (Matrix.fromBlocks (0 : Matrix (Fin (L * m)) (Fin n) ℝ)
        (1 : Matrix (Fin (L * m)) (Fin (L * m)) ℝ)
        (ltvObsMatrix sys L t₀) (ltvMarkovMatrix sys L t₀)).submatrix
        (Equiv.refl _) (Equiv.sumComm (Fin (L * m)) (Fin n)) =
      Matrix.fromBlocks (1 : Matrix (Fin (L * m)) (Fin (L * m)) ℝ)
        (0 : Matrix (Fin (L * m)) (Fin n) ℝ)
        (ltvMarkovMatrix sys L t₀) (ltvObsMatrix sys L t₀) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp
  rw [← Matrix.rank_submatrix _ (Equiv.refl _) (Equiv.sumComm (Fin (L * m)) (Fin n)), hswap,
    Matrix.rank_fromBlocks_eq_card_add_of_isUnit₁₁ _ _ _ (isUnit_one)]
  simp

/-- Dimension formula for the LTV restricted behavior subspace:
`dim U^{t₀} = L * m + rank O_{[t₀, t₀ + L - 1]}`. -/
theorem finrank_ltvRestrictedBehavior {n m r : ℕ} (sys : LTVSystem n m r) (L t₀ : ℕ) :
    Module.finrank ℝ (ltvRestrictedBehavior sys L t₀) =
      L * m + (ltvObsMatrix sys L t₀).rank := by
  rw [ltvRestrictedBehavior_def, ← Matrix.rank_eq_finrank_range_toEuclideanLin,
    rank_ltvBehaviorMatrix]

theorem le_finrank_ltvRestrictedBehavior {n m r : ℕ} (sys : LTVSystem n m r) (L t₀ : ℕ) :
    L * m ≤ Module.finrank ℝ (ltvRestrictedBehavior sys L t₀) := by
  rw [finrank_ltvRestrictedBehavior]
  exact Nat.le_add_right _ _

theorem finrank_ltvRestrictedBehavior_le {n m r : ℕ} (sys : LTVSystem n m r) (L t₀ : ℕ) :
    Module.finrank ℝ (ltvRestrictedBehavior sys L t₀) ≤ L * m + min (L * r) n := by
  rw [finrank_ltvRestrictedBehavior]
  refine Nat.add_le_add_left (le_min ?_ ?_) _
  · exact Matrix.rank_le_height (ltvObsMatrix sys L t₀)
  · exact Matrix.rank_le_width (ltvObsMatrix sys L t₀)

end RestrictedBehavior

/-! ### 4. Time-Varying Rank and Joint Non-Vacuity Witness -/

section TimeVaryingWitness

/-- Concrete 2-state, single-input, single-output LTV system whose observability rank switches
from `1` (for `t₀ < 5`) to `2` (for `5 ≤ t₀`). -/
def timeVaryingRankSystem : LTVSystem 2 1 1 where
  A t := if t < 5 then 0 else Matrix.of ![![0, 1], ![1, 0]]
  B _ := Matrix.of ![![1], ![0]]
  C _ := Matrix.of ![![1, 0]]
  D _ := 1

theorem timeVaryingRankSystem_def :
    timeVaryingRankSystem =
      { A := fun t ↦ if t < 5 then 0 else Matrix.of ![![0, 1], ![1, 0]]
        B := fun _ ↦ Matrix.of ![![1], ![0]]
        C := fun _ ↦ Matrix.of ![![1, 0]]
        D := fun _ ↦ 1 } := by rfl

@[simp]
theorem timeVaryingRankSystem_A (t : ℕ) :
    timeVaryingRankSystem.A t = if t < 5 then 0 else Matrix.of ![![0, 1], ![1, 0]] := by rfl

@[simp]
theorem timeVaryingRankSystem_C (t : ℕ) :
    timeVaryingRankSystem.C t = Matrix.of ![![1, 0]] := by rfl

private lemma obs_timeVarying_lt_entry {L t₀ : ℕ} (ht₀ : t₀ < 5) (i : Fin L) (col : Fin 2) :
    ltvObsMatrix timeVaryingRankSystem L t₀ (finProdFinEquiv (i, 0)) col =
      if i.1 = 0 ∧ col = 0 then 1 else 0 := by
  rw [ltvObsMatrix_apply]
  rcases eq_or_ne i.1 0 with hi | hi
  · have hi' : i = ⟨0, i.pos⟩ := Fin.ext hi
    rw [hi']
    simp only [Nat.add_zero, ltvStateTransition_self, Matrix.mul_one,
      timeVaryingRankSystem_C]
    fin_cases col <;> simp
  · have hpos : 1 ≤ i.1 := Nat.one_le_iff_ne_zero.mpr hi
    have htrans : ltvStateTransition timeVaryingRankSystem t₀ (t₀ + i.1) = 0 := by
      have heq : t₀ + i.1 = (t₀ + (i.1 - 1)) + 1 := by omega
      rw [heq, ltvStateTransition_succ_right timeVaryingRankSystem (by omega),
        timeVaryingRankSystem_A]
      simp [ht₀]
    rw [htrans, Matrix.mul_zero, Matrix.zero_apply]
    simp [hi]

theorem rank_ltvObsMatrix_timeVaryingRankSystem_of_lt (L t₀ : ℕ) (ht₀ : t₀ < 5) (hL : 1 ≤ L) :
    (ltvObsMatrix timeVaryingRankSystem L t₀).rank = 1 := by
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
  let e₀ : EuclideanSpace ℝ (Fin (L * 1)) :=
    EuclideanSpace.single (finProdFinEquiv (⟨0, hL⟩, (0 : Fin 1))) (1 : ℝ)
  have he₀ : e₀ ≠ 0 := by
    intro h
    have h0 := congrArg
      (fun x : EuclideanSpace ℝ (Fin (L * 1)) ↦
        x.ofLp (finProdFinEquiv (⟨0, hL⟩, (0 : Fin 1)))) h
    simp [e₀, EuclideanSpace.single] at h0
  have hrange : LinearMap.range (ltvObsMatrix timeVaryingRankSystem L t₀).toEuclideanLin =
      Submodule.span ℝ {e₀} := by
    ext z
    rw [LinearMap.mem_range, Submodule.mem_span_singleton]
    have hmul : ∀ v : EuclideanSpace ℝ (Fin 2),
        (ltvObsMatrix timeVaryingRankSystem L t₀).toEuclideanLin v = (v.ofLp 0) • e₀ := by
      intro v
      change Matrix.toLpLin 2 2 (ltvObsMatrix timeVaryingRankSystem L t₀) v = (v.ofLp 0) • e₀
      rw [Matrix.toLpLin_apply]
      ext row
      obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective row
      have ha : a = 0 := Subsingleton.elim a 0
      subst ha
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, obs_timeVarying_lt_entry ht₀,
        PiLp.smul_apply, smul_eq_mul, e₀, EuclideanSpace.single]
      rcases eq_or_ne i.1 0 with hi | hi
      · have hi' : i = ⟨0, hL⟩ := Fin.ext hi
        rw [hi']
        simp
      · have hne : i ≠ ⟨0, hL⟩ := fun h ↦ hi (congrArg Fin.val h)
        simp [hi, hne]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v.ofLp 0, (hmul v).symm⟩
    · rintro ⟨c, rfl⟩
      refine ⟨EuclideanSpace.single (0 : Fin 2) c, ?_⟩
      rw [hmul]
      simp [EuclideanSpace.single]
  rw [hrange, finrank_span_singleton he₀]

theorem rank_ltvObsMatrix_timeVaryingRankSystem_of_ge (L t₀ : ℕ) (ht₀ : 5 ≤ t₀) (hL : 2 ≤ L) :
    (ltvObsMatrix timeVaryingRankSystem L t₀).rank = 2 := by
  refine le_antisymm (Matrix.rank_le_width _) ?_
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
  have hker : LinearMap.ker (ltvObsMatrix timeVaryingRankSystem L t₀).toEuclideanLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    change Matrix.toLpLin 2 2 (ltvObsMatrix timeVaryingRankSystem L t₀) v = 0 at hv
    rw [Matrix.toLpLin_apply] at hv
    have hv' := congrArg WithLp.ofLp hv
    have h0 := congrFun hv' (finProdFinEquiv (⟨0, by omega⟩, (0 : Fin 1)))
    have h1 := congrFun hv' (finProdFinEquiv (⟨1, hL⟩, (0 : Fin 1)))
    have ha0 : ¬ t₀ < 5 := by omega
    have htrans1 : ltvStateTransition timeVaryingRankSystem t₀ (t₀ + 1) =
        Matrix.of ![![0, 1], ![1, 0]] := by
      rw [ltvStateTransition_succ_of_le timeVaryingRankSystem le_rfl,
        ltvStateTransition_self, Matrix.mul_one, timeVaryingRankSystem_A]
      simp [ha0]
    simp only [Matrix.mulVec, dotProduct, ltvObsMatrix_apply,
      ltvStateTransition_self, Matrix.mul_one, timeVaryingRankSystem_C, PiLp.zero_apply,
      Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero] at h0
    simp only [Matrix.mulVec, dotProduct, ltvObsMatrix_apply, htrans1, timeVaryingRankSystem_C,
      PiLp.zero_apply, Fin.sum_univ_two, Fin.isValue, Matrix.mul_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_add, add_zero, one_mul, zero_mul] at h1
    ext k
    fin_cases k
    · exact h0
    · exact h1
  have hdim := LinearMap.finrank_range_add_finrank_ker
    (ltvObsMatrix timeVaryingRankSystem L t₀).toEuclideanLin
  rw [hker, finrank_bot, add_zero, finrank_euclideanSpace_fin] at hdim
  exact hdim.ge

theorem finrank_ltvRestrictedBehavior_timeVaryingRankSystem_of_lt (L t₀ : ℕ)
    (ht₀ : t₀ < 5) (hL : 1 ≤ L) :
    Module.finrank ℝ (ltvRestrictedBehavior timeVaryingRankSystem L t₀) = L + 1 := by
  rw [finrank_ltvRestrictedBehavior,
    rank_ltvObsMatrix_timeVaryingRankSystem_of_lt L t₀ ht₀ hL, mul_one]

theorem finrank_ltvRestrictedBehavior_timeVaryingRankSystem_of_ge (L t₀ : ℕ)
    (ht₀ : 5 ≤ t₀) (hL : 2 ≤ L) :
    Module.finrank ℝ (ltvRestrictedBehavior timeVaryingRankSystem L t₀) = L + 2 := by
  rw [finrank_ltvRestrictedBehavior,
    rank_ltvObsMatrix_timeVaryingRankSystem_of_ge L t₀ ht₀ hL, mul_one]

theorem finrank_ltvRestrictedBehavior_timeVaryingRankSystem_ne (L : ℕ) (hL : 2 ≤ L) :
    Module.finrank ℝ (ltvRestrictedBehavior timeVaryingRankSystem L 0) ≠
      Module.finrank ℝ (ltvRestrictedBehavior timeVaryingRankSystem L 5) := by
  rw [finrank_ltvRestrictedBehavior_timeVaryingRankSystem_of_lt L 0 (by norm_num) (by omega),
    finrank_ltvRestrictedBehavior_timeVaryingRankSystem_of_ge L 5 le_rfl hL]
  omega

/-- Concrete joint non-vacuity witness instantiating `SubspaceTrackingProblem 6 2` from the
horizon-3 restricted behaviors of `timeVaryingRankSystem`. -/
def timeVaryingTrackingProblem : SubspaceTrackingProblem 6 2 where
  q := ![4, 5]
  validSig := by
    rw [isValidFlagSignature_iff]
    refine ⟨by norm_num, fun i j hij ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all
    · fin_cases j <;> simp
  trueSubspace t := ltvRestrictedBehavior timeVaryingRankSystem 3 t
  dimInProfile t := by
    by_cases ht : t < 5
    · refine ⟨0, ?_⟩
      simpa using finrank_ltvRestrictedBehavior_timeVaryingRankSystem_of_lt 3 t ht (by norm_num)
    · refine ⟨1, ?_⟩
      simpa using finrank_ltvRestrictedBehavior_timeVaryingRankSystem_of_ge 3 t
        (Nat.le_of_not_lt ht) (by norm_num)
  signal t :=
    let u : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1
    let x := ltvState timeVaryingRankSystem 0 u
    let y := ltvOutput timeVaryingRankSystem x u
    WithLp.toLp 2 (Fin.append (trajWindowLen u t 3) (trajWindowLen y t 3))
  noise _ := 0
  signal_mem t := by
    let u : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1
    exact trajWindowLen_mem_ltvRestrictedBehavior timeVaryingRankSystem
      (isLTVTrajectory_ltvState timeVaryingRankSystem 0 u) 3 t

theorem timeVaryingTrackingProblem_finrank_zero :
    Module.finrank ℝ (timeVaryingTrackingProblem.trueSubspace 0) = 4 :=
  finrank_ltvRestrictedBehavior_timeVaryingRankSystem_of_lt 3 0 (by norm_num) (by norm_num)

theorem timeVaryingTrackingProblem_finrank_five :
    Module.finrank ℝ (timeVaryingTrackingProblem.trueSubspace 5) = 5 :=
  finrank_ltvRestrictedBehavior_timeVaryingRankSystem_of_ge 3 5 le_rfl (by norm_num)

theorem timeVaryingTrackingProblem_toleranceTracking :
    IsToleranceTracking timeVaryingTrackingProblem timeVaryingTrackingProblem.trueSubspace 1 :=
  isToleranceTracking_self timeVaryingTrackingProblem zero_lt_one

end TimeVaryingWitness

end

end Papers.arxiv_2511_06416
