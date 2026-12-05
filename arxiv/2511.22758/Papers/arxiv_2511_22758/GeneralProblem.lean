module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anders Rantzer, "Minimax Optimal Adaptive Control for Systems on Cones", arXiv:2511.22758,
https://arxiv.org/abs/2511.22758v1. Original paper copyright (c) 2025 Anders Rantzer, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2511.22758/README.md. -/

public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Optimization.Minimax.SionMinimax

/-!
# General Minimax Optimal Adaptive Control on Cones

Lean 4 formalization of the general conic adaptive control problem and dynamic programming theory
from Sections 1 and 4 of Anders Rantzer, *Minimax Optimal Adaptive Control for Systems on Cones*
(`arXiv:2511.22758`, `25cdcArxiv.tex`).

## Main declarations

- **Carriers**: `ConeStepSpace`, `ConeBellmanDual`, `mkYV`, `mkStep`, `mkBellman`.
- **Control laws & trajectories**: `ConeControlLaw`, `ConeHistoryControlLaw`, `evalHistoryLaw`,
  `evalHistoryLaw_eq`, `trajectorySum`, `IsValidConePrefix`, `IsFeasibleConeLaw`,
  `SatisfiesConeCostBound`, `satisfiesConeCostBound_forall_step`.
- **Bellman operators & Sion swap**: `coneBellmanVal`, `coneBellmanSingleBackup`,
  `coneBellmanStep`, `coneBellmanRHS`, `coneBellmanStep_eq_coneBellmanRHS`.
- **Feedback controller & sufficiency**: `coneBellmanSelect`, `coneBellmanHistoryLaw`,
  `coneBellmanFeedback`, `satisfiesConeCostBound_coneBellmanFeedback`,
  `coneBellman_sufficiency_of_compact_slices`, `coneBellman_eps_sufficiency`.
- **Cost-to-go invariant & converse**: `IsCostToGoDual`, `costToGoCone`,
  `isCostToGoDual_singleBackup_nonpos`, `isCostToGoDual_of_linearBackup`,
  `mem_costToGoCone_of_singleBackup_le`, `coneBellman_fixedPoint_converse`.

## Source correspondence

- General Problem & `\label{eqn:generalcost}` (`lines 75–92`): `ConeControlLaw`,
  `ConeHistoryControlLaw`, `evalHistoryLaw`, `evalHistoryLaw_eq`, `trajectorySum`,
  `IsValidConePrefix`, `IsFeasibleConeLaw`, `SatisfiesConeCostBound`.
- `\label{eqn:linear}` (`lines 188–192`): `coneBellmanSingleBackup`.
- `\label{eqn:Bellman}` (`lines 201–207`): `coneBellmanVal`, `coneBellmanStep`,
  `coneBellmanRHS`, `coneBellmanStep_eq_coneBellmanRHS`.
- `\label{eqn:controller}` & `\label{eqn:z}` (`lines 211–227`): `coneBellmanSelect`,
  `coneBellmanHistoryLaw`, `coneBellmanFeedback`, `trajectorySum`.
- `\label{thm:general}` (`lines 186–257`, repaired): `satisfiesConeCostBound_coneBellmanFeedback`,
  `coneBellman_sufficiency_of_compact_slices`, `coneBellman_eps_sufficiency`, `IsCostToGoDual`,
  `costToGoCone`, `isCostToGoDual_singleBackup_nonpos`, `isCostToGoDual_of_linearBackup`,
  `mem_costToGoCone_of_singleBackup_le`, `coneBellman_fixedPoint_converse`.
-/

@[expose] public section

open Set

namespace Papers.arxiv_2511_22758

/-! ### Carriers, constructors, and inner-product expansions -/

section Carriers

/-- Product-$L^2$ step space carrying triples `(y, v, ξ)` in `(Y × V) × Y`. -/
abbrev ConeStepSpace (Y V : Type*) := WithLp 2 (WithLp 2 (Y × V) × Y)

/-- Product-$L^2$ dual space carrying `(z, y, v)` in `ConeStepSpace Y V × (Y × V)`. -/
abbrev ConeBellmanDual (Y V : Type*) := WithLp 2 (ConeStepSpace Y V × WithLp 2 (Y × V))

/-- Constructs a state-control pair `(y, v)` in `WithLp 2 (Y × V)`. -/
def mkYV {Y V : Type*} (y : Y) (v : V) : WithLp 2 (Y × V) := WithLp.toLp 2 (y, v)

/-- Definitional equality for `mkYV`. -/
lemma mkYV_def {Y V : Type*} (y : Y) (v : V) : mkYV y v = WithLp.toLp 2 (y, v) := rfl

/-- First coordinate of `mkYV y v` is `y`. -/
@[simp, grind =] lemma mkYV_fst {Y V : Type*} (y : Y) (v : V) : (mkYV y v).fst = y := rfl

/-- Second coordinate of `mkYV y v` is `v`. -/
@[simp, grind =] lemma mkYV_snd {Y V : Type*} (y : Y) (v : V) : (mkYV y v).snd = v := rfl

/-- `mkYV 0 0` equals `0`. -/
@[simp, grind =] lemma mkYV_zero {Y V : Type*} [SeminormedAddCommGroup Y]
    [SeminormedAddCommGroup V] : mkYV (0 : Y) (0 : V) = 0 := rfl

/-- Constructs a one-step trajectory tuple `(y, v, ξ)` in `ConeStepSpace Y V`. -/
def mkStep {Y V : Type*} (y : Y) (v : V) (ξ : Y) : ConeStepSpace Y V :=
  WithLp.toLp 2 (mkYV y v, ξ)

/-- Definitional equality for `mkStep`. -/
lemma mkStep_def {Y V : Type*} (y : Y) (v : V) (ξ : Y) :
    mkStep y v ξ = WithLp.toLp 2 (mkYV y v, ξ) := rfl

/-- First coordinate of `mkStep y v ξ` is `mkYV y v`. -/
@[simp, grind =] lemma mkStep_fst {Y V : Type*} (y : Y) (v : V) (ξ : Y) :
    (mkStep y v ξ).fst = mkYV y v := rfl

/-- Second coordinate of `mkStep y v ξ` is `ξ`. -/
@[simp, grind =] lemma mkStep_snd {Y V : Type*} (y : Y) (v : V) (ξ : Y) :
    (mkStep y v ξ).snd = ξ := rfl

/-- `mkStep 0 0 0` equals `0`. -/
@[simp, grind =] lemma mkStep_zero {Y V : Type*} [SeminormedAddCommGroup Y]
    [SeminormedAddCommGroup V] : mkStep (0 : Y) (0 : V) (0 : Y) = 0 := rfl

/-- Constructs a Bellman state-action tuple `(z, y, v)` in `ConeBellmanDual Y V`. -/
def mkBellman {Y V : Type*} (z : ConeStepSpace Y V) (y : Y) (v : V) : ConeBellmanDual Y V :=
  WithLp.toLp 2 (z, mkYV y v)

/-- Definitional equality for `mkBellman`. -/
lemma mkBellman_def {Y V : Type*} (z : ConeStepSpace Y V) (y : Y) (v : V) :
    mkBellman z y v = WithLp.toLp 2 (z, mkYV y v) := rfl

/-- First coordinate of `mkBellman z y v` is `z`. -/
@[simp, grind =] lemma mkBellman_fst {Y V : Type*} (z : ConeStepSpace Y V) (y : Y) (v : V) :
    (mkBellman z y v).fst = z := rfl

/-- Second coordinate of `mkBellman z y v` is `mkYV y v`. -/
@[simp, grind =] lemma mkBellman_snd {Y V : Type*} (z : ConeStepSpace Y V) (y : Y) (v : V) :
    (mkBellman z y v).snd = mkYV y v := rfl

/-- `mkBellman 0 0 0` equals `0`. -/
@[simp, grind =] lemma mkBellman_zero {Y V : Type*} [SeminormedAddCommGroup Y]
    [SeminormedAddCommGroup V] : mkBellman (0 : ConeStepSpace Y V) (0 : Y) (0 : V) = 0 := rfl

/-- Continuity of `v ↦ mkBellman z y v`. -/
@[fun_prop] lemma continuous_mkBellman {Y V : Type*} [TopologicalSpace Y] [TopologicalSpace V]
    (z : ConeStepSpace Y V) (y : Y) : Continuous (fun v : V ↦ mkBellman z y v) := by
  unfold mkBellman mkYV; fun_prop

variable {Y V : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Inner-product expansion against `mkYV y v`. -/
@[simp, grind =] lemma inner_mkYV (u : WithLp 2 (Y × V)) (y : Y) (v : V) :
    inner ℝ u (mkYV y v) = inner ℝ u.fst y + inner ℝ u.snd v :=
  WithLp.prod_inner_apply u (mkYV y v)

/-- Inner-product expansion against `mkStep y v ξ`. -/
@[simp, grind =] lemma inner_mkStep (s : ConeStepSpace Y V) (y : Y) (v : V) (ξ : Y) :
    inner ℝ s (mkStep y v ξ) =
      inner ℝ s.fst.fst y + inner ℝ s.fst.snd v + inner ℝ s.snd ξ := by
  rw [mkStep_def, WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd]; simp

/-- Inner-product expansion against `mkBellman z y v`. -/
theorem inner_mkBellman (q : ConeBellmanDual Y V) (z : ConeStepSpace Y V)
    (y : Y) (v : V) :
    inner ℝ q (mkBellman z y v) =
      inner ℝ q.fst z + inner ℝ q.snd.fst y + inner ℝ q.snd.snd v := by
  rw [mkBellman_def, WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, inner_mkYV,
    add_assoc]

end Carriers

/-! ### Control laws, compressed trajectories, and conic cost bounds -/

section ControlLaws

/-- A causal state-feedback control law $v_t = \mu_t(y_0, \dots, y_t)$. -/
abbrev ConeControlLaw (Y V : Type*) := ∀ t : ℕ, (Fin (t + 1) → Y) → V

/-- A causal history-dependent control law $v_t = \mu_t(y_0, \dots, y_t, v_0, \dots, v_{t-1})$. -/
abbrev ConeHistoryControlLaw (Y V : Type*) := ∀ t : ℕ, (Fin (t + 1) → Y) → (Fin t → V) → V

/-- Evaluates a history-dependent control law recursively into a `ConeControlLaw`. -/
def evalHistoryLaw {Y V : Type*} (μ : ConeHistoryControlLaw Y V) : ConeControlLaw Y V
  | t, ys => μ t ys fun j ↦ evalHistoryLaw μ j.val (fun k ↦ ys (Fin.castLE (by omega) k))

/-- One-step unfolding equation for `evalHistoryLaw`. -/
lemma evalHistoryLaw_apply {Y V : Type*} (μ : ConeHistoryControlLaw Y V)
    (t : ℕ) (ys : Fin (t + 1) → Y) :
    evalHistoryLaw μ t ys =
      μ t ys fun j ↦ evalHistoryLaw μ j.val (fun k ↦ ys (Fin.castLE (by omega) k)) := by
  rw [evalHistoryLaw]

/-- Along any prefix of length `T + 1`, `evalHistoryLaw μ` matches any control sequence `v`
satisfying `v t = μ t (y_0,...,y_t) (v_0,...,v_{t-1})`. -/
theorem evalHistoryLaw_eq {Y V : Type*} (μ : ConeHistoryControlLaw Y V)
    (y : ℕ → Y) (v : ℕ → V) {T : ℕ}
    (hv : ∀ t ≤ T, v t = μ t (fun k ↦ y k) (fun j ↦ v j)) :
    ∀ t ≤ T, evalHistoryLaw μ t (fun k ↦ y k) = v t := by
  intro t ht
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rw [evalHistoryLaw_apply]
    have hsub : (fun j : Fin t ↦ evalHistoryLaw μ j.val
        (fun k : Fin (j.val + 1) ↦ y (Fin.castLE (Nat.succ_le_of_lt j.isLt) k).val)) =
        fun j : Fin t ↦ v j.val :=
      funext fun j ↦ ih j.val j.isLt (Nat.le_trans j.isLt.le ht)
    change μ t (fun k ↦ y k) (fun j ↦ evalHistoryLaw μ j.val
        (fun k ↦ y (Fin.castLE (Nat.succ_le_of_lt j.isLt) k).val)) = v t
    rw [hsub, ← hv t ht]

/-- Compressed trajectory sum $z_t = \sum_{\tau=0}^{t-1} (y_\tau, \mu_\tau(y_0,\dots,y_\tau),
y_{\tau+1})$ in `ConeStepSpace Y V`. -/
def trajectorySum {Y V : Type*} [SeminormedAddCommGroup Y] [SeminormedAddCommGroup V]
    (μ : ConeControlLaw Y V) (y : ℕ → Y) : ℕ → ConeStepSpace Y V
  | 0 => 0
  | t + 1 => trajectorySum μ y t + mkStep (y t) (μ t (fun k ↦ y k)) (y (t + 1))

/-- Base value of `trajectorySum` at horizon `0`. -/
@[simp, grind =] lemma trajectorySum_zero {Y V : Type*} [SeminormedAddCommGroup Y]
    [SeminormedAddCommGroup V] (μ : ConeControlLaw Y V) (y : ℕ → Y) :
    trajectorySum μ y 0 = 0 := rfl

/-- Step recurrence of `trajectorySum`. -/
@[simp, grind =] lemma trajectorySum_succ {Y V : Type*} [SeminormedAddCommGroup Y]
    [SeminormedAddCommGroup V] (μ : ConeControlLaw Y V) (y : ℕ → Y) (t : ℕ) :
    trajectorySum μ y (t + 1) =
      trajectorySum μ y t + mkStep (y t) (μ t (fun k ↦ y k)) (y (t + 1)) := rfl

/-- Explicit `Finset.range` formula for `trajectorySum`. -/
theorem trajectorySum_eq_sum {Y V : Type*} [SeminormedAddCommGroup Y] [SeminormedAddCommGroup V]
    (μ : ConeControlLaw Y V) (y : ℕ → Y) (T : ℕ) :
    trajectorySum μ y T =
      ∑ t ∈ Finset.range T, mkStep (y t) (μ t (fun k ↦ y k)) (y (t + 1)) := by
  induction T with
  | zero => simp
  | succ t ih => rw [trajectorySum_succ, Finset.sum_range_succ, ih]

private lemma trajectorySum_congr {Y V : Type*} [SeminormedAddCommGroup Y]
    [SeminormedAddCommGroup V] (μ : ConeControlLaw Y V) {y₁ y₂ : ℕ → Y} {T : ℕ}
    (hy : ∀ k ≤ T, y₁ k = y₂ k) : trajectorySum μ y₁ T = trajectorySum μ y₂ T := by
  induction T with
  | zero => simp
  | succ t ih =>
    rw [trajectorySum_succ, trajectorySum_succ, ih (fun k hk ↦ hy k (Nat.le_succ_of_le hk)),
      hy t (Nat.le_succ t), hy (t + 1) le_rfl]
    have hfun : (fun k : Fin (t + 1) ↦ y₁ k.val) = fun k : Fin (t + 1) ↦ y₂ k.val :=
      funext fun k ↦ hy k.val (by have := k.isLt; omega)
    rw [hfun]

private lemma fin_sum_mkStep_eq_trajectorySum {Y V : Type*} [SeminormedAddCommGroup Y]
    [SeminormedAddCommGroup V] (μ : ConeControlLaw Y V) (y : ℕ → Y) (t : ℕ) :
    (∑ τ : Fin t, mkStep (y τ.castSucc.val) (μ τ.val (fun k ↦ y k)) (y τ.succ.val)) =
      trajectorySum μ y t := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, trajectorySum_succ, ← ih]
    simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last]

section ConeBounds

variable {Y V : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Linear expansion of `inner ℝ s (trajectorySum μ y T)` as a finite stage-cost sum. -/
theorem inner_trajectorySum (s : ConeStepSpace Y V) (μ : ConeControlLaw Y V)
    (y : ℕ → Y) (T : ℕ) :
    inner ℝ s (trajectorySum μ y T) =
      ∑ t ∈ Finset.range T, inner ℝ s (mkStep (y t) (μ t (fun k ↦ y k)) (y (t + 1))) := by
  rw [trajectorySum_eq_sum, inner_sum]

/-- Validity of a trajectory prefix `y` of horizon `T` under `μ`: `y 0 = 0` and at every stage
`t < T`, `(y t, μ t (y_0,...,y_t)) ∈ U` and `(y t, μ t (y_0,...,y_t), y (t + 1)) ∈ Vcone`. -/
def IsValidConePrefix (U : ProperCone ℝ (WithLp 2 (Y × V)))
    (Vcone : ProperCone ℝ (ConeStepSpace Y V)) (μ : ConeControlLaw Y V)
    (y : ℕ → Y) (T : ℕ) : Prop :=
  y 0 = 0 ∧ ∀ t < T,
    mkYV (y t) (μ t (fun k ↦ y k)) ∈ U ∧ mkStep (y t) (μ t (fun k ↦ y k)) (y (t + 1)) ∈ Vcone

/-- Definitional equality for `IsValidConePrefix`. -/
lemma isValidConePrefix_def (U : ProperCone ℝ (WithLp 2 (Y × V)))
    (Vcone : ProperCone ℝ (ConeStepSpace Y V)) (μ : ConeControlLaw Y V) (y : ℕ → Y) (T : ℕ) :
    IsValidConePrefix U Vcone μ y T = (y 0 = 0 ∧ ∀ t < T,
      mkYV (y t) (μ t (fun k ↦ y k)) ∈ U ∧ mkStep (y t) (μ t (fun k ↦ y k)) (y (t + 1)) ∈ Vcone) :=
  rfl

/-- Characterization of `IsValidConePrefix`. -/
@[simp, grind =] lemma isValidConePrefix_iff {U : ProperCone ℝ (WithLp 2 (Y × V))}
    {Vcone : ProperCone ℝ (ConeStepSpace Y V)} {μ : ConeControlLaw Y V} {y : ℕ → Y} {T : ℕ} :
    IsValidConePrefix U Vcone μ y T ↔ y 0 = 0 ∧ ∀ t < T,
      mkYV (y t) (μ t (fun k ↦ y k)) ∈ U ∧ mkStep (y t) (μ t (fun k ↦ y k)) (y (t + 1)) ∈ Vcone :=
  .rfl

/-- Prefix restriction monotonicity for `IsValidConePrefix`. -/
lemma isValidConePrefix_mono {U : ProperCone ℝ (WithLp 2 (Y × V))}
    {Vcone : ProperCone ℝ (ConeStepSpace Y V)} {μ : ConeControlLaw Y V}
    {y : ℕ → Y} {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) (h : IsValidConePrefix U Vcone μ y T₂) :
    IsValidConePrefix U Vcone μ y T₁ :=
  ⟨h.1, fun t ht ↦ h.2 t (lt_of_lt_of_le ht hT)⟩

/-- A control law `μ` is feasible on `(U, Vcone)` if for every valid prefix `y` of length `t`,
`(y t, μ t (y_0,...,y_t)) ∈ U`. -/
def IsFeasibleConeLaw (U : ProperCone ℝ (WithLp 2 (Y × V)))
    (Vcone : ProperCone ℝ (ConeStepSpace Y V)) (μ : ConeControlLaw Y V) : Prop :=
  ∀ (y : ℕ → Y) (t : ℕ), IsValidConePrefix U Vcone μ y t → mkYV (y t) (μ t (fun k ↦ y k)) ∈ U

/-- Definitional equality for `IsFeasibleConeLaw`. -/
lemma isFeasibleConeLaw_def (U : ProperCone ℝ (WithLp 2 (Y × V)))
    (Vcone : ProperCone ℝ (ConeStepSpace Y V)) (μ : ConeControlLaw Y V) :
    IsFeasibleConeLaw U Vcone μ = (∀ (y : ℕ → Y) (t : ℕ),
      IsValidConePrefix U Vcone μ y t → mkYV (y t) (μ t (fun k ↦ y k)) ∈ U) := rfl

/-- Characterization of `IsFeasibleConeLaw`. -/
@[simp, grind =] lemma isFeasibleConeLaw_iff {U : ProperCone ℝ (WithLp 2 (Y × V))}
    {Vcone : ProperCone ℝ (ConeStepSpace Y V)} {μ : ConeControlLaw Y V} :
    IsFeasibleConeLaw U Vcone μ ↔ ∀ (y : ℕ → Y) (t : ℕ),
      IsValidConePrefix U Vcone μ y t → mkYV (y t) (μ t (fun k ↦ y k)) ∈ U := .rfl

/-- Any sequence starting at `0` with transitions in `Vcone` yields valid finite prefixes under a
feasible control law `μ`. -/
theorem isValidConePrefix_of_forall_step {U : ProperCone ℝ (WithLp 2 (Y × V))}
    {Vcone : ProperCone ℝ (ConeStepSpace Y V)} {μ : ConeControlLaw Y V}
    (hfeas : IsFeasibleConeLaw U Vcone μ) {y : ℕ → Y} (hy₀ : y 0 = 0)
    (hstep : ∀ t : ℕ, mkStep (y t) (μ t (fun k ↦ y k)) (y (t + 1)) ∈ Vcone) :
    ∀ T : ℕ, IsValidConePrefix U Vcone μ y T := by
  intro T
  induction T with
  | zero => exact ⟨hy₀, fun _ ht ↦ absurd ht (Nat.not_lt_zero _)⟩
  | succ t ih =>
    refine ⟨hy₀, fun k hk ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
    · exact ih.2 k hk'
    · exact ⟨hfeas y k ih, hstep k⟩

/-- A control law `μ` satisfies the general conic cost bound for `(U, Vcone, S)` if `μ` is feasible
and `inner ℝ s (trajectorySum μ y T) ≤ 0` for every valid prefix `(y, T)` and every `s ∈ S`. -/
def SatisfiesConeCostBound (U : ProperCone ℝ (WithLp 2 (Y × V)))
    (Vcone : ProperCone ℝ (ConeStepSpace Y V)) (S : ProperCone ℝ (ConeStepSpace Y V))
    (μ : ConeControlLaw Y V) : Prop :=
  IsFeasibleConeLaw U Vcone μ ∧ ∀ (y : ℕ → Y) (T : ℕ),
    IsValidConePrefix U Vcone μ y T → ∀ s ∈ S, inner ℝ s (trajectorySum μ y T) ≤ 0

/-- Definitional equality for `SatisfiesConeCostBound`. -/
lemma satisfiesConeCostBound_def (U : ProperCone ℝ (WithLp 2 (Y × V)))
    (Vcone : ProperCone ℝ (ConeStepSpace Y V)) (S : ProperCone ℝ (ConeStepSpace Y V))
    (μ : ConeControlLaw Y V) :
    SatisfiesConeCostBound U Vcone S μ = (IsFeasibleConeLaw U Vcone μ ∧
      ∀ (y : ℕ → Y) (T : ℕ), IsValidConePrefix U Vcone μ y T →
        ∀ s ∈ S, inner ℝ s (trajectorySum μ y T) ≤ 0) := rfl

/-- Characterization of `SatisfiesConeCostBound`. -/
@[simp, grind =] lemma satisfiesConeCostBound_iff {U : ProperCone ℝ (WithLp 2 (Y × V))}
    {Vcone : ProperCone ℝ (ConeStepSpace Y V)} {S : ProperCone ℝ (ConeStepSpace Y V)}
    {μ : ConeControlLaw Y V} :
    SatisfiesConeCostBound U Vcone S μ ↔ IsFeasibleConeLaw U Vcone μ ∧
      ∀ (y : ℕ → Y) (T : ℕ), IsValidConePrefix U Vcone μ y T →
        ∀ s ∈ S, inner ℝ s (trajectorySum μ y T) ≤ 0 := .rfl

/-- Infinite-horizon specialization of `SatisfiesConeCostBound` along trajectories starting at `0`
with transitions in `Vcone`. -/
theorem satisfiesConeCostBound_forall_step {U : ProperCone ℝ (WithLp 2 (Y × V))}
    {Vcone : ProperCone ℝ (ConeStepSpace Y V)} {S : ProperCone ℝ (ConeStepSpace Y V)}
    {μ : ConeControlLaw Y V} (h : SatisfiesConeCostBound U Vcone S μ)
    {y : ℕ → Y} (hy₀ : y 0 = 0)
    (hstep : ∀ t : ℕ, mkStep (y t) (μ t (fun k ↦ y k)) (y (t + 1)) ∈ Vcone) :
    (∀ t : ℕ, mkYV (y t) (μ t (fun k ↦ y k)) ∈ U) ∧
      ∀ (T : ℕ) (s : ConeStepSpace Y V), s ∈ S → inner ℝ s (trajectorySum μ y T) ≤ 0 := by
  have hpref := isValidConePrefix_of_forall_step h.1 hy₀ hstep
  exact ⟨fun t ↦ h.1 y t (hpref t), fun T s hs ↦ h.2 y T (hpref T) s hs⟩

end ConeBounds

end ControlLaws

/-! ### Bellman value, Sion minimax swap, and repaired Theorem 1 -/

section BellmanTheory

variable {Y V : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Bellman dual support value $\sup_{q \in Q} \langle q, (z, y, v) \rangle$ over `Q`. -/
noncomputable def coneBellmanVal (Q : Set (ConeBellmanDual Y V))
    (z : ConeStepSpace Y V) (y : Y) (v : V) : ℝ :=
  sSup ((fun q ↦ inner ℝ q (mkBellman z y v)) '' Q)

/-- Definitional equality for `coneBellmanVal`. -/
lemma coneBellmanVal_def (Q : Set (ConeBellmanDual Y V)) :
    coneBellmanVal Q = fun z y v ↦ sSup ((fun q ↦ inner ℝ q (mkBellman z y v)) '' Q) := rfl

/-- Evaluation formula for `coneBellmanVal`. -/
@[simp, grind =] lemma coneBellmanVal_apply (Q : Set (ConeBellmanDual Y V))
    (z : ConeStepSpace Y V) (y : Y) (v : V) :
    coneBellmanVal Q z y v = sSup ((fun q ↦ inner ℝ q (mkBellman z y v)) '' Q) := rfl

/-- At `(0, 0, 0)`, `coneBellmanVal Q 0 0 0 = 0` for any nonempty set `Q`. -/
theorem coneBellmanVal_zero {Q : Set (ConeBellmanDual Y V)} (hQ : Q.Nonempty) :
    coneBellmanVal Q 0 0 0 = 0 := by
  rw [coneBellmanVal_apply]
  have himg : (fun q : ConeBellmanDual Y V ↦ inner ℝ q (mkBellman 0 (0 : Y) (0 : V))) '' Q =
      {0} := by
    ext r; simp only [mkBellman_zero, inner_zero_right, Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨hQ.some, hQ.some_mem, hr.symm⟩⟩
  rw [himg, csSup_singleton]

private lemma bddAbove_inner_mkBellman_image {Q : Set (ConeBellmanDual Y V)}
    (hQ_comp : IsCompact Q) (z : ConeStepSpace Y V) (y : Y) (v : V) :
    BddAbove ((fun q : ConeBellmanDual Y V ↦ inner ℝ q (mkBellman z y v)) '' Q) :=
  (hQ_comp.image_of_continuousOn (continuous_id.inner continuous_const).continuousOn).bddAbove

/-- Every `q ∈ Q` satisfies `inner ℝ q (mkBellman z y v) ≤ coneBellmanVal Q z y v` when `Q` is
compact. -/
lemma inner_le_coneBellmanVal {Q : Set (ConeBellmanDual Y V)} (hQ_comp : IsCompact Q)
    {q : ConeBellmanDual Y V} (hq : q ∈ Q) (z : ConeStepSpace Y V) (y : Y) (v : V) :
    inner ℝ q (mkBellman z y v) ≤ coneBellmanVal Q z y v :=
  le_csSup (bddAbove_inner_mkBellman_image hQ_comp z y v) ⟨q, hq, rfl⟩

/-- Characterization of `coneBellmanVal Q z y v ≤ c` for nonempty compact `Q`. -/
lemma coneBellmanVal_le_iff {Q : Set (ConeBellmanDual Y V)}
    (hQ_ne : Q.Nonempty) (hQ_comp : IsCompact Q) {z : ConeStepSpace Y V} {y : Y} {v : V} {c : ℝ} :
    coneBellmanVal Q z y v ≤ c ↔ ∀ q ∈ Q, inner ℝ q (mkBellman z y v) ≤ c := by
  rw [coneBellmanVal_apply]
  refine ⟨fun h q hq ↦ (inner_le_coneBellmanVal hQ_comp hq z y v).trans h, fun h ↦ ?_⟩
  refine csSup_le (hQ_ne.image _) ?_
  rintro _ ⟨q, hq, rfl⟩
  exact h q hq

/-- Continuity of `v ↦ coneBellmanVal Q z y v` when `Q` is nonempty and compact. -/
theorem continuous_coneBellmanVal {Q : Set (ConeBellmanDual Y V)}
    (hQ_ne : Q.Nonempty) (hQ_comp : IsCompact Q) (z : ConeStepSpace Y V) (y : Y) :
    Continuous (fun v : V ↦ coneBellmanVal Q z y v) := by
  obtain ⟨C, hC⟩ := hQ_comp.isBounded.exists_norm_le
  have hC0 : 0 ≤ C := (norm_nonneg hQ_ne.some).trans (hC hQ_ne.some hQ_ne.some_mem)
  rw [Metric.continuous_iff]
  intro v ε hε
  refine ⟨ε / (C + 1), div_pos hε (by linarith), fun {v'} hv' ↦ ?_⟩
  have hstep : ∀ u w : V, coneBellmanVal Q z y u - coneBellmanVal Q z y w ≤ C * dist u w := by
    intro u w
    rw [sub_le_iff_le_add', coneBellmanVal_le_iff hQ_ne hQ_comp]
    intro q hq
    have hdiff : inner ℝ q (mkBellman z y u) - inner ℝ q (mkBellman z y w) =
        inner ℝ q.snd.snd (u - w) := by
      rw [inner_mkBellman, inner_mkBellman, inner_sub_right]; ring
    have hqle : ‖q.snd.snd‖ ≤ C :=
      (WithLp.norm_snd_le _ q.snd).trans ((WithLp.norm_snd_le _ q).trans (hC q hq))
    have hbd : inner ℝ q.snd.snd (u - w) ≤ C * dist u w :=
      (real_inner_le_norm _ _).trans <|
        (mul_le_mul_of_nonneg_right hqle (norm_nonneg _)).trans_eq (by rw [dist_eq_norm])
    linarith [inner_le_coneBellmanVal hQ_comp hq z y w]
  have habs : dist (coneBellmanVal Q z y v') (coneBellmanVal Q z y v) ≤ C * dist v' v := by
    rw [Real.dist_eq, abs_le]
    have h2 := hstep v v'
    rw [dist_comm v v'] at h2
    exact ⟨by linarith, by linarith [hstep v' v]⟩
  calc dist (coneBellmanVal Q z y v') (coneBellmanVal Q z y v) ≤ C * dist v' v := habs
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hv'.le hC0
    _ < (C + 1) * (ε / (C + 1)) := by nlinarith [div_pos hε (by linarith : 0 < C + 1)]
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- Single-multiplier linear Bellman backup operator (`\label{eqn:linear}`) in `EReal`. -/
noncomputable def coneBellmanSingleBackup (U : ProperCone ℝ (WithLp 2 (Y × V)))
    (Vcone : ProperCone ℝ (ConeStepSpace Y V)) (q : ConeBellmanDual Y V)
    (z : ConeStepSpace Y V) (y : Y) (v : V) : EReal :=
  ⨆ ξ ∈ {ξ : Y | mkStep y v ξ ∈ Vcone}, ⨅ ν ∈ {ν : V | mkYV ξ ν ∈ U},
    (inner ℝ q (mkBellman (z + mkStep y v ξ) ξ ν) : EReal)

/-- Definitional equality for `coneBellmanSingleBackup`. -/
lemma coneBellmanSingleBackup_def (U : ProperCone ℝ (WithLp 2 (Y × V)))
    (Vcone : ProperCone ℝ (ConeStepSpace Y V)) (q : ConeBellmanDual Y V) :
    coneBellmanSingleBackup U Vcone q = fun z y v ↦
      ⨆ ξ ∈ {ξ : Y | mkStep y v ξ ∈ Vcone}, ⨅ ν ∈ {ν : V | mkYV ξ ν ∈ U},
        (inner ℝ q (mkBellman (z + mkStep y v ξ) ξ ν) : EReal) := rfl

/-- Evaluation formula for `coneBellmanSingleBackup`. -/
@[simp, grind =] lemma coneBellmanSingleBackup_apply (U : ProperCone ℝ (WithLp 2 (Y × V)))
    (Vcone : ProperCone ℝ (ConeStepSpace Y V)) (q : ConeBellmanDual Y V)
    (z : ConeStepSpace Y V) (y : Y) (v : V) :
    coneBellmanSingleBackup U Vcone q z y v =
      ⨆ ξ ∈ {ξ : Y | mkStep y v ξ ∈ Vcone}, ⨅ ν ∈ {ν : V | mkYV ξ ν ∈ U},
        (inner ℝ q (mkBellman (z + mkStep y v ξ) ξ ν) : EReal) := rfl

/-- One-step minimax Bellman operator over `coneBellmanVal Q` in `EReal`. -/
noncomputable def coneBellmanStep (Q : Set (ConeBellmanDual Y V))
    (U : ProperCone ℝ (WithLp 2 (Y × V))) (Vcone : ProperCone ℝ (ConeStepSpace Y V))
    (z : ConeStepSpace Y V) (y : Y) (v : V) : EReal :=
  ⨆ ξ ∈ {ξ : Y | mkStep y v ξ ∈ Vcone}, ⨅ ν ∈ {ν : V | mkYV ξ ν ∈ U},
    (coneBellmanVal Q (z + mkStep y v ξ) ξ ν : EReal)

/-- Definitional equality for `coneBellmanStep`. -/
lemma coneBellmanStep_def (Q : Set (ConeBellmanDual Y V))
    (U : ProperCone ℝ (WithLp 2 (Y × V))) (Vcone : ProperCone ℝ (ConeStepSpace Y V)) :
    coneBellmanStep Q U Vcone = fun z y v ↦
      ⨆ ξ ∈ {ξ : Y | mkStep y v ξ ∈ Vcone}, ⨅ ν ∈ {ν : V | mkYV ξ ν ∈ U},
        (coneBellmanVal Q (z + mkStep y v ξ) ξ ν : EReal) := rfl

/-- Evaluation formula for `coneBellmanStep`. -/
@[simp, grind =] lemma coneBellmanStep_apply (Q : Set (ConeBellmanDual Y V))
    (U : ProperCone ℝ (WithLp 2 (Y × V))) (Vcone : ProperCone ℝ (ConeStepSpace Y V))
    (z : ConeStepSpace Y V) (y : Y) (v : V) :
    coneBellmanStep Q U Vcone z y v =
      ⨆ ξ ∈ {ξ : Y | mkStep y v ξ ∈ Vcone}, ⨅ ν ∈ {ν : V | mkYV ξ ν ∈ U},
        (coneBellmanVal Q (z + mkStep y v ξ) ξ ν : EReal) := rfl

/-- Right-hand side of the dual Bellman operator (`\label{eqn:Bellman}`) in `EReal`. -/
noncomputable def coneBellmanRHS (Q : Set (ConeBellmanDual Y V))
    (U : ProperCone ℝ (WithLp 2 (Y × V))) (Vcone : ProperCone ℝ (ConeStepSpace Y V))
    (z : ConeStepSpace Y V) (y : Y) (v : V) : EReal :=
  ⨆ q ∈ Q, ⨆ ξ ∈ {ξ : Y | mkStep y v ξ ∈ Vcone}, ⨅ ν ∈ {ν : V | mkYV ξ ν ∈ U},
    (inner ℝ q (mkBellman (z + mkStep y v ξ) ξ ν) : EReal)

/-- Definitional equality for `coneBellmanRHS`. -/
lemma coneBellmanRHS_def (Q : Set (ConeBellmanDual Y V))
    (U : ProperCone ℝ (WithLp 2 (Y × V))) (Vcone : ProperCone ℝ (ConeStepSpace Y V)) :
    coneBellmanRHS Q U Vcone = fun z y v ↦
      ⨆ q ∈ Q, ⨆ ξ ∈ {ξ : Y | mkStep y v ξ ∈ Vcone}, ⨅ ν ∈ {ν : V | mkYV ξ ν ∈ U},
        (inner ℝ q (mkBellman (z + mkStep y v ξ) ξ ν) : EReal) := rfl

/-- Evaluation formula for `coneBellmanRHS`. -/
@[simp, grind =] lemma coneBellmanRHS_apply (Q : Set (ConeBellmanDual Y V))
    (U : ProperCone ℝ (WithLp 2 (Y × V))) (Vcone : ProperCone ℝ (ConeStepSpace Y V))
    (z : ConeStepSpace Y V) (y : Y) (v : V) :
    coneBellmanRHS Q U Vcone z y v =
      ⨆ q ∈ Q, ⨆ ξ ∈ {ξ : Y | mkStep y v ξ ∈ Vcone}, ⨅ ν ∈ {ν : V | mkYV ξ ν ∈ U},
        (inner ℝ q (mkBellman (z + mkStep y v ξ) ξ ν) : EReal) := rfl

/-- Expresses `coneBellmanRHS` as the supremum of `coneBellmanSingleBackup` over `q ∈ Q`. -/
theorem coneBellmanRHS_eq_iSup_singleBackup (Q : Set (ConeBellmanDual Y V))
    (U : ProperCone ℝ (WithLp 2 (Y × V))) (Vcone : ProperCone ℝ (ConeStepSpace Y V))
    (z : ConeStepSpace Y V) (y : Y) (v : V) :
    coneBellmanRHS Q U Vcone z y v = ⨆ q ∈ Q, coneBellmanSingleBackup U Vcone q z y v := rfl

private lemma ereal_coe_sSup_image {α : Type*} {s : Set α} {g : α → ℝ}
    (hs : s.Nonempty) (hbdd : BddAbove (g '' s)) :
    ((sSup (g '' s) : ℝ) : EReal) = ⨆ x ∈ s, (g x : EReal) := by
  apply le_antisymm
  · obtain ⟨x₀, hx₀⟩ := hs
    have hbot : (⨆ x ∈ s, (g x : EReal)) ≠ ⊥ :=
      (lt_of_lt_of_le (EReal.bot_lt_coe _) (le_iSup₂_of_le x₀ hx₀ le_rfl)).ne'
    obtain ⟨B, hB⟩ := hbdd
    have htop : (⨆ x ∈ s, (g x : EReal)) ≠ ⊤ :=
      (lt_of_le_of_lt (iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr (hB ⟨x, hx, rfl⟩))
        (EReal.coe_lt_top B)).ne
    have hM : (((⨆ x ∈ s, (g x : EReal)).toReal : ℝ) : EReal) = ⨆ x ∈ s, (g x : EReal) :=
      EReal.coe_toReal htop hbot
    rw [← hM]
    refine EReal.coe_le_coe_iff.mpr (csSup_le (Set.Nonempty.image g ⟨x₀, hx₀⟩) ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mp ((le_iSup₂_of_le x hx le_rfl).trans_eq hM.symm)
  · refine iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨x, hx, rfl⟩)

private lemma convex_slice_of_properCone (U : ProperCone ℝ (WithLp 2 (Y × V))) (ξ : Y) :
    Convex ℝ {ν : V | mkYV ξ ν ∈ U} := by
  intro ν₁ hν₁ ν₂ hν₂ a b ha hb hab
  have heq : mkYV ξ (a • ν₁ + b • ν₂) = a • mkYV ξ ν₁ + b • mkYV ξ ν₂ := by
    apply (WithLp.equiv 2 (Y × V)).injective
    ext <;> simp [← add_smul, hab]
  rw [Set.mem_ofPred_eq, heq]
  exact U.add_mem (U.smul_mem hν₁ ha) (U.smul_mem hν₂ hb)

/-- **Minimax swap for the conic Bellman operator (`\label{eqn:Bellman}`)**: whenever `Q` is
nonempty, compact, and convex, noncompact--compact Sion minimax duality swaps `⨆ q ∈ Q` and
`⨅ ν ∈ {ν | mkYV ξ ν ∈ U}` in `EReal`, yielding `coneBellmanStep = coneBellmanRHS`. -/
theorem coneBellmanStep_eq_coneBellmanRHS
    {Q : Set (ConeBellmanDual Y V)} {U : ProperCone ℝ (WithLp 2 (Y × V))}
    {Vcone : ProperCone ℝ (ConeStepSpace Y V)}
    (hQ_ne : Q.Nonempty) (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q)
    (z : ConeStepSpace Y V) (y : Y) (v : V) :
    coneBellmanStep Q U Vcone z y v = coneBellmanRHS Q U Vcone z y v := by
  rw [coneBellmanStep_apply, coneBellmanRHS_apply]
  let Sξ : Set Y := {ξ : Y | mkStep y v ξ ∈ Vcone}
  have hswap : (⨆ q ∈ Q, ⨆ ξ ∈ Sξ,
      ⨅ ν ∈ {ν : V | mkYV ξ ν ∈ U},
        (inner ℝ q (mkBellman (z + mkStep y v ξ) ξ ν) : EReal)) =
      ⨆ ξ ∈ Sξ, ⨆ q ∈ Q,
        ⨅ ν ∈ {ν : V | mkYV ξ ν ∈ U},
          (inner ℝ q (mkBellman (z + mkStep y v ξ) ξ ν) : EReal) :=
    le_antisymm
      (iSup₂_le fun q hq ↦ iSup₂_le fun ξ hξ ↦ le_iSup₂_of_le ξ hξ (le_iSup₂_of_le q hq le_rfl))
      (iSup₂_le fun ξ hξ ↦ iSup₂_le fun q hq ↦ le_iSup₂_of_le q hq (le_iSup₂_of_le ξ hξ le_rfl))
  rw [hswap]
  refine iSup_congr fun ξ ↦ iSup_congr fun _ ↦ ?_
  let w : ConeStepSpace Y V := z + mkStep y v ξ
  let Xξ : Set V := {ν : V | mkYV ξ ν ∈ U}
  have hXξ_conv : Convex ℝ Xξ := convex_slice_of_properCone U ξ
  have hval_eq : (⨅ ν ∈ Xξ, (coneBellmanVal Q w ξ ν : EReal)) =
      ⨅ ν ∈ Xξ, ⨆ q ∈ Q, (inner ℝ q (mkBellman w ξ ν) : EReal) :=
    iInf_congr fun ν ↦ iInf_congr fun _ ↦
      ereal_coe_sSup_image hQ_ne (bddAbove_inner_mkBellman_image hQ_comp w ξ ν)
  rw [hval_eq]
  refine (Optimization.iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn
    (L := fun ν q ↦ inner ℝ q (mkBellman w ξ ν)) hQ_ne hQ_conv hQ_comp
    (fun q _ ↦ (continuous_const.inner (continuous_mkBellman w ξ)).continuousOn)
    (fun q _ ↦ ?_) (fun ν _ ↦ (continuous_id.inner continuous_const).continuousOn)
    (fun ν _ ↦ ?_)).symm
  · let L : V →ₗ[ℝ] ℝ :=
      { toFun := fun ν ↦ inner ℝ q.snd.snd ν
        map_add' := fun _ _ ↦ inner_add_right _ _ _
        map_smul' := fun c _ ↦ inner_smul_right _ _ _ }
    have hfun : (fun ν : V ↦ inner ℝ q (mkBellman w ξ ν)) =
        fun ν ↦ L ν + (inner ℝ q.fst w + inner ℝ q.snd.fst ξ) := by
      ext ν; simp only [inner_mkBellman, L, LinearMap.coe_mk, AddHom.coe_mk]; ring
    rw [hfun]; exact (L.convexOn hXξ_conv).add (convexOn_const _ hXξ_conv)
  · let L : ConeBellmanDual Y V →ₗ[ℝ] ℝ :=
      { toFun := fun q ↦ inner ℝ q (mkBellman w ξ ν)
        map_add' := fun _ _ ↦ inner_add_left _ _ _
        map_smul' := fun c _ ↦ by rw [inner_smul_left, RCLike.conj_to_real]; rfl }
    exact L.concaveOn hQ_conv

end BellmanTheory

/-! ### Bellman feedback controller and sufficiency theorems -/

section FeedbackSufficiency

variable {Y V : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- State-compressed feedback selector $\eta(y, z) \in \arg\min_{v : (y,v) \in \mathcal{U}}
V_Q(z, y, v)$ selecting a minimizer via `Classical.choose` when the slice minimum is attained. -/
noncomputable def coneBellmanSelect (Q : Set (ConeBellmanDual Y V))
    (U : ProperCone ℝ (WithLp 2 (Y × V))) (z : ConeStepSpace Y V) (y : Y) : V :=
  @dite V (∃ v : V, mkYV y v ∈ U ∧
      ∀ v' : V, mkYV y v' ∈ U → coneBellmanVal Q z y v ≤ coneBellmanVal Q z y v')
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Definitional equality for `coneBellmanSelect`. -/
lemma coneBellmanSelect_def (Q : Set (ConeBellmanDual Y V))
    (U : ProperCone ℝ (WithLp 2 (Y × V))) (z : ConeStepSpace Y V) (y : Y) :
    coneBellmanSelect Q U z y =
      @dite V (∃ v : V, mkYV y v ∈ U ∧
          ∀ v' : V, mkYV y v' ∈ U → coneBellmanVal Q z y v ≤ coneBellmanVal Q z y v')
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

/-- Specification of `coneBellmanSelect`: whenever the infimum of `coneBellmanVal Q z y ·` over
`{v | mkYV y v ∈ U}` is attained, `coneBellmanSelect Q U z y` is feasible and attains it. -/
theorem coneBellmanSelect_spec {Q : Set (ConeBellmanDual Y V)}
    {U : ProperCone ℝ (WithLp 2 (Y × V))} {z : ConeStepSpace Y V} {y : Y}
    (h : ∃ v : V, mkYV y v ∈ U ∧
      ∀ v' : V, mkYV y v' ∈ U → coneBellmanVal Q z y v ≤ coneBellmanVal Q z y v') :
    mkYV y (coneBellmanSelect Q U z y) ∈ U ∧
      ∀ v' : V, mkYV y v' ∈ U →
        coneBellmanVal Q z y (coneBellmanSelect Q U z y) ≤ coneBellmanVal Q z y v' := by
  rw [coneBellmanSelect_def, dite_eq_left h]
  exact h.choose_spec

/-- History-form representation of the Bellman feedback controller
$v_t = \eta(y_t, \sum_{\tau=0}^{t-1} (y_\tau, v_\tau, y_{\tau+1}))$. -/
noncomputable def coneBellmanHistoryLaw (Q : Set (ConeBellmanDual Y V))
    (U : ProperCone ℝ (WithLp 2 (Y × V))) : ConeHistoryControlLaw Y V :=
  fun t ys vs ↦ coneBellmanSelect Q U
    (∑ τ : Fin t, mkStep (ys τ.castSucc) (vs τ) (ys τ.succ)) (ys (Fin.last t))

/-- Definitional equality for `coneBellmanHistoryLaw`. -/
lemma coneBellmanHistoryLaw_def (Q : Set (ConeBellmanDual Y V))
    (U : ProperCone ℝ (WithLp 2 (Y × V))) :
    coneBellmanHistoryLaw Q U = fun t ys vs ↦ coneBellmanSelect Q U
      (∑ τ : Fin t, mkStep (ys τ.castSucc) (vs τ) (ys τ.succ)) (ys (Fin.last t)) := rfl

/-- Evaluation formula for `coneBellmanHistoryLaw`. -/
@[simp, grind =] lemma coneBellmanHistoryLaw_apply (Q : Set (ConeBellmanDual Y V))
    (U : ProperCone ℝ (WithLp 2 (Y × V))) (t : ℕ) (ys : Fin (t + 1) → Y) (vs : Fin t → V) :
    coneBellmanHistoryLaw Q U t ys vs = coneBellmanSelect Q U
      (∑ τ : Fin t, mkStep (ys τ.castSucc) (vs τ) (ys τ.succ)) (ys (Fin.last t)) := rfl

/-- Causal Bellman feedback control law (`\label{eqn:controller}`) rolled out via
`evalHistoryLaw`. -/
noncomputable def coneBellmanFeedback (Q : Set (ConeBellmanDual Y V))
    (U : ProperCone ℝ (WithLp 2 (Y × V))) : ConeControlLaw Y V :=
  evalHistoryLaw (coneBellmanHistoryLaw Q U)

/-- Definitional equality for `coneBellmanFeedback`. -/
lemma coneBellmanFeedback_def (Q : Set (ConeBellmanDual Y V))
    (U : ProperCone ℝ (WithLp 2 (Y × V))) :
    coneBellmanFeedback Q U = evalHistoryLaw (coneBellmanHistoryLaw Q U) := rfl

/-- On any trajectory `y`, `coneBellmanFeedback Q U` evaluates `coneBellmanSelect Q U` at the
compressed state `(trajectorySum (coneBellmanFeedback Q U) y t, y t)`. -/
theorem coneBellmanFeedback_apply (Q : Set (ConeBellmanDual Y V))
    (U : ProperCone ℝ (WithLp 2 (Y × V))) (y : ℕ → Y) (t : ℕ) :
    coneBellmanFeedback Q U t (fun k ↦ y k) =
      coneBellmanSelect Q U (trajectorySum (coneBellmanFeedback Q U) y t) (y t) := by
  rw [coneBellmanFeedback_def, evalHistoryLaw_apply, coneBellmanHistoryLaw_apply]
  have hsum := fin_sum_mkStep_eq_trajectorySum (coneBellmanFeedback Q U) y t
  change coneBellmanSelect Q U (∑ τ : Fin t, mkStep (y τ.castSucc.val)
    (evalHistoryLaw (coneBellmanHistoryLaw Q U) τ.val (fun k ↦ y k)) (y τ.succ.val)) (y t) = _
  rw [← coneBellmanFeedback_def, hsum]

private lemma mem_cone_of_isValidConePrefix {X : ProperCone ℝ Y}
    {U : ProperCone ℝ (WithLp 2 (Y × V))} {Vcone : ProperCone ℝ (ConeStepSpace Y V)}
    (hVsub : Vcone ≤ U.prodLp X) {μ : ConeControlLaw Y V} {y : ℕ → Y} {t : ℕ}
    (hpref : IsValidConePrefix U Vcone μ y t) : y t ∈ X := by
  cases t with
  | zero => rw [hpref.1]; exact X.zero_mem
  | succ k => exact (ProperCone.mem_prodLp_iff.mp (hVsub (hpref.2 k (Nat.lt_succ_self k)).2)).2

/-- **Repaired Theorem 1, sufficiency (`(ii) => (i)`, `\label{thm:general}`)**: under compact
convexity of `Q`, containment of `S₀ × {0, 0}` for a cone-generating set `S₀` of `S`,
`∀ y ∈ X, ∃ v, (y, v) ∈ U`, `Vcone ≤ U.prodLp X`, the Bellman inequality on `U`, and attainment
of the step infimum on `X`, `coneBellmanFeedback Q U` satisfies `SatisfiesConeCostBound`. -/
theorem satisfiesConeCostBound_coneBellmanFeedback
    {X : ProperCone ℝ Y} {U : ProperCone ℝ (WithLp 2 (Y × V))}
    {Vcone S : ProperCone ℝ (ConeStepSpace Y V)}
    {S₀ : Set (ConeStepSpace Y V)} {Q : Set (ConeBellmanDual Y V)}
    (hQ_ne : Q.Nonempty) (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q)
    (hS₀_sub : ∀ s ∈ S₀, mkBellman s 0 0 ∈ Q)
    (hS₀_gen : ∀ z : ConeStepSpace Y V,
      (∀ s ∈ S₀, inner ℝ s z ≤ 0) → ∀ s ∈ S, inner ℝ s z ≤ 0)
    (hUX : ∀ y ∈ X, ∃ v : V, mkYV y v ∈ U) (hVsub : Vcone ≤ U.prodLp X)
    (hBellman : ∀ z y v, mkYV y v ∈ U →
      coneBellmanRHS Q U Vcone z y v ≤ (coneBellmanVal Q z y v : EReal))
    (hAtt : ∀ z y, y ∈ X → (∃ v : V, mkYV y v ∈ U) → ∃ v : V, mkYV y v ∈ U ∧
      ∀ v' : V, mkYV y v' ∈ U → coneBellmanVal Q z y v ≤ coneBellmanVal Q z y v') :
    SatisfiesConeCostBound U Vcone S (coneBellmanFeedback Q U) := by
  let μ := coneBellmanFeedback Q U
  have hfeas : IsFeasibleConeLaw U Vcone μ := by
    intro y t hpref
    have hyX := mem_cone_of_isValidConePrefix hVsub hpref
    rw [show μ t (fun k ↦ y k) = coneBellmanSelect Q U (trajectorySum μ y t) (y t) from
      coneBellmanFeedback_apply Q U y t]
    exact (coneBellmanSelect_spec (hAtt _ _ hyX (hUX (y t) hyX))).1
  have hval_nonpos : ∀ (y : ℕ → Y) (T : ℕ), IsValidConePrefix U Vcone μ y T →
      coneBellmanVal Q (trajectorySum μ y T) (y T) (μ T (fun k ↦ y k)) ≤ 0 := by
    intro y T
    induction T with
    | zero =>
      intro hpref
      have hy₀ : y 0 = 0 := hpref.1
      have hatt_0 := hAtt (trajectorySum μ y 0) (y 0)
        (by rw [hy₀]; exact X.zero_mem) (hUX (y 0) (by rw [hy₀]; exact X.zero_mem))
      have hspec := (coneBellmanSelect_spec hatt_0).2 0 (by rw [hy₀, mkYV_zero]; exact U.zero_mem)
      rw [show μ 0 (fun k ↦ y k) = coneBellmanSelect Q U (trajectorySum μ y 0) (y 0) from
        coneBellmanFeedback_apply Q U y 0]
      exact hspec.trans_eq (by rw [trajectorySum_zero, hy₀, coneBellmanVal_zero hQ_ne])
    | succ t ih =>
      intro hpref
      have ih_t := ih (isValidConePrefix_mono (Nat.le_succ t) hpref)
      have hstep_t := hpref.2 t (Nat.lt_succ_self t)
      have hBell := hBellman (trajectorySum μ y t) (y t) (μ t (fun k ↦ y k)) hstep_t.1
      rw [← coneBellmanStep_eq_coneBellmanRHS hQ_ne hQ_comp hQ_conv] at hBell
      have hy_next := mem_cone_of_isValidConePrefix hVsub hpref
      have hspec := coneBellmanSelect_spec
        (hAtt (trajectorySum μ y (t + 1)) (y (t + 1)) hy_next (hUX (y (t + 1)) hy_next))
      have hmin_le : (coneBellmanVal Q (trajectorySum μ y (t + 1)) (y (t + 1))
          (μ (t + 1) (fun k ↦ y k)) : EReal) ≤
          ⨅ ν ∈ {ν : V | mkYV (y (t + 1)) ν ∈ U},
            (coneBellmanVal Q (trajectorySum μ y (t + 1)) (y (t + 1)) ν : EReal) := by
        refine le_iInf₂ fun ν hν ↦ EReal.coe_le_coe_iff.mpr ?_
        rw [show μ (t + 1) (fun k ↦ y k) =
          coneBellmanSelect Q U (trajectorySum μ y (t + 1)) (y (t + 1)) from
          coneBellmanFeedback_apply Q U y (t + 1)]
        exact hspec.2 ν hν
      refine EReal.coe_le_coe_iff.mp (hmin_le.trans ?_)
      have hξ : (⨅ ν ∈ {ν : V | mkYV (y (t + 1)) ν ∈ U},
          (coneBellmanVal Q (trajectorySum μ y (t + 1)) (y (t + 1)) ν : EReal)) ≤
          (coneBellmanVal Q (trajectorySum μ y t) (y t) (μ t (fun k ↦ y k)) : EReal) := by
        rw [trajectorySum_succ]
        exact (le_iSup₂_of_le (y (t + 1)) hstep_t.2 le_rfl).trans hBell
      exact hξ.trans (EReal.coe_le_coe_iff.mpr ih_t)
  refine ⟨hfeas, fun y T hpref ↦ hS₀_gen (trajectorySum μ y T) fun s hs ↦ ?_⟩
  rw [show inner ℝ s (trajectorySum μ y T) =
      inner ℝ (mkBellman s 0 0) (mkBellman (trajectorySum μ y T) (y T) (μ T (fun k ↦ y k))) by
        simp]
  exact (inner_le_coneBellmanVal hQ_comp (hS₀_sub s hs) _ _ _).trans (hval_nonpos y T hpref)

/-- **Compact-slice specialization of sufficiency**: when `{v | mkYV y v ∈ U}` is compact for each
`y ∈ X`, continuity of `coneBellmanVal Q z y ·` yields attainment automatically. -/
theorem coneBellman_sufficiency_of_compact_slices
    {X : ProperCone ℝ Y} {U : ProperCone ℝ (WithLp 2 (Y × V))}
    {Vcone S : ProperCone ℝ (ConeStepSpace Y V)}
    {S₀ : Set (ConeStepSpace Y V)} {Q : Set (ConeBellmanDual Y V)}
    (hQ_ne : Q.Nonempty) (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q)
    (hS₀_sub : ∀ s ∈ S₀, mkBellman s 0 0 ∈ Q)
    (hS₀_gen : ∀ z : ConeStepSpace Y V,
      (∀ s ∈ S₀, inner ℝ s z ≤ 0) → ∀ s ∈ S, inner ℝ s z ≤ 0)
    (hUX : ∀ y ∈ X, ∃ v : V, mkYV y v ∈ U) (hVsub : Vcone ≤ U.prodLp X)
    (hU_comp : ∀ y ∈ X, IsCompact {v : V | mkYV y v ∈ U})
    (hBellman : ∀ z y v, mkYV y v ∈ U →
      coneBellmanRHS Q U Vcone z y v ≤ (coneBellmanVal Q z y v : EReal)) :
    SatisfiesConeCostBound U Vcone S (coneBellmanFeedback Q U) := by
  refine satisfiesConeCostBound_coneBellmanFeedback hQ_ne hQ_comp hQ_conv hS₀_sub hS₀_gen
    hUX hVsub hBellman fun z y hyX hne ↦ ?_
  have hcont : ContinuousOn (fun v : V ↦ coneBellmanVal Q z y v) {v : V | mkYV y v ∈ U} :=
    (continuous_coneBellmanVal hQ_ne hQ_comp z y).continuousOn
  obtain ⟨v, hv_mem, hv_min⟩ := (hU_comp y hyX).exists_isMinOn hne hcont
  exact ⟨v, hv_mem, fun v' hv' ↦ hv_min hv'⟩

private noncomputable def coneEpsBudget (ε : ℝ) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range t, ε / 2 ^ (k + 2)

private lemma coneEpsBudget_le {ε : ℝ} (hε : 0 < ε) (t : ℕ) : coneEpsBudget ε t ≤ ε := by
  have hsum : ∀ n : ℕ, (∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 2)) =
      1 / 2 - (1 / 2 : ℝ) ^ (n + 1) := by
    intro n; induction n with
    | zero => norm_num
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have heq : coneEpsBudget ε t = ε * ∑ k ∈ Finset.range t, (1 / 2 : ℝ) ^ (k + 2) := by
    rw [coneEpsBudget, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [div_eq_mul_inv, one_div, inv_pow]
  rw [heq, hsum t]
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (t + 1)]

private noncomputable def coneBellmanEpsSelect (Q : Set (ConeBellmanDual Y V))
    (U : ProperCone ℝ (WithLp 2 (Y × V))) (ε : ℝ) (t : ℕ)
    (z : ConeStepSpace Y V) (y : Y) : V :=
  @dite V (∃ v : V, mkYV y v ∈ U ∧ coneBellmanVal Q z y v ≤ coneEpsBudget ε (t + 1))
    (Classical.propDecidable _) (fun h ↦ h.choose)
    (fun _ ↦ @dite V (∃ v : V, mkYV y v ∈ U) (Classical.propDecidable _)
      (fun hne ↦ hne.choose) (fun _ ↦ 0))

private noncomputable def coneBellmanEpsHistoryLaw (Q : Set (ConeBellmanDual Y V))
    (U : ProperCone ℝ (WithLp 2 (Y × V))) (ε : ℝ) : ConeHistoryControlLaw Y V :=
  fun t ys vs ↦ coneBellmanEpsSelect Q U ε t
    (∑ τ : Fin t, mkStep (ys τ.castSucc) (vs τ) (ys τ.succ)) (ys (Fin.last t))

/-- **Approximate sufficiency without attainment on `U`**: dropping slice compactness and infimum
attainment on `U`, for every `ε > 0` there exists a causal feasible control law `μ` achieving
`inner ℝ s (trajectorySum μ y T) ≤ ε` at every valid prefix `(y, T)` and every `s ∈ S₀`. -/
theorem coneBellman_eps_sufficiency
    {X : ProperCone ℝ Y} {U : ProperCone ℝ (WithLp 2 (Y × V))}
    {Vcone : ProperCone ℝ (ConeStepSpace Y V)}
    {S₀ : Set (ConeStepSpace Y V)} {Q : Set (ConeBellmanDual Y V)}
    (hQ_ne : Q.Nonempty) (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q)
    (hS₀_sub : ∀ s ∈ S₀, mkBellman s 0 0 ∈ Q) (hUX : ∀ y ∈ X, ∃ v : V, mkYV y v ∈ U)
    (hVsub : Vcone ≤ U.prodLp X)
    (hBellman : ∀ z y v, mkYV y v ∈ U →
      coneBellmanRHS Q U Vcone z y v ≤ (coneBellmanVal Q z y v : EReal))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : ConeControlLaw Y V, IsFeasibleConeLaw U Vcone μ ∧
      ∀ (y : ℕ → Y) (T : ℕ), IsValidConePrefix U Vcone μ y T →
        ∀ s ∈ S₀, inner ℝ s (trajectorySum μ y T) ≤ ε := by
  classical
  let μ : ConeControlLaw Y V := evalHistoryLaw (coneBellmanEpsHistoryLaw Q U ε)
  have hμ_apply : ∀ (y : ℕ → Y) (t : ℕ),
      μ t (fun k ↦ y k) = coneBellmanEpsSelect Q U ε t (trajectorySum μ y t) (y t) := by
    intro y t
    change evalHistoryLaw (coneBellmanEpsHistoryLaw Q U ε) t (fun k ↦ y k) = _
    rw [evalHistoryLaw_apply, coneBellmanEpsHistoryLaw]
    have hsum := fin_sum_mkStep_eq_trajectorySum μ y t
    change coneBellmanEpsSelect Q U ε t (∑ τ : Fin t, mkStep (y τ.castSucc.val)
      (evalHistoryLaw (coneBellmanEpsHistoryLaw Q U ε) τ.val (fun k ↦ y k)) (y τ.succ.val))
      (y t) = _
    rw [show (∑ τ : Fin t, mkStep (y τ.castSucc.val)
      (evalHistoryLaw (coneBellmanEpsHistoryLaw Q U ε) τ.val (fun k ↦ y k)) (y τ.succ.val)) =
      trajectorySum μ y t from hsum]
  have hfeas : IsFeasibleConeLaw U Vcone μ := by
    intro y t hpref
    have hne := hUX (y t) (mem_cone_of_isValidConePrefix hVsub hpref)
    rw [hμ_apply y t, coneBellmanEpsSelect]
    by_cases h : ∃ v : V, mkYV (y t) v ∈ U ∧
        coneBellmanVal Q (trajectorySum μ y t) (y t) v ≤ coneEpsBudget ε (t + 1)
    · rw [dite_eq_left h]; exact h.choose_spec.1
    · rw [dite_eq_right h, dite_eq_left hne]; exact hne.choose_spec
  have hval_budget : ∀ (y : ℕ → Y) (T : ℕ), IsValidConePrefix U Vcone μ y T →
      coneBellmanVal Q (trajectorySum μ y T) (y T) (μ T (fun k ↦ y k)) ≤
        coneEpsBudget ε (T + 1) := by
    intro y T
    induction T with
    | zero =>
      intro hpref
      have hy₀ : y 0 = 0 := hpref.1
      have h0 : ∃ v : V, mkYV (y 0) v ∈ U ∧
          coneBellmanVal Q (trajectorySum μ y 0) (y 0) v ≤ coneEpsBudget ε 1 := by
        refine ⟨0, by rw [hy₀, mkYV_zero]; exact U.zero_mem, ?_⟩
        rw [trajectorySum_zero, hy₀, coneBellmanVal_zero hQ_ne, coneEpsBudget]
        simp only [Finset.sum_range_one]; positivity
      rw [hμ_apply y 0, coneBellmanEpsSelect, dite_eq_left h0]
      exact h0.choose_spec.2
    | succ t ih =>
      intro hpref
      have ih_t := ih (isValidConePrefix_mono (Nat.le_succ t) hpref)
      have hstep_t := hpref.2 t (Nat.lt_succ_self t)
      have hBell := hBellman (trajectorySum μ y t) (y t) (μ t (fun k ↦ y k)) hstep_t.1
      rw [← coneBellmanStep_eq_coneBellmanRHS hQ_ne hQ_comp hQ_conv] at hBell
      have hbud : coneEpsBudget ε (t + 2) = coneEpsBudget ε (t + 1) + ε / 2 ^ (t + 3) := by
        rw [coneEpsBudget, Finset.sum_range_succ, ← coneEpsBudget]
      have hlt : (⨅ ν ∈ {ν : V | mkYV (y (t + 1)) ν ∈ U},
          (coneBellmanVal Q (trajectorySum μ y (t + 1)) (y (t + 1)) ν : EReal)) <
          (coneEpsBudget ε (t + 2) : EReal) := by
        have hξ : (⨅ ν ∈ {ν : V | mkYV (y (t + 1)) ν ∈ U},
            (coneBellmanVal Q (trajectorySum μ y (t + 1)) (y (t + 1)) ν : EReal)) ≤
            (coneEpsBudget ε (t + 1) : EReal) := by
          rw [trajectorySum_succ]
          exact ((le_iSup₂_of_le (y (t + 1)) hstep_t.2 le_rfl).trans hBell).trans
            (EReal.coe_le_coe_iff.mpr ih_t)
        refine hξ.trans_lt (EReal.coe_lt_coe_iff.mpr ?_)
        rw [hbud]
        linarith [div_pos hε (by positivity : (0 : ℝ) < 2 ^ (t + 3))]
      rw [iInf_lt_iff] at hlt
      obtain ⟨ν, hltν⟩ := hlt
      have hν_mem : mkYV (y (t + 1)) ν ∈ U := by
        by_contra hnot
        have hinf : (⨅ (_ : ν ∈ {ν : V | mkYV (y (t + 1)) ν ∈ U}),
            (coneBellmanVal Q (trajectorySum μ y (t + 1)) (y (t + 1)) ν : EReal)) = ⊤ :=
          iInf_eq_top.mpr fun hmem ↦ False.elim (hnot hmem)
        rw [hinf] at hltν
        exact not_top_lt hltν
      have hν_mem' : ν ∈ {ν : V | mkYV (y (t + 1)) ν ∈ U} := hν_mem
      rw [iInf_pos hν_mem'] at hltν
      have h_ex : ∃ v : V, mkYV (y (t + 1)) v ∈ U ∧
          coneBellmanVal Q (trajectorySum μ y (t + 1)) (y (t + 1)) v ≤ coneEpsBudget ε (t + 2) :=
        ⟨ν, hν_mem, (EReal.coe_lt_coe_iff.mp hltν).le⟩
      rw [hμ_apply y (t + 1), coneBellmanEpsSelect, dite_eq_left h_ex]
      exact h_ex.choose_spec.2
  refine ⟨μ, hfeas, fun y T hpref s hs ↦ ?_⟩
  rw [show inner ℝ s (trajectorySum μ y T) =
      inner ℝ (mkBellman s 0 0) (mkBellman (trajectorySum μ y T) (y T) (μ T (fun k ↦ y k))) by
        simp]
  exact ((inner_le_coneBellmanVal hQ_comp (hS₀_sub s hs) _ _ _).trans
    (hval_budget y T hpref)).trans (coneEpsBudget_le hε (T + 1))

end FeedbackSufficiency

/-! ### Trajectory cost-to-go invariant and repaired converse `(i) => (ii)` -/

section FixedPointConverse

variable {Y V : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Cost-to-go dual invariant predicate under a causal control law `μ`: along every valid prefix
`(y, t)` under `μ`, `inner ℝ q (mkBellman (trajectorySum μ y t) (y t) (μ t (y_0,...,y_t))) ≤ 0`. -/
def IsCostToGoDual (U : ProperCone ℝ (WithLp 2 (Y × V)))
    (Vcone : ProperCone ℝ (ConeStepSpace Y V)) (μ : ConeControlLaw Y V)
    (q : ConeBellmanDual Y V) : Prop :=
  ∀ (y : ℕ → Y) (t : ℕ), IsValidConePrefix U Vcone μ y t →
    inner ℝ q (mkBellman (trajectorySum μ y t) (y t) (μ t (fun k ↦ y k))) ≤ 0

/-- Definitional equality for `IsCostToGoDual`. -/
lemma isCostToGoDual_def (U : ProperCone ℝ (WithLp 2 (Y × V)))
    (Vcone : ProperCone ℝ (ConeStepSpace Y V)) (μ : ConeControlLaw Y V) (q : ConeBellmanDual Y V) :
    IsCostToGoDual U Vcone μ q = (∀ (y : ℕ → Y) (t : ℕ), IsValidConePrefix U Vcone μ y t →
      inner ℝ q (mkBellman (trajectorySum μ y t) (y t) (μ t (fun k ↦ y k))) ≤ 0) := rfl

/-- Characterization of `IsCostToGoDual`. -/
@[simp, grind =] lemma isCostToGoDual_iff {U : ProperCone ℝ (WithLp 2 (Y × V))}
    {Vcone : ProperCone ℝ (ConeStepSpace Y V)} {μ : ConeControlLaw Y V} {q : ConeBellmanDual Y V} :
    IsCostToGoDual U Vcone μ q ↔ ∀ (y : ℕ → Y) (t : ℕ), IsValidConePrefix U Vcone μ y t →
      inner ℝ q (mkBellman (trajectorySum μ y t) (y t) (μ t (fun k ↦ y k))) ≤ 0 := .rfl

/-- Maximal proper cone of cost-to-go dual multipliers `q` satisfying `IsCostToGoDual`. -/
def costToGoCone (U : ProperCone ℝ (WithLp 2 (Y × V)))
    (Vcone : ProperCone ℝ (ConeStepSpace Y V)) (μ : ConeControlLaw Y V) :
    ProperCone ℝ (ConeBellmanDual Y V) where
  carrier := {q | IsCostToGoDual U Vcone μ q}
  add_mem' {a b} ha hb y t hpref := by
    rw [inner_add_left]; exact add_nonpos (ha y t hpref) (hb y t hpref)
  zero_mem' y t _ := by simp
  smul_mem' c {a} ha y t hpref := by
    change inner ℝ ((c : ℝ) • a) _ ≤ 0
    rw [inner_smul_left, RCLike.conj_to_real]
    exact mul_nonpos_of_nonneg_of_nonpos c.2 (ha y t hpref)
  isClosed' := by
    have hset : {q : ConeBellmanDual Y V | IsCostToGoDual U Vcone μ q} =
        ⋂ y : ℕ → Y, ⋂ t : ℕ, ⋂ _ : IsValidConePrefix U Vcone μ y t,
          {q | inner ℝ q (mkBellman (trajectorySum μ y t) (y t) (μ t (fun k ↦ y k))) ≤ 0} := by
      ext q; simp only [Set.mem_iInter, Set.mem_ofPred_eq, isCostToGoDual_iff]
    rw [hset]
    refine isClosed_iInter fun y ↦ isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦ ?_
    exact isClosed_le (continuous_id.inner continuous_const) continuous_const

/-- Definitional carrier equality for `costToGoCone`. -/
lemma costToGoCone_def (U : ProperCone ℝ (WithLp 2 (Y × V)))
    (Vcone : ProperCone ℝ (ConeStepSpace Y V)) (μ : ConeControlLaw Y V) :
    (costToGoCone U Vcone μ : Set (ConeBellmanDual Y V)) = {q | IsCostToGoDual U Vcone μ q} := rfl

/-- Membership in `costToGoCone` means `IsCostToGoDual`. -/
@[simp, grind =] lemma mem_costToGoCone_iff {U : ProperCone ℝ (WithLp 2 (Y × V))}
    {Vcone : ProperCone ℝ (ConeStepSpace Y V)} {μ : ConeControlLaw Y V}
    {q : ConeBellmanDual Y V} : q ∈ costToGoCone U Vcone μ ↔ IsCostToGoDual U Vcone μ q := .rfl

/-- Every multiplier `s ∈ S` embeds as `mkBellman s 0 0 ∈ costToGoCone U Vcone μ` when `μ`
satisfies `SatisfiesConeCostBound U Vcone S μ`. -/
theorem mkBellman_mem_costToGoCone_of_satisfies {U : ProperCone ℝ (WithLp 2 (Y × V))}
    {Vcone S : ProperCone ℝ (ConeStepSpace Y V)} {μ : ConeControlLaw Y V}
    (h : SatisfiesConeCostBound U Vcone S μ) {s : ConeStepSpace Y V} (hs : s ∈ S) :
    mkBellman s 0 0 ∈ costToGoCone U Vcone μ := fun y t hpref ↦ by simpa using h.2 y t hpref s hs

/-- Single-step linear Bellman backup nonpositivity along valid prefixes: for feasible `μ`,
`q ∈ costToGoCone U Vcone μ`, and any valid prefix `(y, t)`,
`coneBellmanSingleBackup U Vcone q (trajectorySum μ y t) (y t) (μ t (y_0,...,y_t)) ≤ 0`. -/
theorem isCostToGoDual_singleBackup_nonpos {U : ProperCone ℝ (WithLp 2 (Y × V))}
    {Vcone : ProperCone ℝ (ConeStepSpace Y V)} {μ : ConeControlLaw Y V}
    (hfeas : IsFeasibleConeLaw U Vcone μ) {q : ConeBellmanDual Y V}
    (hq : q ∈ costToGoCone U Vcone μ) {y : ℕ → Y} {t : ℕ}
    (hpref : IsValidConePrefix U Vcone μ y t) :
    coneBellmanSingleBackup U Vcone q (trajectorySum μ y t) (y t) (μ t (fun k ↦ y k)) ≤ 0 := by
  classical
  have hv_t : mkYV (y t) (μ t (fun k ↦ y k)) ∈ U := hfeas y t hpref
  rw [coneBellmanSingleBackup_apply]
  refine iSup₂_le fun ξ hξ ↦ ?_
  let y' : ℕ → Y := fun k ↦ if k = t + 1 then ξ else y k
  have hy'_le : ∀ k ≤ t, y' k = y k := fun k hk ↦ by
    simp [y', Nat.ne_of_lt (Nat.lt_succ_of_le hk)]
  have hy'_prefix : IsValidConePrefix U Vcone μ y' (t + 1) := by
    refine ⟨by rw [hy'_le 0 (Nat.zero_le t), hpref.1], fun k hk ↦ ?_⟩
    have hfun_k : (fun j : Fin (k + 1) ↦ y' j.val) = fun j : Fin (k + 1) ↦ y j.val :=
      funext fun j ↦ hy'_le j.val (by have := j.isLt; omega)
    rw [hy'_le k (by omega), hfun_k]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
    · rw [hy'_le (k + 1) hk']; exact hpref.2 k hk'
    · simpa [y'] using ⟨hv_t, hξ⟩
  have hν_mem : mkYV ξ (μ (t + 1) (fun k ↦ y' k)) ∈ U := by
    simpa [y'] using hfeas y' (t + 1) hy'_prefix
  have hsum_eq : trajectorySum μ y' (t + 1) =
      trajectorySum μ y t + mkStep (y t) (μ t (fun k ↦ y k)) ξ := by
    rw [trajectorySum_succ, trajectorySum_congr μ hy'_le, hy'_le t le_rfl]
    have hfun_t : (fun k : Fin (t + 1) ↦ y' k.val) = fun k : Fin (t + 1) ↦ y k.val :=
      funext fun k ↦ hy'_le k.val (by have := k.isLt; omega)
    simp [y', hfun_t]
  have hq_next : inner ℝ q (mkBellman (trajectorySum μ y t + mkStep (y t) (μ t (fun k ↦ y k)) ξ)
      ξ (μ (t + 1) (fun k ↦ y' k))) ≤ 0 := by
    have hq_raw := (mem_costToGoCone_iff.mp hq) y' (t + 1) hy'_prefix
    rw [hsum_eq] at hq_raw; simpa [y'] using hq_raw
  exact iInf₂_le_of_le (μ (t + 1) (fun k ↦ y' k)) hν_mem (EReal.coe_le_coe_iff.mpr hq_next)

/-- **Linear Bellman backup invariance (`\label{eqn:linear}`)**: if `μ` is feasible on `(U, Vcone)`,
`q` satisfies `IsCostToGoDual U Vcone μ q`, and `q'` is dominated on `U` by
`coneBellmanSingleBackup U Vcone q`, then `q'` also satisfies `IsCostToGoDual`. -/
theorem isCostToGoDual_of_linearBackup {U : ProperCone ℝ (WithLp 2 (Y × V))}
    {Vcone : ProperCone ℝ (ConeStepSpace Y V)} {μ : ConeControlLaw Y V}
    (hfeas : IsFeasibleConeLaw U Vcone μ) {q q' : ConeBellmanDual Y V}
    (hq : IsCostToGoDual U Vcone μ q)
    (hback : ∀ z y v, mkYV y v ∈ U →
      (inner ℝ q' (mkBellman z y v) : EReal) ≤ coneBellmanSingleBackup U Vcone q z y v) :
    IsCostToGoDual U Vcone μ q' := by
  intro y t hpref
  have hle := hback (trajectorySum μ y t) (y t) (μ t (fun k ↦ y k)) (hfeas y t hpref)
  exact EReal.coe_le_coe_iff.mp
    (hle.trans (isCostToGoDual_singleBackup_nonpos hfeas (mem_costToGoCone_iff.mpr hq) hpref))

/-- Membership invariance in `costToGoCone` under single-step Bellman backup domination: if `μ`
is feasible, `q ∈ costToGoCone U Vcone μ`, and `inner ℝ q' (mkBellman z y v)` is bounded by
`coneBellmanSingleBackup U Vcone q z y v` on `U`, then `q' ∈ costToGoCone U Vcone μ`. -/
theorem mem_costToGoCone_of_singleBackup_le {U : ProperCone ℝ (WithLp 2 (Y × V))}
    {Vcone : ProperCone ℝ (ConeStepSpace Y V)} {μ : ConeControlLaw Y V}
    (hfeas : IsFeasibleConeLaw U Vcone μ) {q q' : ConeBellmanDual Y V}
    (hq : q ∈ costToGoCone U Vcone μ)
    (hback : ∀ z y v, mkYV y v ∈ U →
      (inner ℝ q' (mkBellman z y v) : EReal) ≤ coneBellmanSingleBackup U Vcone q z y v) :
    q' ∈ costToGoCone U Vcone μ :=
  mem_costToGoCone_iff.mpr
    (isCostToGoDual_of_linearBackup hfeas (mem_costToGoCone_iff.mp hq) hback)

/-- **Theorem 1, converse (`(i) => (ii)`, `\label{thm:general}`)**: given a causal control law
`μ` satisfying `SatisfiesConeCostBound U Vcone S μ` and the linearity condition
`\eqref{eqn:linear}` on `K := costToGoCone U Vcone μ` whenever finite (and non-`⊤` on
`K.polar ∩ U`), `K` is a closed proper cone containing `S × {0, 0}`, keeps every valid trajectory
prefix in `K.polar`, satisfies `coneBellmanRHS K ≤ sup_{q ∈ K} ⟨q, (z, y, v)⟩` on `U`, and
achieves equality `= 0` at every `(z, y, v)` with `(y, v) ∈ U`, `(z, y, v) ∈ K.polar`, and
nonempty next-step slice `{ξ | mkStep y v ξ ∈ Vcone}`. -/
theorem coneBellman_fixedPoint_converse
    [CompleteSpace Y] [CompleteSpace V]
    {U : ProperCone ℝ (WithLp 2 (Y × V))} {Vcone S : ProperCone ℝ (ConeStepSpace Y V)}
    {μ : ConeControlLaw Y V}
    (hμ : SatisfiesConeCostBound U Vcone S μ)
    (hLin : ∀ q ∈ costToGoCone U Vcone μ,
      (∀ z y v, mkYV y v ∈ U → mkBellman z y v ∈ (costToGoCone U Vcone μ).polar →
        coneBellmanSingleBackup U Vcone q z y v ≠ ⊤) ∧
      ((∀ z y v, mkYV y v ∈ U → coneBellmanSingleBackup U Vcone q z y v = ⊥) ∨
        ∃ q' : ConeBellmanDual Y V,
          (∀ (y : ℕ → Y) (t : ℕ), IsValidConePrefix U Vcone μ y t →
            coneBellmanSingleBackup U Vcone q (trajectorySum μ y t) (y t)
              (μ t fun k ↦ y k) ≠ ⊥) ∧
          ∀ z y v, mkYV y v ∈ U →
            coneBellmanSingleBackup U Vcone q z y v ≠ ⊥ →
            coneBellmanSingleBackup U Vcone q z y v ≠ ⊤ →
            coneBellmanSingleBackup U Vcone q z y v = (inner ℝ q' (mkBellman z y v) : EReal))) :
    let K : ProperCone ℝ (ConeBellmanDual Y V) := costToGoCone U Vcone μ
    (fun s ↦ mkBellman s 0 0) '' (S : Set (ConeStepSpace Y V)) ⊆
        (K : Set (ConeBellmanDual Y V)) ∧
      (∀ (y : ℕ → Y) (t : ℕ), IsValidConePrefix U Vcone μ y t →
        mkBellman (trajectorySum μ y t) (y t) (μ t (fun k ↦ y k)) ∈ K.polar) ∧
      (∀ z y v, mkYV y v ∈ U →
        coneBellmanRHS (K : Set (ConeBellmanDual Y V)) U Vcone z y v ≤
          ⨆ q ∈ (K : Set (ConeBellmanDual Y V)), (inner ℝ q (mkBellman z y v) : EReal)) ∧
      (∀ z y v, mkYV y v ∈ U → mkBellman z y v ∈ K.polar →
        ({ξ : Y | mkStep y v ξ ∈ Vcone}).Nonempty →
        coneBellmanRHS (K : Set (ConeBellmanDual Y V)) U Vcone z y v = 0 ∧
          (⨆ q ∈ (K : Set (ConeBellmanDual Y V)), (inner ℝ q (mkBellman z y v) : EReal)) = 0) := by
  intro K
  have hS_sub : (fun s ↦ mkBellman s 0 0) '' (S : Set (ConeStepSpace Y V)) ⊆
      (K : Set (ConeBellmanDual Y V)) := by
    rintro _ ⟨s, hs, rfl⟩
    exact mkBellman_mem_costToGoCone_of_satisfies hμ hs
  have hPref_pol : ∀ (y : ℕ → Y) (t : ℕ), IsValidConePrefix U Vcone μ y t →
      mkBellman (trajectorySum μ y t) (y t) (μ t (fun k ↦ y k)) ∈ K.polar := by
    intro y t hpref
    rw [ProperCone.mem_polar_iff]
    intro q hq
    exact (mem_costToGoCone_iff.mp hq) y t hpref
  have hRHS_le : ∀ z y v, mkYV y v ∈ U →
      coneBellmanRHS (K : Set (ConeBellmanDual Y V)) U Vcone z y v ≤
        ⨆ q ∈ (K : Set (ConeBellmanDual Y V)), (inner ℝ q (mkBellman z y v) : EReal) := by
    intro z y v hv
    by_cases hpol : mkBellman z y v ∈ K.polar
    · rw [coneBellmanRHS_eq_iSup_singleBackup]
      refine iSup₂_le fun q hq ↦ ?_
      obtain ⟨hntop, hbot | ⟨q', hnbot, hlin⟩⟩ := hLin q hq
      · rw [hbot z y v hv]; exact bot_le
      · have hq'_mem : q' ∈ K := by
          rw [mem_costToGoCone_iff, isCostToGoDual_iff]
          intro y' t' hpref'
          have hv' := hμ.1 y' t' hpref'
          have h0 := isCostToGoDual_singleBackup_nonpos hμ.1 hq hpref'
          have hnt := lt_of_le_of_lt h0 (EReal.coe_lt_top 0)
          have heq := hlin (trajectorySum μ y' t') (y' t') (μ t' fun k ↦ y' k) hv'
            (hnbot y' t' hpref') hnt.ne
          exact EReal.coe_le_coe_iff.mp (heq.symm.le.trans h0)
        by_cases hbot_pt : coneBellmanSingleBackup U Vcone q z y v = ⊥
        · rw [hbot_pt]; exact bot_le
        · rw [hlin z y v hv hbot_pt (hntop z y v hv hpol)]
          exact le_iSup₂_of_le q' hq'_mem le_rfl
    · have htop : (⨆ q ∈ (K : Set (ConeBellmanDual Y V)),
          (inner ℝ q (mkBellman z y v) : EReal)) = ⊤ := by
        rw [ProperCone.mem_polar_iff] at hpol; push Not at hpol
        obtain ⟨q₀, hq₀, hpos⟩ := hpol
        rw [EReal.eq_top_iff_forall_lt]; intro r
        let c : ℝ := max 0 ((r + 1) / inner ℝ q₀ (mkBellman z y v))
        have hcq : c • q₀ ∈ K := K.smul_mem hq₀ (le_max_left _ _)
        have hlt : r < inner ℝ (c • q₀) (mkBellman z y v) := by
          rw [inner_smul_left, RCLike.conj_to_real]
          have hc1 : (r + 1) / inner ℝ q₀ (mkBellman z y v) ≤ c := le_max_right _ _
          have hmul := mul_le_mul_of_nonneg_right hc1 hpos.le
          rw [div_mul_cancel₀ _ hpos.ne'] at hmul
          linarith
        exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hlt) (le_iSup₂_of_le (c • q₀) hcq le_rfl)
      rw [htop]; exact le_top
  refine ⟨hS_sub, hPref_pol, hRHS_le, fun z y v hv hpol hξ_ne ↦ ?_⟩
  have hSup_eq : (⨆ q ∈ (K : Set (ConeBellmanDual Y V)),
      (inner ℝ q (mkBellman z y v) : EReal)) = 0 := by
    apply le_antisymm
    · refine iSup₂_le fun q hq ↦ ?_
      exact EReal.coe_le_coe_iff.mpr ((ProperCone.mem_polar_iff.mp hpol) q hq)
    · exact le_iSup₂_of_le (0 : ConeBellmanDual Y V) K.zero_mem (by simp)
  refine ⟨le_antisymm ((hRHS_le z y v hv).trans_eq hSup_eq) ?_, hSup_eq⟩
  rw [coneBellmanRHS_eq_iSup_singleBackup]
  refine le_trans ?_ (le_iSup₂_of_le (0 : ConeBellmanDual Y V) K.zero_mem le_rfl)
  rw [coneBellmanSingleBackup_apply]
  obtain ⟨ξ₀, hξ₀⟩ := hξ_ne
  refine le_trans ?_ (le_iSup₂_of_le ξ₀ hξ₀ le_rfl)
  exact le_iInf₂ fun ν _ ↦ by simp

end FixedPointConverse

end Papers.arxiv_2511_22758
