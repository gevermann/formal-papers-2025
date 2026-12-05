module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hòa T. Bùi and Alberto De Marchi, "Cutting plane methods with gradient-based heuristics",
arXiv:2511.00520 (v1), https://arxiv.org/abs/2511.00520v1. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2511_00520.ProjectedGradient

/-!
# Standard and Hybrid Cutting-Plane Algorithms (`arXiv:2511.00520v1`)

Formalization of Algorithms 1 and 2, Sections 1.1 and 3.1–3.2, and Table 1 of Hòa T. Bùi and
Alberto De Marchi, *Cutting plane methods with gradient-based heuristics*
(`main.tex`, `arXiv:2511.00520v1`):

- **Standard Cutting-Plane Method**: `CPMIter`, `cpmInit`, `IsCPMTerminated`,
  `IsCPMStep`, `IsCPMFiniteSeq`, finite termination bound `K ≤ X.ncard`, `ε`-optimality at
  termination, cut validity and non-optimal exclusion criteria, universal termination across
  arbitrary `CP(A)` solver oracles, and explicit `(NDP)` witnesses for Algorithm 1 return and
  oracle-update subscripts (`exists_cpm_return_xLB_nonoptimal_witness`,
  `exists_cpm_stalled_if_insert_prev_witness`).
- **Solver configurations**: `SolverConfig` and the five benchmark
  configurations `cpmConfig`, `pgmConfig`, `pgmTauConfig`, `pgmLBConfig`, `pgmTauLBConfig`.
- **Lower-bound cut condition (`\label{sec:cut_lower_bound}`, `\eqref{eq:LB_cuts_descent}`,
  Figure 1)**: `ShouldAddLBCut`, the convex descent consequence `¬ ShouldAddLBCut → f x⁺ < f xLB`,
  and the one-dimensional opposite-sides characterization around a minimizer.
- **Offset backtracking (`\label{sec:cut_offset}`, Algorithm 2)**: `IsOffsetSelected`, immediate
  `m = 0` offset feasibility when `κg ≤ 1`, and finite offset backtracking for arbitrary initial
  offset whenever the incumbent is not yet optimal.
- **Hybrid Cutting-Plane Scheme**: `HybridCPMIter`, `hybridCPMInit`,
  `IsHybridCPMTerminated`, `IsHybridCPMStepWith`, `IsHybridCPMStep`, `IsHybridCPMFiniteSeq`,
  recovery of Algorithm 1 under `cpmConfig`, step invariants, the single-step progress
  dichotomy, and finite-trace `ε`-optimality (potential-based finite termination and Algorithm 3
  coupling live in `HybridCPM.lean`).

## Main declarations

- `Papers.arxiv_2511_00520.CPMIter`, `Papers.arxiv_2511_00520.cpmInit`,
  `Papers.arxiv_2511_00520.IsCPMTerminated`, `Papers.arxiv_2511_00520.IsCPMStep`,
  `Papers.arxiv_2511_00520.IsCPMFiniteSeq`,
  `Papers.arxiv_2511_00520.forall_selector_cpm_finite_termination`,
  `Papers.arxiv_2511_00520.exists_cpm_finite_termination`,
  `Papers.arxiv_2511_00520.isCuttingPlaneFeasible_insert_of_convex`,
  `Papers.arxiv_2511_00520.not_isCuttingPlaneFeasible_insert_self_of_lt`,
  `Papers.arxiv_2511_00520.isCuttingPlaneOptimal_not_mem_oracle_of_lt`,
  `Papers.arxiv_2511_00520.exists_cpm_return_xLB_nonoptimal_witness`,
  `Papers.arxiv_2511_00520.exists_cpm_stalled_if_insert_prev_witness`.
- `Papers.arxiv_2511_00520.SolverConfig`, `Papers.arxiv_2511_00520.cpmConfig`,
  `Papers.arxiv_2511_00520.pgmConfig`, `Papers.arxiv_2511_00520.pgmTauConfig`,
  `Papers.arxiv_2511_00520.pgmLBConfig`, `Papers.arxiv_2511_00520.pgmTauLBConfig`.
- `Papers.arxiv_2511_00520.ShouldAddLBCut`,
  `Papers.arxiv_2511_00520.lt_of_not_shouldAddLBCut`,
  `Papers.arxiv_2511_00520.shouldAddLBCut_of_ordered_min_left`,
  `Papers.arxiv_2511_00520.shouldAddLBCut_of_ordered_min_right`.
- `Papers.arxiv_2511_00520.IsOffsetSelected`,
  `Papers.arxiv_2511_00520.isOffsetSelected_zero_of_isCuttingPlaneFeasible`,
  `Papers.arxiv_2511_00520.exists_isOffsetSelected_of_nonoptimal`.
- `Papers.arxiv_2511_00520.HybridCPMIter`, `Papers.arxiv_2511_00520.hybridCPMInit`,
  `Papers.arxiv_2511_00520.IsHybridCPMTerminated`,
  `Papers.arxiv_2511_00520.IsHybridCPMStepWith`,
  `Papers.arxiv_2511_00520.IsHybridCPMStep`, `Papers.arxiv_2511_00520.IsHybridCPMFiniteSeq`,
  `Papers.arxiv_2511_00520.isHybridCPMStep_iff_exists_with`,
  `Papers.arxiv_2511_00520.isHybridCPMStep_cpmConfig_iff`,
  `Papers.arxiv_2511_00520.IsHybridCPMStep.invariants`,
  `Papers.arxiv_2511_00520.IsHybridCPMStep.ub_lt_or_oracle_ssubset`,
  `Papers.arxiv_2511_00520.IsHybridCPMFiniteSeq.eps_optimal`.

## Source correspondence

- `main.tex` (Section 1.1 lines 101–103, Algorithm 1
  `\label{alg:cp}`, Algorithm 2 `\label{alg:BUI}`, Section 3.1 `\label{sec:cut_offset}`, Section 3.2
  `\label{sec:cut_lower_bound}` `\label{eq:LB_cuts_descent}`, Table 1 `\label{tab:solver_config}`).

## Formalization Notes

- Discrepancies documented in `README.md#formalization-notes`: Algorithm 1 termination return
  iterate (`line 113`, `exists_cpm_return_xLB_nonoptimal_witness`) and oracle-update index
  (`line 118`, `exists_cpm_stalled_if_insert_prev_witness`), alongside Section 1.1 (`Problem.lean`)
  and Appendix B (`TrustRegion.lean`). Algorithm 1 `line 110` also writes unbound `UB_k, LB_k`
  before the `for` loop (`0` is intended in `cpmInit`).
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace Papers.arxiv_2511_00520

/-! ### Standard cutting-plane method (Algorithm 1) -/

section StandardCPM

/-- State of the standard cutting-plane method (`CPM`): current cut oracle `oracle`, incumbent
feasible point `xUB`, upper bound `ub`, and lower bound `lb : WithBot ℝ` (initialized at `⊥`
representing `-∞`). -/
@[ext]
structure CPMIter (E : Type*) where
  /-- Current cutting-plane oracle `A_k`. -/
  oracle : Set E
  /-- Current best feasible point `x_{UB}^k`. -/
  xUB : E
  /-- Current upper bound `UB_k`. -/
  ub : ℝ
  /-- Current lower bound `LB_k` (`⊥` at `k = 0`). -/
  lb : WithBot ℝ

/-- Initial state at iteration `0` of the standard cutting-plane method from `x₀`
(`A₀ = {x₀}`, `UB₀ = f x₀`, `LB₀ = -∞`). -/
def cpmInit {E : Type*} (f : E → ℝ) (x₀ : E) : CPMIter E :=
  { oracle := {x₀}, xUB := x₀, ub := f x₀, lb := ⊥ }

lemma cpmInit_def {E : Type*} (f : E → ℝ) (x₀ : E) :
    cpmInit f x₀ = { oracle := {x₀}, xUB := x₀, ub := f x₀, lb := ⊥ } := rfl

@[simp, grind =]
lemma cpmInit_oracle {E : Type*} (f : E → ℝ) (x₀ : E) : (cpmInit f x₀).oracle = {x₀} := rfl

@[simp, grind =]
lemma cpmInit_xUB {E : Type*} (f : E → ℝ) (x₀ : E) : (cpmInit f x₀).xUB = x₀ := rfl

@[simp, grind =]
lemma cpmInit_ub {E : Type*} (f : E → ℝ) (x₀ : E) : (cpmInit f x₀).ub = f x₀ := rfl

@[simp, grind =]
lemma cpmInit_lb {E : Type*} (f : E → ℝ) (x₀ : E) : (cpmInit f x₀).lb = ⊥ := rfl

/-- Termination criterion `UB_k - LB_k ≤ ε` in the standard cutting-plane method. -/
def IsCPMTerminated {E : Type*} (ε : ℝ) (s : CPMIter E) : Prop :=
  ∃ θ : ℝ, s.lb = (θ : WithBot ℝ) ∧ s.ub - θ ≤ ε

lemma isCPMTerminated_def {E : Type*} (ε : ℝ) (s : CPMIter E) :
    IsCPMTerminated ε s = (∃ θ : ℝ, s.lb = (θ : WithBot ℝ) ∧ s.ub - θ ≤ ε) := rfl

@[simp, grind =]
lemma isCPMTerminated_iff {E : Type*} {ε : ℝ} {s : CPMIter E} :
    IsCPMTerminated ε s ↔ ∃ θ : ℝ, s.lb = (θ : WithBot ℝ) ∧ s.ub - θ ≤ ε := Iff.rfl

/-- At `k = 0`, `LB₀ = -∞`, so `IsCPMTerminated` is always false. -/
theorem not_isCPMTerminated_cpmInit {E : Type*} (f : E → ℝ) (x₀ : E) (ε : ℝ) :
    ¬ IsCPMTerminated ε (cpmInit f x₀) := by
  rintro ⟨θ, hbot, _⟩
  simp at hbot

section StandardCPMSteps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- If `(x, θ)` is optimal for `CP(A)` with `x ∈ A`, and `f` is convex and differentiable, then
`x` globally minimizes `f` over `X` and `θ = f x`. -/
theorem isMinOn_of_mem_oracle_isCuttingPlaneOptimal {f : E → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hdiff : Differentiable ℝ f) {X A : Set E}
    {x : E} {θ : ℝ} (hopt : IsCuttingPlaneOptimal f X A x θ) (hxA : x ∈ A) :
    IsMinOn f X x ∧ θ = f x := by
  have hge : f x ≤ θ := by
    simpa [tangentLinearization_self] using hopt.1.2 x hxA
  have hle : θ ≤ f x := cuttingPlaneOptimal_le_of_convex hconv hdiff hopt hopt.1.1
  have hθ : θ = f x := le_antisymm hle hge
  refine ⟨fun y hy ↦ ?_, hθ⟩
  exact hθ ▸ cuttingPlaneOptimal_le_of_convex hconv hdiff hopt hy

/-- Single outer step of the standard cutting-plane method: solve `CP(A_k)` for
`(x^{k+1}, θ_{k+1})`, update `A_{k+1} = A_k ∪ {x^{k+1}}`,
`UB_{k+1} = min(UB_k, f(x^{k+1}))`, and `LB_{k+1} = θ_{k+1}`. -/
def IsCPMStep (f : E → ℝ) (X : Set E) (s s' : CPMIter E) : Prop :=
  ∃ xNext ∈ X, ∃ θ : ℝ,
    IsCuttingPlaneOptimal f X s.oracle xNext θ ∧
    s'.oracle = insert xNext s.oracle ∧
    s'.lb = (θ : WithBot ℝ) ∧
    (f xNext ≤ s.ub → s'.xUB = xNext ∧ s'.ub = f xNext) ∧
    (¬ f xNext ≤ s.ub → s'.xUB = s.xUB ∧ s'.ub = s.ub)

lemma isCPMStep_def (f : E → ℝ) (X : Set E) (s s' : CPMIter E) :
    IsCPMStep f X s s' =
      (∃ xNext ∈ X, ∃ θ : ℝ,
        IsCuttingPlaneOptimal f X s.oracle xNext θ ∧
        s'.oracle = insert xNext s.oracle ∧
        s'.lb = (θ : WithBot ℝ) ∧
        (f xNext ≤ s.ub → s'.xUB = xNext ∧ s'.ub = f xNext) ∧
        (¬ f xNext ≤ s.ub → s'.xUB = s.xUB ∧ s'.ub = s.ub)) := rfl

@[simp, grind =]
lemma isCPMStep_iff {f : E → ℝ} {X : Set E} {s s' : CPMIter E} :
    IsCPMStep f X s s' ↔
      ∃ xNext ∈ X, ∃ θ : ℝ,
        IsCuttingPlaneOptimal f X s.oracle xNext θ ∧
        s'.oracle = insert xNext s.oracle ∧
        s'.lb = (θ : WithBot ℝ) ∧
        (f xNext ≤ s.ub → s'.xUB = xNext ∧ s'.ub = f xNext) ∧
        (¬ f xNext ≤ s.ub → s'.xUB = s.xUB ∧ s'.ub = s.ub) := Iff.rfl

/-- Invariants preserved by a single standard cutting-plane step: oracle inclusion, incumbent
feasibility, `ub = f xUB`, monotonicity of `ub`, and validity of the lower bound `lb`. -/
theorem IsCPMStep.invariants {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) {X : Set E} {s s' : CPMIter E}
    (hor : s.oracle ⊆ X) (hxub : s.xUB ∈ X) (hub : s.ub = f s.xUB)
    (hstep : IsCPMStep f X s s') :
    s'.oracle ⊆ X ∧ s'.xUB ∈ X ∧ s'.ub = f s'.xUB ∧ s'.ub ≤ s.ub ∧
      ∀ θ : ℝ, s'.lb = (θ : WithBot ℝ) → ∀ y ∈ X, θ ≤ f y := by
  rcases hstep with ⟨xNext, hxNext, θ, hopt, hor', hlb', hle_br, hgt_br⟩
  have hθ_le : ∀ y ∈ X, θ ≤ f y := fun y hy ↦ cuttingPlaneOptimal_le_of_convex hconv hdiff hopt hy
  have hor_sub' : s'.oracle ⊆ X := by
    rw [hor']
    exact Set.insert_subset_iff.mpr ⟨hxNext, hor⟩
  refine ⟨hor_sub', ?_, ?_, ?_, fun θ' hθ' y hy ↦ ?_⟩
  · by_cases hle : f xNext ≤ s.ub
    · rw [(hle_br hle).1]; exact hxNext
    · rw [(hgt_br hle).1]; exact hxub
  · by_cases hle : f xNext ≤ s.ub
    · rw [(hle_br hle).1, (hle_br hle).2]
    · rw [(hgt_br hle).1, (hgt_br hle).2, hub]
  · by_cases hle : f xNext ≤ s.ub
    · rw [(hle_br hle).2]; exact hle
    · rw [(hgt_br hle).2]
  · rw [hlb', WithBot.coe_inj] at hθ'
    rw [← hθ']
    exact hθ_le y hy

/-- If a cutting-plane step has not yet terminated (`¬ IsCPMTerminated ε s'`), then the new cut
point `xNext` was not already in `s.oracle`, so `s.oracle ⊂ s'.oracle`. -/
theorem IsCPMStep.oracle_ssubset_of_not_terminated {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) {X : Set E} {ε : ℝ} (hε : 0 < ε) {s s' : CPMIter E}
    (hstep : IsCPMStep f X s s') (hnot : ¬ IsCPMTerminated ε s') :
    s.oracle ⊂ s'.oracle := by
  rcases hstep with ⟨xNext, _, θ, hopt, hor', hlb', hle_br, hgt_br⟩
  have hx_not : xNext ∉ s.oracle := by
    intro hx_in
    obtain ⟨_, hθ⟩ := isMinOn_of_mem_oracle_isCuttingPlaneOptimal hconv hdiff hopt hx_in
    have hub_le : s'.ub ≤ θ := by
      rw [hθ]
      by_cases hle : f xNext ≤ s.ub
      · rw [(hle_br hle).2]
      · rw [(hgt_br hle).2]
        exact le_of_not_ge hle
    exact hnot ⟨θ, hlb', by linarith⟩
  rw [hor']
  exact Set.ssubset_insert hx_not

/-- Finite execution trace of the standard cutting-plane method of length `K` from `x₀`. -/
def IsCPMFiniteSeq (f : E → ℝ) (X : Set E) (ε : ℝ) (x₀ : E) (s : ℕ → CPMIter E) (K : ℕ) :
    Prop :=
  s 0 = cpmInit f x₀ ∧
    (∀ k < K, ¬ IsCPMTerminated ε (s k) ∧ IsCPMStep f X (s k) (s (k + 1))) ∧
    IsCPMTerminated ε (s K)

lemma isCPMFiniteSeq_def (f : E → ℝ) (X : Set E) (ε : ℝ) (x₀ : E) (s : ℕ → CPMIter E) (K : ℕ) :
    IsCPMFiniteSeq f X ε x₀ s K =
      (s 0 = cpmInit f x₀ ∧
        (∀ k < K, ¬ IsCPMTerminated ε (s k) ∧ IsCPMStep f X (s k) (s (k + 1))) ∧
        IsCPMTerminated ε (s K)) := rfl

@[simp, grind =]
lemma isCPMFiniteSeq_iff {f : E → ℝ} {X : Set E} {ε : ℝ} {x₀ : E} {s : ℕ → CPMIter E}
    {K : ℕ} :
    IsCPMFiniteSeq f X ε x₀ s K ↔
      s 0 = cpmInit f x₀ ∧
        (∀ k < K, ¬ IsCPMTerminated ε (s k) ∧ IsCPMStep f X (s k) (s (k + 1))) ∧
        IsCPMTerminated ε (s K) := Iff.rfl

/-- State invariants along a finite cutting-plane execution trace. -/
theorem IsCPMFiniteSeq.invariants {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) {X : Set E} {ε : ℝ} {x₀ : E} (hx₀ : x₀ ∈ X)
    {s : ℕ → CPMIter E} {K : ℕ} (hseq : IsCPMFiniteSeq f X ε x₀ s K) :
    ∀ k ≤ K, (s k).oracle ⊆ X ∧ (s k).xUB ∈ X ∧ (s k).ub = f (s k).xUB ∧
      ∀ θ : ℝ, (s k).lb = (θ : WithBot ℝ) → ∀ y ∈ X, θ ≤ f y := by
  intro k hk
  induction k with
  | zero =>
    rw [hseq.1]
    refine ⟨Set.singleton_subset_iff.mpr hx₀, hx₀, rfl, fun θ hbot _ _ ↦ ?_⟩
    simp at hbot
  | succ k ih =>
    have hk_lt : k < K := Nat.lt_of_succ_le hk
    obtain ⟨hor, hxub, hub, _⟩ := ih hk_lt.le
    obtain ⟨hor', hxub', hub', _, hlb'⟩ :=
      (hseq.2.1 k hk_lt).2.invariants hconv hdiff hor hxub hub
    exact ⟨hor', hxub', hub', hlb'⟩

/-- `ε`-optimality at termination of `IsCPMFiniteSeq`: `(s K).xUB ∈ X` and
`f ((s K).xUB) ≤ f y + ε` for all `y ∈ X`. -/
theorem IsCPMFiniteSeq.eps_optimal {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) {X : Set E} {ε : ℝ} {x₀ : E} (hx₀ : x₀ ∈ X)
    {s : ℕ → CPMIter E} {K : ℕ} (hseq : IsCPMFiniteSeq f X ε x₀ s K) :
    (s K).xUB ∈ X ∧ ∀ y ∈ X, f ((s K).xUB) ≤ f y + ε := by
  obtain ⟨_, hxub, hub, hlb⟩ := hseq.invariants hconv hdiff hx₀ K le_rfl
  rcases hseq.2.2 with ⟨θ, hθ, hgap⟩
  refine ⟨hxub, fun y hy ↦ ?_⟩
  have hθ_le : θ ≤ f y := hlb θ hθ y hy
  linarith

/-- Universal finite iteration bound `K ≤ X.ncard` for every `IsCPMFiniteSeq` on a finite set
`X`. -/
theorem IsCPMFiniteSeq.le_ncard {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) {X : Set E} (hXfin : X.Finite) {ε : ℝ} (hε : 0 < ε)
    {x₀ : E} (hx₀ : x₀ ∈ X) {s : ℕ → CPMIter E} {K : ℕ}
    (hseq : IsCPMFiniteSeq f X ε x₀ s K) :
    K ≤ X.ncard := by
  have hKpos : 0 < K := by
    by_contra hK0
    have hKz : K = 0 := Nat.eq_zero_of_not_pos hK0
    have hterm0 := hseq.2.2
    rw [hKz, hseq.1] at hterm0
    exact not_isCPMTerminated_cpmInit f x₀ ε hterm0
  have hcard_step : ∀ k ≤ K - 1, k + 1 ≤ (s k).oracle.ncard := fun k hk ↦ by
    induction k with
    | zero => rw [hseq.1, cpmInit_oracle, Set.ncard_singleton]
    | succ m ih =>
      have hm_lt : m < K - 1 := Nat.lt_of_succ_le hk
      have hm_ltK : m < K := lt_of_lt_of_le hm_lt (Nat.sub_le K 1)
      have hm1_ltK : m + 1 < K := by omega
      have hss := (hseq.2.1 m hm_ltK).2.oracle_ssubset_of_not_terminated hconv hdiff hε
        (hseq.2.1 (m + 1) hm1_ltK).1
      have hfin_m1 : (s (m + 1)).oracle.Finite :=
        hXfin.subset (hseq.invariants hconv hdiff hx₀ (m + 1) hm1_ltK.le).1
      have hlt_card : (s m).oracle.ncard < (s (m + 1)).oracle.ncard :=
        Set.ncard_lt_ncard hss hfin_m1
      have ih_m := ih hm_lt.le
      omega
  have hle_last := hcard_step (K - 1) le_rfl
  have hor_sub : (s (K - 1)).oracle ⊆ X :=
    (hseq.invariants hconv hdiff hx₀ (K - 1) (Nat.sub_le K 1)).1
  have hle_X : (s (K - 1)).oracle.ncard ≤ X.ncard := Set.ncard_le_ncard hor_sub hXfin
  omega

/-- **Universal finite termination and `ε`-optimality of the standard cutting-plane method** across
all `CP(A)` solver selection rules `cpSolve`. -/
theorem forall_selector_cpm_finite_termination {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) {X : Set E} (hXfin : X.Finite) {ε : ℝ} (hε : 0 < ε)
    {x₀ : E} (hx₀ : x₀ ∈ X) (cpSolve : Set E → E × ℝ)
    (hsolve : ∀ A : Set E, A ⊆ X → A.Finite → A.Nonempty →
      IsCuttingPlaneOptimal f X A (cpSolve A).1 (cpSolve A).2) :
    ∃ (K : ℕ) (s : ℕ → CPMIter E),
      1 ≤ K ∧ K ≤ X.ncard ∧ IsCPMFiniteSeq f X ε x₀ s K ∧
      (s K).xUB ∈ X ∧ ∀ y ∈ X, f ((s K).xUB) ≤ f y + ε := by
  classical
  let stepFn : CPMIter E → CPMIter E := fun st ↦
    let res := cpSolve st.oracle
    { oracle := insert res.1 st.oracle
      xUB := if f res.1 ≤ st.ub then res.1 else st.xUB
      ub := if f res.1 ≤ st.ub then f res.1 else st.ub
      lb := (res.2 : WithBot ℝ) }
  let s : ℕ → CPMIter E := Nat.rec (cpmInit f x₀) fun _ cur ↦ stepFn cur
  have hmkStep : ∀ k : ℕ, (s k).oracle ⊆ X → (s k).oracle.Finite → (s k).oracle.Nonempty →
      IsCPMStep f X (s k) (s (k + 1)) := fun k hor hfin hne ↦ by
    have hopt := hsolve (s k).oracle hor hfin hne
    refine ⟨(cpSolve (s k).oracle).1, hopt.1.1, (cpSolve (s k).oracle).2, hopt, rfl, rfl,
      fun hle ↦ ?_, fun hgt ↦ ?_⟩
    · change ((if f (cpSolve (s k).oracle).1 ≤ (s k).ub then (cpSolve (s k).oracle).1 else
        (s k).xUB) = (cpSolve (s k).oracle).1) ∧
        ((if f (cpSolve (s k).oracle).1 ≤ (s k).ub then f (cpSolve (s k).oracle).1 else
          (s k).ub) = f (cpSolve (s k).oracle).1)
      split_ifs
      exact ⟨rfl, rfl⟩
    · change ((if f (cpSolve (s k).oracle).1 ≤ (s k).ub then (cpSolve (s k).oracle).1 else
        (s k).xUB) = (s k).xUB) ∧
        ((if f (cpSolve (s k).oracle).1 ≤ (s k).ub then f (cpSolve (s k).oracle).1 else
          (s k).ub) = (s k).ub)
      split_ifs
      exact ⟨rfl, rfl⟩
  have hstep_inv : ∀ k : ℕ, (s k).oracle ⊆ X ∧ (s k).oracle.Finite ∧ (s k).oracle.Nonempty ∧
      (s k).xUB ∈ X ∧ (s k).ub = f (s k).xUB ∧ IsCPMStep f X (s k) (s (k + 1)) := fun k ↦ by
    induction k with
    | zero =>
      have h0 : (s 0).oracle ⊆ X := Set.singleton_subset_iff.mpr hx₀
      have hf0 : (s 0).oracle.Finite := Set.finite_singleton x₀
      have hn0 : (s 0).oracle.Nonempty := Set.singleton_nonempty x₀
      exact ⟨h0, hf0, hn0, hx₀, rfl, hmkStep 0 h0 hf0 hn0⟩
    | succ k ih =>
      rcases ih with ⟨hor, _, hne, hxub, hub, hstepk⟩
      obtain ⟨hor', hxub', hub', _, _⟩ := hstepk.invariants hconv hdiff hor hxub hub
      have hfin' : (s (k + 1)).oracle.Finite := hXfin.subset hor'
      have hne' : (s (k + 1)).oracle.Nonempty := by
        rcases hstepk with ⟨_, _, _, _, hins, _, _⟩
        exact hne.mono (hins ▸ Set.subset_insert _ _)
      exact ⟨hor', hfin', hne', hxub', hub', hmkStep (k + 1) hor' hfin' hne'⟩
  have hex : ∃ K : ℕ, IsCPMTerminated ε (s K) := by
    by_contra hnever
    push Not at hnever
    have hcard_grow : ∀ k : ℕ, k + 1 ≤ (s k).oracle.ncard := fun k ↦ by
      induction k with
      | zero => simp [s]
      | succ m ih =>
        have hss := (hstep_inv m).2.2.2.2.2.oracle_ssubset_of_not_terminated hconv hdiff hε
          (hnever (m + 1))
        have hlt := Set.ncard_lt_ncard hss (hstep_inv (m + 1)).2.1
        omega
    have hle := hcard_grow X.ncard
    have hleX : (s X.ncard).oracle.ncard ≤ X.ncard :=
      Set.ncard_le_ncard (hstep_inv X.ncard).1 hXfin
    omega
  let K : ℕ := Nat.find hex
  have hseq : IsCPMFiniteSeq f X ε x₀ s K :=
    ⟨rfl, fun k hk ↦ ⟨Nat.find_min hex hk, (hstep_inv k).2.2.2.2.2⟩, Nat.find_spec hex⟩
  have hKpos : 1 ≤ K := by
    by_contra hlt
    have hKz : K = 0 := by omega
    have hterm := Nat.find_spec hex
    change IsCPMTerminated ε (s K) at hterm
    rw [hKz] at hterm
    exact not_isCPMTerminated_cpmInit f x₀ ε hterm
  obtain ⟨hxub, heps⟩ := hseq.eps_optimal hconv hdiff hx₀
  exact ⟨K, s, hKpos, hseq.le_ncard hconv hdiff hXfin hε hx₀, hseq, hxub, heps⟩

/-- Finite termination and `ε`-optimality of the standard cutting-plane method on any finite set
`X`. -/
theorem exists_cpm_finite_termination {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) {X : Set E} (hXfin : X.Finite) {ε : ℝ} (hε : 0 < ε)
    {x₀ : E} (hx₀ : x₀ ∈ X) :
    ∃ (K : ℕ) (s : ℕ → CPMIter E),
      1 ≤ K ∧ K ≤ X.ncard ∧ IsCPMFiniteSeq f X ε x₀ s K ∧
      (s K).xUB ∈ X ∧ ∀ y ∈ X, f ((s K).xUB) ≤ f y + ε := by
  classical
  let cpSolve : Set E → E × ℝ := fun A ↦
    if h : A.Finite ∧ A.Nonempty then
      ( (exists_isCuttingPlaneOptimal f hXfin ⟨x₀, hx₀⟩ h.1 h.2).choose,
        (exists_isCuttingPlaneOptimal f hXfin ⟨x₀, hx₀⟩ h.1 h.2).choose_spec.2.choose )
    else (x₀, 0)
  have hsolve : ∀ A : Set E, A ⊆ X → A.Finite → A.Nonempty →
      IsCuttingPlaneOptimal f X A (cpSolve A).1 (cpSolve A).2 := fun A _ hAfin hAne ↦ by
    have hcp : cpSolve A =
        ( (exists_isCuttingPlaneOptimal f hXfin ⟨x₀, hx₀⟩ hAfin hAne).choose,
          (exists_isCuttingPlaneOptimal f hXfin ⟨x₀, hx₀⟩ hAfin hAne).choose_spec.2.choose ) := by
      dsimp only [cpSolve]
      split_ifs with h
      · rfl
      · exact absurd ⟨hAfin, hAne⟩ h
    rw [hcp]
    exact (exists_isCuttingPlaneOptimal f hXfin ⟨x₀, hx₀⟩ hAfin hAne).choose_spec.2.choose_spec
  exact forall_selector_cpm_finite_termination hconv hdiff hXfin hε hx₀ cpSolve hsolve

/-- Cut validity: for convex differentiable `f`, adding a cut at `xₐ` preserves cutting-plane
feasibility of `(y, f y)` for every `y ∈ X` (in particular any global minimizer `(x*, f x*)`). -/
theorem isCuttingPlaneFeasible_insert_of_convex {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) {X A : Set E} (xₐ : E) {y : E} (hy : y ∈ X) :
    IsCuttingPlaneFeasible f X (insert xₐ A) y (f y) :=
  isCuttingPlaneFeasible_self_of_convex hconv hdiff hy

/-- Non-optimal point exclusion: adding a tangent cut at `xₐ` eliminates `(xₐ, θ)` from
`CP(insert xₐ A)` whenever `θ < f xₐ`. -/
theorem not_isCuttingPlaneFeasible_insert_self_of_lt {f : E → ℝ} {X A : Set E} {xₐ : E} {θ : ℝ}
    (hlt : θ < f xₐ) :
    ¬ IsCuttingPlaneFeasible f X (insert xₐ A) xₐ θ := by
  intro ⟨_, hcuts⟩
  have hle := hcuts xₐ (Set.mem_insert xₐ A)
  rw [tangentLinearization_self] at hle
  linarith

/-- If an optimal cutting-plane iterate `(xLB, θ)` has strict gap `θ < f xLB`, then `xLB ∉ A`,
so inserting `xLB` strictly enlarges the oracle and excludes `(xLB, θ)`. -/
theorem isCuttingPlaneOptimal_not_mem_oracle_of_lt {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) {X A : Set E} {xLB : E} {θ : ℝ}
    (hopt : IsCuttingPlaneOptimal f X A xLB θ) (hlt : θ < f xLB) :
    xLB ∉ A ∧ A ⊂ insert xLB A ∧ ¬ IsCuttingPlaneFeasible f X (insert xLB A) xLB θ := by
  refine ⟨fun hxA ↦ ?_, ?_, not_isCuttingPlaneFeasible_insert_self_of_lt hlt⟩
  · have hθ := (isMinOn_of_mem_oracle_isCuttingPlaneOptimal hconv hdiff hopt hxA).2
    linarith
  · exact Set.ssubset_insert fun hxA ↦ by
      have hθ := (isMinOn_of_mem_oracle_isCuttingPlaneOptimal hconv hdiff hopt hxA).2
      linarith

end StandardCPMSteps

private lemma exists_polyhedron_segment_fin2 :
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let P : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 ≤ z 0 ∧ z 0 ≤ 1 ∧ z 1 = 0}
    TauCeti.IsConvexPolyhedron P ∧ Bornology.IsBounded P ∧ P.Nonempty ∧
      discreteFeasibleSet 2 P = {x₀, e₀} := by
  intro x₀ e₀ P
  let c₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
  let c₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
  let g : Fin 4 → (EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ) :=
    ![(-c₀).toContinuousAffineMap,
      c₀.toContinuousAffineMap - ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) 1,
      c₁.toContinuousAffineMap,
      (-c₁).toContinuousAffineMap]
  have hPpoly : TauCeti.IsConvexPolyhedron P := by
    have hEq : P = {z | ∀ i : Fin 4, g i z ≤ 0} := by
      ext z
      simp only [P, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff,
        and_true, Matrix.cons_val_zero, Matrix.cons_val_succ, ContinuousAffineMap.coe_sub,
        ContinuousAffineMap.coe_const, ContinuousLinearMap.coe_toContinuousAffineMap, neg_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearMap.proj_apply, Pi.sub_apply, Function.const_apply, g, c₀, c₁]
      constructor
      · rintro ⟨h0, h1, hz1⟩
        exact ⟨by change -(z 0) ≤ 0; linarith, by change z 0 - 1 ≤ 0; linarith,
          by change z 1 ≤ 0; linarith, by change -(z 1) ≤ 0; linarith⟩
      · rintro ⟨h0, h1, h2, h3⟩
        exact ⟨by change -(z 0) ≤ 0 at h0; linarith,
          by change z 0 - 1 ≤ 0 at h1; linarith,
          by change z 1 ≤ 0 at h2; change -(z 1) ≤ 0 at h3; linarith⟩
    rw [hEq]
    exact TauCeti.isConvexPolyhedron_setOf_forall g
  have hPbdd : Bornology.IsBounded P := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
    refine ⟨1, fun z hz ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖z‖ ^ 2 ≤ 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hz.2.2]
      nlinarith [hz.1, hz.2.1]
    exact le_of_sq_le_sq hsq (by norm_num)
  have hx₀P : x₀ ∈ P := ⟨le_rfl, zero_le_one, rfl⟩
  have hEqX : discreteFeasibleSet 2 P = {x₀, e₀} := by
    ext z
    simp only [mem_discreteFeasibleSet_iff, mem_intLattice_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hzint, hz0_ge, hz0_le, hz1⟩
      rcases hzint 0 with ⟨k, hk⟩
      have hk0 : 0 ≤ k := by exact_mod_cast hk.symm ▸ hz0_ge
      have hk1 : k ≤ 1 := by exact_mod_cast hk.symm ▸ hz0_le
      have hcases : k = 0 ∨ k = 1 := by omega
      rcases hcases with rfl | rfl
      · left; ext i; fin_cases i <;> simp [x₀, ← hk, hz1]
      · right; ext i; fin_cases i <;> simp [e₀, ← hk, hz1]
    · rintro (rfl | rfl)
      · exact ⟨fun i ↦ ⟨0, by fin_cases i <;> simp [x₀]⟩, le_rfl, zero_le_one, rfl⟩
      · refine ⟨fun i ↦ ⟨if i = 0 then 1 else 0, by fin_cases i <;> simp [e₀]⟩, ?_⟩
        simp [P, e₀]
  exact ⟨hPpoly, hPbdd, ⟨x₀, hx₀P⟩, hEqX⟩

private lemma hasGradientAt_coord0_sq :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (z 0) ^ 2
    ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f ∧
      ∀ z : EuclideanSpace ℝ (Fin 2), HasGradientAt f ((2 * z 0) • e₀) z := by
  intro e₀ f
  have hconv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp [f, smul_eq_mul]
    nlinarith [sq_nonneg (x 0 - y 0), mul_nonneg ha hb]
  let coord : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
  have hgrad_at (z : EuclideanSpace ℝ (Fin 2)) : HasGradientAt f ((2 * z 0) • e₀) z := by
    have hp : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) coord z := coord.hasFDerivAt
    have hmul : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 0) ^ 2) ((2 * z 0) • coord) z :=
      (hp.mul hp).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by simp [sq])
        |>.congr_fderiv (by ext v; simp [two_mul, add_smul])
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hmul using 1
    ext v
    simp [coord, PiLp.inner_apply, e₀]
  exact ⟨hconv, fun z ↦ (hgrad_at z).differentiableAt, hgrad_at⟩

/-- **Incumbent-vs-lower-bound return witness for standard CPM**: on the `(NDP)` instance with
bounded convex polyhedron `P = {z | 0 ≤ z 0 ∧ z 0 ≤ 1 ∧ z 1 = 0}`, `X = ℤ² ∩ P = {0, e₀}`,
convex smooth `f(x) = x₀²`, and `x₀ = 0`, `CP({0})` has both `(0, 0)` and `(e₀, 0)` as optimal
solutions; stepping to `x¹ = e₀, θ₁ = 0` achieves `UB₁ - LB₁ = 0 ≤ 1/2`, so returning `x¹`
(`xLB`) fails `1/2`-optimality (`f(e₀) = 1 > 0 + 1/2`), whereas returning `x_{UB}^1 = 0` is
globally optimal. -/
theorem exists_cpm_return_xLB_nonoptimal_witness :
    ∃ (P X : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (x₀ x₁ : EuclideanSpace ℝ (Fin 2)) (s : ℕ → CPMIter (EuclideanSpace ℝ (Fin 2))),
      TauCeti.IsConvexPolyhedron P ∧ Bornology.IsBounded P ∧ P.Nonempty ∧
      X = discreteFeasibleSet 2 P ∧
      X ⊆ binarySet 2 ∧ X.Finite ∧ x₀ ∈ X ∧ x₁ ∈ X ∧
      ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f ∧
      IsCPMFiniteSeq f X (1 / 2) x₀ s 1 ∧
      IsCuttingPlaneOptimal f X (s 0).oracle x₁ 0 ∧
      (s 1).lb = ((0 : ℝ) : WithBot ℝ) ∧
      (s 1).xUB = x₀ ∧ IsMinOn f X (s 1).xUB ∧
      f x₁ > f x₀ + 1 / 2 := by
  obtain ⟨hPpoly, hPbdd, hPne, hEqX⟩ := exists_polyhedron_segment_fin2
  obtain ⟨hconv, hdiff, hgrad_at⟩ := hasGradientAt_coord0_sq
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let P : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 ≤ z 0 ∧ z 0 ≤ 1 ∧ z 1 = 0}
  let X : Set (EuclideanSpace ℝ (Fin 2)) := discreteFeasibleSet 2 P
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (z 0) ^ 2
  have hx₀_bin : x₀ ∈ binarySet 2 := mem_binarySet_iff.mpr fun _ ↦ Or.inl (by simp [x₀])
  have he₀_bin : e₀ ∈ binarySet 2 := mem_binarySet_iff.mpr fun i ↦ by
    fin_cases i <;> simp [e₀]
  have hX_bin : X ⊆ binarySet 2 := fun z hz ↦ by
    have hz' : z ∈ ({x₀, e₀} : Set (EuclideanSpace ℝ (Fin 2))) := by
      change z ∈ discreteFeasibleSet 2 P at hz
      rwa [← hEqX]
    rcases hz' with rfl | rfl <;> assumption
  have hX_fin : X.Finite := finite_discreteFeasibleSet_of_isBounded hPbdd
  have hx₀X : x₀ ∈ X := by
    change x₀ ∈ discreteFeasibleSet 2 P
    rw [hEqX]
    exact Or.inl rfl
  have he₀X : e₀ ∈ X := by
    change e₀ ∈ discreteFeasibleSet 2 P
    rw [hEqX]
    exact Or.inr rfl
  have hgrad0 : gradient f x₀ = 0 := by
    rw [(hgrad_at x₀).gradient]
    simp [x₀]
  have hfx₀ : f x₀ = 0 := by simp [f, x₀]
  have hfe₀ : f e₀ = 1 := by simp [f, e₀]
  have hopt : IsCuttingPlaneOptimal f X {x₀} e₀ 0 := by
    refine ⟨⟨he₀X, fun xa hxa ↦ ?_⟩, fun y η ⟨_, hyCuts⟩ ↦ ?_⟩
    · rw [Set.mem_singleton_iff.mp hxa, tangentLinearization_apply, hgrad0, hfx₀]
      simp
    · have hcut := hyCuts x₀ (Set.mem_singleton x₀)
      rw [tangentLinearization_apply, hgrad0, hfx₀] at hcut
      simpa using hcut
  let s1 : CPMIter (EuclideanSpace ℝ (Fin 2)) :=
    { oracle := insert e₀ {x₀}, xUB := x₀, ub := 0, lb := ((0 : ℝ) : WithBot ℝ) }
  let s : ℕ → CPMIter (EuclideanSpace ℝ (Fin 2)) := fun k ↦ if k = 0 then cpmInit f x₀ else s1
  have hs0_eq : s 0 = cpmInit f x₀ := rfl
  have hs1_eq : s 1 = s1 := rfl
  have hseq : IsCPMFiniteSeq f X (1 / 2) x₀ s 1 := by
    refine ⟨rfl, fun k hk ↦ ?_, ⟨0, by rw [hs1_eq], by rw [hs1_eq]; norm_num⟩⟩
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    refine ⟨not_isCPMTerminated_cpmInit f x₀ (1 / 2), ?_⟩
    refine ⟨e₀, he₀X, 0, hopt, by rw [hs1_eq, hs0_eq]; rfl, by rw [hs1_eq],
      fun hle ↦ ?_, fun _ ↦ ⟨by rw [hs1_eq, hs0_eq]; rfl,
        by rw [hs1_eq, hs0_eq, cpmInit_ub, hfx₀]⟩⟩
    exfalso
    rw [hs0_eq, cpmInit_ub, hfe₀, hfx₀] at hle
    norm_num at hle
  have hmin : IsMinOn f X x₀ := fun y _ ↦ by
    rw [hfx₀]
    exact sq_nonneg (y 0)
  refine ⟨P, X, f, x₀, e₀, s, hPpoly, hPbdd, hPne, rfl, hX_bin, hX_fin, hx₀X, he₀X,
    hconv, hdiff, hseq, hopt, by rw [hs1_eq], by rw [hs1_eq], ?_, ?_⟩
  · simpa [hs1_eq] using hmin
  · linarith

/-- **Oracle-update witness for standard CPM**: on the `(NDP)` instance `X = {0, e₀}` with
`f(x) = x₀²`, starting from non-optimal `x⁰ = e₀`, `CP({e₀})` yields `x¹ = 0`, `θ₁ = -1 < 1 = UB₀`;
inserting `{x⁰}` (`insert x⁰ {x⁰}`) leaves `A₁ = {e₀}` unchanged, whereas inserting `{x¹}` yields
`A₁ = {0, e₀}` and discovers the optimum. -/
theorem exists_cpm_stalled_if_insert_prev_witness :
    ∃ (P X : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (x₀ x₁ : EuclideanSpace ℝ (Fin 2)),
      TauCeti.IsConvexPolyhedron P ∧ Bornology.IsBounded P ∧ P.Nonempty ∧
      X = discreteFeasibleSet 2 P ∧ x₀ ∈ X ∧ x₁ ∈ X ∧
      ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f ∧
      IsCuttingPlaneOptimal f X {x₀} x₁ (-1) ∧
      insert x₀ ({x₀} : Set (EuclideanSpace ℝ (Fin 2))) = {x₀} ∧
      x₁ ≠ x₀ ∧ {x₀} ⊂ insert x₁ ({x₀} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsMinOn f X x₁ ∧ f x₁ < f x₀ := by
  obtain ⟨hPpoly, hPbdd, hPne, hEqX⟩ := exists_polyhedron_segment_fin2
  obtain ⟨hconv, hdiff, hgrad_at⟩ := hasGradientAt_coord0_sq
  let p₀ : EuclideanSpace ℝ (Fin 2) := 0
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let P : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 ≤ z 0 ∧ z 0 ≤ 1 ∧ z 1 = 0}
  let X : Set (EuclideanSpace ℝ (Fin 2)) := discreteFeasibleSet 2 P
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (z 0) ^ 2
  have hp₀X : p₀ ∈ X := by
    change p₀ ∈ discreteFeasibleSet 2 P
    rw [hEqX]
    exact Or.inl rfl
  have he₀X : e₀ ∈ X := by
    change e₀ ∈ discreteFeasibleSet 2 P
    rw [hEqX]
    exact Or.inr rfl
  have htan (y : EuclideanSpace ℝ (Fin 2)) : tangentLinearization f e₀ y = 2 * y 0 - 1 := by
    rw [tangentLinearization_apply, (hgrad_at e₀).gradient]
    have he₀0 : e₀ 0 = 1 := by simp [e₀]
    have hfe₀ : f e₀ = 1 := by simp [f, he₀0]
    rw [hfe₀, he₀0, real_inner_smul_left, PiLp.inner_apply, Fin.sum_univ_two]
    simp [e₀]
    ring
  have hopt : IsCuttingPlaneOptimal f X {e₀} p₀ (-1) := by
    refine ⟨⟨hp₀X, fun xa hxa ↦ ?_⟩, fun y η ⟨hyX, hyCuts⟩ ↦ ?_⟩
    · rw [Set.mem_singleton_iff.mp hxa, htan p₀]
      simp [p₀]
    · have hcut := hyCuts e₀ (Set.mem_singleton e₀)
      rw [htan y] at hcut
      have hy0 : 0 ≤ y 0 := hyX.2.1
      linarith
  have hne : p₀ ≠ e₀ := fun heq ↦ by
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) heq
    simp [p₀, e₀] at h0
  have hss : ({e₀} : Set (EuclideanSpace ℝ (Fin 2))) ⊂ insert p₀ {e₀} :=
    Set.ssubset_insert fun hmem ↦ hne (Set.mem_singleton_iff.mp hmem)
  have hmin : IsMinOn f X p₀ := fun y _ ↦ by
    have fp₀ : f p₀ = 0 := by simp [f, p₀]
    rw [fp₀]
    exact sq_nonneg (y 0)
  have hlt : f p₀ < f e₀ := by
    have fp₀ : f p₀ = 0 := by simp [f, p₀]
    have fe₀ : f e₀ = 1 := by simp [f, e₀]
    linarith
  exact ⟨P, X, f, e₀, p₀, hPpoly, hPbdd, hPne, rfl, he₀X, hp₀X, hconv, hdiff, hopt,
    Set.insert_eq_of_mem (Set.mem_singleton e₀), hne, hss, hmin, hlt⟩

end StandardCPM

/-! ### Solver configurations (`tab:solver_config`) and lower-bound cut criterion -/

section ConfigsAndLBCuts

/-- Algorithmic configuration flags for the hybrid cutting-plane method. -/
@[ext]
structure SolverConfig where
  /-- Enable local heuristic solver (`use_local_solver`). -/
  useLocalSolver : Bool
  /-- Enable cut offset tightening (`use_offset`). -/
  useOffset : Bool
  /-- Enable conditional lower-bound cuts (`use_LB_cuts`). -/
  useLBCuts : Bool
  deriving DecidableEq

/-- Baseline `CPM` solver configuration (`false, false, false`). -/
def cpmConfig : SolverConfig :=
  { useLocalSolver := false, useOffset := false, useLBCuts := false }

lemma cpmConfig_def :
    cpmConfig = { useLocalSolver := false, useOffset := false, useLBCuts := false } := rfl

@[simp, grind =] lemma cpmConfig_useLocalSolver : cpmConfig.useLocalSolver = false := rfl
@[simp, grind =] lemma cpmConfig_useOffset : cpmConfig.useOffset = false := rfl
@[simp, grind =] lemma cpmConfig_useLBCuts : cpmConfig.useLBCuts = false := rfl

/-- `PGM` solver configuration (`true, false, false`). -/
def pgmConfig : SolverConfig :=
  { useLocalSolver := true, useOffset := false, useLBCuts := false }

lemma pgmConfig_def :
    pgmConfig = { useLocalSolver := true, useOffset := false, useLBCuts := false } := rfl

@[simp, grind =] lemma pgmConfig_useLocalSolver : pgmConfig.useLocalSolver = true := rfl
@[simp, grind =] lemma pgmConfig_useOffset : pgmConfig.useOffset = false := rfl
@[simp, grind =] lemma pgmConfig_useLBCuts : pgmConfig.useLBCuts = false := rfl

/-- `PGM-τ` solver configuration (`true, true, false`). -/
def pgmTauConfig : SolverConfig :=
  { useLocalSolver := true, useOffset := true, useLBCuts := false }

lemma pgmTauConfig_def :
    pgmTauConfig = { useLocalSolver := true, useOffset := true, useLBCuts := false } := rfl

@[simp, grind =] lemma pgmTauConfig_useLocalSolver : pgmTauConfig.useLocalSolver = true := rfl
@[simp, grind =] lemma pgmTauConfig_useOffset : pgmTauConfig.useOffset = true := rfl
@[simp, grind =] lemma pgmTauConfig_useLBCuts : pgmTauConfig.useLBCuts = false := rfl

/-- `PGM-LB` solver configuration (`true, false, true`). -/
def pgmLBConfig : SolverConfig :=
  { useLocalSolver := true, useOffset := false, useLBCuts := true }

lemma pgmLBConfig_def :
    pgmLBConfig = { useLocalSolver := true, useOffset := false, useLBCuts := true } := rfl

@[simp, grind =] lemma pgmLBConfig_useLocalSolver : pgmLBConfig.useLocalSolver = true := rfl
@[simp, grind =] lemma pgmLBConfig_useOffset : pgmLBConfig.useOffset = false := rfl
@[simp, grind =] lemma pgmLBConfig_useLBCuts : pgmLBConfig.useLBCuts = true := rfl

/-- `PGM-τ-LB` solver configuration (`true, true, true`). -/
def pgmTauLBConfig : SolverConfig :=
  { useLocalSolver := true, useOffset := true, useLBCuts := true }

lemma pgmTauLBConfig_def :
    pgmTauLBConfig = { useLocalSolver := true, useOffset := true, useLBCuts := true } := rfl

@[simp, grind =] lemma pgmTauLBConfig_useLocalSolver : pgmTauLBConfig.useLocalSolver = true := rfl
@[simp, grind =] lemma pgmTauLBConfig_useOffset : pgmTauLBConfig.useOffset = true := rfl
@[simp, grind =] lemma pgmTauLBConfig_useLBCuts : pgmTauLBConfig.useLBCuts = true := rfl

section LBCutCriterion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Conditional lower-bound cut criterion: `⟪∇f(x⁺), xLB - x⁺⟫ ≤ 0`. -/
def ShouldAddLBCut (f : E → ℝ) (xLB xNext : E) : Prop :=
  ⟪gradient f xNext, xLB - xNext⟫_ℝ ≤ 0

lemma shouldAddLBCut_def (f : E → ℝ) (xLB xNext : E) :
    ShouldAddLBCut f xLB xNext = (⟪gradient f xNext, xLB - xNext⟫_ℝ ≤ 0) := rfl

@[simp, grind =]
lemma shouldAddLBCut_iff {f : E → ℝ} {xLB xNext : E} :
    ShouldAddLBCut f xLB xNext ↔ ⟪gradient f xNext, xLB - xNext⟫_ℝ ≤ 0 := Iff.rfl

/-- When `xLB = xNext`, the lower-bound cut criterion holds trivially (`0 ≤ 0`). -/
theorem shouldAddLBCut_self (f : E → ℝ) (x : E) : ShouldAddLBCut f x x := by
  simp

/-- **Value comparison when the lower-bound cut criterion fails**: for convex differentiable `f`,
whenever `¬ ShouldAddLBCut f xLB xNext` (`0 < ⟪∇f(x⁺), xLB - x⁺⟫`), the local point `x⁺` strictly
improves on `xLB` (`f(x⁺) < f(xLB)`). -/
theorem lt_of_not_shouldAddLBCut {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) {xLB xNext : E} (hnot : ¬ ShouldAddLBCut f xLB xNext) :
    f xNext < f xLB := by
  have hpos : 0 < ⟪gradient f xNext, xLB - xNext⟫_ℝ := lt_of_not_ge hnot
  have hconv_le := tangentLinearization_le_of_convexOn hconv (hdiff xNext) xLB
  rw [tangentLinearization_apply] at hconv_le
  linarith

end LBCutCriterion

/-- **1D opposite-sides criterion (left `xLB`)**: for convex differentiable `f : ℝ → ℝ`, if
`xLB ≤ xMin < xNext` and `f xMin < f xNext`, then `ShouldAddLBCut f xLB xNext` holds. -/
theorem shouldAddLBCut_of_ordered_min_left {f : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) {xLB xMin xNext : ℝ} (h1 : xLB ≤ xMin) (h2 : xMin < xNext)
    (hf : f xMin < f xNext) :
    ShouldAddLBCut f xLB xNext := by
  have hcv := hconv.inner_gradient_sub_le (hdiff xNext) xMin
  simp only [RCLike.inner_apply, conj_trivial, gradient_eq_deriv] at hcv
  have hneg : deriv f xNext * (xMin - xNext) < 0 := by linarith
  have hxMin_neg : xMin - xNext < 0 := sub_neg.mpr h2
  have hderiv_pos : 0 < deriv f xNext := by
    by_contra hle
    have hnonneg : 0 ≤ deriv f xNext * (xMin - xNext) :=
      mul_nonneg_of_nonpos_of_nonpos (not_lt.mp hle) hxMin_neg.le
    linarith
  have hxLB_nonpos : xLB - xNext ≤ 0 := by linarith
  rw [shouldAddLBCut_iff, RCLike.inner_apply, conj_trivial, gradient_eq_deriv, mul_comm]
  exact mul_nonpos_of_nonneg_of_nonpos hderiv_pos.le hxLB_nonpos

/-- **1D opposite-sides criterion (right `xLB`)**: for convex differentiable `f : ℝ → ℝ`, if
`xNext < xMin ≤ xLB` and `f xMin < f xNext`, then `ShouldAddLBCut f xLB xNext` holds. -/
theorem shouldAddLBCut_of_ordered_min_right {f : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) {xLB xMin xNext : ℝ} (h1 : xNext < xMin) (h2 : xMin ≤ xLB)
    (hf : f xMin < f xNext) :
    ShouldAddLBCut f xLB xNext := by
  have hcv := hconv.inner_gradient_sub_le (hdiff xNext) xMin
  simp only [RCLike.inner_apply, conj_trivial, gradient_eq_deriv] at hcv
  have hneg : deriv f xNext * (xMin - xNext) < 0 := by linarith
  have hxMin_pos : 0 < xMin - xNext := sub_pos.mpr h1
  have hderiv_neg : deriv f xNext < 0 := by
    by_contra hge
    have hnonneg : 0 ≤ deriv f xNext * (xMin - xNext) :=
      mul_nonneg (not_lt.mp hge) hxMin_pos.le
    linarith
  have hxLB_nonneg : 0 ≤ xLB - xNext := by linarith
  rw [shouldAddLBCut_iff, RCLike.inner_apply, conj_trivial, gradient_eq_deriv, mul_comm]
  exact mul_nonpos_of_nonpos_of_nonneg hderiv_neg.le hxLB_nonneg

end ConfigsAndLBCuts

/-! ### Offset backtracking and hybrid cutting-plane algorithm (Algorithm 2) -/

section HybridCPM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Offset backtracking stopping condition: starting from `τSat := min τCur (κg * (ub - lb))`,
`m` is the first nonnegative integer such that `X ∩ cutSet f A ub (κτ ^ m * τSat)` is nonempty,
setting `incNext := if m = 0 then incCur else false`. -/
def IsOffsetSelected (f : E → ℝ) (X A : Set E) (ub κg κτ τCur τSel lb : ℝ)
    (incCur incNext : Bool) : Prop :=
  ∃ m : ℕ,
    let τSat := min τCur (κg * (ub - lb))
    τSel = κτ ^ m * τSat ∧
      (X ∩ cutSet f A ub τSel).Nonempty ∧
      (∀ i < m, ¬ (X ∩ cutSet f A ub (κτ ^ i * τSat)).Nonempty) ∧
      incNext = (if m = 0 then incCur else false)

lemma isOffsetSelected_def (f : E → ℝ) (X A : Set E) (ub κg κτ τCur τSel lb : ℝ)
    (incCur incNext : Bool) :
    IsOffsetSelected f X A ub κg κτ τCur τSel lb incCur incNext =
      (∃ m : ℕ,
        let τSat := min τCur (κg * (ub - lb))
        τSel = κτ ^ m * τSat ∧
          (X ∩ cutSet f A ub τSel).Nonempty ∧
          (∀ i < m, ¬ (X ∩ cutSet f A ub (κτ ^ i * τSat)).Nonempty) ∧
          incNext = (if m = 0 then incCur else false)) := rfl

@[simp, grind =]
lemma isOffsetSelected_iff {f : E → ℝ} {X A : Set E} {ub κg κτ τCur τSel lb : ℝ}
    {incCur incNext : Bool} :
    IsOffsetSelected f X A ub κg κτ τCur τSel lb incCur incNext ↔
      ∃ m : ℕ,
        let τSat := min τCur (κg * (ub - lb))
        τSel = κτ ^ m * τSat ∧
          (X ∩ cutSet f A ub τSel).Nonempty ∧
          (∀ i < m, ¬ (X ∩ cutSet f A ub (κτ ^ i * τSat)).Nonempty) ∧
          incNext = (if m = 0 then incCur else false) := Iff.rfl

/-- Any selected offset `τSel` is strictly positive whenever `τCur > 0`, `κg > 0`, `κτ > 0`,
and `lb < ub`. -/
theorem IsOffsetSelected.pos {f : E → ℝ} {X A : Set E} {ub κg κτ τCur τSel lb : ℝ}
    {incCur incNext : Bool} (hτ : 0 < τCur) (hκg : 0 < κg) (hκτ : 0 < κτ) (hgap : lb < ub)
    (hsel : IsOffsetSelected f X A ub κg κτ τCur τSel lb incCur incNext) :
    0 < τSel := by
  rcases hsel with ⟨m, hτeq, _, _, _⟩
  rw [hτeq]
  have hgap_pos : 0 < κg * (ub - lb) := mul_pos hκg (sub_pos.mpr hgap)
  have hsat_pos : 0 < min τCur (κg * (ub - lb)) := lt_min hτ hgap_pos
  positivity

/-- Immediate `m = 0` offset acceptance: when `(xLB, lb)` is feasible for `CP(A)`, `κg ≤ 1`,
and `lb ≤ ub`, `τSat := min τCur (κg * (ub - lb))` satisfies
`(X ∩ cutSet f A ub τSat).Nonempty` via `xLB`, so `IsOffsetSelected` holds at `m = 0` without
reducing `increaseOffset`. -/
theorem isOffsetSelected_zero_of_isCuttingPlaneFeasible {f : E → ℝ} {X A : Set E} {xLB : E}
    {ub κg κτ τCur lb : ℝ} {incCur : Bool}
    (hfeas : IsCuttingPlaneFeasible f X A xLB lb) (hκg : κg ≤ 1) (hgap : lb ≤ ub) :
    IsOffsetSelected f X A ub κg κτ τCur (min τCur (κg * (ub - lb))) lb incCur incCur := by
  refine ⟨0, by simp, ?_, fun i hi ↦ absurd hi (Nat.not_lt_zero i), rfl⟩
  exact ⟨xLB, isCuttingPlaneOptimal_mem_cutSet hfeas hκg (sub_nonneg.mpr hgap) (min_le_right _ _)⟩

/-- Uniqueness of the `m = 0` offset selection under `CP(A)` feasibility and `κg ≤ 1`. -/
theorem IsOffsetSelected.eq_zero_of_isCuttingPlaneFeasible {f : E → ℝ} {X A : Set E} {xLB : E}
    {ub κg κτ τCur τSel lb : ℝ} {incCur incNext : Bool}
    (hfeas : IsCuttingPlaneFeasible f X A xLB lb) (hκg : κg ≤ 1) (hgap : lb ≤ ub)
    (hsel : IsOffsetSelected f X A ub κg κτ τCur τSel lb incCur incNext) :
    τSel = min τCur (κg * (ub - lb)) ∧ incNext = incCur := by
  rcases hsel with ⟨m, hτeq, _, hmin, hinc⟩
  have hm0 : m = 0 := by
    by_contra hm_ne
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_ne
    have hnot := hmin 0 hm_pos
    apply hnot
    refine ⟨xLB, ?_⟩
    simpa using isCuttingPlaneOptimal_mem_cutSet hfeas hκg (sub_nonneg.mpr hgap) (min_le_right _ _)
  subst hm0
  simp only [pow_zero, one_mul] at hτeq
  simp only [↓reduceIte] at hinc
  exact ⟨hτeq, hinc⟩

/-- Finite offset backtracking: whenever `f` is convex differentiable and the incumbent `ub` is
strictly above `f x*` for some `x* ∈ X`, backtracking with `κτ ∈ (0, 1)` from any `τSat > 0`
terminates at a first step `m` with nonempty cut intersection. -/
theorem exists_isOffsetSelected_of_nonoptimal {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) {X A : Set E} {ub κg κτ τCur lb : ℝ}
    (hκg : 0 < κg) (hκτ : κτ ∈ Set.Ioo 0 1) (hτ : 0 < τCur) (hgap : lb < ub)
    (hNonOpt : ∃ xStar ∈ X, f xStar < ub) (incCur : Bool) :
    ∃ (τSel : ℝ) (incNext : Bool),
      0 < τSel ∧ IsOffsetSelected f X A ub κg κτ τCur τSel lb incCur incNext := by
  classical
  rcases exists_pos_offset_inter_cutSet_nonempty hconv hdiff hNonOpt (A := A) with ⟨τ₀, hτ₀, hne⟩
  let τSat : ℝ := min τCur (κg * (ub - lb))
  have hSat : 0 < τSat := lt_min hτ (mul_pos hκg (sub_pos.mpr hgap))
  have htend : Filter.Tendsto (fun m : ℕ ↦ κτ ^ m * τSat) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hκτ.1.le hκτ.2).mul_const τSat
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp htend) τ₀ hτ₀
  have hM_lt : κτ ^ M * τSat < τ₀ := by
    have hd := hM M le_rfl
    have hpos : 0 < κτ ^ M * τSat := mul_pos (pow_pos hκτ.1 M) hSat
    rwa [Real.dist_eq, sub_zero, abs_of_pos hpos] at hd
  have hex_m : ∃ m : ℕ, (X ∩ cutSet f A ub (κτ ^ m * τSat)).Nonempty := by
    rcases hne with ⟨xStar, hxStar, hcut⟩
    refine ⟨M, xStar, hxStar, mem_cutSet_iff.mpr fun xa hxa ↦ ?_⟩
    exact ((mem_cutSet_iff.mp hcut) xa hxa).trans (by linarith)
  let m : ℕ := Nat.find hex_m
  refine ⟨κτ ^ m * τSat, if m = 0 then incCur else false, mul_pos (pow_pos hκτ.1 m) hSat,
    m, rfl, Nat.find_spec hex_m, fun i hi ↦ Nat.find_min hex_m hi, rfl⟩

/-- State of the hybrid cutting-plane method. -/
@[ext]
structure HybridCPMIter (E : Type*) where
  /-- Current cutting-plane oracle `A_k`. -/
  oracle : Set E
  /-- Current incumbent feasible point `x_{UB}^k`. -/
  xUB : E
  /-- Current upper bound `UB_k`. -/
  ub : ℝ
  /-- Current offset threshold `τ_k`. -/
  tau : ℝ
  /-- Flag controlling adaptive offset growth (`increase_offset`). -/
  increaseOffset : Bool

/-- Initial state `k = 0` of the hybrid cutting-plane method. -/
def hybridCPMInit {E : Type*} (f : E → ℝ) (cfg : SolverConfig) (x₀ : E) (τ₀ : ℝ) :
    HybridCPMIter E :=
  { oracle := {x₀}, xUB := x₀, ub := f x₀, tau := τ₀, increaseOffset := cfg.useOffset }

lemma hybridCPMInit_def {E : Type*} (f : E → ℝ) (cfg : SolverConfig) (x₀ : E) (τ₀ : ℝ) :
    hybridCPMInit f cfg x₀ τ₀ =
      { oracle := {x₀}, xUB := x₀, ub := f x₀, tau := τ₀, increaseOffset := cfg.useOffset } :=
  rfl

@[simp, grind =]
lemma hybridCPMInit_oracle {E : Type*} (f : E → ℝ) (cfg : SolverConfig) (x₀ : E) (τ₀ : ℝ) :
    (hybridCPMInit f cfg x₀ τ₀).oracle = {x₀} := rfl

@[simp, grind =]
lemma hybridCPMInit_xUB {E : Type*} (f : E → ℝ) (cfg : SolverConfig) (x₀ : E) (τ₀ : ℝ) :
    (hybridCPMInit f cfg x₀ τ₀).xUB = x₀ := rfl

@[simp, grind =]
lemma hybridCPMInit_ub {E : Type*} (f : E → ℝ) (cfg : SolverConfig) (x₀ : E) (τ₀ : ℝ) :
    (hybridCPMInit f cfg x₀ τ₀).ub = f x₀ := rfl

@[simp, grind =]
lemma hybridCPMInit_tau {E : Type*} (f : E → ℝ) (cfg : SolverConfig) (x₀ : E) (τ₀ : ℝ) :
    (hybridCPMInit f cfg x₀ τ₀).tau = τ₀ := rfl

@[simp, grind =]
lemma hybridCPMInit_increaseOffset {E : Type*} (f : E → ℝ) (cfg : SolverConfig) (x₀ : E)
    (τ₀ : ℝ) :
    (hybridCPMInit f cfg x₀ τ₀).increaseOffset = cfg.useOffset := rfl

/-- Termination condition in the hybrid cutting-plane method: there exists an optimal solution
`(xLB, lb)` to `CP(A_k)` with `ub - lb ≤ ε`. -/
def IsHybridCPMTerminated (f : E → ℝ) (X : Set E) (ε : ℝ) (s : HybridCPMIter E) : Prop :=
  ∃ xLB ∈ X, ∃ lb : ℝ, IsCuttingPlaneOptimal f X s.oracle xLB lb ∧ s.ub - lb ≤ ε

lemma isHybridCPMTerminated_def (f : E → ℝ) (X : Set E) (ε : ℝ) (s : HybridCPMIter E) :
    IsHybridCPMTerminated f X ε s =
      (∃ xLB ∈ X, ∃ lb : ℝ, IsCuttingPlaneOptimal f X s.oracle xLB lb ∧ s.ub - lb ≤ ε) := rfl

@[simp, grind =]
lemma isHybridCPMTerminated_iff {f : E → ℝ} {X : Set E} {ε : ℝ} {s : HybridCPMIter E} :
    IsHybridCPMTerminated f X ε s ↔
      ∃ xLB ∈ X, ∃ lb : ℝ, IsCuttingPlaneOptimal f X s.oracle xLB lb ∧ s.ub - lb ≤ ε := Iff.rfl

/-- Explicit-witness single non-terminal iteration of the hybrid cutting-plane method, exposing
the lower-bound iterate `(xLB, lb)` and local candidate `xNext`. -/
def IsHybridCPMStepWith (f : E → ℝ) (X : Set E) (cfg : SolverConfig) (κg κτ ε : ℝ)
    (xLB : E) (lb : ℝ) (xNext : E) (s s' : HybridCPMIter E) : Prop :=
  xLB ∈ X ∧
    IsCuttingPlaneOptimal f X s.oracle xLB lb ∧
    ε < s.ub - lb ∧
    ∃ (tauNext : ℝ) (incNext : Bool),
      (if cfg.useLocalSolver then
        ∃ τUsed : ℝ,
          (if cfg.useOffset then
            IsOffsetSelected f X s.oracle s.ub κg κτ s.tau τUsed lb s.increaseOffset incNext ∧
            tauNext = (if incNext then τUsed / κτ else τUsed)
          else
            τUsed = 0 ∧ tauNext = s.tau ∧ incNext = s.increaseOffset) ∧
          xNext ∈ X ∩ cutSet f s.oracle s.ub τUsed
      else
        xNext = xLB ∧ tauNext = s.tau ∧ incNext = s.increaseOffset) ∧
      s'.tau = tauNext ∧
      s'.increaseOffset = incNext ∧
      (f xNext ≤ s.ub → s'.xUB = xNext ∧ s'.ub = f xNext) ∧
      (¬ f xNext ≤ s.ub → s'.xUB = s.xUB ∧ s'.ub = s.ub) ∧
      (cfg.useLBCuts = true ∧ ShouldAddLBCut f xLB xNext →
        s'.oracle = insert xLB (insert xNext s.oracle)) ∧
      (¬ (cfg.useLBCuts = true ∧ ShouldAddLBCut f xLB xNext) →
        s'.oracle = insert xNext s.oracle)

lemma isHybridCPMStepWith_def (f : E → ℝ) (X : Set E) (cfg : SolverConfig) (κg κτ ε : ℝ)
    (xLB : E) (lb : ℝ) (xNext : E) (s s' : HybridCPMIter E) :
    IsHybridCPMStepWith f X cfg κg κτ ε xLB lb xNext s s' =
      (xLB ∈ X ∧
        IsCuttingPlaneOptimal f X s.oracle xLB lb ∧
        ε < s.ub - lb ∧
        ∃ (tauNext : ℝ) (incNext : Bool),
          (if cfg.useLocalSolver then
            ∃ τUsed : ℝ,
              (if cfg.useOffset then
                IsOffsetSelected f X s.oracle s.ub κg κτ s.tau τUsed lb s.increaseOffset
                  incNext ∧
                tauNext = (if incNext then τUsed / κτ else τUsed)
              else
                τUsed = 0 ∧ tauNext = s.tau ∧ incNext = s.increaseOffset) ∧
              xNext ∈ X ∩ cutSet f s.oracle s.ub τUsed
          else
            xNext = xLB ∧ tauNext = s.tau ∧ incNext = s.increaseOffset) ∧
          s'.tau = tauNext ∧
          s'.increaseOffset = incNext ∧
          (f xNext ≤ s.ub → s'.xUB = xNext ∧ s'.ub = f xNext) ∧
          (¬ f xNext ≤ s.ub → s'.xUB = s.xUB ∧ s'.ub = s.ub) ∧
          (cfg.useLBCuts = true ∧ ShouldAddLBCut f xLB xNext →
            s'.oracle = insert xLB (insert xNext s.oracle)) ∧
          (¬ (cfg.useLBCuts = true ∧ ShouldAddLBCut f xLB xNext) →
            s'.oracle = insert xNext s.oracle)) := rfl

@[simp, grind =]
lemma isHybridCPMStepWith_iff {f : E → ℝ} {X : Set E} {cfg : SolverConfig} {κg κτ ε : ℝ}
    {xLB : E} {lb : ℝ} {xNext : E} {s s' : HybridCPMIter E} :
    IsHybridCPMStepWith f X cfg κg κτ ε xLB lb xNext s s' ↔
      xLB ∈ X ∧
        IsCuttingPlaneOptimal f X s.oracle xLB lb ∧
        ε < s.ub - lb ∧
        ∃ (tauNext : ℝ) (incNext : Bool),
          (if cfg.useLocalSolver then
            ∃ τUsed : ℝ,
              (if cfg.useOffset then
                IsOffsetSelected f X s.oracle s.ub κg κτ s.tau τUsed lb s.increaseOffset
                  incNext ∧
                tauNext = (if incNext then τUsed / κτ else τUsed)
              else
                τUsed = 0 ∧ tauNext = s.tau ∧ incNext = s.increaseOffset) ∧
              xNext ∈ X ∩ cutSet f s.oracle s.ub τUsed
          else
            xNext = xLB ∧ tauNext = s.tau ∧ incNext = s.increaseOffset) ∧
          s'.tau = tauNext ∧
          s'.increaseOffset = incNext ∧
          (f xNext ≤ s.ub → s'.xUB = xNext ∧ s'.ub = f xNext) ∧
          (¬ f xNext ≤ s.ub → s'.xUB = s.xUB ∧ s'.ub = s.ub) ∧
          (cfg.useLBCuts = true ∧ ShouldAddLBCut f xLB xNext →
            s'.oracle = insert xLB (insert xNext s.oracle)) ∧
          (¬ (cfg.useLBCuts = true ∧ ShouldAddLBCut f xLB xNext) →
            s'.oracle = insert xNext s.oracle) := Iff.rfl

/-- Single non-terminal iteration of the hybrid cutting-plane method. -/
def IsHybridCPMStep (f : E → ℝ) (X : Set E) (cfg : SolverConfig) (κg κτ ε : ℝ)
    (s s' : HybridCPMIter E) : Prop :=
  ∃ xLB ∈ X, ∃ lb : ℝ,
    IsCuttingPlaneOptimal f X s.oracle xLB lb ∧
    ε < s.ub - lb ∧
    ∃ (xNext : E) (tauNext : ℝ) (incNext : Bool),
      (if cfg.useLocalSolver then
        ∃ τUsed : ℝ,
          (if cfg.useOffset then
            IsOffsetSelected f X s.oracle s.ub κg κτ s.tau τUsed lb s.increaseOffset incNext ∧
            tauNext = (if incNext then τUsed / κτ else τUsed)
          else
            τUsed = 0 ∧ tauNext = s.tau ∧ incNext = s.increaseOffset) ∧
          xNext ∈ X ∩ cutSet f s.oracle s.ub τUsed
      else
        xNext = xLB ∧ tauNext = s.tau ∧ incNext = s.increaseOffset) ∧
      s'.tau = tauNext ∧
      s'.increaseOffset = incNext ∧
      (f xNext ≤ s.ub → s'.xUB = xNext ∧ s'.ub = f xNext) ∧
      (¬ f xNext ≤ s.ub → s'.xUB = s.xUB ∧ s'.ub = s.ub) ∧
      (cfg.useLBCuts = true ∧ ShouldAddLBCut f xLB xNext →
        s'.oracle = insert xLB (insert xNext s.oracle)) ∧
      (¬ (cfg.useLBCuts = true ∧ ShouldAddLBCut f xLB xNext) →
        s'.oracle = insert xNext s.oracle)

lemma isHybridCPMStep_def (f : E → ℝ) (X : Set E) (cfg : SolverConfig) (κg κτ ε : ℝ)
    (s s' : HybridCPMIter E) :
    IsHybridCPMStep f X cfg κg κτ ε s s' =
      (∃ xLB ∈ X, ∃ lb : ℝ,
        IsCuttingPlaneOptimal f X s.oracle xLB lb ∧
        ε < s.ub - lb ∧
        ∃ (xNext : E) (tauNext : ℝ) (incNext : Bool),
          (if cfg.useLocalSolver then
            ∃ τUsed : ℝ,
              (if cfg.useOffset then
                IsOffsetSelected f X s.oracle s.ub κg κτ s.tau τUsed lb s.increaseOffset
                  incNext ∧
                tauNext = (if incNext then τUsed / κτ else τUsed)
              else
                τUsed = 0 ∧ tauNext = s.tau ∧ incNext = s.increaseOffset) ∧
              xNext ∈ X ∩ cutSet f s.oracle s.ub τUsed
          else
            xNext = xLB ∧ tauNext = s.tau ∧ incNext = s.increaseOffset) ∧
          s'.tau = tauNext ∧
          s'.increaseOffset = incNext ∧
          (f xNext ≤ s.ub → s'.xUB = xNext ∧ s'.ub = f xNext) ∧
          (¬ f xNext ≤ s.ub → s'.xUB = s.xUB ∧ s'.ub = s.ub) ∧
          (cfg.useLBCuts = true ∧ ShouldAddLBCut f xLB xNext →
            s'.oracle = insert xLB (insert xNext s.oracle)) ∧
          (¬ (cfg.useLBCuts = true ∧ ShouldAddLBCut f xLB xNext) →
            s'.oracle = insert xNext s.oracle)) := rfl

@[simp, grind =]
lemma isHybridCPMStep_iff {f : E → ℝ} {X : Set E} {cfg : SolverConfig} {κg κτ ε : ℝ}
    {s s' : HybridCPMIter E} :
    IsHybridCPMStep f X cfg κg κτ ε s s' ↔
      ∃ xLB ∈ X, ∃ lb : ℝ,
        IsCuttingPlaneOptimal f X s.oracle xLB lb ∧
        ε < s.ub - lb ∧
        ∃ (xNext : E) (tauNext : ℝ) (incNext : Bool),
          (if cfg.useLocalSolver then
            ∃ τUsed : ℝ,
              (if cfg.useOffset then
                IsOffsetSelected f X s.oracle s.ub κg κτ s.tau τUsed lb s.increaseOffset
                  incNext ∧
                tauNext = (if incNext then τUsed / κτ else τUsed)
              else
                τUsed = 0 ∧ tauNext = s.tau ∧ incNext = s.increaseOffset) ∧
              xNext ∈ X ∩ cutSet f s.oracle s.ub τUsed
          else
            xNext = xLB ∧ tauNext = s.tau ∧ incNext = s.increaseOffset) ∧
          s'.tau = tauNext ∧
          s'.increaseOffset = incNext ∧
          (f xNext ≤ s.ub → s'.xUB = xNext ∧ s'.ub = f xNext) ∧
          (¬ f xNext ≤ s.ub → s'.xUB = s.xUB ∧ s'.ub = s.ub) ∧
          (cfg.useLBCuts = true ∧ ShouldAddLBCut f xLB xNext →
            s'.oracle = insert xLB (insert xNext s.oracle)) ∧
          (¬ (cfg.useLBCuts = true ∧ ShouldAddLBCut f xLB xNext) →
            s'.oracle = insert xNext s.oracle) := Iff.rfl

/-- Relating `IsHybridCPMStep` to `IsHybridCPMStepWith`. -/
theorem isHybridCPMStep_iff_exists_with {f : E → ℝ} {X : Set E} {cfg : SolverConfig}
    {κg κτ ε : ℝ} {s s' : HybridCPMIter E} :
    IsHybridCPMStep f X cfg κg κτ ε s s' ↔
      ∃ xLB : E, ∃ lb : ℝ, ∃ xNext : E,
        IsHybridCPMStepWith f X cfg κg κτ ε xLB lb xNext s s' := by
  constructor
  · rintro ⟨xLB, hxLB, lb, hopt, hgap, xNext, tauNext, incNext, hrest⟩
    exact ⟨xLB, lb, xNext, hxLB, hopt, hgap, tauNext, incNext, hrest⟩
  · rintro ⟨xLB, lb, xNext, hxLB, hopt, hgap, tauNext, incNext, hrest⟩
    exact ⟨xLB, hxLB, lb, hopt, hgap, xNext, tauNext, incNext, hrest⟩

/-- Constructing `IsHybridCPMStep` from `IsHybridCPMStepWith`. -/
theorem IsHybridCPMStep.of_with {f : E → ℝ} {X : Set E} {cfg : SolverConfig} {κg κτ ε : ℝ}
    {xLB : E} {lb : ℝ} {xNext : E} {s s' : HybridCPMIter E}
    (hw : IsHybridCPMStepWith f X cfg κg κτ ε xLB lb xNext s s') :
    IsHybridCPMStep f X cfg κg κτ ε s s' :=
  isHybridCPMStep_iff_exists_with.mpr ⟨xLB, lb, xNext, hw⟩

/-- **Hybrid-to-standard CPM reduction**: when `cfg = cpmConfig`
(`useLocalSolver = false`, `useOffset = false`, `useLBCuts = false`), a step `IsHybridCPMStep`
reduces directly to `IsCPMStep` with `ε < s.ub - lb`. -/
theorem isHybridCPMStep_cpmConfig_iff {f : E → ℝ} {X : Set E} {κg κτ ε : ℝ}
    {s s' : HybridCPMIter E} :
    IsHybridCPMStep f X cpmConfig κg κτ ε s s' ↔
      s'.tau = s.tau ∧ s'.increaseOffset = s.increaseOffset ∧
      ∃ xNext ∈ X, ∃ lb : ℝ,
        IsCuttingPlaneOptimal f X s.oracle xNext lb ∧ ε < s.ub - lb ∧
        s'.oracle = insert xNext s.oracle ∧
        (f xNext ≤ s.ub → s'.xUB = xNext ∧ s'.ub = f xNext) ∧
        (¬ f xNext ≤ s.ub → s'.xUB = s.xUB ∧ s'.ub = s.ub) := by
  simp only [isHybridCPMStep_iff, cpmConfig, Bool.false_eq_true, ↓reduceIte, false_and,
    not_false_eq_true, IsEmpty.forall_iff, true_and, forall_const]
  constructor
  · rintro ⟨xLB, hxLB, lb, hopt, hgap, xNext, tauNext, incNext, ⟨hxNext_eq, rfl, rfl⟩,
      htau, hinc, hle_br, hgt_br, hor⟩
    rw [hxNext_eq] at hle_br hgt_br hor
    exact ⟨htau, hinc, xLB, hxLB, lb, hopt, hgap, hor, hle_br, hgt_br⟩
  · rintro ⟨htau, hinc, xLB, hxLB, lb, hopt, hgap, hor, hle_br, hgt_br⟩
    exact ⟨xLB, hxLB, lb, hopt, hgap, xLB, s.tau, s.increaseOffset, ⟨rfl, rfl, rfl⟩,
      htau, hinc, hle_br, hgt_br, hor⟩

/-- State invariants preserved by `IsHybridCPMStepWith`: `oracle ⊆ X`, `s.oracle ⊆ s'.oracle`,
`xUB ∈ X`, `ub = f xUB`, `s'.ub ≤ s.ub`, and `0 < s'.tau` under positive parameters. -/
theorem IsHybridCPMStepWith.invariants {f : E → ℝ} {X : Set E} {cfg : SolverConfig}
    {κg κτ ε : ℝ} (hε : 0 < ε) (hκg : 0 < κg) (hκτ : 0 < κτ) {xLB : E} {lb : ℝ} {xNext : E}
    {s s' : HybridCPMIter E} (hor : s.oracle ⊆ X) (hxub : s.xUB ∈ X) (hub : s.ub = f s.xUB)
    (htau : 0 < s.tau) (hw : IsHybridCPMStepWith f X cfg κg κτ ε xLB lb xNext s s') :
    s'.oracle ⊆ X ∧ s.oracle ⊆ s'.oracle ∧ s'.xUB ∈ X ∧ s'.ub = f s'.xUB ∧
      s'.ub ≤ s.ub ∧ 0 < s'.tau := by
  rcases hw with ⟨hxLB, _, hgap, tauNext, incNext, hmode, htau', _, hle_br, hgt_br,
    hor_lb, hor_nolb⟩
  have hxNext_X : xNext ∈ X := by
    by_cases hloc : cfg.useLocalSolver = true
    · simp only [hloc, ↓reduceIte] at hmode
      exact hmode.choose_spec.2.1
    · simp only [hloc] at hmode
      rw [hmode.1]
      exact hxLB
  have htau'_pos : 0 < s'.tau := by
    rw [htau']
    by_cases hloc : cfg.useLocalSolver = true
    · simp only [hloc, ↓reduceIte] at hmode
      rcases hmode with ⟨τUsed, hτcond, _⟩
      by_cases hoff : cfg.useOffset = true
      · simp only [hoff, ↓reduceIte] at hτcond
        have hτUsed_pos : 0 < τUsed := hτcond.1.pos htau hκg hκτ (by linarith)
        rw [hτcond.2]
        split_ifs
        · exact div_pos hτUsed_pos hκτ
        · exact hτUsed_pos
      · simp only [hoff] at hτcond
        rw [hτcond.2.1]
        exact htau
    · simp only [hloc] at hmode
      rw [hmode.2.1]
      exact htau
  refine ⟨?_, ?_, ?_, ?_, ?_, htau'_pos⟩
  · by_cases hlb : cfg.useLBCuts = true ∧ ShouldAddLBCut f xLB xNext
    · rw [hor_lb hlb]
      exact Set.insert_subset_iff.mpr ⟨hxLB, Set.insert_subset_iff.mpr ⟨hxNext_X, hor⟩⟩
    · rw [hor_nolb hlb]
      exact Set.insert_subset_iff.mpr ⟨hxNext_X, hor⟩
  · by_cases hlb : cfg.useLBCuts = true ∧ ShouldAddLBCut f xLB xNext
    · rw [hor_lb hlb]
      exact (Set.subset_insert xNext s.oracle).trans (Set.subset_insert xLB _)
    · rw [hor_nolb hlb]
      exact Set.subset_insert xNext s.oracle
  · by_cases hle : f xNext ≤ s.ub
    · rw [(hle_br hle).1]; exact hxNext_X
    · rw [(hgt_br hle).1]; exact hxub
  · by_cases hle : f xNext ≤ s.ub
    · rw [(hle_br hle).1, (hle_br hle).2]
    · rw [(hgt_br hle).1, (hgt_br hle).2, hub]
  · by_cases hle : f xNext ≤ s.ub
    · rw [(hle_br hle).2]; exact hle
    · rw [(hgt_br hle).2]

/-- State invariants preserved by `IsHybridCPMStep`. -/
theorem IsHybridCPMStep.invariants {f : E → ℝ} {X : Set E} {cfg : SolverConfig}
    {κg κτ ε : ℝ} (hε : 0 < ε) (hκg : 0 < κg) (hκτ : 0 < κτ) {s s' : HybridCPMIter E}
    (hor : s.oracle ⊆ X) (hxub : s.xUB ∈ X) (hub : s.ub = f s.xUB) (htau : 0 < s.tau)
    (hstep : IsHybridCPMStep f X cfg κg κτ ε s s') :
    s'.oracle ⊆ X ∧ s.oracle ⊆ s'.oracle ∧ s'.xUB ∈ X ∧ s'.ub = f s'.xUB ∧
      s'.ub ≤ s.ub ∧ 0 < s'.tau :=
  let ⟨_, _, _, hw⟩ := isHybridCPMStep_iff_exists_with.mp hstep
  hw.invariants hε hκg hκτ hor hxub hub htau

/-- When `cfg.useLocalSolver = false`, a step of `IsHybridCPMStepWith` preserves
`∀ y ∈ s.oracle, s.ub ≤ f y`. -/
theorem IsHybridCPMStepWith.forall_oracle_ub_le {f : E → ℝ} {X : Set E} {cfg : SolverConfig}
    (hloc : cfg.useLocalSolver = false) {κg κτ ε : ℝ} {xLB : E} {lb : ℝ} {xNext : E}
    {s s' : HybridCPMIter E} (hor_ub : ∀ y ∈ s.oracle, s.ub ≤ f y)
    (hw : IsHybridCPMStepWith f X cfg κg κτ ε xLB lb xNext s s') :
    ∀ y ∈ s'.oracle, s'.ub ≤ f y := by
  rcases hw with ⟨_, _, _, _, _, hmode, _, _, hle_br, hgt_br, hor_lb, hor_nolb⟩
  simp only [hloc, Bool.false_eq_true, ↓reduceIte] at hmode
  have hx_eq : xNext = xLB := hmode.1
  have hub'_le_s : s'.ub ≤ s.ub := by
    by_cases hle : f xNext ≤ s.ub
    · rw [(hle_br hle).2]; exact hle
    · rw [(hgt_br hle).2]
  have hub'_le_xLB : s'.ub ≤ f xLB := by
    rw [← hx_eq]
    by_cases hle : f xNext ≤ s.ub
    · rw [(hle_br hle).2]
    · rw [(hgt_br hle).2]
      exact le_of_not_ge hle
  intro y hy
  by_cases hlb : cfg.useLBCuts = true ∧ ShouldAddLBCut f xLB xNext
  · rw [hor_lb hlb] at hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy1
    · exact hub'_le_xLB
    · rcases Set.mem_insert_iff.mp hy1 with rfl | hy0
      · rwa [hx_eq]
      · exact hub'_le_s.trans (hor_ub y hy0)
  · rw [hor_nolb hlb] at hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy0
    · rwa [hx_eq]
    · exact hub'_le_s.trans (hor_ub y hy0)

/-- Core progress dichotomy for `IsHybridCPMStepWith` under either
`useLocalSolver = false ∨ useOffset = true` (`CPM`, `PGM-τ`, `PGM-τ-LB`) or
`useLBCuts = true ∧ f xNext ≤ f xLB` (`PGM-LB` with a monotone local solver starting from
`xLB`). -/
theorem IsHybridCPMStepWith.ub_lt_or_oracle_ssubset {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) {X : Set E} {cfg : SolverConfig} {κg κτ ε : ℝ}
    (hε : 0 < ε) (hκg : 0 < κg) (hκτ : 0 < κτ) {xLB : E} {lb : ℝ} {xNext : E}
    {s s' : HybridCPMIter E} (_hxub : s.xUB ∈ X) (_hub : s.ub = f s.xUB) (htau : 0 < s.tau)
    (hor_ub : cfg.useLocalSolver = false → ∀ y ∈ s.oracle, s.ub ≤ f y)
    (hcfg : cfg.useLocalSolver = false ∨ cfg.useOffset = true ∨
      (cfg.useLBCuts = true ∧ f xNext ≤ f xLB))
    (hw : IsHybridCPMStepWith f X cfg κg κτ ε xLB lb xNext s s') :
    s'.ub < s.ub ∨ s.oracle ⊂ s'.oracle := by
  rcases hw with ⟨_, hopt, hgap, tauNext, incNext, hmode, _, _, hle_br, _, hor_lb, hor_nolb⟩
  by_cases hloc : cfg.useLocalSolver = true
  · simp only [hloc, ↓reduceIte] at hmode
    rcases hmode with ⟨τUsed, hτcond, _, hcut⟩
    by_cases hoff : cfg.useOffset = true
    · simp only [hoff, ↓reduceIte] at hτcond
      have hτUsed_pos : 0 < τUsed := hτcond.1.pos htau hκg hκτ (by linarith)
      by_cases hx_in : xNext ∈ s.oracle
      · left
        have htan_le := (mem_cutSet_iff.mp hcut) xNext hx_in
        rw [tangentLinearization_self] at htan_le
        have hfx_lt : f xNext < s.ub := by linarith
        rw [(hle_br hfx_lt.le).2]
        exact hfx_lt
      · right
        by_cases hlb : cfg.useLBCuts = true ∧ ShouldAddLBCut f xLB xNext
        · rw [hor_lb hlb]
          exact (Set.ssubset_insert hx_in).trans_subset (Set.subset_insert xLB _)
        · rw [hor_nolb hlb]
          exact Set.ssubset_insert hx_in
    · have hlb_mono : cfg.useLBCuts = true ∧ f xNext ≤ f xLB := by
        rcases hcfg with hf | ht | hm
        · exact absurd hloc (by simp [hf])
        · exact absurd ht hoff
        · exact hm
      simp only [hoff] at hτcond
      rw [hτcond.1] at hcut
      by_cases hlt : f xNext < s.ub
      · left
        rw [(hle_br hlt.le).2]
        exact hlt
      · right
        by_cases hx_in : xNext ∈ s.oracle
        · have hle_ub : f xNext ≤ s.ub := by
            have htan := (mem_cutSet_iff.mp hcut) xNext hx_in
            rw [tangentLinearization_self] at htan
            linarith
          have hfx_eq : f xNext = s.ub := le_antisymm hle_ub (not_lt.mp hlt)
          have hcut_xLB := hopt.1.2 xNext hx_in
          rw [tangentLinearization_apply] at hcut_xLB
          have hshould : ShouldAddLBCut f xLB xNext := by
            rw [shouldAddLBCut_iff]
            linarith
          have hxLB_not : xLB ∉ s.oracle := by
            intro hxLB_in
            obtain ⟨_, hlb_eq⟩ := isMinOn_of_mem_oracle_isCuttingPlaneOptimal hconv hdiff hopt
              hxLB_in
            linarith [hlb_mono.2]
          rw [hor_lb ⟨hlb_mono.1, hshould⟩]
          refine (Set.ssubset_insert hxLB_not).trans_subset fun z hz ↦ ?_
          rcases Set.mem_insert_iff.mp hz with hzx | hz'
          · rw [hzx]; exact Set.mem_insert xLB _
          · exact Set.mem_insert_of_mem xLB (Set.mem_insert_of_mem xNext hz')
        · by_cases hlb : cfg.useLBCuts = true ∧ ShouldAddLBCut f xLB xNext
          · rw [hor_lb hlb]
            exact (Set.ssubset_insert hx_in).trans_subset (Set.subset_insert xLB _)
          · rw [hor_nolb hlb]
            exact Set.ssubset_insert hx_in
  · simp only [hloc] at hmode
    rcases hmode with ⟨hx_eq, _, _⟩
    have hlocF : cfg.useLocalSolver = false := Bool.eq_false_iff.mpr hloc
    have hx_not : xLB ∉ s.oracle := by
      intro hx_in
      obtain ⟨_, hlb_eq⟩ := isMinOn_of_mem_oracle_isCuttingPlaneOptimal hconv hdiff hopt hx_in
      have hub_le : s.ub ≤ f xLB := hor_ub hlocF xLB hx_in
      linarith
    rw [hx_eq] at hor_lb hor_nolb
    right
    by_cases hlb : cfg.useLBCuts = true ∧ ShouldAddLBCut f xLB xLB
    · rw [hor_lb hlb]
      exact (Set.ssubset_insert hx_not).trans_subset (Set.subset_insert xLB _)
    · rw [hor_nolb hlb]
      exact Set.ssubset_insert hx_not

/-- Core progress dichotomy for `IsHybridCPMStep` (`useLocalSolver = false ∨ useOffset = true`):
every step either strictly decreases `ub` (`s'.ub < s.ub`) or strictly enlarges `oracle`
(`s.oracle ⊂ s'.oracle`). -/
theorem IsHybridCPMStep.ub_lt_or_oracle_ssubset {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) {X : Set E} {cfg : SolverConfig}
    (hcfg : cfg.useLocalSolver = false ∨ cfg.useOffset = true) {κg κτ ε : ℝ}
    (hε : 0 < ε) (hκg : 0 < κg) (hκτ : 0 < κτ) {s s' : HybridCPMIter E}
    (hxub : s.xUB ∈ X) (hub : s.ub = f s.xUB) (htau : 0 < s.tau)
    (hor_ub : cfg.useLocalSolver = false → ∀ y ∈ s.oracle, s.ub ≤ f y)
    (hstep : IsHybridCPMStep f X cfg κg κτ ε s s') :
    s'.ub < s.ub ∨ s.oracle ⊂ s'.oracle := by
  obtain ⟨_, _, _, hw⟩ := isHybridCPMStep_iff_exists_with.mp hstep
  exact hw.ub_lt_or_oracle_ssubset hconv hdiff hε hκg hκτ hxub hub htau hor_ub
    (hcfg.elim Or.inl (fun h ↦ Or.inr (Or.inl h)))

/-- Finite execution trace of the hybrid cutting-plane method of length `K`. -/
def IsHybridCPMFiniteSeq (f : E → ℝ) (X : Set E) (cfg : SolverConfig) (κg κτ ε : ℝ)
    (x₀ : E) (τ₀ : ℝ) (s : ℕ → HybridCPMIter E) (K : ℕ) : Prop :=
  s 0 = hybridCPMInit f cfg x₀ τ₀ ∧
    (∀ k < K, IsHybridCPMStep f X cfg κg κτ ε (s k) (s (k + 1))) ∧
    IsHybridCPMTerminated f X ε (s K)

lemma isHybridCPMFiniteSeq_def (f : E → ℝ) (X : Set E) (cfg : SolverConfig) (κg κτ ε : ℝ)
    (x₀ : E) (τ₀ : ℝ) (s : ℕ → HybridCPMIter E) (K : ℕ) :
    IsHybridCPMFiniteSeq f X cfg κg κτ ε x₀ τ₀ s K =
      (s 0 = hybridCPMInit f cfg x₀ τ₀ ∧
        (∀ k < K, IsHybridCPMStep f X cfg κg κτ ε (s k) (s (k + 1))) ∧
        IsHybridCPMTerminated f X ε (s K)) := rfl

@[simp, grind =]
lemma isHybridCPMFiniteSeq_iff {f : E → ℝ} {X : Set E} {cfg : SolverConfig} {κg κτ ε : ℝ}
    {x₀ : E} {τ₀ : ℝ} {s : ℕ → HybridCPMIter E} {K : ℕ} :
    IsHybridCPMFiniteSeq f X cfg κg κτ ε x₀ τ₀ s K ↔
      s 0 = hybridCPMInit f cfg x₀ τ₀ ∧
        (∀ k < K, IsHybridCPMStep f X cfg κg κτ ε (s k) (s (k + 1))) ∧
        IsHybridCPMTerminated f X ε (s K) := Iff.rfl

/-- State invariants along a finite hybrid cutting-plane execution trace (including oracle
nonemptiness). -/
theorem IsHybridCPMFiniteSeq.invariants {f : E → ℝ} {X : Set E} {cfg : SolverConfig}
    {κg κτ ε : ℝ} (hε : 0 < ε) (hκg : 0 < κg) (hκτ : 0 < κτ) {x₀ : E} (hx₀ : x₀ ∈ X)
    {τ₀ : ℝ} (hτ₀ : 0 < τ₀) {s : ℕ → HybridCPMIter E} {K : ℕ}
    (hseq : IsHybridCPMFiniteSeq f X cfg κg κτ ε x₀ τ₀ s K) :
    ∀ k ≤ K, (s k).oracle ⊆ X ∧ (s k).oracle.Nonempty ∧ (s k).xUB ∈ X ∧
      (s k).ub = f (s k).xUB ∧ 0 < (s k).tau := by
  intro k hk
  induction k with
  | zero =>
    rw [hseq.1]
    exact ⟨Set.singleton_subset_iff.mpr hx₀, Set.singleton_nonempty x₀, hx₀, rfl, hτ₀⟩
  | succ k ih =>
    have hk_lt : k < K := Nat.lt_of_succ_le hk
    obtain ⟨hor, hne, hxub, hub, htau⟩ := ih hk_lt.le
    obtain ⟨hor', hor_sub', hxub', hub', _, htau'⟩ :=
      (hseq.2.1 k hk_lt).invariants hε hκg hκτ hor hxub hub htau
    exact ⟨hor', hne.mono hor_sub', hxub', hub', htau'⟩

/-- `ε`-optimality at termination of `IsHybridCPMFiniteSeq`: `(s K).xUB ∈ X` and
`f ((s K).xUB) ≤ f y + ε` for all `y ∈ X`. -/
theorem IsHybridCPMFiniteSeq.eps_optimal {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) {X : Set E} {cfg : SolverConfig} {κg κτ ε : ℝ}
    (hε : 0 < ε) (hκg : 0 < κg) (hκτ : 0 < κτ) {x₀ : E} (hx₀ : x₀ ∈ X) {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    {s : ℕ → HybridCPMIter E} {K : ℕ}
    (hseq : IsHybridCPMFiniteSeq f X cfg κg κτ ε x₀ τ₀ s K) :
    (s K).xUB ∈ X ∧ ∀ y ∈ X, f ((s K).xUB) ≤ f y + ε := by
  obtain ⟨_, _, hxub, hub, _⟩ := hseq.invariants hε hκg hκτ hx₀ hτ₀ K le_rfl
  rcases hseq.2.2 with ⟨xLB, _, lb, hopt, hgap⟩
  refine ⟨hxub, fun y hy ↦ ?_⟩
  have hlb_le := cuttingPlaneOptimal_le_of_convex hconv hdiff hopt hy
  linarith

end HybridCPM

end Papers.arxiv_2511_00520
