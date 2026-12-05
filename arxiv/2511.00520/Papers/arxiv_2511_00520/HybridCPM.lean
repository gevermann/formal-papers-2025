module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hòa T. Bùi and Alberto De Marchi, "Cutting plane methods with gradient-based heuristics",
arXiv:2511.00520 (v1), https://arxiv.org/abs/2511.00520v1. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2511_00520.CuttingPlane

/-!
# Hybrid Cutting-Plane Termination and Algorithm 3 Coupling (`arXiv:2511.00520v1`)

Global finite termination, exact projected-gradient coupling, and non-termination sharpness for
Algorithm 2 of Hòa T. Bùi and Alberto De Marchi, *Cutting plane methods with
gradient-based heuristics* (`main.tex`, `arXiv:2511.00520v1`):

- **Potential function & length bound (`hybridPotential`)**: strict potential drop along every
  step satisfying `s'.ub < s.ub ∨ s.oracle ⊂ s'.oracle`, yielding the universal bound
  `K ≤ 2 * X.ncard` for `CPM`, `PGM-τ`, `PGM-LB` (with monotone local search), and `PGM-τ-LB`.
- **Universal Algorithm 2 termination (`forall_selector_hybridCPM_finite_termination`)**: finite
  termination (`K ≤ 2 * X.ncard`) and `ε`-optimality across arbitrary `CP(A)` and local solver
  selectors under `CPM`, `PGM-τ`, `PGM-LB`, and `PGM-τ-LB`.
- **General finite-set Algorithm 3 & existential Algorithm 2**:
  discrete projection isolation on any finite set `A ⊆ E` in a complete inner product space,
  finite exact termination of Algorithm 3 (`PGM`), and existential Algorithm 2 termination via
  `exists_hybridCPM_finite_termination` without trivializing the local solver.
- **Integer-lattice Algorithm 2 + Algorithm 3 coupling**: end-to-end finite termination and
  `ε`-optimality when Algorithm 3 (`PGM`, Theorem 2.1) serves as the local heuristic inside
  Algorithm 2 (`forall_selector_hybridCPM_pgm_finite_termination`,
  `exists_hybridCPM_pgm_finite_termination`).
- **Plain `PGM` non-termination sharpness (`exists_pgmConfig_nonterminating_witness`)**: a convex
  quadratic `(NDP)` instance on `{0, 1}²` where Algorithm 2 under `pgmConfig` (`useOffset = false`,
  `useLBCuts = false`) cycles indefinitely with Algorithm 3 (`PGM`) as the local solver.

## Main declarations

- `Papers.arxiv_2511_00520.hybridPotential`,
  `Papers.arxiv_2511_00520.IsHybridCPMFiniteSeq.le_two_mul_ncard`,
  `Papers.arxiv_2511_00520.IsHybridCPMFiniteSeq.forall_oracle_ub_le`.
- `Papers.arxiv_2511_00520.forall_selector_hybridCPM_finite_termination`,
  `Papers.arxiv_2511_00520.metricProjSet_eq_singleton_of_finite`,
  `Papers.arxiv_2511_00520.exists_pgm_finite_exact_termination_of_finite`,
  `Papers.arxiv_2511_00520.exists_hybridCPM_finite_termination`.
- `Papers.arxiv_2511_00520.forall_selector_hybridCPM_pgm_finite_termination`,
  `Papers.arxiv_2511_00520.exists_hybridCPM_pgm_finite_termination`,
  `Papers.arxiv_2511_00520.exists_pgmConfig_nonterminating_witness`.

## Source correspondence

- `main.tex` (Algorithm 2 `\label{alg:BUI}`, Section 2
  `\label{alg:PGM}`, Section 3.1
  `\label{sec:cut_offset}`, Section 3.2 `\label{sec:cut_lower_bound}`, Table 1
  `\label{tab:solver_config}`).

## Formalization Notes

- None beyond the discrepancies documented in `README.md#formalization-notes`.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace Papers.arxiv_2511_00520

/-! ### Potential function and finite-trace bounds for Algorithm 2 -/

section PotentialAndTermination

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Termination potential `|{y ∈ X | f y < s.ub}| + |X \ s.oracle|` for the hybrid cutting-plane
iteration. -/
noncomputable def hybridPotential (f : E → ℝ) (X : Set E) (s : HybridCPMIter E) : ℕ := by
  classical
  exact ({y ∈ X | f y < s.ub}).ncard + (X \ s.oracle).ncard

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
lemma hybridPotential_def (f : E → ℝ) (X : Set E) (s : HybridCPMIter E) :
    hybridPotential f X s = by
      classical
      exact ({y ∈ X | f y < s.ub}).ncard + (X \ s.oracle).ncard := rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- On any finite set `X`, `hybridPotential f X s ≤ 2 * X.ncard`. -/
theorem hybridPotential_le_two_mul_ncard (f : E → ℝ) {X : Set E} (hXfin : X.Finite)
    (s : HybridCPMIter E) :
    hybridPotential f X s ≤ 2 * X.ncard := by
  classical
  rw [hybridPotential_def]
  have h1 : ({y ∈ X | f y < s.ub}).ncard ≤ X.ncard :=
    Set.ncard_le_ncard (Set.sep_subset X _) hXfin
  have h2 : (X \ s.oracle).ncard ≤ X.ncard :=
    Set.ncard_le_ncard Set.sdiff_subset hXfin
  omega

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- Every single step satisfying `s'.ub ≤ s.ub`, `s.oracle ⊆ s'.oracle`, `s'.oracle ⊆ X`,
`s'.xUB ∈ X`, `s'.ub = f s'.xUB`, and `s'.ub < s.ub ∨ s.oracle ⊂ s'.oracle` strictly decreases
`hybridPotential f X`. -/
theorem hybridPotential_lt_of_progress {f : E → ℝ} {X : Set E} (hXfin : X.Finite)
    {s s' : HybridCPMIter E} (hor' : s'.oracle ⊆ X) (hor_sub : s.oracle ⊆ s'.oracle)
    (hxub' : s'.xUB ∈ X) (hub' : s'.ub = f s'.xUB) (hub_le : s'.ub ≤ s.ub)
    (hprog : s'.ub < s.ub ∨ s.oracle ⊂ s'.oracle) :
    hybridPotential f X s' < hybridPotential f X s := by
  classical
  rw [hybridPotential_def, hybridPotential_def]
  have hsub_fin : ({y ∈ X | f y < s.ub}).Finite := hXfin.subset (Set.sep_subset X _)
  have hdiff_fin : (X \ s.oracle).Finite := hXfin.subset Set.sdiff_subset
  have hsub_le : ({y ∈ X | f y < s'.ub}).ncard ≤ ({y ∈ X | f y < s.ub}).ncard :=
    Set.ncard_le_ncard (fun y ⟨hyX, hy⟩ ↦ ⟨hyX, hy.trans_le hub_le⟩) hsub_fin
  have hdiff_le : (X \ s'.oracle).ncard ≤ (X \ s.oracle).ncard :=
    Set.ncard_le_ncard (Set.sdiff_subset_sdiff_right hor_sub) hdiff_fin
  rcases hprog with hub_lt | hor_ss
  · have hss : {y ∈ X | f y < s'.ub} ⊂ {y ∈ X | f y < s.ub} := by
      refine ⟨fun y ⟨hyX, hy⟩ ↦ ⟨hyX, hy.trans hub_lt⟩, fun hrev ↦ ?_⟩
      have hxub_in : s'.xUB ∈ {y ∈ X | f y < s.ub} := ⟨hxub', hub' ▸ hub_lt⟩
      have hxub_lt := (hrev hxub_in).2
      linarith
    have hlt := Set.ncard_lt_ncard hss hsub_fin
    omega
  · obtain ⟨z, hz', hznot⟩ := Set.exists_of_ssubset hor_ss
    have hss : X \ s'.oracle ⊂ X \ s.oracle := by
      refine ⟨Set.sdiff_subset_sdiff_right hor_sub, fun hrev ↦ ?_⟩
      have hz_in : z ∈ X \ s.oracle := ⟨hor' hz', hznot⟩
      exact (hrev hz_in).2 hz'
    have hlt := Set.ncard_lt_ncard hss hdiff_fin
    omega

/-- Strict potential drop for `IsHybridCPMStepWith` under `CPM`, `PGM-τ`, `PGM-τ-LB`, or
monotone-local `PGM-LB`. -/
theorem IsHybridCPMStepWith.hybridPotential_lt {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) {X : Set E} (hXfin : X.Finite) {cfg : SolverConfig}
    {κg κτ ε : ℝ} (hε : 0 < ε) (hκg : 0 < κg) (hκτ : 0 < κτ) {xLB : E} {lb : ℝ} {xNext : E}
    {s s' : HybridCPMIter E} (hor : s.oracle ⊆ X) (hxub : s.xUB ∈ X) (hub : s.ub = f s.xUB)
    (htau : 0 < s.tau) (hor_ub : cfg.useLocalSolver = false → ∀ y ∈ s.oracle, s.ub ≤ f y)
    (hcfg : cfg.useLocalSolver = false ∨ cfg.useOffset = true ∨
      (cfg.useLBCuts = true ∧ f xNext ≤ f xLB))
    (hw : IsHybridCPMStepWith f X cfg κg κτ ε xLB lb xNext s s') :
    hybridPotential f X s' < hybridPotential f X s := by
  obtain ⟨hor', hor_sub, hxub', hub', hub_le, _⟩ := hw.invariants hε hκg hκτ hor hxub hub htau
  exact hybridPotential_lt_of_progress hXfin hor' hor_sub hxub' hub' hub_le
    (hw.ub_lt_or_oracle_ssubset hconv hdiff hε hκg hκτ hxub hub htau hor_ub hcfg)

/-- When `cfg.useLocalSolver = false`, a single `IsHybridCPMStep` preserves
`∀ y ∈ s.oracle, s.ub ≤ f y`. -/
theorem IsHybridCPMStep.forall_oracle_ub_le {f : E → ℝ} {X : Set E} {cfg : SolverConfig}
    (hloc : cfg.useLocalSolver = false) {κg κτ ε : ℝ} {s s' : HybridCPMIter E}
    (hor_ub : ∀ y ∈ s.oracle, s.ub ≤ f y) (hstep : IsHybridCPMStep f X cfg κg κτ ε s s') :
    ∀ y ∈ s'.oracle, s'.ub ≤ f y :=
  let ⟨_, _, _, hw⟩ := isHybridCPMStep_iff_exists_with.mp hstep
  hw.forall_oracle_ub_le hloc hor_ub

/-- When `cfg.useLocalSolver = false`, a finite hybrid cutting-plane execution trace maintains
`∀ y ∈ (s k).oracle, (s k).ub ≤ f y` for all `k ≤ K`. -/
theorem IsHybridCPMFiniteSeq.forall_oracle_ub_le {f : E → ℝ} {X : Set E} {cfg : SolverConfig}
    (hloc : cfg.useLocalSolver = false) {κg κτ ε : ℝ} {x₀ : E} {τ₀ : ℝ}
    {s : ℕ → HybridCPMIter E} {K : ℕ} (hseq : IsHybridCPMFiniteSeq f X cfg κg κτ ε x₀ τ₀ s K) :
    ∀ k ≤ K, ∀ y ∈ (s k).oracle, (s k).ub ≤ f y := by
  intro k hk
  induction k with
  | zero =>
    intro y hy
    rw [hseq.1, hybridCPMInit_oracle] at hy
    rw [hseq.1, hybridCPMInit_ub, Set.mem_singleton_iff.mp hy]
  | succ k ih =>
    have hk_lt : k < K := Nat.lt_of_succ_le hk
    exact (hseq.2.1 k hk_lt).forall_oracle_ub_le hloc (ih hk_lt.le)

/-- Universal length bound `K ≤ 2 * X.ncard` for finite hybrid cutting-plane execution traces
under `CPM`, `PGM-τ`, or `PGM-τ-LB` (`useLocalSolver = false ∨ useOffset = true`). -/
theorem IsHybridCPMFiniteSeq.le_two_mul_ncard {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) {X : Set E} (hXfin : X.Finite) {cfg : SolverConfig}
    (hcfg : cfg.useLocalSolver = false ∨ cfg.useOffset = true) {κg κτ ε : ℝ}
    (hε : 0 < ε) (hκg : 0 < κg) (hκτ : 0 < κτ) {x₀ : E} (hx₀ : x₀ ∈ X) {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    {s : ℕ → HybridCPMIter E} {K : ℕ} (hseq : IsHybridCPMFiniteSeq f X cfg κg κτ ε x₀ τ₀ s K) :
    K ≤ 2 * X.ncard := by
  have hdrop : ∀ k ≤ K, k + hybridPotential f X (s k) ≤ hybridPotential f X (s 0) := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < K := Nat.lt_of_succ_le hk
      obtain ⟨hor, _, hxub, hub, htau⟩ := hseq.invariants hε hκg hκτ hx₀ hτ₀ m hm_lt.le
      obtain ⟨_, _, _, hw⟩ := isHybridCPMStep_iff_exists_with.mp (hseq.2.1 m hm_lt)
      have hor_ub : cfg.useLocalSolver = false → ∀ y ∈ (s m).oracle, (s m).ub ≤ f y :=
        fun hloc ↦ hseq.forall_oracle_ub_le hloc m hm_lt.le
      have hlt := hw.hybridPotential_lt hconv hdiff hXfin hε hκg hκτ hor hxub hub htau hor_ub
        (hcfg.elim Or.inl (fun h ↦ Or.inr (Or.inl h)))
      have ihm := ih hm_lt.le
      omega
  have h0 := hdrop K le_rfl
  have hle0 := hybridPotential_le_two_mul_ncard f hXfin (s 0)
  omega

private noncomputable def lbCutCond (P : Prop) : Bool := by
  classical
  exact decide P

private lemma lbCutCond_true {P : Prop} : lbCutCond P = true ↔ P := by
  classical
  simp [lbCutCond]

private lemma lbCutCond_false {P : Prop} : lbCutCond P = false ↔ ¬ P := by
  classical
  simp [lbCutCond]

private noncomputable def hybridMachineNext (f : E → ℝ) (X : Set E) (cfg : SolverConfig)
    (κg κτ : ℝ) (cpSolve : Set E → E × ℝ) (localSolve : Set E → E → E)
    (cur : HybridCPMIter E) : HybridCPMIter E :=
  let res := cpSolve cur.oracle
  let xLB := res.1
  let lb := res.2
  let τUsed := if cfg.useOffset then min cur.tau (κg * (cur.ub - lb)) else 0
  let incNext := cur.increaseOffset
  let tauNext :=
    if cfg.useLocalSolver then
      if cfg.useOffset then (if incNext then τUsed / κτ else τUsed) else cur.tau
    else cur.tau
  let xNext :=
    if cfg.useLocalSolver then localSolve (X ∩ cutSet f cur.oracle cur.ub τUsed) xLB else xLB
  { oracle :=
      if cfg.useLBCuts && lbCutCond (ShouldAddLBCut f xLB xNext) then
        insert xLB (insert xNext cur.oracle)
      else insert xNext cur.oracle
    xUB := if f xNext ≤ cur.ub then xNext else cur.xUB
    ub := if f xNext ≤ cur.ub then f xNext else cur.ub
    tau := tauNext
    increaseOffset := incNext }

private noncomputable def hybridMachineStep (f : E → ℝ) (X : Set E) (cfg : SolverConfig)
    (κg κτ ε : ℝ) (cpSolve : Set E → E × ℝ) (localSolve : Set E → E → E)
    (cur : Bool × HybridCPMIter E) : Bool × HybridCPMIter E :=
  if cur.1 then cur
  else
    let res := cpSolve cur.2.oracle
    if ε < cur.2.ub - res.2 then
      (false, hybridMachineNext f X cfg κg κτ cpSolve localSolve cur.2)
    else
      (true, cur.2)

private lemma hybridMachineNext_isHybridCPMStepWith {f : E → ℝ} {X : Set E} (hXfin : X.Finite)
    {cfg : SolverConfig} {κg κτ ε : ℝ} (hε : 0 < ε) (hκg : κg ∈ Set.Ioc (0 : ℝ) 1)
    (_hκτ : κτ ∈ Set.Ioo (0 : ℝ) 1) (cpSolve : Set E → E × ℝ)
    (hcp : ∀ A : Set E, A ⊆ X → A.Finite → A.Nonempty →
      IsCuttingPlaneOptimal f X A (cpSolve A).1 (cpSolve A).2)
    (localSolve : Set E → E → E)
    (hloc : ∀ (A : Set E) (xStart : E), A ⊆ X → A.Finite → xStart ∈ A →
      localSolve A xStart ∈ A ∧
        (cfg.useLocalSolver = true ∧ cfg.useOffset = false → f (localSolve A xStart) ≤ f xStart))
    {cur : HybridCPMIter E} (hor : cur.oracle ⊆ X) (hfin : cur.oracle.Finite)
    (hne : cur.oracle.Nonempty) (_htau : 0 < cur.tau)
    (hgap : ε < cur.ub - (cpSolve cur.oracle).2) :
    let res := cpSolve cur.oracle
    let τUsed := if cfg.useOffset then min cur.tau (κg * (cur.ub - res.2)) else 0
    let xNext :=
      if cfg.useLocalSolver then localSolve (X ∩ cutSet f cur.oracle cur.ub τUsed) res.1 else res.1
    IsHybridCPMStepWith f X cfg κg κτ ε res.1 res.2 xNext cur
      (hybridMachineNext f X cfg κg κτ cpSolve localSolve cur) ∧
      (cfg.useLocalSolver = true ∧ cfg.useOffset = false → f xNext ≤ f res.1) := by
  intro res τUsed xNext
  have hopt : IsCuttingPlaneOptimal f X cur.oracle res.1 res.2 := hcp cur.oracle hor hfin hne
  have hle_ub : res.2 ≤ cur.ub := by linarith
  have hcut_mem : res.1 ∈ X ∩ cutSet f cur.oracle cur.ub τUsed := by
    by_cases hoff : cfg.useOffset = true
    · simp only [τUsed, hoff, ↓reduceIte]
      exact isCuttingPlaneOptimal_mem_cutSet hopt.1 hκg.2 (sub_nonneg.mpr hle_ub) (min_le_right _ _)
    · simp only [τUsed, hoff]
      exact isCuttingPlaneOptimal_mem_cutSet (κg := 1) hopt.1 le_rfl (sub_nonneg.mpr hle_ub)
        (mul_nonneg zero_le_one (sub_nonneg.mpr hle_ub))
  have hloc_res :
      cfg.useLocalSolver = true →
        localSolve (X ∩ cutSet f cur.oracle cur.ub τUsed) res.1 ∈
          X ∩ cutSet f cur.oracle cur.ub τUsed ∧
        (cfg.useOffset = false →
          f (localSolve (X ∩ cutSet f cur.oracle cur.ub τUsed) res.1) ≤ f res.1) := fun hL ↦ by
    have hmem := hloc (X ∩ cutSet f cur.oracle cur.ub τUsed) res.1 Set.inter_subset_left
      (hXfin.subset Set.inter_subset_left) hcut_mem
    exact ⟨hmem.1, fun hO ↦ hmem.2 ⟨hL, hO⟩⟩
  refine ⟨?_, fun ⟨hL, hO⟩ ↦ ?_⟩
  · refine ⟨hopt.1.1, hopt, hgap,
      (hybridMachineNext f X cfg κg κτ cpSolve localSolve cur).tau, cur.increaseOffset, ?_, rfl,
      rfl, fun hle ↦ ?_, fun hgt ↦ ?_, fun hlb ↦ ?_, fun hnolb ↦ ?_⟩
    · by_cases hL : cfg.useLocalSolver = true
      · simp only [hL, ↓reduceIte]
        refine ⟨τUsed, ?_, ?_⟩
        · by_cases hoff : cfg.useOffset = true
          · simp only [hoff, ↓reduceIte]
            refine ⟨?_, ?_⟩
            · simp only [τUsed, hoff, ↓reduceIte]
              exact isOffsetSelected_zero_of_isCuttingPlaneFeasible hopt.1 hκg.2 hle_ub
            · dsimp only [hybridMachineNext, τUsed, res]
              simp only [hL, hoff, ↓reduceIte]
          · have hoffF : cfg.useOffset = false := Bool.eq_false_iff.mpr hoff
            simp only [hoffF, Bool.false_eq_true, ↓reduceIte]
            refine ⟨?_, ?_, trivial⟩
            · simp only [τUsed, hoffF, Bool.false_eq_true, ↓reduceIte]
            · dsimp only [hybridMachineNext]
              simp only [hL, hoffF, Bool.false_eq_true, ↓reduceIte]
        · simpa [xNext, hL] using (hloc_res hL).1
      · have hLF : cfg.useLocalSolver = false := Bool.eq_false_iff.mpr hL
        simp only [hLF, Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, ?_, trivial⟩
        · simp only [xNext, hLF, Bool.false_eq_true, ↓reduceIte]
        · dsimp only [hybridMachineNext]
          simp only [hLF, Bool.false_eq_true, ↓reduceIte]
    · dsimp only [hybridMachineNext, res, τUsed, xNext] at hle ⊢
      simp only [hle, ↓reduceIte, and_self]
    · dsimp only [hybridMachineNext, res, τUsed, xNext] at hgt ⊢
      simp only [hgt, ↓reduceIte, and_self]
    · dsimp only [hybridMachineNext, res, τUsed, xNext] at hlb ⊢
      simp only [hlb.1, lbCutCond_true.mpr hlb.2, Bool.and_self, ↓reduceIte]
    · dsimp only [hybridMachineNext, res, τUsed, xNext] at hnolb ⊢
      by_cases hC : cfg.useLBCuts = true
      · have hnot : ¬ ShouldAddLBCut f (cpSolve cur.oracle).1 _ := fun h ↦ hnolb ⟨hC, h⟩
        simp only [hC, lbCutCond_false.mpr hnot, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      · have hCf : cfg.useLBCuts = false := Bool.eq_false_iff.mpr hC
        simp only [hCf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · simp only [xNext, hL, ↓reduceIte]
    exact (hloc_res hL).2 hO

/-- **Universal finite termination and `ε`-optimality of the hybrid cutting-plane method**
across all `CP(A)` solvers and local solvers for `CPM`, `PGM-τ`, `PGM-LB` (with monotone local
search), and `PGM-τ-LB`, with iteration bound `K ≤ 2 * X.ncard`. -/
theorem forall_selector_hybridCPM_finite_termination {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) {X : Set E} (hXfin : X.Finite) {cfg : SolverConfig}
    (hcfg : cfg.useLocalSolver = false ∨ cfg.useOffset = true ∨ cfg.useLBCuts = true)
    {κg κτ ε : ℝ} (hκg : κg ∈ Set.Ioc (0 : ℝ) 1) (hκτ : κτ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε)
    {x₀ : E} (hx₀ : x₀ ∈ X) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (cpSolve : Set E → E × ℝ)
    (hcp : ∀ A : Set E, A ⊆ X → A.Finite → A.Nonempty →
      IsCuttingPlaneOptimal f X A (cpSolve A).1 (cpSolve A).2)
    (localSolve : Set E → E → E)
    (hloc : ∀ (A : Set E) (xStart : E), A ⊆ X → A.Finite → xStart ∈ A →
      localSolve A xStart ∈ A ∧
        (cfg.useLocalSolver = true ∧ cfg.useOffset = false → f (localSolve A xStart) ≤ f xStart)) :
    ∃ (K : ℕ) (s : ℕ → HybridCPMIter E),
      K ≤ 2 * X.ncard ∧
      IsHybridCPMFiniteSeq f X cfg κg κτ ε x₀ τ₀ s K ∧
      (s K).xUB ∈ X ∧ ∀ y ∈ X, f ((s K).xUB) ≤ f y + ε := by
  classical
  let st : ℕ → Bool × HybridCPMIter E :=
    Nat.rec (false, hybridCPMInit f cfg x₀ τ₀) fun _ cur ↦
      hybridMachineStep f X cfg κg κτ ε cpSolve localSolve cur
  let s : ℕ → HybridCPMIter E := fun k ↦ (st k).2
  have hInv : ∀ k : ℕ, (st k).1 = false →
      (s k).oracle ⊆ X ∧ (s k).oracle.Finite ∧ (s k).oracle.Nonempty ∧
      (s k).xUB ∈ X ∧ (s k).ub = f (s k).xUB ∧ 0 < (s k).tau ∧
      (cfg.useLocalSolver = false → ∀ y ∈ (s k).oracle, (s k).ub ≤ f y) := fun k ↦ by
    induction k with
    | zero =>
      intro _
      refine ⟨Set.singleton_subset_iff.mpr hx₀, Set.finite_singleton x₀,
        Set.singleton_nonempty x₀, hx₀, rfl, hτ₀, fun _ y hy ↦ ?_⟩
      change y ∈ (hybridCPMInit f cfg x₀ τ₀).oracle at hy
      rw [hybridCPMInit_oracle, Set.mem_singleton_iff] at hy
      subst hy
      exact le_rfl
    | succ k ih =>
      intro hk1_false
      have hk0_false : (st k).1 = false := by
        by_contra hnot
        have hk0_true : (st k).1 = true := Bool.eq_true_of_not_eq_false hnot
        have hstep_eq : st (k + 1) = st k := by
          change hybridMachineStep f X cfg κg κτ ε cpSolve localSolve (st k) = st k
          dsimp only [hybridMachineStep]
          simp only [hk0_true, ↓reduceIte]
        have hcontra : (st (k + 1)).1 = true := by rw [hstep_eq]; exact hk0_true
        rw [hk1_false] at hcontra
        exact Bool.false_ne_true hcontra
      obtain ⟨hor, hfin, hne, hxub, hub, htau, hor_ub⟩ := ih hk0_false
      have hgap : ε < (s k).ub - (cpSolve (s k).oracle).2 := by
        by_contra hnot
        have hnot' : ¬ ε < (st k).2.ub - (cpSolve (st k).2.oracle).2 := hnot
        have hstep_eq : st (k + 1) = (true, (st k).2) := by
          change hybridMachineStep f X cfg κg κτ ε cpSolve localSolve (st k) = (true, (st k).2)
          dsimp only [hybridMachineStep]
          simp only [hk0_false, Bool.false_eq_true, ↓reduceIte, hnot']
        have hcontra : (st (k + 1)).1 = true := by rw [hstep_eq]
        rw [hk1_false] at hcontra
        exact Bool.false_ne_true hcontra
      have hnext_eq : s (k + 1) = hybridMachineNext f X cfg κg κτ cpSolve localSolve (s k) := by
        have hgap' : ε < (st k).2.ub - (cpSolve (st k).2.oracle).2 := hgap
        change (hybridMachineStep f X cfg κg κτ ε cpSolve localSolve (st k)).2 = _
        dsimp only [hybridMachineStep]
        simp only [hk0_false, Bool.false_eq_true, ↓reduceIte, hgap']
        rfl
      obtain ⟨hw, _⟩ := hybridMachineNext_isHybridCPMStepWith hXfin hε hκg hκτ cpSolve hcp
        localSolve hloc hor hfin hne htau hgap
      rw [← hnext_eq] at hw
      obtain ⟨hor', hor_sub', hxub', hub', _, htau'⟩ :=
        hw.invariants hε hκg.1 hκτ.1 hor hxub hub htau
      refine ⟨hor', hXfin.subset hor', hne.mono hor_sub', hxub', hub', htau', fun hlocF ↦ ?_⟩
      exact hw.forall_oracle_ub_le hlocF (hor_ub hlocF)
  have hstep_drop : ∀ k : ℕ, (st (k + 1)).1 = false →
      (st k).1 = false ∧
      IsHybridCPMStep f X cfg κg κτ ε (s k) (s (k + 1)) ∧
      hybridPotential f X (s (k + 1)) < hybridPotential f X (s k) := fun k hk1_false ↦ by
    have hk0_false : (st k).1 = false := by
      by_contra hnot
      have hk0_true : (st k).1 = true := Bool.eq_true_of_not_eq_false hnot
      have hstep_eq : st (k + 1) = st k := by
        change hybridMachineStep f X cfg κg κτ ε cpSolve localSolve (st k) = st k
        dsimp only [hybridMachineStep]
        simp only [hk0_true, ↓reduceIte]
      have hcontra : (st (k + 1)).1 = true := by rw [hstep_eq]; exact hk0_true
      rw [hk1_false] at hcontra
      exact Bool.false_ne_true hcontra
    obtain ⟨hor, hfin, hne, hxub, hub, htau, hor_ub⟩ := hInv k hk0_false
    have hgap : ε < (s k).ub - (cpSolve (s k).oracle).2 := by
      by_contra hnot
      have hnot' : ¬ ε < (st k).2.ub - (cpSolve (st k).2.oracle).2 := hnot
      have hstep_eq : st (k + 1) = (true, (st k).2) := by
        change hybridMachineStep f X cfg κg κτ ε cpSolve localSolve (st k) = (true, (st k).2)
        dsimp only [hybridMachineStep]
        simp only [hk0_false, Bool.false_eq_true, ↓reduceIte, hnot']
      have hcontra : (st (k + 1)).1 = true := by rw [hstep_eq]
      rw [hk1_false] at hcontra
      exact Bool.false_ne_true hcontra
    have hnext_eq : s (k + 1) = hybridMachineNext f X cfg κg κτ cpSolve localSolve (s k) := by
      have hgap' : ε < (st k).2.ub - (cpSolve (st k).2.oracle).2 := hgap
      change (hybridMachineStep f X cfg κg κτ ε cpSolve localSolve (st k)).2 = _
      dsimp only [hybridMachineStep]
      simp only [hk0_false, Bool.false_eq_true, ↓reduceIte, hgap']
      rfl
    let τUsedk := if cfg.useOffset then min (s k).tau (κg * ((s k).ub - (cpSolve (s k).oracle).2))
      else 0
    let xNextk := if cfg.useLocalSolver then
      localSolve (X ∩ cutSet f (s k).oracle (s k).ub τUsedk) (cpSolve (s k).oracle).1
      else (cpSolve (s k).oracle).1
    obtain ⟨hw, hmono⟩ := hybridMachineNext_isHybridCPMStepWith hXfin hε hκg hκτ cpSolve hcp
      localSolve hloc hor hfin hne htau hgap
    have hw' : IsHybridCPMStepWith f X cfg κg κτ ε (cpSolve (s k).oracle).1
        (cpSolve (s k).oracle).2 xNextk (s k) (s (k + 1)) := by
      change IsHybridCPMStepWith f X cfg κg κτ ε (cpSolve (s k).oracle).1
        (cpSolve (s k).oracle).2 xNextk (s k) (hybridMachineNext f X cfg κg κτ cpSolve localSolve
          (s k)) at hw
      rwa [← hnext_eq] at hw
    have hcfg_branch : cfg.useLocalSolver = false ∨ cfg.useOffset = true ∨
        (cfg.useLBCuts = true ∧ f xNextk ≤ f (cpSolve (s k).oracle).1) := by
      rcases hcfg with hf | ht | hl
      · exact Or.inl hf
      · exact Or.inr (Or.inl ht)
      · by_cases hL : cfg.useLocalSolver = true
        · by_cases hO : cfg.useOffset = true
          · exact Or.inr (Or.inl hO)
          · exact Or.inr (Or.inr ⟨hl, hmono ⟨hL, Bool.eq_false_iff.mpr hO⟩⟩)
        · exact Or.inl (Bool.eq_false_iff.mpr hL)
    exact ⟨hk0_false, IsHybridCPMStep.of_with hw',
      hw'.hybridPotential_lt hconv hdiff hXfin hε hκg.1 hκτ.1 hor hxub hub htau hor_ub hcfg_branch⟩
  have hex_stop : ∃ K : ℕ, (st K).1 = true := by
    by_contra hnever
    push Not at hnever
    have hall_false : ∀ k : ℕ, (st k).1 = false := fun k ↦ Bool.eq_false_iff.mpr (hnever k)
    have hbound : ∀ k : ℕ, k + hybridPotential f X (s k) ≤ hybridPotential f X (s 0) := fun k ↦ by
      induction k with
      | zero => simp
      | succ m ih =>
        have hlt := (hstep_drop m (hall_false (m + 1))).2.2
        omega
    have hcontra := hbound (hybridPotential f X (s 0) + 1)
    omega
  let Kstop : ℕ := Nat.find hex_stop
  have hKstop_pos : 0 < Kstop := by
    by_contra hK0
    have hKz : Kstop = 0 := Nat.eq_zero_of_not_pos hK0
    have htrue := Nat.find_spec hex_stop
    change (st Kstop).1 = true at htrue
    rw [hKz] at htrue
    exact Bool.false_ne_true htrue
  let K : ℕ := Kstop - 1
  have hK_succ : K + 1 = Kstop := Nat.sub_add_cancel hKstop_pos
  have hbefore_false : ∀ k ≤ K, (st k).1 = false := fun k hk ↦
    Bool.eq_false_iff.mpr (Nat.find_min hex_stop (by omega))
  have hK_term : IsHybridCPMTerminated f X ε (s K) := by
    have hK_false : (st K).1 = false := hbefore_false K le_rfl
    have hstop_true : (st (K + 1)).1 = true := hK_succ ▸ Nat.find_spec hex_stop
    have hle : (s K).ub - (cpSolve (s K).oracle).2 ≤ ε := by
      by_contra hgt
      have hlt : ε < (st K).2.ub - (cpSolve (st K).2.oracle).2 := lt_of_not_ge hgt
      have hfalse : (st (K + 1)).1 = false := by
        change (hybridMachineStep f X cfg κg κτ ε cpSolve localSolve (st K)).1 = false
        dsimp only [hybridMachineStep]
        simp only [hK_false, Bool.false_eq_true, ↓reduceIte, hlt]
      rw [hstop_true] at hfalse
      exact Bool.false_ne_true.symm hfalse
    obtain ⟨_, hfinK, hneK, _, _, _, _⟩ := hInv K hK_false
    have horK : (s K).oracle ⊆ X := (hInv K hK_false).1
    have hoptK := hcp (s K).oracle horK hfinK hneK
    exact ⟨(cpSolve (s K).oracle).1, hoptK.1.1, (cpSolve (s K).oracle).2, hoptK, hle⟩
  have hseq : IsHybridCPMFiniteSeq f X cfg κg κτ ε x₀ τ₀ s K := by
    refine ⟨rfl, fun k hk ↦ ?_, hK_term⟩
    exact (hstep_drop k (hbefore_false (k + 1) (Nat.succ_le_of_lt hk))).2.1
  have hbound : ∀ k ≤ K, k + hybridPotential f X (s k) ≤ hybridPotential f X (s 0) := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < K := Nat.lt_of_succ_le hk
      have hlt := (hstep_drop m (hbefore_false (m + 1) (Nat.succ_le_of_lt hm_lt))).2.2
      have ihm := ih hm_lt.le
      omega
  have hK_le : K ≤ 2 * X.ncard := by
    have h0 := hbound K le_rfl
    have hle0 := hybridPotential_le_two_mul_ncard f hXfin (s 0)
    omega
  obtain ⟨hxub, heps⟩ := hseq.eps_optimal hconv hdiff hε hκg.1 hκτ.1 hx₀ hτ₀
  exact ⟨K, s, hK_le, hseq, hxub, heps⟩

end PotentialAndTermination

/-! ### Finite-set Algorithm 3 termination and existential Algorithm 2 termination -/

section GeneralFinitePGM

/-- **Finite-set discrete projection isolation**: in any real inner product space `E`, for any
finite set `A`, `x ∈ A`, and `v : E`, there exists `η₀ > 0` such that `Π_A(x - η • v) = {x}` for
all `η ∈ (0, η₀)`. -/
theorem metricProjSet_eq_singleton_of_finite {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A : Set E} (hAfin : A.Finite) {x : E} (hx : x ∈ A) (v : E) :
    ∃ η₀ > (0 : ℝ), ∀ η ∈ Set.Ioo (0 : ℝ) η₀, metricProjSet A (x - η • v) = {x} := by
  classical
  let A_fin : Finset E := hAfin.toFinset
  let others : Finset E := A_fin.erase x
  by_cases ho : others.Nonempty
  · let δ : ℝ := others.inf' ho fun u ↦ ‖u - x‖
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_inf'_iff]
      intro u hu
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_erase.mp hu).1)
    let M : ℝ := 1 + ‖v‖ * A_fin.sum fun u ↦ ‖u - x‖
    have hM_pos : 0 < M := by positivity
    refine ⟨δ ^ 2 / (2 * M), by positivity, fun η ⟨hη_pos, hη_lt⟩ ↦ ?_⟩
    have hstrict : ∀ w ∈ A, w ≠ x →
        ‖x - (x - η • v)‖ ^ 2 < ‖w - (x - η • v)‖ ^ 2 := fun w hwA hwx ↦ by
      have hw_others : w ∈ others := Finset.mem_erase.mpr ⟨hwx, (hAfin.mem_toFinset).mpr hwA⟩
      have hδ_le : δ ≤ ‖w - x‖ := Finset.inf'_le (fun u ↦ ‖u - x‖) hw_others
      have hsq_ge : δ ^ 2 ≤ ‖w - x‖ ^ 2 := sq_le_sq' (by linarith [hδ_pos]) hδ_le
      have hw_mem : w ∈ A_fin := (hAfin.mem_toFinset).mpr hwA
      have hw_le_sum : ‖w - x‖ ≤ A_fin.sum fun u ↦ ‖u - x‖ :=
        Finset.single_le_sum (fun u _ ↦ norm_nonneg (u - x)) hw_mem
      have hinner_bound : |⟪v, w - x⟫_ℝ| ≤ ‖v‖ * A_fin.sum fun u ↦ ‖u - x‖ :=
        (abs_real_inner_le_norm v (w - x)).trans
          (mul_le_mul_of_nonneg_left hw_le_sum (norm_nonneg v))
      have h2η_lt : 2 * η * (‖v‖ * A_fin.sum fun u ↦ ‖u - x‖) < δ ^ 2 := by
        have hlt1 : 2 * η * M < δ ^ 2 := by
          have hmul := mul_lt_mul_of_pos_right hη_lt (by positivity : 0 < 2 * M)
          rw [div_mul_cancel₀ _ (by positivity : 2 * M ≠ 0)] at hmul
          linarith
        have hle1 : ‖v‖ * A_fin.sum (fun u ↦ ‖u - x‖) ≤ M := by
          dsimp [M]; linarith
        have hle2 := mul_le_mul_of_nonneg_left hle1 (by positivity : 0 ≤ 2 * η)
        linarith
      have hcross : -(2 * η * ⟪v, w - x⟫_ℝ) < δ ^ 2 := by
        have hab : -(2 * η * ⟪v, w - x⟫_ℝ) ≤ 2 * η * |⟪v, w - x⟫_ℝ| := by
          nlinarith [neg_le_abs ⟪v, w - x⟫_ℝ, hη_pos]
        have hmul := mul_le_mul_of_nonneg_left hinner_bound (by positivity : 0 ≤ 2 * η)
        linarith
      have hexp : ‖w - (x - η • v)‖ ^ 2 =
          ‖w - x‖ ^ 2 + 2 * η * ⟪v, w - x⟫_ℝ + ‖η • v‖ ^ 2 := by
        rw [show w - (x - η • v) = (w - x) + η • v by abel, norm_add_sq_real,
          inner_smul_right, real_inner_comm (w - x) v]
        ring
      have hleft : ‖x - (x - η • v)‖ ^ 2 = ‖η • v‖ ^ 2 := by
        rw [show x - (x - η • v) = η • v by abel]
      rw [hexp, hleft]
      linarith
    ext y
    rw [Set.mem_singleton_iff]
    refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · by_contra hyx
      have hlt := hstrict y hy.1 hyx
      have hle := (mem_metricProjSet_iff_sq.mp hy).2 x hx
      linarith
    · rw [hy, mem_metricProjSet_iff_sq]
      refine ⟨hx, fun w hwA ↦ ?_⟩
      by_cases hwx : w = x
      · rw [hwx]
      · exact (hstrict w hwA hwx).le
  · refine ⟨1, zero_lt_one, fun η _ ↦ ?_⟩
    have hsing : A = {x} := by
      ext y
      rw [Set.mem_singleton_iff]
      refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ hx⟩
      by_contra hyx
      exact ho ⟨y, Finset.mem_erase.mpr ⟨hyx, (hAfin.mem_toFinset).mpr hy⟩⟩
    ext y
    simp only [mem_metricProjSet_iff, hsing, Set.mem_singleton_iff, forall_eq]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ le_rfl⟩⟩

section FiniteHilbertPGM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma exists_isPGMInnerFirstStop_of_selector_finite {A : Set E} (hAfin : A.Finite)
    (f : E → ℝ) (α β γPrev : ℝ) (hβ : β ∈ Set.Ioo 0 1) (hγ : 0 < γPrev)
    {xPrev : E} (hx : xPrev ∈ A) (proj : E → E)
    (hproj : ∀ z : E, proj z ∈ metricProjSet A z) :
    ∃ k : ℕ, IsPGMInnerFirstStop A f α β γPrev xPrev
      (proj (xPrev - pgmTrialStep γPrev β k • gradient f xPrev)) k := by
  classical
  let y : ℕ → E := fun i ↦ proj (xPrev - pgmTrialStep γPrev β i • gradient f xPrev)
  let P : ℕ → Prop := fun i ↦
    y i = xPrev ∨ SatisfiesPGSuffDecrease f α (pgmTrialStep γPrev β i) xPrev (y i) ∨
      SatisfiesPGQualityRatio f α xPrev (y i)
  have hex : ∃ k : ℕ, P k := by
    obtain ⟨η₀, hη₀, hsing⟩ := metricProjSet_eq_singleton_of_finite hAfin hx (gradient f xPrev)
    have htend := tendsto_pgmTrialStep_zero γPrev hβ.1.le hβ.2
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend) η₀ hη₀
    have hK_lt : pgmTrialStep γPrev β K < η₀ := by
      have hdist := hK K le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_pos (pgmTrialStep_pos hγ hβ.1 K)] at hdist
    have hset : metricProjSet A (xPrev - pgmTrialStep γPrev β K • gradient f xPrev) = {xPrev} :=
      hsing (pgmTrialStep γPrev β K) ⟨pgmTrialStep_pos hγ hβ.1 K, hK_lt⟩
    have hyK_mem : y K ∈ ({xPrev} : Set E) := by
      rw [← hset]
      exact hproj _
    exact ⟨K, Or.inl (Set.mem_singleton_iff.mp hyK_mem)⟩
  let k : ℕ := Nat.find hex
  refine ⟨k, hproj _, Nat.find_spec hex, fun i hi ↦ ?_⟩
  have hnot := Nat.find_min hex hi
  simp only [P, not_or] at hnot
  exact ⟨y i, hproj _, hnot.1, hnot.2.1, hnot.2.2⟩

/-- **Finite-set projected-gradient termination in arbitrary complete inner product spaces**:
for any finite set `A ⊆ E`, `x₀ ∈ A`, `α, β ∈ (0, 1)`, and `γ₀ > 0`, there exists a finite trace
`IsPGMFiniteSeq` with `J < A.ncard`, strictly decreasing objective before termination, and
terminal PGM-criticality. -/
theorem exists_pgm_finite_exact_termination_of_finite (f : E → ℝ) {A : Set E} (hAfin : A.Finite)
    {x₀ : E} (hx₀ : x₀ ∈ A) {α β γ₀ : ℝ} (hα : α ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1)
    (hγ₀ : 0 < γ₀) :
    ∃ (J : ℕ) (x : ℕ → E) (γ : ℕ → ℝ),
      J < A.ncard ∧
      IsPGMFiniteSeq A f α β γ₀ x₀ x γ J ∧
      (∀ j ≤ J, x j ∈ A) ∧
      (∀ j < J, f (x (j + 1)) < f (x j)) ∧
      IsPGMCritical A f (x J) ∧
      f (x J) ≤ f x₀ := by
  classical
  let proj : E → E := fun z ↦ (nonempty_metricProjSet_of_finite hAfin ⟨x₀, hx₀⟩ z).some
  have hproj : ∀ z : E, proj z ∈ metricProjSet A z :=
    fun z ↦ (nonempty_metricProjSet_of_finite hAfin ⟨x₀, hx₀⟩ z).some_mem
  have haux : ∀ m : ℕ, ∀ (y₀ : E) (δ₀ : ℝ), y₀ ∈ A → 0 < δ₀ →
      ({y ∈ A | f y < f y₀}).ncard ≤ m →
      ∃ (J : ℕ) (x : ℕ → E) (γ : ℕ → ℝ), IsPGMFiniteSeq A f α β δ₀ y₀ x γ J := by
    intro m
    induction m with
    | zero =>
      intro y₀ δ₀ hy₀ hδ₀ hm0
      obtain ⟨k, hstop⟩ :=
        exists_isPGMInnerFirstStop_of_selector_finite hAfin f α β δ₀ hβ hδ₀ hy₀ proj hproj
      let y₁ := proj (y₀ - pgmTrialStep δ₀ β k • gradient f y₀)
      have heq : y₁ = y₀ := by
        by_contra hne
        have hlt := hstop.lt_of_ne hy₀ hα.1 hβ.1 hδ₀ hne
        have hpos : 0 < ({y ∈ A | f y < f y₀}).ncard :=
          (Set.ncard_pos (hAfin.subset (Set.sep_subset A _))).mpr ⟨y₁, hstop.mem_next, hlt⟩
        omega
      have hstop' : IsPGMInnerFirstStop A f α β δ₀ y₀ y₀ k := by
        have heq' : proj (y₀ - pgmTrialStep δ₀ β k • gradient f y₀) = y₀ := heq
        rwa [heq'] at hstop
      refine ⟨0, fun _ ↦ y₀, fun _ ↦ δ₀, rfl, rfl, fun _ hj ↦ absurd hj (Nat.not_lt_zero _),
        ⟨k, hstop'⟩⟩
    | succ m ih =>
      intro y₀ δ₀ hy₀ hδ₀ hle_m
      obtain ⟨k, hstop⟩ :=
        exists_isPGMInnerFirstStop_of_selector_finite hAfin f α β δ₀ hβ hδ₀ hy₀ proj hproj
      let y₁ := proj (y₀ - pgmTrialStep δ₀ β k • gradient f y₀)
      by_cases heq : y₁ = y₀
      · have hstop' : IsPGMInnerFirstStop A f α β δ₀ y₀ y₀ k := by
          have heq' : proj (y₀ - pgmTrialStep δ₀ β k • gradient f y₀) = y₀ := heq
          rwa [heq'] at hstop
        refine ⟨0, fun _ ↦ y₀, fun _ ↦ δ₀, rfl, rfl, fun _ hj ↦ absurd hj (Nat.not_lt_zero _),
          ⟨k, hstop'⟩⟩
      · have hlt : f y₁ < f y₀ := hstop.lt_of_ne hy₀ hα.1 hβ.1 hδ₀ heq
        have hss : {y ∈ A | f y < f y₁} ⊂ {y ∈ A | f y < f y₀} := by
          refine ⟨fun y ⟨hyA, hy1⟩ ↦ ⟨hyA, hy1.trans hlt⟩, fun hrev ↦ ?_⟩
          have hy₁_mem : y₁ ∈ {y ∈ A | f y < f y₀} := ⟨hstop.mem_next, hlt⟩
          exact lt_irrefl _ (hrev hy₁_mem).2
        have hcard_lt : ({y ∈ A | f y < f y₁}).ncard < ({y ∈ A | f y < f y₀}).ncard :=
          Set.ncard_lt_ncard hss (hAfin.subset (Set.sep_subset A _))
        obtain ⟨J', x', γ', hseq'⟩ := ih y₁ (pgmTrialStep δ₀ β k) hstop.mem_next
          (pgmTrialStep_pos hδ₀ hβ.1 k) (by omega)
        let x : ℕ → E := fun j ↦ match j with | 0 => y₀ | j + 1 => x' j
        let γ : ℕ → ℝ := fun j ↦ match j with | 0 => δ₀ | j + 1 => γ' j
        refine ⟨J' + 1, x, γ, rfl, rfl, fun j hj ↦ ?_, ?_⟩
        · cases j with
          | zero =>
            have hstop' : IsPGMInnerFirstStop A f α β (γ 0) (x 0) (x 1) k := by
              simpa [x, γ, hseq'.1] using hstop
            exact ⟨k, hstop', hseq'.2.1, by simpa [x, hseq'.1] using heq⟩
          | succ j' => exact hseq'.2.2.1 j' (Nat.succ_lt_succ_iff.mp hj)
        · exact hseq'.2.2.2
  obtain ⟨J, x, γ, hseq⟩ := haux ({y ∈ A | f y < f x₀}).ncard x₀ γ₀ hx₀ hγ₀ le_rfl
  exact ⟨J, x, γ, hseq.lt_ncard hAfin hx₀ hα.1 hβ.1 hγ₀, hseq, hseq.mem_of_le hx₀,
    fun j hj ↦ hseq.strict_decrease_of_lt hx₀ hα.1 hβ.1 hγ₀ hj, hseq.isPGMCritical hβ.1 hγ₀,
    hseq.le_init hx₀ hα.1 hβ.1 hγ₀⟩

private noncomputable def finitePGMTerminal (f : E → ℝ) (A : Set E) (hAfin : A.Finite)
    (xStart : E) (hx : xStart ∈ A) : E :=
  let h := exists_pgm_finite_exact_termination_of_finite f hAfin hx
    (α := (1 / 2 : ℝ)) (β := (1 / 2 : ℝ)) (γ₀ := (1 : ℝ))
    (by constructor <;> norm_num) (by constructor <;> norm_num) one_pos
  h.choose_spec.choose h.choose

private lemma finitePGMTerminal_mem_and_le (f : E → ℝ) (A : Set E) (hAfin : A.Finite)
    (xStart : E) (hx : xStart ∈ A) :
    finitePGMTerminal f A hAfin xStart hx ∈ A ∧
      f (finitePGMTerminal f A hAfin xStart hx) ≤ f xStart := by
  let h := exists_pgm_finite_exact_termination_of_finite f hAfin hx
    (α := (1 / 2 : ℝ)) (β := (1 / 2 : ℝ)) (γ₀ := (1 : ℝ))
    (by constructor <;> norm_num) (by constructor <;> norm_num) one_pos
  rcases h.choose_spec.choose_spec.choose_spec with ⟨_, _, hmem, _, _, hle⟩
  exact ⟨hmem h.choose le_rfl, hle⟩

/-- **Finite termination and `ε`-optimality of the hybrid cutting-plane method** on any finite
domain `X` (using finite projected-gradient descent on `X ∩ cutSet` as its local solver) for
`CPM`, `PGM-τ`, `PGM-LB`, and `PGM-τ-LB`. -/
theorem exists_hybridCPM_finite_termination {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) {X : Set E} (hXfin : X.Finite) {cfg : SolverConfig}
    (hcfg : cfg.useLocalSolver = false ∨ cfg.useOffset = true ∨ cfg.useLBCuts = true)
    {κg κτ ε : ℝ} (hκg : κg ∈ Set.Ioc (0 : ℝ) 1) (hκτ : κτ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε)
    {x₀ : E} (hx₀ : x₀ ∈ X) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    ∃ (K : ℕ) (s : ℕ → HybridCPMIter E),
      K ≤ 2 * X.ncard ∧
      IsHybridCPMFiniteSeq f X cfg κg κτ ε x₀ τ₀ s K ∧
      (s K).xUB ∈ X ∧ ∀ y ∈ X, f ((s K).xUB) ≤ f y + ε := by
  classical
  let cpSolve : Set E → E × ℝ := fun A ↦
    if h : A.Finite ∧ A.Nonempty then
      ( (exists_isCuttingPlaneOptimal f hXfin ⟨x₀, hx₀⟩ h.1 h.2).choose,
        (exists_isCuttingPlaneOptimal f hXfin ⟨x₀, hx₀⟩ h.1 h.2).choose_spec.2.choose )
    else (x₀, 0)
  have hcp : ∀ A : Set E, A ⊆ X → A.Finite → A.Nonempty →
      IsCuttingPlaneOptimal f X A (cpSolve A).1 (cpSolve A).2 := fun A _ hAfin hAne ↦ by
    have hcp_eq : cpSolve A =
        ( (exists_isCuttingPlaneOptimal f hXfin ⟨x₀, hx₀⟩ hAfin hAne).choose,
          (exists_isCuttingPlaneOptimal f hXfin ⟨x₀, hx₀⟩ hAfin hAne).choose_spec.2.choose ) := by
      dsimp only [cpSolve]
      split_ifs with h
      · rfl
      · exact absurd ⟨hAfin, hAne⟩ h
    rw [hcp_eq]
    exact (exists_isCuttingPlaneOptimal f hXfin ⟨x₀, hx₀⟩ hAfin hAne).choose_spec.2.choose_spec
  let localSolve : Set E → E → E := fun A xStart ↦
    if h : A.Finite ∧ xStart ∈ A then finitePGMTerminal f A h.1 xStart h.2 else xStart
  have hloc : ∀ (A : Set E) (xStart : E), A ⊆ X → A.Finite → xStart ∈ A →
      localSolve A xStart ∈ A ∧
        (cfg.useLocalSolver = true ∧ cfg.useOffset = false → f (localSolve A xStart) ≤ f xStart) :=
    fun A xStart _ hAfin hxStart ↦ by
      have hls_eq : localSolve A xStart = finitePGMTerminal f A hAfin xStart hxStart := by
        dsimp only [localSolve]
        split_ifs with h
        · rfl
        · exact absurd ⟨hAfin, hxStart⟩ h
      rw [hls_eq]
      have hres := finitePGMTerminal_mem_and_le f A hAfin xStart hxStart
      exact ⟨hres.1, fun _ ↦ hres.2⟩
  exact forall_selector_hybridCPM_finite_termination hconv hdiff hXfin hcfg hκg hκτ hε hx₀ hτ₀
    cpSolve hcp localSolve hloc

end FiniteHilbertPGM

end GeneralFinitePGM

/-! ### End-to-end Algorithm 2 + Algorithm 3 (`PGM`) on integer-lattice domains -/

section LatticeHybridPGM

/-- **End-to-end universal termination of hybrid CPM coupled with projected-gradient descent** on
any compact integer-lattice subset `X ⊆ ℤⁿ`: across all `CP(A)` solvers `cpSolve` and all
Euclidean projection tie-breaking selectors `proj`, hybrid CPM with `PGM` local subproblem calls
terminates in at most `2 * X.ncard` iterations at an `ε`-optimal solution under `CPM`, `PGM-τ`,
`PGM-LB`, and `PGM-τ-LB`. -/
theorem forall_selector_hybridCPM_pgm_finite_termination {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hconv : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : X ⊆ intLattice n) (hXcpt : IsCompact X) {cfg : SolverConfig}
    (hcfg : cfg.useLocalSolver = false ∨ cfg.useOffset = true ∨ cfg.useLBCuts = true)
    {κg κτ ε : ℝ} (hκg : κg ∈ Set.Ioc (0 : ℝ) 1) (hκτ : κτ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ X) {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    {α β γ₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hγ₀ : 0 < γ₀)
    (cpSolve : Set (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) × ℝ)
    (hcp : ∀ A : Set (EuclideanSpace ℝ (Fin n)), A ⊆ X → A.Finite → A.Nonempty →
      IsCuttingPlaneOptimal f X A (cpSolve A).1 (cpSolve A).2)
    (proj : Set (EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hproj : ∀ A : Set (EuclideanSpace ℝ (Fin n)), A ⊆ X → A.Nonempty →
      ∀ z : EuclideanSpace ℝ (Fin n), proj A z ∈ metricProjSet A z) :
    ∃ (K : ℕ) (s : ℕ → HybridCPMIter (EuclideanSpace ℝ (Fin n))),
      K ≤ 2 * X.ncard ∧
      IsHybridCPMFiniteSeq f X cfg κg κτ ε x₀ τ₀ s K ∧
      (s K).xUB ∈ X ∧ ∀ y ∈ X, f ((s K).xUB) ≤ f y + ε := by
  classical
  have hXfin : X.Finite := finite_intLattice_subset_of_isCompact hX hXcpt
  let pgmSolve : Set (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) := fun A xStart ↦
    if h : A ⊆ X ∧ A.Finite ∧ xStart ∈ A then
      let hterm := forall_selector_pgm_finite_exact_termination f (h.1.trans hX) h.2.1.isCompact
        h.2.2 hα hβ hγ₀ (proj A) (hproj A h.1 ⟨xStart, h.2.2⟩)
      hterm.choose_spec.choose hterm.choose
    else xStart
  have hloc : ∀ (A : Set (EuclideanSpace ℝ (Fin n))) (xStart : EuclideanSpace ℝ (Fin n)),
      A ⊆ X → A.Finite → xStart ∈ A →
      pgmSolve A xStart ∈ A ∧
        (cfg.useLocalSolver = true ∧ cfg.useOffset = false → f (pgmSolve A xStart) ≤ f xStart) :=
    fun A xStart hAX hAfin hxStart ↦ by
      have hterm := forall_selector_pgm_finite_exact_termination f (hAX.trans hX) hAfin.isCompact
        hxStart hα hβ hγ₀ (proj A) (hproj A hAX ⟨xStart, hxStart⟩)
      have heq : pgmSolve A xStart = hterm.choose_spec.choose hterm.choose := by
        dsimp only [pgmSolve]
        split_ifs with h
        · rfl
        · exact absurd ⟨hAX, hAfin, hxStart⟩ h
      rw [heq]
      rcases hterm.choose_spec.choose_spec.choose_spec with ⟨_, _, hmem, _, _, hle, _⟩
      exact ⟨hmem hterm.choose le_rfl, fun _ ↦ hle⟩
  exact forall_selector_hybridCPM_finite_termination hconv hdiff hXfin hcfg hκg hκτ hε hx₀ hτ₀
    cpSolve hcp pgmSolve hloc

/-- Existential end-to-end termination of hybrid CPM coupled with projected-gradient descent on
any compact integer-lattice subset `X ⊆ ℤⁿ`. -/
theorem exists_hybridCPM_pgm_finite_termination {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hconv : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : X ⊆ intLattice n) (hXcpt : IsCompact X) {cfg : SolverConfig}
    (hcfg : cfg.useLocalSolver = false ∨ cfg.useOffset = true ∨ cfg.useLBCuts = true)
    {κg κτ ε : ℝ} (hκg : κg ∈ Set.Ioc (0 : ℝ) 1) (hκτ : κτ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ X) {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    {α β γ₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hγ₀ : 0 < γ₀) :
    ∃ (K : ℕ) (s : ℕ → HybridCPMIter (EuclideanSpace ℝ (Fin n))),
      K ≤ 2 * X.ncard ∧
      IsHybridCPMFiniteSeq f X cfg κg κτ ε x₀ τ₀ s K ∧
      (s K).xUB ∈ X ∧ ∀ y ∈ X, f ((s K).xUB) ≤ f y + ε := by
  classical
  have hXfin : X.Finite := finite_intLattice_subset_of_isCompact hX hXcpt
  let cpSolve : Set (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) × ℝ := fun A ↦
    if h : A.Finite ∧ A.Nonempty then
      ( (exists_isCuttingPlaneOptimal f hXfin ⟨x₀, hx₀⟩ h.1 h.2).choose,
        (exists_isCuttingPlaneOptimal f hXfin ⟨x₀, hx₀⟩ h.1 h.2).choose_spec.2.choose )
    else (x₀, 0)
  have hcp : ∀ A : Set (EuclideanSpace ℝ (Fin n)), A ⊆ X → A.Finite → A.Nonempty →
      IsCuttingPlaneOptimal f X A (cpSolve A).1 (cpSolve A).2 := fun A _ hAfin hAne ↦ by
    have hcp_eq : cpSolve A =
        ( (exists_isCuttingPlaneOptimal f hXfin ⟨x₀, hx₀⟩ hAfin hAne).choose,
          (exists_isCuttingPlaneOptimal f hXfin ⟨x₀, hx₀⟩ hAfin hAne).choose_spec.2.choose ) := by
      dsimp only [cpSolve]
      split_ifs with h
      · rfl
      · exact absurd ⟨hAfin, hAne⟩ h
    rw [hcp_eq]
    exact (exists_isCuttingPlaneOptimal f hXfin ⟨x₀, hx₀⟩ hAfin hAne).choose_spec.2.choose_spec
  let proj : Set (EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun A z ↦
    if h : A ⊆ X ∧ A.Nonempty then
      (nonempty_metricProjSet_of_finite (hXfin.subset h.1) h.2 z).some
    else z
  have hproj : ∀ A : Set (EuclideanSpace ℝ (Fin n)), A ⊆ X → A.Nonempty →
      ∀ z : EuclideanSpace ℝ (Fin n), proj A z ∈ metricProjSet A z := fun A hAX hAne z ↦ by
    have hp_eq : proj A z = (nonempty_metricProjSet_of_finite (hXfin.subset hAX) hAne z).some := by
      dsimp only [proj]
      split_ifs with h
      · rfl
      · exact absurd ⟨hAX, hAne⟩ h
    rw [hp_eq]
    exact (nonempty_metricProjSet_of_finite (hXfin.subset hAX) hAne z).some_mem
  exact forall_selector_hybridCPM_pgm_finite_termination f hconv hdiff hX hXcpt hcfg hκg hκτ hε
    hx₀ hτ₀ hα hβ hγ₀ cpSolve hcp proj hproj

end LatticeHybridPGM

/-! ### Non-termination cycling witness for plain `pgmConfig` -/

section NonTerminationWitness

private lemma exists_unitBox_fin2 :
    let p₀₀ : EuclideanSpace ℝ (Fin 2) := 0
    let p₁₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let p₀₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let p₁₁ : EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)
    let P : Set (EuclideanSpace ℝ (Fin 2)) := {z | ∀ i : Fin 2, 0 ≤ z i ∧ z i ≤ 1}
    TauCeti.IsConvexPolyhedron P ∧ Bornology.IsBounded P ∧ P.Nonempty ∧
      discreteFeasibleSet 2 P = {p₀₀, p₁₀, p₀₁, p₁₁} := by
  intro p₀₀ p₁₀ p₀₁ p₁₁ P
  let coord : Fin 2 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
  let g : Fin 2 × Bool → (EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ) := fun p ↦
    if p.2 then
      (coord p.1).toContinuousAffineMap - ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) 1
    else
      (-coord p.1).toContinuousAffineMap
  have hPpoly : TauCeti.IsConvexPolyhedron P := by
    have hEq : P = {z | ∀ p : Fin 2 × Bool, g p z ≤ 0} := by
      ext z
      simp only [P, Set.mem_ofPred_eq, Prod.forall, Bool.forall_bool, Bool.false_eq_true,
        ↓reduceIte, ContinuousAffineMap.coe_sub, ContinuousAffineMap.coe_const,
        ContinuousLinearMap.coe_toContinuousAffineMap, Pi.sub_apply, Function.const_apply,
        sub_nonpos, g]
      have hcoord (i : Fin 2) : coord i z = z i := rfl
      refine ⟨fun h i ↦ ⟨?_, ?_⟩, fun h i ↦ ?_⟩
      · change -(coord i z) ≤ 0
        rw [hcoord]
        linarith [(h i).1]
      · change coord i z ≤ 1
        rw [hcoord]
        exact (h i).2
      · obtain ⟨h0, h1⟩ := h i
        change -(coord i z) ≤ 0 at h0
        change coord i z ≤ 1 at h1
        rw [hcoord] at h0 h1
        exact ⟨by linarith, h1⟩
    rw [hEq]
    exact TauCeti.isConvexPolyhedron_setOf_forall g
  have hPbdd : Bornology.IsBounded P := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
    refine ⟨2, fun z hz ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖z‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      nlinarith [(hz 0).1, (hz 0).2, (hz 1).1, (hz 1).2]
    exact le_of_sq_le_sq hsq (by norm_num)
  have hp₀₀P : p₀₀ ∈ P := fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hEqX : discreteFeasibleSet 2 P = {p₀₀, p₁₀, p₀₁, p₁₁} := by
    ext z
    simp only [mem_discreteFeasibleSet_iff, mem_intLattice_iff, P, Set.mem_ofPred_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hzint, hzP⟩
      rcases hzint 0 with ⟨k₀, hk₀⟩
      rcases hzint 1 with ⟨k₁, hk₁⟩
      have h0_ge : 0 ≤ k₀ := by exact_mod_cast hk₀.symm ▸ (hzP 0).1
      have h0_le : k₀ ≤ 1 := by exact_mod_cast hk₀.symm ▸ (hzP 0).2
      have h1_ge : 0 ≤ k₁ := by exact_mod_cast hk₁.symm ▸ (hzP 1).1
      have h1_le : k₁ ≤ 1 := by exact_mod_cast hk₁.symm ▸ (hzP 1).2
      have hk0 : k₀ = 0 ∨ k₀ = 1 := by omega
      have hk1 : k₁ = 0 ∨ k₁ = 1 := by omega
      rcases hk0 with rfl | rfl <;> rcases hk1 with rfl | rfl
      · left; ext i; fin_cases i <;> simp [p₀₀, ← hk₀, ← hk₁]
      · right; right; left; ext i; fin_cases i <;> simp [p₀₁, ← hk₀, ← hk₁]
      · right; left; ext i; fin_cases i <;> simp [p₁₀, ← hk₀, ← hk₁]
      · right; right; right; ext i; fin_cases i <;> simp [p₁₁, ← hk₀, ← hk₁]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨fun i ↦ ⟨0, by fin_cases i <;> simp [p₀₀]⟩, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
      · refine ⟨fun i ↦ ⟨if i = 0 then 1 else 0, by fin_cases i <;> simp [p₁₀]⟩, fun i ↦ ?_⟩
        fin_cases i <;> simp [p₁₀]
      · refine ⟨fun i ↦ ⟨if i = 1 then 1 else 0, by fin_cases i <;> simp [p₀₁]⟩, fun i ↦ ?_⟩
        fin_cases i <;> simp [p₀₁]
      · refine ⟨fun i ↦ ⟨1, by fin_cases i <;> simp [p₁₁]⟩, fun i ↦ ?_⟩
        fin_cases i <;> simp [p₁₁]
  exact ⟨hPpoly, hPbdd, ⟨p₀₀, hp₀₀P⟩, hEqX⟩

private lemma hasGradientAt_cycling_quad :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun z ↦ 5 * (z 0 - (9 / 10 : ℝ) * z 1) ^ 2 - (1 / 5 : ℝ) * z 0 + (1 / 20 : ℝ) * z 1
    ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f ∧
      ∀ z : EuclideanSpace ℝ (Fin 2),
        gradient f z =
          (10 * (z 0 - (9 / 10 : ℝ) * z 1) - 1 / 5) • e₀ +
            (-9 * (z 0 - (9 / 10 : ℝ) * z 1) + 1 / 20) • e₁ := by
  intro e₀ e₁ f
  have hconv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp [f, smul_eq_mul]
    have hsq : (a * x 0 + b * y 0 - 9 / 10 * (a * x 1 + b * y 1)) ^ 2 ≤
        a * (x 0 - 9 / 10 * x 1) ^ 2 + b * (y 0 - 9 / 10 * y 1) ^ 2 := by
      have hlin : a * x 0 + b * y 0 - 9 / 10 * (a * x 1 + b * y 1) =
          a * (x 0 - 9 / 10 * x 1) + b * (y 0 - 9 / 10 * y 1) := by ring
      rw [hlin]
      nlinarith [sq_nonneg ((x 0 - 9 / 10 * x 1) - (y 0 - 9 / 10 * y 1)), mul_nonneg ha hb]
    nlinarith [show a * ((1 / 5 : ℝ) * x 0) + b * ((1 / 5 : ℝ) * y 0) =
      (1 / 5 : ℝ) * (a * x 0 + b * y 0) by ring,
      show a * ((1 / 20 : ℝ) * x 1) + b * ((1 / 20 : ℝ) * y 1) =
        (1 / 20 : ℝ) * (a * x 1 + b * y 1) by ring]
  let c₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
  let c₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
  have hgrad_at (z : EuclideanSpace ℝ (Fin 2)) :
      HasGradientAt f
        ((10 * (z 0 - (9 / 10 : ℝ) * z 1) - 1 / 5) • e₀ +
          (-9 * (z 0 - (9 / 10 : ℝ) * z 1) + 1 / 20) • e₁) z := by
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ w 0 - (9 / 10 : ℝ) * w 1
    let Lu : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := c₀ - (9 / 10 : ℝ) • c₁
    have hu : HasFDerivAt u Lu z := c₀.hasFDerivAt.sub (c₁.hasFDerivAt.const_smul (9 / 10 : ℝ))
    have hquad : HasFDerivAt (fun w ↦ 5 * u w ^ 2) ((10 * u z) • Lu) z := by
      have h5 := (hu.pow 2).const_mul 5
      refine h5.congr_fderiv ?_
      ext v
      simp [Lu, smul_eq_mul]
      ring
    have hfull : HasFDerivAt f ((10 * u z) • Lu - (1 / 5 : ℝ) • c₀ + (1 / 20 : ℝ) • c₁) z :=
      (hquad.sub (c₀.hasFDerivAt.const_smul (1 / 5 : ℝ))).add
        (c₁.hasFDerivAt.const_smul (1 / 20 : ℝ))
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hfull using 1
    ext v
    simp [Lu, u, c₀, c₁, PiLp.inner_apply, e₀, e₁]
    ring
  exact ⟨hconv, fun z ↦ (hgrad_at z).differentiableAt, fun z ↦ (hgrad_at z).gradient⟩

/-- **Sharpness witness: hybrid CPM under plain `pgmConfig` can cycle indefinitely**: on the
convex quadratic binary problem on `{0, 1}²` with
`f(x) = 5 (x₀ - 9/10 x₁)² - 1/5 x₀ + 1/20 x₁`, starting from `x₀ = (0, 0)` with `ε = 1/20`,
`CP({0})` selects `xLB = (1, 0)` (`lb = -1/5`), projected-gradient descent (`IsPGMFiniteSeq`) on
`X ∩ cutSet f {0} 0 0` steps from `(1, 0)` back to the critical point `(0, 0)` in `J = 1`
iteration, and under `pgmConfig` (`useOffset = false`, `useLBCuts = false`) the oracle remains
`{0}` forever without reaching `ε`-optimality (`f(1, 1) = -1/10`). -/
theorem exists_pgmConfig_nonterminating_witness :
    ∃ (P X : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (x₀ xLB : EuclideanSpace ℝ (Fin 2))
      (s : ℕ → HybridCPMIter (EuclideanSpace ℝ (Fin 2)))
      (xPGM : ℕ → EuclideanSpace ℝ (Fin 2)) (γPGM : ℕ → ℝ),
      TauCeti.IsConvexPolyhedron P ∧ Bornology.IsBounded P ∧ P.Nonempty ∧
      X = discreteFeasibleSet 2 P ∧ X ⊆ binarySet 2 ∧
      ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f ∧
      x₀ ∈ X ∧ xLB ∈ X ∧
      s 0 = hybridCPMInit f pgmConfig x₀ 1 ∧
      (∀ k : ℕ, s k = s 0) ∧
      (∀ k : ℕ, IsHybridCPMStepWith f X pgmConfig (1 / 10) (1 / 2) (1 / 20)
        xLB (-1 / 5) x₀ (s k) (s (k + 1))) ∧
      (∀ k : ℕ, ¬ IsHybridCPMTerminated f X (1 / 20) (s k)) ∧
      IsPGMFiniteSeq (X ∩ cutSet f (s 0).oracle (s 0).ub 0) f (1 / 4) (1 / 2) 1
        xLB xPGM γPGM 1 ∧
      xPGM 1 = x₀ ∧
      ¬ (∀ y ∈ X, f ((s 0).xUB) ≤ f y + 1 / 20) := by
  obtain ⟨hPpoly, hPbdd, hPne, hEqX⟩ := exists_unitBox_fin2
  obtain ⟨hconv, hdiff, hgrad⟩ := hasGradientAt_cycling_quad
  let p₀₀ : EuclideanSpace ℝ (Fin 2) := 0
  let p₁₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let p₀₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let p₁₁ : EuclideanSpace ℝ (Fin 2) :=
    EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)
  let P : Set (EuclideanSpace ℝ (Fin 2)) := {z | ∀ i : Fin 2, 0 ≤ z i ∧ z i ≤ 1}
  let X : Set (EuclideanSpace ℝ (Fin 2)) := discreteFeasibleSet 2 P
  let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun z ↦ 5 * (z 0 - (9 / 10 : ℝ) * z 1) ^ 2 - (1 / 5 : ℝ) * z 0 + (1 / 20 : ℝ) * z 1
  have hp_mem : ∀ p ∈ ({p₀₀, p₁₀, p₀₁, p₁₁} : Set (EuclideanSpace ℝ (Fin 2))),
      p ∈ X := fun p hp ↦ by
    change p ∈ discreteFeasibleSet 2 P
    rwa [hEqX]
  have hp₀₀X : p₀₀ ∈ X := hp_mem p₀₀ (Or.inl rfl)
  have hp₁₀X : p₁₀ ∈ X := hp_mem p₁₀ (Or.inr (Or.inl rfl))
  have hp₀₁X : p₀₁ ∈ X := hp_mem p₀₁ (Or.inr (Or.inr (Or.inl rfl)))
  have hp₁₁X : p₁₁ ∈ X := hp_mem p₁₁ (Or.inr (Or.inr (Or.inr rfl)))
  have hX_bin : X ⊆ binarySet 2 := fun z hz ↦ by
    have hz' : z ∈ ({p₀₀, p₁₀, p₀₁, p₁₁} : Set (EuclideanSpace ℝ (Fin 2))) := by
      change z ∈ discreteFeasibleSet 2 P at hz
      rwa [← hEqX]
    rcases hz' with rfl | rfl | rfl | rfl <;> exact mem_binarySet_iff.mpr fun i ↦ by
      fin_cases i <;> simp [p₀₀, p₁₀, p₀₁, p₁₁]
  have hfp₀₀ : f p₀₀ = 0 := by simp [f, p₀₀]
  have hfp₁₀ : f p₁₀ = 24 / 5 := by simp [f, p₁₀]; norm_num
  have hfp₁₁ : f p₁₁ = -1 / 10 := by simp [f, p₁₁]; norm_num
  have hgrad₀₀ : gradient f p₀₀ = (-1 / 5 : ℝ) • p₁₀ + (1 / 20 : ℝ) • p₀₁ := by
    rw [hgrad p₀₀]
    simp [p₀₀, p₁₀, p₀₁]
    norm_num
  have hgrad₁₀ : gradient f p₁₀ = (49 / 5 : ℝ) • p₁₀ + (-179 / 20 : ℝ) • p₀₁ := by
    rw [hgrad p₁₀]
    simp [p₁₀, p₀₁]
    norm_num
  have htan₀₀ (y : EuclideanSpace ℝ (Fin 2)) :
      tangentLinearization f p₀₀ y = -(1 / 5 : ℝ) * y 0 + (1 / 20 : ℝ) * y 1 := by
    rw [tangentLinearization_apply, hfp₀₀, hgrad₀₀, zero_add, sub_zero, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, PiLp.inner_apply, PiLp.inner_apply,
      Fin.sum_univ_two]
    simp [p₁₀, p₀₁]
    ring
  have htan_val :
      tangentLinearization f p₀₀ p₀₀ = 0 ∧
      tangentLinearization f p₀₀ p₁₀ = -1 / 5 ∧
      tangentLinearization f p₀₀ p₀₁ = 1 / 20 ∧
      tangentLinearization f p₀₀ p₁₁ = -3 / 20 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [htan₀₀] <;> simp [p₀₀, p₁₀, p₀₁, p₁₁] <;> norm_num
  have hopt_unique : ∀ y : EuclideanSpace ℝ (Fin 2), ∀ η : ℝ,
      IsCuttingPlaneFeasible f X {p₀₀} y η → -1 / 5 ≤ η := fun y η ⟨hyX, hyCuts⟩ ↦ by
    have hcut := hyCuts p₀₀ (Set.mem_singleton p₀₀)
    have hy' : y ∈ ({p₀₀, p₁₀, p₀₁, p₁₁} : Set (EuclideanSpace ℝ (Fin 2))) := by
      change y ∈ discreteFeasibleSet 2 P at hyX
      rwa [← hEqX]
    rcases hy' with rfl | rfl | rfl | rfl
    · linarith [htan_val.1]
    · linarith [htan_val.2.1]
    · linarith [htan_val.2.2.1]
    · linarith [htan_val.2.2.2]
  have hopt : IsCuttingPlaneOptimal f X {p₀₀} p₁₀ (-1 / 5) :=
    ⟨⟨hp₁₀X, fun xa hxa ↦ (Set.mem_singleton_iff.mp hxa) ▸ htan_val.2.1.le⟩, hopt_unique⟩
  let s₀ : HybridCPMIter (EuclideanSpace ℝ (Fin 2)) := hybridCPMInit f pgmConfig p₀₀ 1
  let s : ℕ → HybridCPMIter (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ s₀
  have hs₀_or : s₀.oracle = {p₀₀} := by simp [s₀]
  have hs₀_ub : s₀.ub = 0 := by simp [s₀, hfp₀₀]
  have hs₀_xUB : s₀.xUB = p₀₀ := by simp [s₀]
  let Acut : Set (EuclideanSpace ℝ (Fin 2)) := X ∩ cutSet f s₀.oracle s₀.ub 0
  have hAcut_eq : Acut = {p₀₀, p₁₀, p₁₁} := by
    ext y
    simp only [Acut, Set.mem_inter_iff, hs₀_or, hs₀_ub, mem_cutSet_iff, Set.mem_singleton_iff,
      forall_eq, sub_zero, Set.mem_insert_iff]
    constructor
    · rintro ⟨hyX, hyle⟩
      have hy' : y ∈ ({p₀₀, p₁₀, p₀₁, p₁₁} : Set (EuclideanSpace ℝ (Fin 2))) := by
        change y ∈ discreteFeasibleSet 2 P at hyX
        rwa [← hEqX]
      rcases hy' with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exfalso; linarith [htan_val.2.2.1]
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨hp₀₀X, htan_val.1.le⟩
      · exact ⟨hp₁₀X, by linarith [htan_val.2.1]⟩
      · exact ⟨hp₁₁X, by linarith [htan_val.2.2.2]⟩
  have hAcut_bin : Acut ⊆ binarySet 2 := Set.inter_subset_left.trans hX_bin
  have hp₀₀_proj : p₀₀ ∈ metricProjSet Acut (p₁₀ - (1 : ℝ) • gradient f p₁₀) := by
    rw [mem_metricProjSet_iff_isMinOn_binary_sum hAcut_bin]
    refine ⟨by rw [hAcut_eq]; exact Or.inl rfl, isMinOn_iff.mpr fun y hy ↦ ?_⟩
    rw [hAcut_eq] at hy
    have hvec (w : EuclideanSpace ℝ (Fin 2)) :
        ∑ i : Fin 2, (1 - 2 * (p₁₀ - (1 : ℝ) • gradient f p₁₀) i) * w i =
          (93 / 5 : ℝ) * w 0 - (169 / 10 : ℝ) * w 1 := by
      rw [Fin.sum_univ_two, one_smul, PiLp.sub_apply, PiLp.sub_apply, hgrad₁₀]
      simp [p₁₀, p₀₁]
      ring
    rw [hvec p₀₀, hvec y]
    rcases hy with rfl | rfl | rfl <;> simp [p₀₀, p₁₀, p₁₁] <;> norm_num
  have hsuff0 : SatisfiesPGSuffDecrease f (1 / 4) 1 p₁₀ p₀₀ := by
    rw [satisfiesPGSuffDecrease_iff, hfp₀₀, hfp₁₀]
    have hnorm : ‖p₀₀ - p₁₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [p₀₀, p₁₀]
    rw [hnorm]
    norm_num
  have hp₀₀_self : p₀₀ ∈ metricProjSet Acut (p₀₀ - (1 : ℝ) • gradient f p₀₀) := by
    rw [mem_metricProjSet_iff_isMinOn_binary_sum hAcut_bin]
    refine ⟨by rw [hAcut_eq]; exact Or.inl rfl, isMinOn_iff.mpr fun y hy ↦ ?_⟩
    rw [hAcut_eq] at hy
    have hvec (w : EuclideanSpace ℝ (Fin 2)) :
        ∑ i : Fin 2, (1 - 2 * (p₀₀ - (1 : ℝ) • gradient f p₀₀) i) * w i =
          (3 / 5 : ℝ) * w 0 + (11 / 10 : ℝ) * w 1 := by
      rw [Fin.sum_univ_two, one_smul, PiLp.sub_apply, PiLp.sub_apply, hgrad₀₀]
      simp [p₀₀, p₁₀, p₀₁]
      ring
    rw [hvec p₀₀, hvec y]
    rcases hy with rfl | rfl | rfl <;> simp [p₀₀, p₁₀, p₁₁] <;> norm_num
  have hp_ne : p₀₀ ≠ p₁₀ := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    simp [p₀₀, p₁₀] at h0
  let xPGM : ℕ → EuclideanSpace ℝ (Fin 2) := fun j ↦ if j = 0 then p₁₀ else p₀₀
  let γPGM : ℕ → ℝ := fun _ ↦ 1
  have hpgm : IsPGMFiniteSeq Acut f (1 / 4) (1 / 2) 1 p₁₀ xPGM γPGM 1 := by
    refine ⟨rfl, rfl, fun j hj ↦ ?_, ?_⟩
    · have hj0 : j = 0 := Nat.lt_one_iff.mp hj
      subst hj0
      refine ⟨0, ⟨by simpa [xPGM, γPGM] using hp₀₀_proj,
        Or.inr (Or.inl (by simpa [xPGM, γPGM] using hsuff0)),
        fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩, by simp [γPGM], by simpa [xPGM] using hp_ne⟩
    · refine ⟨0, by simpa [xPGM, γPGM] using hp₀₀_self, Or.inl rfl,
        fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  have hstep : ∀ k : ℕ, IsHybridCPMStepWith f X pgmConfig (1 / 10) (1 / 2) (1 / 20)
      p₁₀ (-1 / 5) p₀₀ (s k) (s (k + 1)) := fun _ ↦ by
    refine ⟨hp₁₀X, by rwa [hs₀_or], by rw [hs₀_ub]; norm_num, s₀.tau, s₀.increaseOffset,
      ?_, rfl, rfl, fun _ ↦ ⟨hs₀_xUB.symm, by rw [hs₀_ub, hfp₀₀]⟩,
      fun hgt ↦ absurd (by rw [hs₀_ub, hfp₀₀]) hgt,
      fun hlb ↦ absurd hlb.1 (by simp),
      fun _ ↦ by rw [hs₀_or, Set.insert_eq_of_mem (Set.mem_singleton p₀₀)]⟩
    simp only [pgmConfig_useLocalSolver, ↓reduceIte, pgmConfig_useOffset, Bool.false_eq_true]
    refine ⟨0, ⟨rfl, rfl, rfl⟩, ?_⟩
    change p₀₀ ∈ Acut
    rw [hAcut_eq]
    exact Or.inl rfl
  have hnotTerm : ∀ k : ℕ, ¬ IsHybridCPMTerminated f X (1 / 20) (s k) := by
    intro k ⟨y, _, lb, hyOpt, hgap⟩
    have hyOpt' : IsCuttingPlaneOptimal f X s₀.oracle y lb := hyOpt
    rw [hs₀_or] at hyOpt'
    have hlb_le : lb ≤ -1 / 5 := hyOpt'.2 p₁₀ (-1 / 5) hopt.1
    have hgap' : s₀.ub - lb ≤ 1 / 20 := hgap
    rw [hs₀_ub] at hgap'
    linarith
  have hnotOpt : ¬ (∀ y ∈ X, f s₀.xUB ≤ f y + 1 / 20) := fun hAll ↦ by
    have hle := hAll p₁₁ hp₁₁X
    rw [hs₀_xUB, hfp₀₀, hfp₁₁] at hle
    norm_num at hle
  exact ⟨P, X, f, p₀₀, p₁₀, s, xPGM, γPGM, hPpoly, hPbdd, hPne, rfl, hX_bin, hconv, hdiff,
    hp₀₀X, hp₁₀X, rfl, fun _ ↦ rfl, hstep, hnotTerm, hpgm, rfl, hnotOpt⟩

end NonTerminationWitness

end Papers.arxiv_2511_00520
