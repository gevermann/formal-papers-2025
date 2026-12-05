module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deeparnab Chakrabarty, Xi Chen,
   Simeon Ristic, C. Seshadhri, and Erik Waingarten, "Monotonicity Testing of High-Dimensional
   Distributions with Subcube Conditioning", arXiv:2502.16355 (v1),
   https://arxiv.org/abs/2502.16355v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16355.SubcubeModel

/-!
# Subcube Query Programs, Decision Trees, Coordinate Oracles, and Yao's Minimax

Bounded-depth adaptive subcube query programs, deterministic subcube decision trees, randomized
subcube algorithms, the coordinate-oracle model, product-distribution i.i.d. simulation, and Yao's
minimax indistinguishability lemmas for Chakrabarty, Chen, Ristic, Seshadhri, and Waingarten
(*Monotonicity Testing of High-Dimensional Distributions with Subcube Conditioning*,
`arXiv:2502.16355v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_16355.SubcubeProg`, `Papers.arxiv_2502_16355.bindRandSubcubeProg`,
  `Papers.arxiv_2502_16355.prodPMF_fin_zero`, `Papers.arxiv_2502_16355.prodPMF_fin_succ`,
  `Papers.arxiv_2502_16355.replicateSubcubeQuery`.
- `Papers.arxiv_2502_16355.SubcubeDTree`, `Papers.arxiv_2502_16355.RandSubcubeAlg`,
  `Papers.arxiv_2502_16355.dtreeAcceptProb`, `Papers.arxiv_2502_16355.algAcceptProb`,
  `Papers.arxiv_2502_16355.algRejectProb`.
- `Papers.arxiv_2502_16355.IsCoordOracleProg`, `Papers.arxiv_2502_16355.IsCoordOracleAlg`,
  `Papers.arxiv_2502_16355.IsMonotonicityTester`,
  `Papers.arxiv_2502_16355.IsStrictMonotonicityTester`,
  `Papers.arxiv_2502_16355.IsMonotoneUniformityTester`.
- `Papers.arxiv_2502_16355.simulateOnSamples`, `Papers.arxiv_2502_16355.dtree_to_iid_samples`,
  `Papers.arxiv_2502_16355.sampleMix`, `Papers.arxiv_2502_16355.toProbDist_bind_fintype`,
  `Papers.arxiv_2502_16355.abs_sum_algAcceptProb_sub_le_tvDistPMF_sampleMix`,
  `Papers.arxiv_2502_16355.not_isMonotonicityTester_of_tvDistPMF_sampleMix_lt`,
  `Papers.arxiv_2502_16355.not_isMonotoneUniformityTester_of_tvDistPMF_sampleMix_lt`.

## Source correspondence

- `intro.tex`: `IsCoordOracleProg`, `IsCoordOracleAlg`, `IsMonotonicityTester`,
  `IsStrictMonotonicityTester`, `IsMonotoneUniformityTester`.
- `testing-monotonicity.tex`: `SubcubeProg`,
  `bindRandSubcubeProg`, `replicateSubcubeQuery`,
  `isCoordOracleAlg_bindRandSubcubeProg_replicateSubcubeQuery`.
- `lower-bound.tex`:
  `SubcubeDTree`, `RandSubcubeAlg`, `dtreeAcceptProb`, `algAcceptProb`, `algRejectProb`,
  `simulateOnSamples`, `dtree_to_iid_samples`, `sampleMix`,
  `abs_sum_algAcceptProb_sub_le_tvDistPMF_sampleMix`,
  `not_isMonotonicityTester_of_tvDistPMF_sampleMix_lt`.
- `uniformity-of-mon.tex`:
  `IsMonotoneUniformityTester`, `not_isMonotoneUniformityTester_of_tvDistPMF_sampleMix_lt`.

## Formalization notes

None.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2502_16355

open ProbabilityTheory

/-! ### 1. Subcube Query Programs, Randomized Sequencing, and Replicated Queries -/

/-- Adaptive subcube conditioning query program of query depth at most `q` over `Fin n → Bool`. -/
inductive SubcubeProg.{u} (n : ℕ) (α : Type u) : ℕ → Type u
  /-- Return `val` immediately without further queries. -/
  | pure {q : ℕ} (val : α) : SubcubeProg n α q
  /-- Query subcube `ρ` and branch on the received vertex `x ~ subcubeCondPMF p ρ`. -/
  | query {q : ℕ} (ρ : Subcube (Fin n)) (next : (Fin n → Bool) → SubcubeProg n α q) :
      SubcubeProg n α (q + 1)

namespace SubcubeProg

/-- Finite-type instance for bounded-depth subcube query programs over finite output types. -/
noncomputable instance instFintype {n : ℕ} {α : Type*} [Fintype α] :
    {q : ℕ} → Fintype (SubcubeProg n α q)
  | 0 => Fintype.ofEquiv α
      { toFun := .pure, invFun := fun | .pure v => v,
        left_inv := fun _ ↦ rfl, right_inv := fun | .pure _ => rfl }
  | q + 1 =>
    let _ : Fintype (SubcubeProg n α q) := instFintype (q := q)
    Fintype.ofEquiv (α ⊕ (Subcube (Fin n) × ((Fin n → Bool) → SubcubeProg n α q)))
      { toFun := fun | Sum.inl v => .pure v | Sum.inr (ρ, k) => .query ρ k
        invFun := fun | .pure v => Sum.inl v | .query ρ k => Sum.inr (ρ, k)
        left_inv := fun | Sum.inl _ => rfl | Sum.inr ⟨_, _⟩ => rfl
        right_inv := fun | .pure _ => rfl | .query _ _ => rfl }

/-- Output distribution of a subcube query program executed against `p`. -/
noncomputable def eval {n : ℕ} {α : Type*} (p : PMF (Fin n → Bool)) :
    {q : ℕ} → SubcubeProg n α q → PMF α
  | _, .pure val => PMF.pure val
  | _, .query ρ next => (subcubeCondPMF p ρ).bind (fun x ↦ eval p (next x))

/-- Evaluating a `pure` program returns `PMF.pure val`. -/
@[simp, grind =] lemma eval_pure {n q : ℕ} {α : Type*} (p : PMF (Fin n → Bool)) (val : α) :
    (SubcubeProg.pure (n := n) (q := q) val).eval p = PMF.pure val := by rfl

/-- Evaluating a `query` program binds a draw from `subcubeCondPMF p ρ` into `next`. -/
@[simp, grind =] lemma eval_query {n q : ℕ} {α : Type*} (p : PMF (Fin n → Bool))
    (ρ : Subcube (Fin n)) (next : (Fin n → Bool) → SubcubeProg n α q) :
    (SubcubeProg.query ρ next).eval p =
      (subcubeCondPMF p ρ).bind (fun x ↦ (next x).eval p) := by rfl

/-- Relax the query-depth bound of a subcube query program from `q` to `q'` for `q ≤ q'`. -/
def weaken {n : ℕ} {α : Type*} : {q q' : ℕ} → (q ≤ q') → SubcubeProg n α q → SubcubeProg n α q'
  | _, _, _, .pure val => .pure val
  | q + 1, 0, h, .query _ _ => absurd h (Nat.not_succ_le_zero q)
  | _ + 1, _ + 1, h, .query ρ next =>
    .query ρ (fun x ↦ (next x).weaken (Nat.le_of_succ_le_succ h))

/-- Relaxing the query budget via `SubcubeProg.weaken` preserves oracle evaluation. -/
@[simp] theorem eval_weaken {n q q' : ℕ} {α : Type*} (h : q ≤ q') (P : SubcubeProg n α q)
    (p : PMF (Fin n → Bool)) : (P.weaken h).eval p = P.eval p := by
  induction P generalizing q' with
  | pure _ => simp [weaken]
  | @query q₀ _ _ ih =>
    cases q' with
    | zero => exact absurd h (Nat.not_succ_le_zero q₀)
    | succ _ =>
      simp only [weaken, eval_query]
      exact congrArg _ (funext fun x ↦ ih x (Nat.le_of_succ_le_succ h))

/-- Post-compose the output of a subcube query program with `f : α → β`. -/
def map {n : ℕ} {α β : Type*} (f : α → β) : {q : ℕ} → SubcubeProg n α q → SubcubeProg n β q
  | _, .pure val => .pure (f val)
  | _, .query ρ next => .query ρ (fun x ↦ (next x).map f)

/-- Evaluating `P.map f` pushes `P.eval p` forward along `f`. -/
@[simp] theorem eval_map {n q : ℕ} {α β : Type*} (f : α → β) (P : SubcubeProg n α q)
    (p : PMF (Fin n → Bool)) : (P.map f).eval p = (P.eval p).map f := by
  induction P with
  | pure val => exact (PMF.pure_bind val (PMF.pure ∘ f)).symm
  | query _ _ ih => simp only [map, eval_query, PMF.map_bind]; exact congrArg _ (funext ih)

/-- Monadic sequential composition of subcube query programs, summing query budgets `q₁ + q₂`. -/
def bind {n : ℕ} {α β : Type*} :
    {q₁ q₂ : ℕ} → SubcubeProg n α q₁ → (α → SubcubeProg n β q₂) → SubcubeProg n β (q₁ + q₂)
  | q₁, q₂, .pure val, k => (k val).weaken (Nat.le_add_left q₂ q₁)
  | _ + 1, _, .query ρ next, k =>
    (SubcubeProg.query ρ (fun x ↦ (next x).bind k)).weaken (by omega)

/-- Oracle evaluation commutes with `SubcubeProg.bind`. -/
@[simp] theorem eval_bind {n q₁ q₂ : ℕ} {α β : Type*} (P : SubcubeProg n α q₁)
    (k : α → SubcubeProg n β q₂) (p : PMF (Fin n → Bool)) :
    (P.bind k).eval p = (P.eval p).bind (fun a ↦ (k a).eval p) := by
  induction P with
  | pure _ => simp [bind]
  | query _ _ ih =>
    simp only [bind, eval_weaken, eval_query, PMF.bind_bind]; exact congrArg _ (funext ih)

end SubcubeProg

/-- Randomized sequential composition of distributions over subcube query programs: samples
`P₁ ~ m` and a continuation table `tbl ~ prodPMF f`, returning `P₁.bind tbl`. -/
noncomputable def bindRandSubcubeProg {n q₁ q₂ : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (m : PMF (SubcubeProg n α q₁)) (f : α → PMF (SubcubeProg n β q₂)) :
    PMF (SubcubeProg n β (q₁ + q₂)) :=
  m.bind (fun P₁ ↦ (prodPMF f).map (fun tbl ↦ P₁.bind tbl))

/-- Definitional expansion of `bindRandSubcubeProg`. -/
lemma bindRandSubcubeProg_def {n q₁ q₂ : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (m : PMF (SubcubeProg n α q₁)) (f : α → PMF (SubcubeProg n β q₂)) :
    bindRandSubcubeProg m f = m.bind (fun P₁ ↦ (prodPMF f).map (fun tbl ↦ P₁.bind tbl)) := by rfl

/-- Evaluating `bindRandSubcubeProg m f` against `p` sequences outputs via `PMF.bind`. -/
theorem bind_eval_bindRandSubcubeProg {n q₁ q₂ : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (m : PMF (SubcubeProg n α q₁)) (f : α → PMF (SubcubeProg n β q₂))
    (p : PMF (Fin n → Bool)) :
    (bindRandSubcubeProg m f).bind (·.eval p) =
      (m.bind (·.eval p)).bind (fun a ↦ (f a).bind (·.eval p)) := by
  rw [bindRandSubcubeProg_def, PMF.bind_bind, PMF.bind_bind]
  refine congrArg _ (funext fun P₁ ↦ ?_)
  rw [PMF.bind_map]; simp_rw [Function.comp_def, SubcubeProg.eval_bind]
  rw [PMF.bind_comm (prodPMF f)]; refine congrArg _ (funext fun a ↦ ?_)
  have hmarg : (prodPMF f).bind (fun tbl ↦ (tbl a).eval p) =
      ((prodPMF f).map (fun tbl ↦ tbl a)).bind (·.eval p) := by rw [PMF.bind_map]; rfl
  rw [hmarg, map_eval_prodPMF]

/-- Product distribution over `Fin 0` concentrates on the unique empty tuple `Fin.elim0`. -/
lemma prodPMF_fin_zero {α : Type*} [Fintype α] (q : PMF α) :
    prodPMF (fun _ : Fin 0 ↦ q) = PMF.pure Fin.elim0 := by
  ext θ; obtain rfl : θ = Fin.elim0 := Subsingleton.elim _ _; simp

/-- Recursive decomposition of an `(m + 1)`-fold i.i.d. `prodPMF` along `Fin.cons`. -/
lemma prodPMF_fin_succ {α : Type*} [Fintype α] {m : ℕ} (q : PMF α) :
    prodPMF (fun _ : Fin (m + 1) ↦ q) =
      q.bind (fun x₀ ↦ (prodPMF (fun _ : Fin m ↦ q)).map (Fin.cons x₀)) := by
  ext θ
  rw [prodPMF_apply, Fin.prod_univ_succ, PMF.bind_apply, tsum_fintype, Finset.sum_eq_single (θ 0)]
  · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (Fin.tail θ)]
    · rw [ite_eq_left (Fin.cons_self_tail θ).symm, prodPMF_apply]; rfl
    · intro y _ hy; split_ifs with hcons
      · exact (hy (by simpa using congr_arg Fin.tail hcons.symm)).elim
      · rfl
    · simp
  · intro x₀ _ hx₀; rw [PMF.map_apply, tsum_fintype]
    have h0 : (∑ y : Fin m → α, @ite _ (θ = Fin.cons x₀ y) (Classical.propDecidable _)
        (prodPMF (fun _ ↦ q) y) 0) = 0 := Finset.sum_eq_zero fun y _ ↦ by
      split_ifs with hcons
      · exact (hx₀ (by simpa using (congr_fun hcons 0).symm)).elim
      · rfl
    rw [h0, mul_zero]
  · simp

/-- Query the subcube `ρ` independently `m` times, returning `Fin m → (Fin n → Bool)`. -/
def replicateSubcubeQuery {n : ℕ} (ρ : Subcube (Fin n)) :
    (m : ℕ) → SubcubeProg n (Fin m → Fin n → Bool) m
  | 0 => .pure Fin.elim0
  | m + 1 => .query ρ (fun x ↦ (replicateSubcubeQuery ρ m).map (Fin.cons x))

/-- Evaluating `replicateSubcubeQuery ρ m` against `p` yields the `m`-fold product of
`subcubeCondPMF p ρ`. -/
@[simp] theorem eval_replicateSubcubeQuery {n : ℕ} (ρ : Subcube (Fin n)) (m : ℕ)
    (p : PMF (Fin n → Bool)) :
    (replicateSubcubeQuery ρ m).eval p = prodPMF (fun _ : Fin m ↦ subcubeCondPMF p ρ) := by
  induction m with
  | zero => rw [replicateSubcubeQuery, SubcubeProg.eval_pure, prodPMF_fin_zero]
  | succ m ih =>
    rw [replicateSubcubeQuery, SubcubeProg.eval_query, prodPMF_fin_succ]
    refine congrArg _ (funext fun x ↦ ?_); rw [SubcubeProg.eval_map, ih]

/-! ### 2. Decision Trees, Coordinate Oracles, and Distribution Testers -/

/-- Deterministic depth-`q` subcube conditioning decision tree outputting `Bool`. -/
abbrev SubcubeDTree (n q : ℕ) : Type := SubcubeProg n Bool q

/-- Randomized depth-`q` subcube conditioning algorithm (`PMF` over `SubcubeDTree n q`). -/
abbrev RandSubcubeAlg (n q : ℕ) : Type := PMF (SubcubeDTree n q)

/-- Acceptance probability of a deterministic subcube decision tree `T` on `p`. -/
noncomputable def dtreeAcceptProb {n q : ℕ} (T : SubcubeDTree n q)
    (p : PMF (Fin n → Bool)) : ℝ := (T.eval p).toProbDist true

/-- Definitional expansion of `dtreeAcceptProb`. -/
lemma dtreeAcceptProb_def {n q : ℕ} (T : SubcubeDTree n q) (p : PMF (Fin n → Bool)) :
    dtreeAcceptProb T p = (T.eval p).toProbDist true := by rfl

/-- Acceptance probability of a randomized subcube algorithm `A` on `p`. -/
noncomputable def algAcceptProb {n q : ℕ} (A : RandSubcubeAlg n q)
    (p : PMF (Fin n → Bool)) : ℝ := (A.bind (·.eval p)).toProbDist true

/-- Definitional expansion of `algAcceptProb`. -/
lemma algAcceptProb_def {n q : ℕ} (A : RandSubcubeAlg n q) (p : PMF (Fin n → Bool)) :
    algAcceptProb A p = (A.bind (·.eval p)).toProbDist true := by rfl

/-- Rejection probability of a randomized subcube algorithm `A` on `p`. -/
noncomputable def algRejectProb {n q : ℕ} (A : RandSubcubeAlg n q)
    (p : PMF (Fin n → Bool)) : ℝ := (A.bind (·.eval p)).toProbDist false

/-- Definitional expansion of `algRejectProb`. -/
lemma algRejectProb_def {n q : ℕ} (A : RandSubcubeAlg n q) (p : PMF (Fin n → Bool)) :
    algRejectProb A p = (A.bind (·.eval p)).toProbDist false := by rfl

/-- Acceptance probability of any randomized subcube algorithm is nonnegative. -/
lemma algAcceptProb_nonneg {n q : ℕ} (A : RandSubcubeAlg n q) (p : PMF (Fin n → Bool)) :
    0 ≤ algAcceptProb A p := (A.bind (·.eval p)).toProbDist_nonneg true

/-- Acceptance probability of any randomized subcube algorithm is at most `1`. -/
lemma algAcceptProb_le_one {n q : ℕ} (A : RandSubcubeAlg n q) (p : PMF (Fin n → Bool)) :
    algAcceptProb A p ≤ 1 := (A.bind (·.eval p)).isProbDist_toProbDist.le_one true

/-- Complementarity of rejection and acceptance probabilities:
`algRejectProb A p = 1 - algAcceptProb A p`. -/
theorem algRejectProb_eq_one_sub_algAcceptProb {n q : ℕ} (A : RandSubcubeAlg n q)
    (p : PMF (Fin n → Bool)) : algRejectProb A p = 1 - algAcceptProb A p := by
  have h1 : (A.bind (·.eval p)).toProbDist true + (A.bind (·.eval p)).toProbDist false = 1 := by
    simpa [Fintype.sum_bool] using (A.bind (·.eval p)).isProbDist_toProbDist.sum_eq_one
  rw [algRejectProb_def, algAcceptProb_def]; linarith

/-- Coordinate-oracle predicate on subcube query programs (`∀` queried `ρ`, `ρ = ⊤ ∨ ρ.dim = 1`). -/
def IsCoordOracleProg {n : ℕ} {α : Type*} : {q : ℕ} → SubcubeProg n α q → Prop
  | _, .pure _ => True
  | _, .query ρ next => (ρ = ⊤ ∨ ρ.dim = 1) ∧ ∀ x, IsCoordOracleProg (next x)

/-- Every `pure` subcube query program satisfies `IsCoordOracleProg`. -/
@[simp] lemma isCoordOracleProg_pure {n q : ℕ} {α : Type*} (val : α) :
    IsCoordOracleProg (SubcubeProg.pure (n := n) (q := q) val) := trivial

/-- Characterization of `IsCoordOracleProg` on a `query` node. -/
@[simp, grind =] lemma isCoordOracleProg_query {n q : ℕ} {α : Type*} (ρ : Subcube (Fin n))
    (next : (Fin n → Bool) → SubcubeProg n α q) :
    IsCoordOracleProg (SubcubeProg.query ρ next) ↔
      (ρ = ⊤ ∨ ρ.dim = 1) ∧ ∀ x, IsCoordOracleProg (next x) := Iff.rfl

/-- Relaxing query depth via `SubcubeProg.weaken` preserves `IsCoordOracleProg`. -/
@[simp] theorem isCoordOracleProg_weaken {n q q' : ℕ} {α : Type*} (h : q ≤ q')
    (P : SubcubeProg n α q) : IsCoordOracleProg (P.weaken h) ↔ IsCoordOracleProg P := by
  induction P generalizing q' with
  | pure _ => simp [SubcubeProg.weaken]
  | @query q₀ _ _ ih =>
    cases q' with
    | zero => exact absurd h (Nat.not_succ_le_zero q₀)
    | succ _ =>
      simp only [SubcubeProg.weaken, isCoordOracleProg_query]
      exact and_congr_right fun _ ↦ forall_congr' fun x ↦ ih x (Nat.le_of_succ_le_succ h)

/-- Mapping outputs via `SubcubeProg.map` preserves `IsCoordOracleProg`. -/
@[simp] theorem isCoordOracleProg_map {n q : ℕ} {α β : Type*} (f : α → β)
    (P : SubcubeProg n α q) : IsCoordOracleProg (P.map f) ↔ IsCoordOracleProg P := by
  induction P with
  | pure _ => simp [SubcubeProg.map]
  | query _ _ ih =>
    simp only [SubcubeProg.map, isCoordOracleProg_query]
    exact and_congr_right fun _ ↦ forall_congr' ih

/-- `SubcubeProg.bind` preserves `IsCoordOracleProg`. -/
theorem IsCoordOracleProg.bind {n q₁ q₂ : ℕ} {α β : Type*} {P : SubcubeProg n α q₁}
    {k : α → SubcubeProg n β q₂} (hP : IsCoordOracleProg P)
    (hk : ∀ a, IsCoordOracleProg (k a)) : IsCoordOracleProg (P.bind k) := by
  induction P with
  | pure val => simp [SubcubeProg.bind, hk val]
  | query _ _ ih =>
    simp only [SubcubeProg.bind, isCoordOracleProg_weaken, isCoordOracleProg_query]
    exact ⟨hP.1, fun x ↦ ih x (hP.2 x)⟩

/-- `replicateSubcubeQuery ρ m` satisfies `IsCoordOracleProg` whenever `ρ = ⊤ ∨ ρ.dim = 1`. -/
theorem isCoordOracleProg_replicateSubcubeQuery {n : ℕ} {ρ : Subcube (Fin n)}
    (hρ : ρ = ⊤ ∨ ρ.dim = 1) (m : ℕ) : IsCoordOracleProg (replicateSubcubeQuery ρ m) := by
  induction m with
  | zero => simp [replicateSubcubeQuery]
  | succ _ ih => simp [replicateSubcubeQuery, hρ, ih]

/-- A randomized subcube algorithm operates in the coordinate-oracle model if every decision tree
in its support satisfies `IsCoordOracleProg`. -/
def IsCoordOracleAlg {n q : ℕ} (A : RandSubcubeAlg n q) : Prop :=
  ∀ T ∈ A.support, IsCoordOracleProg T

/-- Definitional expansion of `IsCoordOracleAlg`. -/
lemma isCoordOracleAlg_def {n q : ℕ} (A : RandSubcubeAlg n q) :
    IsCoordOracleAlg A = (∀ T ∈ A.support, IsCoordOracleProg T) := by rfl

/-- Characterization of `IsCoordOracleAlg`. -/
@[simp, grind =] lemma isCoordOracleAlg_iff {n q : ℕ} {A : RandSubcubeAlg n q} :
    IsCoordOracleAlg A ↔ ∀ T ∈ A.support, IsCoordOracleProg T := Iff.rfl

/-- `bindRandSubcubeProg` preserves `IsCoordOracleProg` across randomized program supports. -/
theorem isCoordOracleProg_mem_support_bindRandSubcubeProg {n q₁ q₂ : ℕ} {α β : Type*}
    [Fintype α] [Fintype β] {m : PMF (SubcubeProg n α q₁)}
    {f : α → PMF (SubcubeProg n β q₂)}
    (hm : ∀ P₁ ∈ m.support, IsCoordOracleProg P₁)
    (hf : ∀ a, ∀ P₂ ∈ (f a).support, IsCoordOracleProg P₂) :
    ∀ P ∈ (bindRandSubcubeProg m f).support, IsCoordOracleProg P := by
  intro P hP
  rw [bindRandSubcubeProg_def, PMF.mem_support_bind_iff] at hP; obtain ⟨P₁, hP₁, hmap⟩ := hP
  rw [PMF.mem_support_map_iff] at hmap; obtain ⟨tbl, htbl, rfl⟩ := hmap
  refine (hm P₁ hP₁).bind fun a ↦ hf a (tbl a) ?_
  rw [PMF.mem_support_iff] at htbl ⊢; rw [prodPMF_apply] at htbl
  exact fun h0 ↦ htbl (Finset.prod_eq_zero (Finset.mem_univ a) h0)

/-- `bindRandSubcubeProg` preserves `IsCoordOracleAlg`. -/
theorem isCoordOracleAlg_bindRandSubcubeProg {n q₁ q₂ : ℕ} {α : Type*} [Fintype α]
    {m : PMF (SubcubeProg n α q₁)} {f : α → RandSubcubeAlg n q₂}
    (hm : ∀ P₁ ∈ m.support, IsCoordOracleProg P₁) (hf : ∀ a, IsCoordOracleAlg (f a)) :
    IsCoordOracleAlg (bindRandSubcubeProg m f) :=
  isCoordOracleProg_mem_support_bindRandSubcubeProg hm hf

/-- Sequencing `replicateSubcubeQuery ρ m` (`ρ = ⊤ ∨ ρ.dim = 1`) via `bindRandSubcubeProg`
preserves `IsCoordOracleAlg`. -/
theorem isCoordOracleAlg_bindRandSubcubeProg_replicateSubcubeQuery {n m q₂ : ℕ}
    {ρ : Subcube (Fin n)} (hρ : ρ = ⊤ ∨ ρ.dim = 1)
    {f : (Fin m → Fin n → Bool) → RandSubcubeAlg n q₂}
    (hf : ∀ samples, IsCoordOracleAlg (f samples)) :
    IsCoordOracleAlg (bindRandSubcubeProg (PMF.pure (replicateSubcubeQuery ρ m)) f) := by
  refine isCoordOracleAlg_bindRandSubcubeProg (fun P₁ hP₁ ↦ ?_) hf
  rw [PMF.support_pure, Set.mem_singleton_iff] at hP₁; subst hP₁
  exact isCoordOracleProg_replicateSubcubeQuery hρ m

/-- Randomized `(ε, c)`-monotonicity tester (`≥ c` completeness and soundness). -/
def IsMonotonicityTester {n q : ℕ} (A : RandSubcubeAlg n q) (ε c : ℝ) : Prop :=
  (∀ p : PMF (Fin n → Bool), IsMonotonePMF p → c ≤ algAcceptProb A p) ∧
  (∀ p : PMF (Fin n → Bool), IsEpsFarFromMonotone ε p → c ≤ algRejectProb A p)

/-- Definitional expansion of `IsMonotonicityTester`. -/
lemma isMonotonicityTester_def {n q : ℕ} (A : RandSubcubeAlg n q) (ε c : ℝ) :
    IsMonotonicityTester A ε c =
      ((∀ p : PMF (Fin n → Bool), IsMonotonePMF p → c ≤ algAcceptProb A p) ∧
       (∀ p : PMF (Fin n → Bool), IsEpsFarFromMonotone ε p → c ≤ algRejectProb A p)) := by rfl

/-- Characterization of `IsMonotonicityTester`. -/
@[simp, grind =] lemma isMonotonicityTester_iff {n q : ℕ} {A : RandSubcubeAlg n q} {ε c : ℝ} :
    IsMonotonicityTester A ε c ↔
      (∀ p : PMF (Fin n → Bool), IsMonotonePMF p → c ≤ algAcceptProb A p) ∧
      (∀ p : PMF (Fin n → Bool), IsEpsFarFromMonotone ε p → c ≤ algRejectProb A p) := Iff.rfl

/-- Strict `(ε, c)`-monotonicity tester (`> c` completeness and soundness). -/
def IsStrictMonotonicityTester {n q : ℕ} (A : RandSubcubeAlg n q) (ε c : ℝ) : Prop :=
  (∀ p : PMF (Fin n → Bool), IsMonotonePMF p → c < algAcceptProb A p) ∧
  (∀ p : PMF (Fin n → Bool), IsEpsFarFromMonotone ε p → c < algRejectProb A p)

/-- Definitional expansion of `IsStrictMonotonicityTester`. -/
lemma isStrictMonotonicityTester_def {n q : ℕ} (A : RandSubcubeAlg n q) (ε c : ℝ) :
    IsStrictMonotonicityTester A ε c =
      ((∀ p : PMF (Fin n → Bool), IsMonotonePMF p → c < algAcceptProb A p) ∧
       (∀ p : PMF (Fin n → Bool), IsEpsFarFromMonotone ε p → c < algRejectProb A p)) := by rfl

/-- Characterization of `IsStrictMonotonicityTester`. -/
@[simp, grind =] lemma isStrictMonotonicityTester_iff {n q : ℕ} {A : RandSubcubeAlg n q} {ε c : ℝ} :
    IsStrictMonotonicityTester A ε c ↔
      (∀ p : PMF (Fin n → Bool), IsMonotonePMF p → c < algAcceptProb A p) ∧
      (∀ p : PMF (Fin n → Bool), IsEpsFarFromMonotone ε p → c < algRejectProb A p) := Iff.rfl

/-- Every strict monotonicity tester is a non-strict monotonicity tester. -/
theorem IsStrictMonotonicityTester.isMonotonicityTester {n q : ℕ} {A : RandSubcubeAlg n q}
    {ε c : ℝ} (h : IsStrictMonotonicityTester A ε c) : IsMonotonicityTester A ε c :=
  ⟨fun p hp ↦ (h.1 p hp).le, fun p hp ↦ (h.2 p hp).le⟩

/-- Promise tester for uniformity of monotone hypercube distributions. -/
def IsMonotoneUniformityTester {n q : ℕ} (A : RandSubcubeAlg n q) (ε c : ℝ) : Prop :=
  c ≤ algAcceptProb A (uniformCubePMF n) ∧
  (∀ p : PMF (Fin n → Bool), IsMonotonePMF p → IsEpsFarFromUniform ε p → c ≤ algRejectProb A p)

/-- Definitional expansion of `IsMonotoneUniformityTester`. -/
lemma isMonotoneUniformityTester_def {n q : ℕ} (A : RandSubcubeAlg n q) (ε c : ℝ) :
    IsMonotoneUniformityTester A ε c =
      (c ≤ algAcceptProb A (uniformCubePMF n) ∧
       (∀ p : PMF (Fin n → Bool),
         IsMonotonePMF p → IsEpsFarFromUniform ε p → c ≤ algRejectProb A p)) := by rfl

/-- Characterization of `IsMonotoneUniformityTester`. -/
@[simp, grind =] lemma isMonotoneUniformityTester_iff {n q : ℕ}
    {A : RandSubcubeAlg n q} {ε c : ℝ} :
    IsMonotoneUniformityTester A ε c ↔
      c ≤ algAcceptProb A (uniformCubePMF n) ∧
      (∀ p : PMF (Fin n → Bool),
        IsMonotonePMF p → IsEpsFarFromUniform ε p → c ≤ algRejectProb A p) := Iff.rfl

/-! ### 3. i.i.d. Simulation on Product Distributions and Yao's Minimax Principle -/

/-- Simulate a depth-`q` subcube decision tree on `q` independent hypercube samples by patching
sample `0` onto the root query subcube and recursing on `Fin.tail`. -/
def simulateOnSamples {n : ℕ} : {q : ℕ} → SubcubeDTree n q → (Fin q → Fin n → Bool) → Bool
  | _, .pure val, _ => val
  | _, .query ρ next, samples =>
    simulateOnSamples (next (subcubePatch ρ (samples 0))) (Fin.tail samples)

/-- Simulating a `pure` decision tree returns its constant decision. -/
@[simp, grind =] lemma simulateOnSamples_pure {n q : ℕ} (val : Bool)
    (samples : Fin q → Fin n → Bool) :
    simulateOnSamples (SubcubeProg.pure val) samples = val := by rfl

/-- Simulating a `query` decision tree patches `samples 0` onto `ρ` and recurses on `Fin.tail`. -/
@[simp, grind =] lemma simulateOnSamples_query {n q : ℕ} (ρ : Subcube (Fin n))
    (next : (Fin n → Bool) → SubcubeDTree n q) (samples : Fin (q + 1) → Fin n → Bool) :
    simulateOnSamples (SubcubeProg.query ρ next) samples =
      simulateOnSamples (next (subcubePatch ρ (samples 0))) (Fin.tail samples) := by rfl

/-- Output `PMF Bool` of `T` on `prodPMF P` equals the pushforward of `q` i.i.d. samples from
`prodPMF P` under `simulateOnSamples T`. -/
theorem eval_prodPMF_eq_map_simulateOnSamples {n q : ℕ} (T : SubcubeDTree n q)
    (P : Fin n → PMF Bool) :
    T.eval (prodPMF P) = (prodPMF (fun _ : Fin q ↦ prodPMF P)).map (simulateOnSamples T) := by
  induction T with
  | @pure q₀ val =>
    ext b; rw [SubcubeProg.eval_pure, PMF.map_apply]
    by_cases hb : b = val
    · subst hb; simp only [PMF.pure_apply_self, simulateOnSamples_pure, ↓reduceIte]
      exact (prodPMF (fun _ : Fin q₀ ↦ prodPMF P)).tsum_coe.symm
    · simp [hb]
  | query ρ next ih =>
    rw [prodPMF_fin_succ, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def, simulateOnSamples_query, Fin.cons_zero,
      Fin.tail_cons]
    simp_rw [← ih]
    have hmap : (prodPMF P).bind (fun x₀ ↦ (next (subcubePatch ρ x₀)).eval (prodPMF P)) =
        ((prodPMF P).map (subcubePatch ρ)).bind (fun y ↦ (next y).eval (prodPMF P)) := by
      rw [PMF.bind_map]; rfl
    rw [hmap, ← subcubeCondPMF_prodPMF, SubcubeProg.eval_query]

/-- **Decision Tree to i.i.d. Samples**: for every product distribution `prodPMF P` and
deterministic `q`-query subcube decision tree `T`, `dtreeAcceptProb T (prodPMF P)` equals the
acceptance probability of `simulateOnSamples T` on `q` i.i.d. draws from `prodPMF P`. -/
theorem dtree_to_iid_samples {n q : ℕ} (T : SubcubeDTree n q) (P : Fin n → PMF Bool) :
    dtreeAcceptProb T (prodPMF P) =
      ((prodPMF (fun _ : Fin q ↦ prodPMF P)).map (simulateOnSamples T)).toProbDist true := by
  rw [dtreeAcceptProb_def, eval_prodPMF_eq_map_simulateOnSamples]

/-- Mixture distribution over `q` i.i.d. hypercube samples induced by drawing `θ ~ D` and then
drawing `q` independent samples from `prodPMF (P θ)`. -/
noncomputable def sampleMix {ι : Type*} {n : ℕ} (P : ι → Fin n → PMF Bool) (q : ℕ)
    (D : PMF ι) : PMF (Fin q → Fin n → Bool) :=
  D.bind (fun θ ↦ prodPMF (fun _ : Fin q ↦ prodPMF (P θ)))

/-- Definitional expansion of `sampleMix`. -/
lemma sampleMix_def {ι : Type*} {n : ℕ} (P : ι → Fin n → PMF Bool) (q : ℕ) (D : PMF ι) :
    sampleMix P q D = D.bind (fun θ ↦ prodPMF (fun _ : Fin q ↦ prodPMF (P θ))) := by rfl

/-- Real point mass of a monadic bind `D.bind K` over a finite index type `ι`. -/
lemma toProbDist_bind_fintype {ι β : Type*} [Fintype ι] (D : PMF ι) (K : ι → PMF β)
    (b : β) : (D.bind K).toProbDist b = ∑ θ : ι, D.toProbDist θ * (K θ).toProbDist b := by
  rw [PMF.toProbDist_apply, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun θ _ ↦ ENNReal.mul_ne_top (D.apply_ne_top θ) ((K θ).apply_ne_top b)]
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul

private lemma sum_algAcceptProb_eq_sum_sampleMix {ι : Type*} [Fintype ι] {n q : ℕ}
    (D : PMF ι) (P : ι → Fin n → PMF Bool) (A : RandSubcubeAlg n q) :
    ∑ θ : ι, D.toProbDist θ * algAcceptProb A (prodPMF (P θ)) =
      ∑ S : Fin q → Fin n → Bool, (sampleMix P q D).toProbDist S *
        (A.map (fun T ↦ simulateOnSamples T S)).toProbDist true := by
  have halg (θ : ι) : algAcceptProb A (prodPMF (P θ)) =
      ((prodPMF (fun _ : Fin q ↦ prodPMF (P θ))).bind
        (fun S ↦ A.map (fun T ↦ simulateOnSamples T S))).toProbDist true := by
    rw [algAcceptProb_def]; refine congrArg (fun M : PMF Bool ↦ M.toProbDist true) ?_
    simp_rw [eval_prodPMF_eq_map_simulateOnSamples, ← PMF.bind_pure_comp]
    exact PMF.bind_comm A _ _
  simp_rw [halg, ← toProbDist_bind_fintype, ← PMF.bind_bind, ← sampleMix_def]

/-- **Yao Minimax Total-Variation Bound** (two-family form). -/
theorem abs_sum_algAcceptProb_sub_le_tvDistPMF_sampleMix₂ {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] {n q : ℕ}
    (D_yes : PMF ι₁) (P_yes : ι₁ → Fin n → PMF Bool)
    (D_no : PMF ι₂) (P_no : ι₂ → Fin n → PMF Bool) (A : RandSubcubeAlg n q) :
    |∑ θ₁ : ι₁, D_yes.toProbDist θ₁ * algAcceptProb A (prodPMF (P_yes θ₁)) -
        ∑ θ₂ : ι₂, D_no.toProbDist θ₂ * algAcceptProb A (prodPMF (P_no θ₂))| ≤
      tvDistPMF (sampleMix P_yes q D_yes) (sampleMix P_no q D_no) := by
  rw [sum_algAcceptProb_eq_sum_sampleMix, sum_algAcceptProb_eq_sum_sampleMix]
  exact abs_sum_mul_sub_le_tvDistPMF _ _
    (fun S ↦ (A.map (fun T ↦ simulateOnSamples T S)).toProbDist_nonneg true)
    (fun S ↦ (A.map (fun T ↦ simulateOnSamples T S)).isProbDist_toProbDist.le_one true)

/-- **Yao Minimax Total-Variation Bound**: for any finite index type `ι`, priors `D_yes, D_no`,
product family `P`, and randomized `q`-query subcube algorithm `A`, the gap in prior-averaged
acceptance probabilities is at most `tvDistPMF (sampleMix P q D_yes) (sampleMix P q D_no)`. -/
theorem abs_sum_algAcceptProb_sub_le_tvDistPMF_sampleMix {ι : Type*} [Fintype ι] {n q : ℕ}
    (D_yes D_no : PMF ι) (P : ι → Fin n → PMF Bool) (A : RandSubcubeAlg n q) :
    |∑ θ : ι, D_yes.toProbDist θ * algAcceptProb A (prodPMF (P θ)) -
        ∑ θ : ι, D_no.toProbDist θ * algAcceptProb A (prodPMF (P θ))| ≤
      tvDistPMF (sampleMix P q D_yes) (sampleMix P q D_no) :=
  abs_sum_algAcceptProb_sub_le_tvDistPMF_sampleMix₂ D_yes P D_no P A

private lemma sum_algAcceptProb_le_of_far_mass {ι : Type*} [Fintype ι] {n q : ℕ}
    (D_no : PMF ι) (P_no : ι → Fin n → PMF Bool) (A : RandSubcubeAlg n q)
    {S_far : Finset ι} {c δ : ℝ} (hc : 0 ≤ c)
    (hrej_far : ∀ θ ∈ S_far, c ≤ algRejectProb A (prodPMF (P_no θ)))
    (hmass : 1 - δ ≤ ∑ θ ∈ S_far, D_no.toProbDist θ) :
    ∑ θ : ι, D_no.toProbDist θ * algAcceptProb A (prodPMF (P_no θ)) ≤ 1 - c * (1 - δ) := by
  classical
  have hpt (θ : ι) : algAcceptProb A (prodPMF (P_no θ)) ≤ 1 - if θ ∈ S_far then c else 0 := by
    split_ifs with hmem
    · have hr := hrej_far θ hmem; rw [algRejectProb_eq_one_sub_algAcceptProb] at hr; linarith
    · simpa using algAcceptProb_le_one A (prodPMF (P_no θ))
  calc
    ∑ θ : ι, D_no.toProbDist θ * algAcceptProb A (prodPMF (P_no θ))
        ≤ ∑ θ : ι, D_no.toProbDist θ * (1 - if θ ∈ S_far then c else 0) :=
          Finset.sum_le_sum fun θ _ ↦ mul_le_mul_of_nonneg_left (hpt θ) (D_no.toProbDist_nonneg θ)
    _ = (∑ θ : ι, D_no.toProbDist θ) - c * ∑ θ ∈ S_far, D_no.toProbDist θ := by
          simp only [mul_sub, mul_one, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite,
            Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const_zero, add_zero,
            Finset.mul_sum]
          exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
    _ = 1 - c * ∑ θ ∈ S_far, D_no.toProbDist θ := by rw [D_no.isProbDist_toProbDist.sum_eq_one]
    _ ≤ 1 - c * (1 - δ) := by nlinarith

/-- **Yao Impossibility Lemma for `IsMonotonicityTester`** (two-family form). -/
theorem not_isMonotonicityTester_of_tvDistPMF_sampleMix₂_lt {ι₁ ι₂ : Type*}
    [Finite ι₁] [Finite ι₂] {n q : ℕ}
    (D_yes : PMF ι₁) (P_yes : ι₁ → Fin n → PMF Bool)
    (D_no : PMF ι₂) (P_no : ι₂ → Fin n → PMF Bool)
    {S_far : Finset ι₂} {ε c δ : ℝ} (hc : 0 ≤ c)
    (hyes : ∀ θ₁ ∈ D_yes.support, IsMonotonePMF (prodPMF (P_yes θ₁)))
    (hno : ∀ θ₂ ∈ S_far, IsEpsFarFromMonotone ε (prodPMF (P_no θ₂)))
    (hmass : 1 - δ ≤ ∑ θ₂ ∈ S_far, D_no.toProbDist θ₂)
    (htv : tvDistPMF (sampleMix P_yes q D_yes) (sampleMix P_no q D_no) < c * (2 - δ) - 1)
    (A : RandSubcubeAlg n q) : ¬ IsMonotonicityTester A ε c := by
  cases nonempty_fintype ι₁; cases nonempty_fintype ι₂; rintro ⟨hacc, hrej⟩
  have hyes_lb : c ≤ ∑ θ₁ : ι₁, D_yes.toProbDist θ₁ * algAcceptProb A (prodPMF (P_yes θ₁)) := by
    calc
      c = ∑ θ₁ : ι₁, D_yes.toProbDist θ₁ * c := by
          rw [← Finset.sum_mul, D_yes.isProbDist_toProbDist.sum_eq_one, one_mul]
      _ ≤ ∑ θ₁ : ι₁, D_yes.toProbDist θ₁ * algAcceptProb A (prodPMF (P_yes θ₁)) :=
          Finset.sum_le_sum fun θ₁ _ ↦ by
            by_cases hsupp : θ₁ ∈ D_yes.support
            · exact mul_le_mul_of_nonneg_left (hacc _ (hyes θ₁ hsupp)) (D_yes.toProbDist_nonneg θ₁)
            · rw [PMF.mem_support_iff, not_not] at hsupp; simp [PMF.toProbDist_apply, hsupp]
  have hno_ub := sum_algAcceptProb_le_of_far_mass D_no P_no A hc
    (fun θ₂ hmem ↦ hrej _ (hno θ₂ hmem)) hmass
  have hgap := (le_abs_self _).trans
    (abs_sum_algAcceptProb_sub_le_tvDistPMF_sampleMix₂ D_yes P_yes D_no P_no A)
  linarith

/-- **Yao Impossibility Lemma for `IsMonotonicityTester`**. -/
theorem not_isMonotonicityTester_of_tvDistPMF_sampleMix_lt {ι : Type*} [Finite ι] {n q : ℕ}
    (D_yes D_no : PMF ι) (P : ι → Fin n → PMF Bool)
    {S_far : Finset ι} {ε c δ : ℝ} (hc : 0 ≤ c)
    (hyes : ∀ θ ∈ D_yes.support, IsMonotonePMF (prodPMF (P θ)))
    (hno : ∀ θ ∈ S_far, IsEpsFarFromMonotone ε (prodPMF (P θ)))
    (hmass : 1 - δ ≤ ∑ θ ∈ S_far, D_no.toProbDist θ)
    (htv : tvDistPMF (sampleMix P q D_yes) (sampleMix P q D_no) < c * (2 - δ) - 1)
    (A : RandSubcubeAlg n q) : ¬ IsMonotonicityTester A ε c :=
  not_isMonotonicityTester_of_tvDistPMF_sampleMix₂_lt D_yes P D_no P hc hyes hno hmass htv A

/-- **Yao Impossibility Lemma for `IsMonotoneUniformityTester`**. -/
theorem not_isMonotoneUniformityTester_of_tvDistPMF_sampleMix_lt {ι : Type*} [Finite ι]
    {n q : ℕ} (D_no : PMF ι) (P_no : ι → Fin n → PMF Bool)
    {S_far : Finset ι} {ε c δ : ℝ} (hc : 0 ≤ c)
    (hmono : ∀ θ ∈ S_far, IsMonotonePMF (prodPMF (P_no θ)))
    (hfar : ∀ θ ∈ S_far, IsEpsFarFromUniform ε (prodPMF (P_no θ)))
    (hmass : 1 - δ ≤ ∑ θ ∈ S_far, D_no.toProbDist θ)
    (htv : tvDistPMF (prodPMF (fun _ : Fin q ↦ uniformCubePMF n)) (sampleMix P_no q D_no) <
      c * (2 - δ) - 1)
    (A : RandSubcubeAlg n q) : ¬ IsMonotoneUniformityTester A ε c := by
  cases nonempty_fintype ι; rintro ⟨hacc_unif, hrej⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let P_unif : Unit → Fin n → PMF Bool := fun _ _ ↦ rademacherBitPMF 0 h0
  have hunif_eq : prodPMF (P_unif ()) = uniformCubePMF n := by
    rw [← rademacherProdPMF_def]
    exact rademacherProdPMF_zero (fun _ ↦ h0)
  have hmix_unif : sampleMix P_unif q (PMF.pure ()) =
      prodPMF (fun _ : Fin q ↦ uniformCubePMF n) := by
    rw [sampleMix_def, PMF.pure_bind]; simp_rw [hunif_eq]
  have hyes_sum :
      ∑ u : Unit, (PMF.pure ()).toProbDist u * algAcceptProb A (prodPMF (P_unif u)) =
        algAcceptProb A (uniformCubePMF n) := by
    rw [Fintype.sum_unique, PMF.toProbDist_apply, PMF.pure_apply_self, ENNReal.toReal_one,
      one_mul, hunif_eq]
  have hno_ub := sum_algAcceptProb_le_of_far_mass D_no P_no A hc
    (fun θ hmem ↦ hrej _ (hmono θ hmem) (hfar θ hmem)) hmass
  have hgap := (le_abs_self _).trans
    (abs_sum_algAcceptProb_sub_le_tvDistPMF_sampleMix₂ (PMF.pure ()) P_unif D_no P_no A)
  rw [hyes_sum, hmix_unif] at hgap; linarith

end Papers.arxiv_2502_16355
