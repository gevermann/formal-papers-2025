module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Mohammad
   Pirani, "On the Design of Resilient Distributed Single Time-Scale Estimators: A
   Graph-Theoretic Approach", arXiv:2505.01757 (v1), https://arxiv.org/abs/2505.01757. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Optimization.Control.Controllability.Basic
public import Papers.arxiv_2505_01757.LinObservability

/-!
# LTI System Model, Parent SCCs, and Observational Equivalence

This module formalizes discrete-time LTI system and sensor measurement models, canonical system
digraphs, parent strongly connected components, structural observability, and observational
equivalence of sensors.

## Source correspondence

Correspondence with `link-rev3.tex` (`arXiv:2505.01757v1`):

* Equations (1)–(3) (`eq_syst`, `eq_yi`, `eq_y`, `link-rev3.tex:132-143`): state dynamics
  `ltiNextState` / `ltiStateTrajectory`, local measurements `localMeasurement`, and concatenated
  global measurements `globalMeasurement` / `concatOutputMatrix`.
* System influence digraph `influenceDigraph A`, structural full-rank `IsStructurallyFullRank`
  (`link-rev3.tex:135, 193, 277`), Lin structural observability `IsStructurallyObservable`
  (`Papers.arxiv_2505_01757.LinObservability`), parent SCCs `IsParentSCC` (`link-rev3.tex:191`),
  output connectivity `IsOutputConnected`, and their equivalence
  `isStructurallyObservable_iff_isOutputConnected`.
* Definition 2 (`defn_equiv`, `link-rev3.tex:178-182`): structural observational equivalence
  `AreStructurallyObsEquivalent` and algebraic Kalman equivalence `AreKalmanObsEquivalent`.
* Lemma 1 (`lem_parent`, `link-rev3.tex:192-201`):
  - Part (i) (`lemma_one_part_i`, `lemma_one_part_i_matrix`): output from every parent SCC is
    necessary and sufficient for structural observability of a full-rank system.
  - Part (ii) (`parent_scc_reachability_iff`, `lemma_one_part_ii`): mutual reachability inside a
    parent SCC and structural observational equivalence of sensors covering the same parent SCC.
* Figure 3 (`fig_graph`, `link-rev3.tex:184-189`): concrete 4-state system `fig3SystemMatrix` and
  2-sensor output matrix `fig3OutputMatrix` (`areStructurallyObsEquivalent_fig3`,
  `areKalmanObsEquivalent_fig3`).

## Source notes

* Lemma 1(i) (`lem_parent`, `link-rev3.tex:192-195`): structural observability characterizes
  generic Kalman observability rather than algebraic Kalman observability `Matrix.IsObservable` for
  every nonzero matrix realization with the same sparsity pattern. Witnessed on the exact 9-arc
  sparsity pattern of Figure 3 in `lemma_one_kalman_counterexample`.
* Lemma 1(ii) (`lem_parent`, `link-rev3.tex:196-201`): literal wording omits the uniqueness
  hypothesis `honly` (no third sensor observes `S₀` — which conflicts with Assumption 2 whenever
  `q ≥ 2`) and the remaining-SCC coverage hypothesis `hother`, and structural equivalence does not
  imply algebraic Kalman equivalence `AreKalmanObsEquivalent`. All three obstructions are witnessed
  in `lemma_one_part_ii_counterexamples`, and `lemma_one_part_ii` supplies the sharp repair.
-/

public section

namespace Papers.arxiv_2505_01757

open Matrix Relation

variable {n m p : Type*}

section LTISystemAndMeasurements

/-- Row-wise concatenation of local output matrices `C_i : Matrix p n ℝ` across all sensors `i : m`
into a global output matrix `Matrix (m × p) n ℝ`. -/
def concatOutputMatrix (C_loc : m → Matrix p n ℝ) : Matrix (m × p) n ℝ :=
  Matrix.of fun idx v ↦ C_loc idx.1 idx.2 v

lemma concatOutputMatrix_def (C_loc : m → Matrix p n ℝ) :
    concatOutputMatrix C_loc = Matrix.of fun idx v ↦ C_loc idx.1 idx.2 v := by
  rw [concatOutputMatrix]

@[simp]
theorem concatOutputMatrix_apply (C_loc : m → Matrix p n ℝ) (idx : m × p) (v : n) :
    concatOutputMatrix C_loc idx v = C_loc idx.1 idx.2 v := by
  rw [concatOutputMatrix_def, Matrix.of_apply]

variable [Fintype n]

/-- One step of discrete-time LTI state dynamics `x(k + 1) = A *ᵥ x(k) + ν(k)`. -/
def ltiNextState (A : Matrix n n ℝ) (x ν : n → ℝ) : n → ℝ :=
  A *ᵥ x + ν

lemma ltiNextState_def (A : Matrix n n ℝ) (x ν : n → ℝ) :
    ltiNextState A x ν = A *ᵥ x + ν := by
  rw [ltiNextState]

@[simp]
theorem ltiNextState_apply (A : Matrix n n ℝ) (x ν : n → ℝ) (v : n) :
    ltiNextState A x ν v = (A *ᵥ x) v + ν v := by
  rw [ltiNextState_def]; rfl

/-- Multi-step LTI state trajectory from initial state `x₀` under process noise `ν : ℕ → n → ℝ`. -/
def ltiStateTrajectory (A : Matrix n n ℝ) (x₀ : n → ℝ) (ν : ℕ → n → ℝ) : ℕ → n → ℝ :=
  Nat.rec x₀ (fun k xk ↦ ltiNextState A xk (ν k))

lemma ltiStateTrajectory_def (A : Matrix n n ℝ) (x₀ : n → ℝ) (ν : ℕ → n → ℝ) :
    ltiStateTrajectory A x₀ ν = Nat.rec x₀ (fun k xk ↦ ltiNextState A xk (ν k)) := by
  unfold ltiStateTrajectory; rfl

@[simp]
theorem ltiStateTrajectory_zero (A : Matrix n n ℝ) (x₀ : n → ℝ) (ν : ℕ → n → ℝ) :
    ltiStateTrajectory A x₀ ν 0 = x₀ := by
  unfold ltiStateTrajectory; rfl

@[simp]
theorem ltiStateTrajectory_succ (A : Matrix n n ℝ) (x₀ : n → ℝ) (ν : ℕ → n → ℝ) (k : ℕ) :
    ltiStateTrajectory A x₀ ν (k + 1) = A *ᵥ ltiStateTrajectory A x₀ ν k + ν k := by
  unfold ltiStateTrajectory ltiNextState; rfl

/-- In the noiseless case `ν = 0`, the LTI trajectory equals `(A ^ k) *ᵥ x₀`. -/
theorem ltiStateTrajectory_zero_noise [DecidableEq n] (A : Matrix n n ℝ) (x₀ : n → ℝ) (k : ℕ) :
    ltiStateTrajectory A x₀ 0 k = (A ^ k) *ᵥ x₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ltiStateTrajectory_succ, ih, Pi.zero_apply, add_zero, pow_succ', Matrix.mulVec_mulVec]

/-- Local sensor measurement vector `y_i(k) = C_i *ᵥ x(k) + ζ_i(k)`. -/
def localMeasurement (C_i : Matrix p n ℝ) (x : n → ℝ) (ζ_i : p → ℝ) : p → ℝ :=
  C_i *ᵥ x + ζ_i

lemma localMeasurement_def (C_i : Matrix p n ℝ) (x : n → ℝ) (ζ_i : p → ℝ) :
    localMeasurement C_i x ζ_i = C_i *ᵥ x + ζ_i := by
  rw [localMeasurement]

@[simp]
theorem localMeasurement_apply (C_i : Matrix p n ℝ) (x : n → ℝ) (ζ_i : p → ℝ) (r : p) :
    localMeasurement C_i x ζ_i r = (C_i *ᵥ x) r + ζ_i r := by
  rw [localMeasurement_def]; rfl

/-- Global concatenated sensor measurement vector `y(k) = C *ᵥ x(k) + ζ(k)`. -/
def globalMeasurement (C : Matrix m n ℝ) (x : n → ℝ) (ζ : m → ℝ) : m → ℝ :=
  C *ᵥ x + ζ

lemma globalMeasurement_def (C : Matrix m n ℝ) (x : n → ℝ) (ζ : m → ℝ) :
    globalMeasurement C x ζ = C *ᵥ x + ζ := by
  rw [globalMeasurement]

@[simp]
theorem globalMeasurement_apply (C : Matrix m n ℝ) (x : n → ℝ) (ζ : m → ℝ) (i : m) :
    globalMeasurement C x ζ i = (C *ᵥ x) i + ζ i := by
  rw [globalMeasurement_def]; rfl

/-- The `(i, r)` entry of `globalMeasurement (concatOutputMatrix C_loc)` agrees with the `r`-th
component of sensor `i`'s `localMeasurement (C_loc i)`. -/
theorem globalMeasurement_concatOutputMatrix (C_loc : m → Matrix p n ℝ) (x : n → ℝ)
    (ζ : m → p → ℝ) (i : m) (r : p) :
    globalMeasurement (concatOutputMatrix C_loc) x (fun idx ↦ ζ idx.1 idx.2) (i, r) =
      localMeasurement (C_loc i) x (ζ i) r := by
  simp [globalMeasurement, localMeasurement, Matrix.mulVec, dotProduct]

end LTISystemAndMeasurements

section SystemDigraphAndParentSCCs

/-- If `A` has non-zero diagonal entries, then `influenceDigraph A` is structurally full-rank. -/
theorem isStructurallyFullRank_influenceDigraph_of_diag_ne_zero {A : Matrix n n ℝ}
    (hdiag : ∀ v : n, A v v ≠ 0) : IsStructurallyFullRank (influenceDigraph A) :=
  isStructurallyFullRank_of_isReflexive
    (Digraph.isReflexive_iff.mpr fun v ↦ (influenceDigraph_adj A v v).mpr (hdiag v))

/-- Every invertible matrix `A : Matrix n n ℝ` (`A.det ≠ 0`) has a structurally full-rank system
digraph `influenceDigraph A`. -/
theorem isStructurallyFullRank_influenceDigraph_of_det_ne_zero [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hdet : A.det ≠ 0) : IsStructurallyFullRank (influenceDigraph A) :=
  (isStructurallyFullRank_iff_exists_det_ne_zero (influenceDigraph A)).mpr
    ⟨A, isSupportedOnDigraph_influenceDigraph A, hdet⟩

/-- A strongly connected component `S : 𝒜.SCC` of a system digraph `𝒜` is a parent SCC (sink SCC)
if it has no outgoing arcs to other SCCs of `𝒜`. -/
def IsParentSCC (𝒜 : Digraph n) (S : 𝒜.SCC) : Prop :=
  S.IsSink

lemma isParentSCC_def (𝒜 : Digraph n) (S : 𝒜.SCC) :
    IsParentSCC 𝒜 S = S.IsSink := by
  rw [IsParentSCC]

@[simp]
theorem isParentSCC_iff_isSink {𝒜 : Digraph n} {S : 𝒜.SCC} :
    IsParentSCC 𝒜 S ↔ S.IsSink := .rfl

/-- Characterization of a parent SCC as an SCC closed under outgoing directed arcs. -/
theorem isParentSCC_iff_forall_adj {𝒜 : Digraph n} {S : 𝒜.SCC} :
    IsParentSCC 𝒜 S ↔ ∀ u ∈ S.carrier, ∀ v : n, 𝒜.Adj u v → v ∈ S.carrier :=
  Digraph.SCC.isSink_iff_forall_adj

/-- Characterization of a parent SCC as an SCC closed under directed paths. -/
theorem isParentSCC_iff_forall_reflTransGen {𝒜 : Digraph n} {S : 𝒜.SCC} :
    IsParentSCC 𝒜 S ↔ ∀ u ∈ S.carrier, ∀ v : n, ReflTransGen 𝒜.Adj u v → v ∈ S.carrier :=
  Digraph.SCC.isSink_iff_forall_reflTransGen

/-- On a finite state space `n`, every SCC of `𝒜` has a directed path to at least one parent SCC. -/
theorem exists_isParentSCC_le [Finite n] (𝒜 : Digraph n) (C : 𝒜.SCC) :
    ∃ S : 𝒜.SCC, IsParentSCC 𝒜 S ∧ C ≤ S :=
  𝒜.exists_isSink_le C

/-- On a finite state space `n`, every state node `v` has a directed path in `𝒜` to some state node
belonging to a parent SCC of `𝒜`. -/
theorem exists_path_to_parentSCC [Finite n] (𝒜 : Digraph n) (v : n) :
    ∃ S : 𝒜.SCC, IsParentSCC 𝒜 S ∧ ∃ u ∈ S.carrier, ReflTransGen 𝒜.Adj v u := by
  obtain ⟨S, hS, hle⟩ := exists_isParentSCC_le 𝒜 (𝒜.toSCC v)
  obtain ⟨u, hu⟩ := S.carrier_nonempty
  have hle' : 𝒜.toSCC v ≤ 𝒜.toSCC u := by
    rwa [Digraph.SCC.mem_carrier.mp hu]
  exact ⟨S, hS, u, hu, Digraph.toSCC_le_iff.mp hle'⟩

end SystemDigraphAndParentSCCs

section StructuralObservabilityAndLemmaOne

/-- A system digraph `𝒜` is output-connected with respect to a set `O : Set n` of directly
measured state nodes if from every state node `v : n` there is a directed path in `𝒜` to at least
one measured state node `w ∈ O`. -/
def IsOutputConnected (𝒜 : Digraph n) (O : Set n) : Prop :=
  ∀ v : n, ∃ w ∈ O, ReflTransGen 𝒜.Adj v w

lemma isOutputConnected_def (𝒜 : Digraph n) (O : Set n) :
    IsOutputConnected 𝒜 O = ∀ v : n, ∃ w ∈ O, ReflTransGen 𝒜.Adj v w := by
  rw [IsOutputConnected]

@[simp]
theorem isOutputConnected_iff {𝒜 : Digraph n} {O : Set n} :
    IsOutputConnected 𝒜 O ↔ ∀ v : n, ∃ w ∈ O, ReflTransGen 𝒜.Adj v w := .rfl

/-- Set of state nodes directly measured by a subset `U : Set m` of active sensors. -/
def activeMeasuredStates (O_loc : m → Set n) (U : Set m) : Set n :=
  ⋃ i ∈ U, O_loc i

lemma activeMeasuredStates_def (O_loc : m → Set n) (U : Set m) :
    activeMeasuredStates O_loc U = ⋃ i ∈ U, O_loc i := by
  rw [activeMeasuredStates]

@[simp]
theorem mem_activeMeasuredStates_iff (O_loc : m → Set n) (U : Set m) (v : n) :
    v ∈ activeMeasuredStates O_loc U ↔ ∃ i ∈ U, v ∈ O_loc i := by
  simp [activeMeasuredStates]

/-- Submatrix of `C : Matrix m n ℝ` restricted to a subset `U : Set m` of active sensor rows. -/
def restrictSensors (C : Matrix m n ℝ) (U : Set m) : Matrix U n ℝ :=
  C.submatrix Subtype.val id

lemma restrictSensors_def (C : Matrix m n ℝ) (U : Set m) :
    restrictSensors C U = C.submatrix Subtype.val id := by
  rw [restrictSensors]

@[simp]
theorem restrictSensors_apply (C : Matrix m n ℝ) (U : Set m) (i : U) (v : n) :
    restrictSensors C U i v = C i.1 v := by
  rw [restrictSensors_def]; rfl

/-- Set of state nodes directly sensed by sensor row `i` of `C : Matrix m n ℝ`. -/
def sensorRowSensed (C : Matrix m n ℝ) (i : m) : Set n :=
  {v : n | C i v ≠ 0}

lemma sensorRowSensed_def (C : Matrix m n ℝ) (i : m) :
    sensorRowSensed C i = {v : n | C i v ≠ 0} := by
  rw [sensorRowSensed]

@[simp]
theorem mem_sensorRowSensed_iff (C : Matrix m n ℝ) (i : m) (v : n) :
    v ∈ sensorRowSensed C i ↔ C i v ≠ 0 := .rfl

/-- The sensed vertices of `restrictSensors C U` equal the union of `sensorRowSensed C i` over
active sensors `i ∈ U`. -/
@[simp]
theorem sensedVertices_restrictSensors (C : Matrix m n ℝ) (U : Set m) :
    sensedVertices (restrictSensors C U) =
      activeMeasuredStates (sensorRowSensed C) U := by
  ext v
  rw [mem_sensedVertices_iff, mem_activeMeasuredStates_iff]
  constructor
  · rintro ⟨⟨i, hi⟩, hne⟩
    rw [restrictSensors_apply] at hne
    exact ⟨i, hi, (mem_sensorRowSensed_iff C i v).mpr hne⟩
  · rintro ⟨i, hi, hne⟩
    exact ⟨⟨i, hi⟩, by rwa [restrictSensors_apply, ← mem_sensorRowSensed_iff]⟩

/-- Output indicator matrix realizing a family `O_loc : m → Set n` of local measured state sets:
entry `((i, u), v)` is `1` if `u = v` and `u ∈ O_loc i`, and `0` otherwise. -/
noncomputable def sensorIndicatorMatrix [DecidableEq n] (O_loc : m → Set n) :
    Matrix (m × n) n ℝ :=
  Matrix.of fun (i, u) v ↦
    if u = v then @ite ℝ (u ∈ O_loc i) (Classical.propDecidable _) 1 0 else 0

lemma sensorIndicatorMatrix_def [DecidableEq n] (O_loc : m → Set n) :
    sensorIndicatorMatrix O_loc =
      Matrix.of fun (i, u) v ↦
        if u = v then @ite ℝ (u ∈ O_loc i) (Classical.propDecidable _) 1 0 else 0 := by
  rw [sensorIndicatorMatrix]

@[simp]
theorem sensorIndicatorMatrix_apply [DecidableEq n] (O_loc : m → Set n) (idx : m × n) (v : n) :
    sensorIndicatorMatrix O_loc idx v =
      if idx.2 = v then @ite ℝ (idx.2 ∈ O_loc idx.1) (Classical.propDecidable _) 1 0 else 0 := by
  rcases idx with ⟨i, u⟩
  rw [sensorIndicatorMatrix_def, Matrix.of_apply]

/-- The sensed vertices of `sensorIndicatorMatrix O_loc` equal `activeMeasuredStates O_loc univ`. -/
@[simp]
theorem sensedVertices_sensorIndicatorMatrix [DecidableEq n] (O_loc : m → Set n) :
    sensedVertices (sensorIndicatorMatrix O_loc) =
      activeMeasuredStates O_loc Set.univ := by
  ext v
  rw [mem_sensedVertices_iff, mem_activeMeasuredStates_iff]
  constructor
  · rintro ⟨⟨i, u⟩, hne⟩
    rw [sensorIndicatorMatrix_apply] at hne
    split_ifs at hne with h1 h2
    · exact ⟨i, Set.mem_univ i, h1 ▸ h2⟩
    · exact (hne rfl).elim
    · exact (hne rfl).elim
  · rintro ⟨i, -, hv⟩
    refine ⟨(i, v), ?_⟩
    rw [sensorIndicatorMatrix_apply]
    simp [hv]

/-- Two sensor nodes `i, j : m` of `(𝒜, C)` are structurally observationally equivalent if
removing either sensor `i` or sensor `j` preserves Lin structural observability
`IsStructurallyObservable`, whereas removing both makes `(𝒜, C)` structurally unobservable. -/
def AreStructurallyObsEquivalent [Fintype n] [DecidableEq n]
    (𝒜 : Digraph n) (C : Matrix m n ℝ) (i j : m) : Prop :=
  IsStructurallyObservable 𝒜 (restrictSensors C {i}ᶜ) ∧
    IsStructurallyObservable 𝒜 (restrictSensors C {j}ᶜ) ∧
    ¬ IsStructurallyObservable 𝒜 (restrictSensors C ({i, j}ᶜ : Set m))

lemma areStructurallyObsEquivalent_def [Fintype n] [DecidableEq n]
    (𝒜 : Digraph n) (C : Matrix m n ℝ) (i j : m) :
    AreStructurallyObsEquivalent 𝒜 C i j =
      (IsStructurallyObservable 𝒜 (restrictSensors C {i}ᶜ) ∧
        IsStructurallyObservable 𝒜 (restrictSensors C {j}ᶜ) ∧
        ¬ IsStructurallyObservable 𝒜 (restrictSensors C ({i, j}ᶜ : Set m))) := by
  rw [AreStructurallyObsEquivalent]

@[simp]
theorem areStructurallyObsEquivalent_iff [Fintype n] [DecidableEq n]
    {𝒜 : Digraph n} {C : Matrix m n ℝ} {i j : m} :
    AreStructurallyObsEquivalent 𝒜 C i j ↔
      IsStructurallyObservable 𝒜 (restrictSensors C {i}ᶜ) ∧
        IsStructurallyObservable 𝒜 (restrictSensors C {j}ᶜ) ∧
        ¬ IsStructurallyObservable 𝒜 (restrictSensors C ({i, j}ᶜ : Set m)) := .rfl

/-- Two sensor nodes `i, j : m` of `(A, C)` are algebraically observationally equivalent if
removing either measurement row `i` or `j` preserves Kalman observability `Matrix.IsObservable`,
whereas removing both makes `(A, C)` unobservable. -/
def AreKalmanObsEquivalent [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (C : Matrix m n ℝ)
    (i j : m) : Prop :=
  IsObservable A (restrictSensors C {i}ᶜ) ∧
    IsObservable A (restrictSensors C {j}ᶜ) ∧
    ¬ IsObservable A (restrictSensors C ({i, j}ᶜ : Set m))

lemma areKalmanObsEquivalent_def [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (C : Matrix m n ℝ) (i j : m) :
    AreKalmanObsEquivalent A C i j =
      (IsObservable A (restrictSensors C {i}ᶜ) ∧
        IsObservable A (restrictSensors C {j}ᶜ) ∧
        ¬ IsObservable A (restrictSensors C ({i, j}ᶜ : Set m))) := by
  rw [AreKalmanObsEquivalent]

@[simp]
theorem areKalmanObsEquivalent_iff [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    {C : Matrix m n ℝ} {i j : m} :
    AreKalmanObsEquivalent A C i j ↔
      IsObservable A (restrictSensors C {i}ᶜ) ∧
        IsObservable A (restrictSensors C {j}ᶜ) ∧
        ¬ IsObservable A (restrictSensors C ({i, j}ᶜ : Set m)) := .rfl

/-- On a finite state space `n`, a system digraph `𝒜` is output-connected to `O` if and only if
every parent SCC of `𝒜` contains at least one measured state node in `O`. -/
theorem isOutputConnected_iff_forall_isParentSCC [Finite n] {𝒜 : Digraph n} {O : Set n} :
    IsOutputConnected 𝒜 O ↔ ∀ S : 𝒜.SCC, IsParentSCC 𝒜 S → (S.carrier ∩ O).Nonempty := by
  constructor
  · intro hconn S hS
    obtain ⟨u, hu⟩ := S.carrier_nonempty
    obtain ⟨w, hwO, huw⟩ := hconn u
    exact ⟨w, hS.mem_carrier_of_reflTransGen hu huw, hwO⟩
  · intro hparent v
    obtain ⟨S, hS, u, huS, hvu⟩ := exists_path_to_parentSCC 𝒜 v
    obtain ⟨w, hwS, hwO⟩ := hparent S hS
    exact ⟨w, hwO, hvu.trans (Digraph.SCC.reflTransGen_of_mem_carrier huS hwS)⟩

/-- Lin's structural observability equivalence for structurally full-rank systems: on a finite
state space `n` with finitely many sensors `m`, a structurally full-rank digraph `𝒜` is
structurally observable with output matrix `C` if and only if `𝒜` is output-connected to
`sensedVertices C`. -/
theorem isStructurallyObservable_iff_isOutputConnected [Fintype n] [DecidableEq n] [Finite m]
    {𝒜 : Digraph n} (hfull : IsStructurallyFullRank 𝒜) (C : Matrix m n ℝ) :
    IsStructurallyObservable 𝒜 C ↔ IsOutputConnected 𝒜 (sensedVertices C) := by
  constructor
  · intro hobs
    rw [isOutputConnected_iff_forall_isParentSCC]
    intro S hS
    by_contra hnot
    have hdisj : Disjoint S.carrier (sensedVertices C) :=
      Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hnot)
    exact not_isStructurallyObservable_of_sink_scc_unsensed
      (isParentSCC_iff_isSink.mp hS) hdisj hobs
  · intro hconn
    exact isStructurallyObservable_of_isStructurallyFullRank_of_reachable hfull hconn

/-- Given a structurally full-rank system digraph `𝒜` on a finite state space `n` with finitely
many sensors `m`, having at least one output from every parent SCC in `𝒜` is necessary and
sufficient for Lin structural observability `IsStructurallyObservable 𝒜 C`. -/
theorem lemma_one_part_i [Fintype n] [DecidableEq n] [Finite m] {𝒜 : Digraph n}
    (hfull : IsStructurallyFullRank 𝒜) (C : Matrix m n ℝ) :
    (∀ S : 𝒜.SCC, IsParentSCC 𝒜 S → (S.carrier ∩ sensedVertices C).Nonempty) ↔
      IsStructurallyObservable 𝒜 C := by
  constructor
  · intro hparent
    exact isStructurallyObservable_of_scc_sensed hfull
      fun S hS ↦ hparent S (isParentSCC_iff_isSink.mpr hS)
  · intro hobs S hS
    by_contra hnot
    have hdisj : Disjoint S.carrier (sensedVertices C) :=
      Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hnot)
    exact not_isStructurallyObservable_of_sink_scc_unsensed
      (isParentSCC_iff_isSink.mp hS) hdisj hobs

/-- Specialization of parent-SCC output coverage equivalence to an invertible system matrix
`A : Matrix n n ℝ` (`A.det ≠ 0`) and output matrix `C : Matrix m n ℝ`. -/
theorem lemma_one_part_i_matrix [Fintype n] [DecidableEq n] [Finite m] {A : Matrix n n ℝ}
    (hdet : A.det ≠ 0) (C : Matrix m n ℝ) :
    (∀ S : (influenceDigraph A).SCC, IsParentSCC (influenceDigraph A) S →
      (S.carrier ∩ sensedVertices C).Nonempty) ↔
      IsStructurallyObservable (influenceDigraph A) C :=
  lemma_one_part_i (isStructurallyFullRank_influenceDigraph_of_det_ne_zero hdet) C

/-- For any two state nodes `u₁, u₂` in the same parent SCC `S` of `𝒜`, every state node `x` can
reach `u₁` in `𝒜` if and only if `x` can reach `u₂`. -/
theorem parent_scc_reachability_iff {𝒜 : Digraph n} {S : 𝒜.SCC} {u₁ u₂ : n}
    (hu₁ : u₁ ∈ S.carrier) (hu₂ : u₂ ∈ S.carrier) (x : n) :
    ReflTransGen 𝒜.Adj x u₁ ↔ ReflTransGen 𝒜.Adj x u₂ :=
  ⟨fun hx₁ ↦ hx₁.trans (Digraph.SCC.reflTransGen_of_mem_carrier hu₁ hu₂),
    fun hx₂ ↦ hx₂.trans (Digraph.SCC.reflTransGen_of_mem_carrier hu₂ hu₁)⟩

/-- Suppose `𝒜` is structurally full-rank on a finite state space `n` with finitely many sensors
`m`, two distinct sensors `i ≠ j` observe state nodes in the same parent SCC `S₀` of `𝒜` (with no
other sensor observing `S₀`), while every other parent SCC `S ≠ S₀` is observed by at least one
sensor `k ∉ ({i, j} : Set m)`. Then sensors `i` and `j` are structurally observationally
equivalent. -/
theorem lemma_one_part_ii [Fintype n] [DecidableEq n] [Finite m] {𝒜 : Digraph n}
    (hfull : IsStructurallyFullRank 𝒜) {C : Matrix m n ℝ} {S₀ : 𝒜.SCC}
    (hS₀ : IsParentSCC 𝒜 S₀) {i j : m} (hij : i ≠ j)
    (hi : (S₀.carrier ∩ sensorRowSensed C i).Nonempty)
    (hj : (S₀.carrier ∩ sensorRowSensed C j).Nonempty)
    (honly : ∀ k : m, k ≠ i → k ≠ j → S₀.carrier ∩ sensorRowSensed C k = ∅)
    (hother : ∀ S : 𝒜.SCC, IsParentSCC 𝒜 S → S ≠ S₀ →
      ∃ k : m, k ≠ i ∧ k ≠ j ∧ (S.carrier ∩ sensorRowSensed C k).Nonempty) :
    AreStructurallyObsEquivalent 𝒜 C i j := by
  rw [areStructurallyObsEquivalent_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [← lemma_one_part_i hfull, sensedVertices_restrictSensors]
    intro S hS
    by_cases hSS₀ : S = S₀
    · subst hSS₀
      obtain ⟨w, hwS, hwj⟩ := hj
      exact ⟨w, hwS, mem_activeMeasuredStates_iff _ _ _ |>.mpr ⟨j, hij.symm, hwj⟩⟩
    · obtain ⟨k, hki, -, w, hwS, hwk⟩ := hother S hS hSS₀
      exact ⟨w, hwS, mem_activeMeasuredStates_iff _ _ _ |>.mpr ⟨k, hki, hwk⟩⟩
  · rw [← lemma_one_part_i hfull, sensedVertices_restrictSensors]
    intro S hS
    by_cases hSS₀ : S = S₀
    · subst hSS₀
      obtain ⟨w, hwS, hwi⟩ := hi
      exact ⟨w, hwS, mem_activeMeasuredStates_iff _ _ _ |>.mpr ⟨i, hij, hwi⟩⟩
    · obtain ⟨k, -, hkj, w, hwS, hwk⟩ := hother S hS hSS₀
      exact ⟨w, hwS, mem_activeMeasuredStates_iff _ _ _ |>.mpr ⟨k, hkj, hwk⟩⟩
  · rw [← lemma_one_part_i hfull, sensedVertices_restrictSensors]
    intro hall
    obtain ⟨w, hwS₀, hwact⟩ := hall S₀ hS₀
    rw [mem_activeMeasuredStates_iff] at hwact
    obtain ⟨k, hk_not, hwk⟩ := hwact
    have hki : k ≠ i := fun h ↦ hk_not (by simp [h])
    have hkj : k ≠ j := fun h ↦ hk_not (by simp [h])
    have hemp := honly k hki hkj
    have hmem : w ∈ S₀.carrier ∩ sensorRowSensed C k := ⟨hwS₀, hwk⟩
    rw [hemp] at hmem
    exact hmem

end StructuralObservabilityAndLemmaOne

section FigureThreeExample

/-- Concrete `4`-state system matrix with self-loops `(1, 1, 2, 1)` and coupling weights
`a_{21} = 1`, `a_{32} = 1`, `a_{42} = 2`, `a_{43} = 1`, `a_{34} = 1`:
`A = !![1, 0, 0, 0; 1, 1, 0, 0; 0, 1, 2, 1; 0, 2, 1, 1]`. -/
def fig3SystemMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     1, 1, 0, 0;
     0, 1, 2, 1;
     0, 2, 1, 1]

lemma fig3SystemMatrix_def :
    fig3SystemMatrix =
      !![1, 0, 0, 0;
         1, 1, 0, 0;
         0, 1, 2, 1;
         0, 2, 1, 1] := by
  rw [fig3SystemMatrix]

/-- Two-sensor output matrix measuring state nodes `2` and `3`:
`C = !![0, 0, 1, 0; 0, 0, 0, 1]`. -/
def fig3OutputMatrix : Matrix (Fin 2) (Fin 4) ℝ :=
  !![0, 0, 1, 0;
     0, 0, 0, 1]

lemma fig3OutputMatrix_def :
    fig3OutputMatrix =
      !![0, 0, 1, 0;
         0, 0, 0, 1] := by
  rw [fig3OutputMatrix]

/-- Local measured state sets for the two sensors of `fig3OutputMatrix`: sensor `0` measures `{2}`
and sensor `1` measures `{3}`. -/
def fig3SensorSets : Fin 2 → Set (Fin 4)
  | 0 => {2}
  | 1 => {3}

lemma fig3SensorSets_def (i : Fin 2) :
    fig3SensorSets i = match i with | 0 => {2} | 1 => {3} := by
  unfold fig3SensorSets; rfl

@[simp]
theorem fig3SensorSets_zero : fig3SensorSets 0 = ({2} : Set (Fin 4)) := by
  rw [fig3SensorSets_def]

@[simp]
theorem fig3SensorSets_one : fig3SensorSets 1 = ({3} : Set (Fin 4)) := by
  rw [fig3SensorSets_def]

/-- All diagonal entries of `fig3SystemMatrix` are non-zero, so `influenceDigraph fig3SystemMatrix`
is structurally full-rank. -/
theorem isStructurallyFullRank_fig3 :
    IsStructurallyFullRank (influenceDigraph fig3SystemMatrix) := by
  apply isStructurallyFullRank_influenceDigraph_of_diag_ne_zero
  intro v
  fin_cases v <;> simp [fig3SystemMatrix]

/-- Every state node in `Fin 4` has a directed path in `influenceDigraph fig3SystemMatrix` to both
`2` and `3`. -/
theorem reflTransGen_fig3_to_two_and_three (v : Fin 4) :
    ReflTransGen (influenceDigraph fig3SystemMatrix).Adj v 2 ∧
      ReflTransGen (influenceDigraph fig3SystemMatrix).Adj v 3 := by
  have h01 : (influenceDigraph fig3SystemMatrix).Adj 0 1 := by simp [fig3SystemMatrix]
  have h13 : (influenceDigraph fig3SystemMatrix).Adj 1 3 := by simp [fig3SystemMatrix]
  have h32 : (influenceDigraph fig3SystemMatrix).Adj 3 2 := by simp [fig3SystemMatrix]
  have h23 : (influenceDigraph fig3SystemMatrix).Adj 2 3 := by simp [fig3SystemMatrix]
  fin_cases v
  · exact ⟨((ReflTransGen.single h01).tail h13).tail h32, (ReflTransGen.single h01).tail h13⟩
  · exact ⟨(ReflTransGen.single h13).tail h32, ReflTransGen.single h13⟩
  · exact ⟨.refl, ReflTransGen.single h23⟩
  · exact ⟨ReflTransGen.single h32, .refl⟩

/-- No directed arc in `influenceDigraph fig3SystemMatrix` leaves the parent SCC `{2, 3}`. -/
theorem fig3_parent_closed {u v : Fin 4} (hu : u = 2 ∨ u = 3)
    (hadj : (influenceDigraph fig3SystemMatrix).Adj u v) : v = 2 ∨ v = 3 := by
  rw [influenceDigraph_adj] at hadj
  fin_cases u <;> fin_cases v <;> simp_all [fig3SystemMatrix]

/-- Any path in `influenceDigraph fig3SystemMatrix` starting in `{2, 3}` remains in `{2, 3}`. -/
theorem fig3_parent_closed_reflTransGen {u v : Fin 4} (hu : u = 2 ∨ u = 3)
    (hpath : ReflTransGen (influenceDigraph fig3SystemMatrix).Adj u v) : v = 2 ∨ v = 3 := by
  induction hpath with
  | refl => exact hu
  | tail _ hxy ih => exact fig3_parent_closed ih hxy

/-- Sensors `0` and `1` for `(fig3SystemMatrix, fig3OutputMatrix)` are structurally observationally
equivalent (`AreStructurallyObsEquivalent`). -/
theorem areStructurallyObsEquivalent_fig3 :
    AreStructurallyObsEquivalent (influenceDigraph fig3SystemMatrix) fig3OutputMatrix 0 1 := by
  rw [areStructurallyObsEquivalent_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [isStructurallyObservable_iff_isOutputConnected isStructurallyFullRank_fig3,
      sensedVertices_restrictSensors]
    intro v
    refine ⟨3, ?_, (reflTransGen_fig3_to_two_and_three v).2⟩
    rw [mem_activeMeasuredStates_iff]
    exact ⟨1, by decide, by simp [fig3OutputMatrix]⟩
  · rw [isStructurallyObservable_iff_isOutputConnected isStructurallyFullRank_fig3,
      sensedVertices_restrictSensors]
    intro v
    refine ⟨2, ?_, (reflTransGen_fig3_to_two_and_three v).1⟩
    rw [mem_activeMeasuredStates_iff]
    exact ⟨0, by decide, by simp [fig3OutputMatrix]⟩
  · rw [isStructurallyObservable_iff_isOutputConnected isStructurallyFullRank_fig3,
      sensedVertices_restrictSensors]
    intro hconn
    obtain ⟨w, hw, -⟩ := hconn 2
    rw [mem_activeMeasuredStates_iff] at hw
    rcases hw with ⟨i, hi, -⟩
    fin_cases i <;> simp at hi

@[simp]
theorem restrictSensors_mul_mulVec_apply [Fintype n] (C : Matrix m n ℝ) (U : Set m)
    (M : Matrix n n ℝ) (x : n → ℝ) (i : U) :
    ((restrictSensors C U * M) *ᵥ x) i = (C *ᵥ (M *ᵥ x)) i.1 := by
  rw [← Matrix.mulVec_mulVec]
  simp [Matrix.mulVec, dotProduct]

@[simp]
theorem fig3OutputMatrix_mulVec_zero (v : Fin 4 → ℝ) :
    (fig3OutputMatrix *ᵥ v) 0 = v 2 := by
  simp [fig3OutputMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

@[simp]
theorem fig3OutputMatrix_mulVec_one (v : Fin 4 → ℝ) :
    (fig3OutputMatrix *ᵥ v) 1 = v 3 := by
  simp [fig3OutputMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

@[simp]
theorem fig3SystemMatrix_mulVec_zero (v : Fin 4 → ℝ) :
    (fig3SystemMatrix *ᵥ v) 0 = v 0 := by
  simp [fig3SystemMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

@[simp]
theorem fig3SystemMatrix_mulVec_one (v : Fin 4 → ℝ) :
    (fig3SystemMatrix *ᵥ v) 1 = v 0 + v 1 := by
  simp [fig3SystemMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

@[simp]
theorem fig3SystemMatrix_mulVec_two (v : Fin 4 → ℝ) :
    (fig3SystemMatrix *ᵥ v) 2 = v 1 + 2 * v 2 + v 3 := by
  simp [fig3SystemMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

@[simp]
theorem fig3SystemMatrix_mulVec_three (v : Fin 4 → ℝ) :
    (fig3SystemMatrix *ᵥ v) 3 = 2 * v 1 + v 2 + v 3 := by
  simp [fig3SystemMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Helper: every vector `x : Fin 4 → ℝ` in the unobservable submodule of `fig3SystemMatrix` with
respect to a single sensor measuring state `2` is zero. -/
private theorem isObservable_fig3_without_one :
    IsObservable fig3SystemMatrix (restrictSensors fig3OutputMatrix ({1}ᶜ : Set (Fin 2))) := by
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro x hx
  have hmem : (0 : Fin 2) ∈ ({1}ᶜ : Set (Fin 2)) := by decide
  let i0 : ({1}ᶜ : Set (Fin 2)) := ⟨0, hmem⟩
  have hk0 := congr_fun (hx 0) i0
  have hk1 := congr_fun (hx 1) i0
  have hk2 := congr_fun (hx 2) i0
  have hk3 := congr_fun (hx 3) i0
  have hpow2 : (fig3SystemMatrix ^ 2) *ᵥ x =
      fig3SystemMatrix *ᵥ (fig3SystemMatrix *ᵥ x) := by
    rw [sq, Matrix.mulVec_mulVec]
  have hpow3 : (fig3SystemMatrix ^ 3) *ᵥ x =
      fig3SystemMatrix *ᵥ (fig3SystemMatrix *ᵥ (fig3SystemMatrix *ᵥ x)) := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one, ← Matrix.mulVec_mulVec, hpow2]
  simp only [restrictSensors_mul_mulVec_apply, i0, pow_zero, Matrix.one_mulVec, pow_one,
    hpow2, hpow3, fig3OutputMatrix_mulVec_zero, fig3SystemMatrix_mulVec_zero,
    fig3SystemMatrix_mulVec_one, fig3SystemMatrix_mulVec_two, fig3SystemMatrix_mulVec_three,
    Pi.zero_apply] at hk0 hk1 hk2 hk3
  have hx0 : x 0 = 0 := by linarith
  have hx1 : x 1 = 0 := by linarith
  have hx2 : x 2 = 0 := by linarith
  have hx3 : x 3 = 0 := by linarith
  ext j
  fin_cases j <;> simp [hx0, hx1, hx2, hx3]

/-- Helper: every vector `x : Fin 4 → ℝ` in the unobservable submodule of `fig3SystemMatrix` with
respect to a single sensor measuring state `3` is zero. -/
private theorem isObservable_fig3_without_zero :
    IsObservable fig3SystemMatrix (restrictSensors fig3OutputMatrix ({0}ᶜ : Set (Fin 2))) := by
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro x hx
  have hmem : (1 : Fin 2) ∈ ({0}ᶜ : Set (Fin 2)) := by decide
  let i1 : ({0}ᶜ : Set (Fin 2)) := ⟨1, hmem⟩
  have hk0 := congr_fun (hx 0) i1
  have hk1 := congr_fun (hx 1) i1
  have hk2 := congr_fun (hx 2) i1
  have hk3 := congr_fun (hx 3) i1
  have hpow2 : (fig3SystemMatrix ^ 2) *ᵥ x =
      fig3SystemMatrix *ᵥ (fig3SystemMatrix *ᵥ x) := by
    rw [sq, Matrix.mulVec_mulVec]
  have hpow3 : (fig3SystemMatrix ^ 3) *ᵥ x =
      fig3SystemMatrix *ᵥ (fig3SystemMatrix *ᵥ (fig3SystemMatrix *ᵥ x)) := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one, ← Matrix.mulVec_mulVec, hpow2]
  simp only [restrictSensors_mul_mulVec_apply, i1, pow_zero, Matrix.one_mulVec, pow_one,
    hpow2, hpow3, fig3OutputMatrix_mulVec_one, fig3SystemMatrix_mulVec_zero,
    fig3SystemMatrix_mulVec_one, fig3SystemMatrix_mulVec_two, fig3SystemMatrix_mulVec_three,
    Pi.zero_apply] at hk0 hk1 hk2 hk3
  have hx0 : x 0 = 0 := by linarith
  have hx1 : x 1 = 0 := by linarith
  have hx2 : x 2 = 0 := by linarith
  have hx3 : x 3 = 0 := by linarith
  ext j
  fin_cases j <;> simp [hx0, hx1, hx2, hx3]

/-- Sensors `0` and `1` for `(fig3SystemMatrix, fig3OutputMatrix)` are also algebraically Kalman
observationally equivalent (`AreKalmanObsEquivalent`). -/
theorem areKalmanObsEquivalent_fig3 :
    AreKalmanObsEquivalent fig3SystemMatrix fig3OutputMatrix 0 1 := by
  refine ⟨isObservable_fig3_without_zero, isObservable_fig3_without_one, ?_⟩
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro hall
  have hne : (fun _ : Fin 4 ↦ (1 : ℝ)) ≠ 0 := by
    intro h
    have h0 := congr_fun h 0
    norm_num at h0
  apply hne
  apply hall
  intro k
  ext ⟨i, hi⟩
  fin_cases i <;> simp at hi

/-- Structural observability does not imply algebraic Kalman observability for every nonzero matrix
realization with the same sparsity pattern: with `A = !![1, 0, 0, 0; 1, 1, 0, 0; 0, 1, 2, 1;
0, 1, 1, 1]` (exact sparsity pattern of `fig3SystemMatrix`, `A.det = 1 ≠ 0`) and `C = !![0, 0, 0,
1]`, every parent SCC is measured and `(influenceDigraph A, C)` is structurally observable, yet
`(0, 1, -1, 0)` is an unobservable eigenvector of `(A, C)`. -/
theorem lemma_one_kalman_counterexample :
    let A : Matrix (Fin 4) (Fin 4) ℝ :=
      !![1, 0, 0, 0;
         1, 1, 0, 0;
         0, 1, 2, 1;
         0, 1, 1, 1]
    let C : Matrix (Fin 1) (Fin 4) ℝ := !![0, 0, 0, 1]
    influenceDigraph A = influenceDigraph fig3SystemMatrix ∧
      A.det ≠ 0 ∧
      (∀ S : (influenceDigraph A).SCC, IsParentSCC (influenceDigraph A) S →
        (S.carrier ∩ sensedVertices C).Nonempty) ∧
      IsStructurallyObservable (influenceDigraph A) C ∧
      ¬ IsObservable A C := by
  intro A C
  have hgraph : influenceDigraph A = influenceDigraph fig3SystemMatrix := by
    ext u v
    rw [influenceDigraph_adj, influenceDigraph_adj]
    fin_cases u <;> fin_cases v <;> simp [A, fig3SystemMatrix]
  have hdet : A.det ≠ 0 := by
    have hd : A.det = 1 := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp [A, Matrix.det_fin_three]
      norm_num
    linarith
  have hfull : IsStructurallyFullRank (influenceDigraph A) :=
    isStructurallyFullRank_influenceDigraph_of_det_ne_zero hdet
  have hparent : ∀ S : (influenceDigraph A).SCC, IsParentSCC (influenceDigraph A) S →
      (S.carrier ∩ sensedVertices C).Nonempty := by
    intro S hS
    obtain ⟨u, hu⟩ := S.carrier_nonempty
    have hclosed : ∀ a ∈ S.carrier, ∀ b : Fin 4, (influenceDigraph A).Adj a b → b ∈ S.carrier :=
      isParentSCC_iff_forall_adj.mp hS
    have h3 : (3 : Fin 4) ∈ S.carrier := by
      have hpath : ReflTransGen (influenceDigraph A).Adj u 3 := by
        simpa [hgraph] using (reflTransGen_fig3_to_two_and_three u).2
      have : ∀ {a b : Fin 4}, ReflTransGen (influenceDigraph A).Adj a b →
          a ∈ S.carrier → b ∈ S.carrier := by
        intro a b hab ha
        induction hab with
        | refl => exact ha
        | tail _ hxy ih => exact hclosed _ ih _ hxy
      exact this hpath hu
    refine ⟨3, h3, ?_⟩
    rw [mem_sensedVertices_iff]
    exact ⟨0, by simp [C]⟩
  have hsobs : IsStructurallyObservable (influenceDigraph A) C :=
    (lemma_one_part_i hfull C).mp hparent
  have hnot_kalman : ¬ IsObservable A C := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro hall
    let x : Fin 4 → ℝ := ![0, 1, -1, 0]
    have hAx : A *ᵥ x = x := by
      ext i
      fin_cases i <;> simp [A, x, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; norm_num
    have hApow : ∀ k : ℕ, (A ^ k) *ᵥ x = x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hAx]
    have hx_obs : ∀ k : ℕ, (C * A ^ k) *ᵥ x = 0 := by
      intro k
      rw [← Matrix.mulVec_mulVec, hApow k]
      ext i
      fin_cases i
      simp [C, x, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hx0 := hall x hx_obs
    have hx1 := congr_fun hx0 1
    simp [x] at hx1
  exact ⟨hgraph, hdet, hparent, hsobs, hnot_kalman⟩

/-- Three obstructions for shared-parent-SCC observational equivalence (`lemma_one_part_ii`):
1. **Uniqueness `honly` is necessary**: on a full-rank `2`-state system (`influenceDigraph A₁ = ⊤`)
   with `3` sensors `C₁ = !![1, 0; 0, 1; 1, 0]` observing its unique parent SCC `S₁`, sensors `0`
   and `1` are NOT structurally observationally equivalent because sensor `2` keeps the system
   observable after removing `{0, 1}`.
2. **Remaining-SCC coverage `hother` is necessary**: on `A₂ = 1` (`Fin 2`) with `C₂ = !![1, 1;
   1, 0]`, `S₂ = toSCC 0` is observed only by sensors `0` and `1`, yet sensors `0` and `1` are NOT
   structurally observationally equivalent because removing sensor `0` leaves parent SCC `{1}`
   unobserved.
3. **Algebraic Kalman equivalence fails even under `honly` + `hother`**: on `A₃ = !![1, 1, 1; 1, 2,
   1; 1, 1, 2]` (`det = 1 ≠ 0`, `influenceDigraph A₃ = ⊤`) and `C₃ = !![1, 0, 0; 0, 1, 0]`, both
   `honly` and `hother` hold and sensors `0, 1` are structurally observationally equivalent, yet
   `AreKalmanObsEquivalent A₃ C₃ 0 1` fails (`x = ![0, 1, -1]` is unobservable for `(A₃, C₃
   restricted to {1}ᶜ)`). -/
theorem lemma_one_part_ii_counterexamples :
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 2]
    let C₁ : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 1, 0]
    let S₁ := (influenceDigraph A₁).toSCC 0
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C₂ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 0]
    let S₂ := (influenceDigraph A₂).toSCC 0
    let A₃ : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 1; 1, 2, 1; 1, 1, 2]
    let C₃ : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0]
    let S₃ := (influenceDigraph A₃).toSCC 0
    (A₁.det ≠ 0 ∧ IsStructurallyFullRank (influenceDigraph A₁) ∧
        IsParentSCC (influenceDigraph A₁) S₁ ∧
        (S₁.carrier ∩ sensorRowSensed C₁ 0).Nonempty ∧
        (S₁.carrier ∩ sensorRowSensed C₁ 1).Nonempty ∧
        (S₁.carrier ∩ sensorRowSensed C₁ 2).Nonempty ∧
        (∀ S : (influenceDigraph A₁).SCC, IsParentSCC (influenceDigraph A₁) S → S ≠ S₁ →
          ∃ k : Fin 3, k ≠ 0 ∧ k ≠ 1 ∧ (S.carrier ∩ sensorRowSensed C₁ k).Nonempty) ∧
        ¬ AreStructurallyObsEquivalent (influenceDigraph A₁) C₁ 0 1) ∧
      (A₂.det ≠ 0 ∧ IsStructurallyFullRank (influenceDigraph A₂) ∧
        IsParentSCC (influenceDigraph A₂) S₂ ∧
        (S₂.carrier ∩ sensorRowSensed C₂ 0).Nonempty ∧
        (S₂.carrier ∩ sensorRowSensed C₂ 1).Nonempty ∧
        (∀ k : Fin 2, k ≠ 0 → k ≠ 1 → S₂.carrier ∩ sensorRowSensed C₂ k = ∅) ∧
        ¬ AreStructurallyObsEquivalent (influenceDigraph A₂) C₂ 0 1) ∧
      (A₃.det ≠ 0 ∧ IsStructurallyFullRank (influenceDigraph A₃) ∧
        IsParentSCC (influenceDigraph A₃) S₃ ∧
        (S₃.carrier ∩ sensorRowSensed C₃ 0).Nonempty ∧
        (S₃.carrier ∩ sensorRowSensed C₃ 1).Nonempty ∧
        (∀ k : Fin 2, k ≠ 0 → k ≠ 1 → S₃.carrier ∩ sensorRowSensed C₃ k = ∅) ∧
        (∀ S : (influenceDigraph A₃).SCC, IsParentSCC (influenceDigraph A₃) S → S ≠ S₃ →
          ∃ k : Fin 2, k ≠ 0 ∧ k ≠ 1 ∧ (S.carrier ∩ sensorRowSensed C₃ k).Nonempty) ∧
        AreStructurallyObsEquivalent (influenceDigraph A₃) C₃ 0 1 ∧
        ¬ AreKalmanObsEquivalent A₃ C₃ 0 1) := by
  intro A₁ C₁ S₁ A₂ C₂ S₂ A₃ C₃ S₃
  -- Part 1: necessity of `honly`
  have hA₁_det : A₁.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp [A₁]
    norm_num
  have hA₁_full : IsStructurallyFullRank (influenceDigraph A₁) :=
    isStructurallyFullRank_influenceDigraph_of_det_ne_zero hA₁_det
  have hA₁_top : influenceDigraph A₁ = ⊤ := by
    ext u v
    rw [influenceDigraph_adj]
    fin_cases u <;> fin_cases v <;> simp [A₁]
  have hS₁_all : ∀ u : Fin 2, u ∈ S₁.carrier := by
    intro u
    rw [Digraph.SCC.mem_carrier, Digraph.toSCC_eq_iff, hA₁_top]
    exact ⟨ReflTransGen.single trivial, ReflTransGen.single trivial⟩
  have hS₁_parent : IsParentSCC (influenceDigraph A₁) S₁ := by
    rw [isParentSCC_iff_forall_adj]
    intro _ _ v _
    exact hS₁_all v
  have hS₁_uniq : ∀ S : (influenceDigraph A₁).SCC, S = S₁ := by
    intro S
    obtain ⟨u, hu⟩ := S.carrier_nonempty
    rw [← Digraph.SCC.mem_carrier.mp hu]
    exact Digraph.toSCC_eq_iff.mpr (by
      rw [hA₁_top]
      exact ⟨ReflTransGen.single trivial, ReflTransGen.single trivial⟩)
  have hnot₁ : ¬ AreStructurallyObsEquivalent (influenceDigraph A₁) C₁ 0 1 := by
    intro heq
    rw [areStructurallyObsEquivalent_iff] at heq
    apply heq.2.2
    rw [← lemma_one_part_i hA₁_full, sensedVertices_restrictSensors]
    intro S _
    rw [hS₁_uniq S]
    refine ⟨0, hS₁_all 0, mem_activeMeasuredStates_iff _ _ _ |>.mpr ?_⟩
    exact ⟨2, by decide, by simp [C₁]⟩
  -- Part 2: necessity of `hother`
  have hA₂_det : A₂.det ≠ 0 := by simp [A₂]
  have hA₂_full : IsStructurallyFullRank (influenceDigraph A₂) :=
    isStructurallyFullRank_influenceDigraph_of_det_ne_zero hA₂_det
  have hA₂_adj : ∀ u v : Fin 2, (influenceDigraph A₂).Adj u v ↔ u = v := by
    intro u v
    rw [influenceDigraph_adj]
    fin_cases u <;> fin_cases v <;> simp [A₂, eq_comm]
  have hS₂_parent : IsParentSCC (influenceDigraph A₂) S₂ := by
    rw [isParentSCC_iff_forall_adj]
    intro u hu v huv
    rw [hA₂_adj] at huv
    subst huv
    exact hu
  have hS₂_zero : (0 : Fin 2) ∈ S₂.carrier := rfl
  have hnot₂ : ¬ AreStructurallyObsEquivalent (influenceDigraph A₂) C₂ 0 1 := by
    intro heq
    rw [areStructurallyObsEquivalent_iff] at heq
    have hconn : IsOutputConnected (influenceDigraph A₂)
        (sensedVertices (restrictSensors C₂ ({0}ᶜ : Set (Fin 2)))) :=
      (isStructurallyObservable_iff_isOutputConnected hA₂_full _).mp heq.1
    rw [sensedVertices_restrictSensors, isOutputConnected_iff] at hconn
    obtain ⟨w, hw_mem, hpath⟩ := hconn 1
    have haux : ∀ {a b : Fin 2}, ReflTransGen (influenceDigraph A₂).Adj a b → a = b := by
      intro a b hab
      induction hab with
      | refl => rfl
      | tail _ hxy ih =>
        rw [hA₂_adj] at hxy
        exact ih.trans hxy
    rw [← haux hpath, mem_activeMeasuredStates_iff] at hw_mem
    rcases hw_mem with ⟨k, hk0, hkw⟩
    fin_cases k
    · exact hk0 rfl
    · simp [C₂] at hkw
  -- Part 3: failure of Kalman equivalence under `honly` + `hother`
  have hA₃_det : A₃.det ≠ 0 := by
    rw [Matrix.det_fin_three]
    simp [A₃]
    norm_num
  have hA₃_full : IsStructurallyFullRank (influenceDigraph A₃) :=
    isStructurallyFullRank_influenceDigraph_of_det_ne_zero hA₃_det
  have hA₃_top : influenceDigraph A₃ = ⊤ := by
    ext u v
    rw [influenceDigraph_adj]
    fin_cases u <;> fin_cases v <;> simp [A₃]
  have hS₃_all : ∀ u : Fin 3, u ∈ S₃.carrier := by
    intro u
    rw [Digraph.SCC.mem_carrier, Digraph.toSCC_eq_iff, hA₃_top]
    exact ⟨ReflTransGen.single trivial, ReflTransGen.single trivial⟩
  have hS₃_parent : IsParentSCC (influenceDigraph A₃) S₃ := by
    rw [isParentSCC_iff_forall_adj]
    intro _ _ v _
    exact hS₃_all v
  have hS₃_uniq : ∀ S : (influenceDigraph A₃).SCC, S = S₃ := by
    intro S
    obtain ⟨u, hu⟩ := S.carrier_nonempty
    rw [← Digraph.SCC.mem_carrier.mp hu]
    exact Digraph.toSCC_eq_iff.mpr (by
      rw [hA₃_top]
      exact ⟨ReflTransGen.single trivial, ReflTransGen.single trivial⟩)
  have hS₃_0 : (S₃.carrier ∩ sensorRowSensed C₃ 0).Nonempty :=
    ⟨0, hS₃_all 0, by simp [C₃]⟩
  have hS₃_1 : (S₃.carrier ∩ sensorRowSensed C₃ 1).Nonempty :=
    ⟨1, hS₃_all 1, by simp [C₃]⟩
  have honly₃ : ∀ k : Fin 2, k ≠ 0 → k ≠ 1 → S₃.carrier ∩ sensorRowSensed C₃ k = ∅ := by
    intro k hk0 hk1
    fin_cases k <;> contradiction
  have hother₃ : ∀ S : (influenceDigraph A₃).SCC, IsParentSCC (influenceDigraph A₃) S → S ≠ S₃ →
      ∃ k : Fin 2, k ≠ 0 ∧ k ≠ 1 ∧ (S.carrier ∩ sensorRowSensed C₃ k).Nonempty := by
    intro S _ hne
    exact (hne (hS₃_uniq S)).elim
  have hsobs₃ : AreStructurallyObsEquivalent (influenceDigraph A₃) C₃ 0 1 :=
    lemma_one_part_ii hA₃_full hS₃_parent (by decide) hS₃_0 hS₃_1 honly₃ hother₃
  have hnot_kalman₃ : ¬ AreKalmanObsEquivalent A₃ C₃ 0 1 := by
    intro heq
    rw [areKalmanObsEquivalent_iff] at heq
    let x : Fin 3 → ℝ := ![0, 1, -1]
    have hAx : A₃ *ᵥ x = x := by
      ext i
      fin_cases i <;> simp [A₃, x, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
    have hApow : ∀ k : ℕ, (A₃ ^ k) *ᵥ x = x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hAx]
    have hx_obs : ∀ k : ℕ, (restrictSensors C₃ ({1}ᶜ : Set (Fin 2)) * A₃ ^ k) *ᵥ x = 0 := by
      intro k
      ext ⟨i, hi⟩
      fin_cases i
      · rw [restrictSensors_mul_mulVec_apply, hApow k]
        simp [C₃, x, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · exact (hi rfl).elim
    have hx0 := Matrix.isObservable_iff_forall_eq_zero.mp heq.2.1 x hx_obs
    have hx1 := congr_fun hx0 1
    simp [x] at hx1
  refine ⟨⟨hA₁_det, hA₁_full, hS₁_parent,
      ⟨0, hS₁_all 0, by simp [C₁]⟩, ⟨1, hS₁_all 1, by simp [C₁]⟩,
      ⟨0, hS₁_all 0, by simp [C₁]⟩,
      fun S _ hne ↦ (hne (hS₁_uniq S)).elim, hnot₁⟩,
    ⟨hA₂_det, hA₂_full, hS₂_parent,
      ⟨0, hS₂_zero, by simp [C₂]⟩, ⟨0, hS₂_zero, by simp [C₂]⟩,
      fun k hk0 hk1 ↦ by fin_cases k <;> contradiction, hnot₂⟩,
    ⟨hA₃_det, hA₃_full, hS₃_parent, hS₃_0, hS₃_1, honly₃, hother₃, hsobs₃, hnot_kalman₃⟩⟩

end FigureThreeExample

end Papers.arxiv_2505_01757
