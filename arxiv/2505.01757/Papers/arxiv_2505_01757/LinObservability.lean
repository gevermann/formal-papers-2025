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

public import PaperLib.Combinatorics.Digraph.Boundary
public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Self-Contained Lin Structural Observability via Cycle Contraction

This module establishes the Popov–Belevitch–Hautus (PBH) complex eigenvector observability criterion
and Lin's structural observability characterization for finite structurally full-rank digraphs under
standard Lean axioms:

- **Core definitions**: `influenceDigraph`, `IsSupportedOnDigraph`, `sensedVertices`,
  `IsStructurallyFullRank` (existence of a spanning `1`-factor `∀ v, G.Adj v (σ v)`), and
  `IsStructurallyObservable` (existence of a supported real state matrix `A` with
  `Matrix.IsObservable A C`).
- **Real PBH criterion**: `isObservable_real_iff_pbh`.
- **Spanning reachability in-forests**: `ReachabilityForest` and `exists_reachabilityForest`.
- **Lin sufficiency**: `exists_det_ne_zero_isObservable_of_isStructurallyFullRank_of_reachable`,
  `isStructurallyObservable_of_isStructurallyFullRank_of_reachable`, and
  `isStructurallyObservable_of_scc_sensed`.
- **Sink-SCC necessity**: `not_isObservable_of_sink_scc_unsensed` and
  `not_isStructurallyObservable_of_sink_scc_unsensed`.

Note: the upstream `PaperLib.Optimization.StructuralControllability.Basic` and
`PaperLib.Optimization.Control.Controllability.{Hautus,StructuralObservability,LinObservability}`
modules transitively import `PaperLib.LinearAlgebra.KalmanObservability.Decomposition`, which
currently fails to build on Lean `v4.36.0` (line 473: `unusedSimpArgs`). This module therefore
provides a self-contained implementation strictly inside `namespace Papers.arxiv_2505_01757`
building only on working `PaperLib` digraph and Kalman observability foundations.
-/

public section

namespace Papers.arxiv_2505_01757

open Matrix

/-! ### Core Definitions -/

section CoreDefs

variable {n m R : Type*}

/-- The influence digraph of a square matrix `A`: there is a directed arc `j → i` whenever
`A i j ≠ 0`. -/
def influenceDigraph [Zero R] (A : Matrix n n R) : Digraph n :=
  ⟨fun j i ↦ A i j ≠ 0⟩

lemma influenceDigraph_def [Zero R] (A : Matrix n n R) :
    influenceDigraph A = ⟨fun j i ↦ A i j ≠ 0⟩ := by
  rw [influenceDigraph]

@[simp]
theorem influenceDigraph_adj [Zero R] (A : Matrix n n R) (j i : n) :
    (influenceDigraph A).Adj j i ↔ A i j ≠ 0 := .rfl

@[simp]
theorem influenceDigraph_zero [Zero R] :
    influenceDigraph (0 : Matrix n n R) = ⊥ := by
  ext j i
  simp [influenceDigraph_adj]

/-- A square matrix `A` is supported on a digraph `G` if every nonzero entry `A u v ≠ 0`
corresponds to a directed arc `v → u` in `G`. -/
def IsSupportedOnDigraph [Zero R] (G : Digraph n) (A : Matrix n n R) : Prop :=
  ∀ u v : n, A u v ≠ 0 → G.Adj v u

lemma isSupportedOnDigraph_def [Zero R] (G : Digraph n) (A : Matrix n n R) :
    IsSupportedOnDigraph G A = ∀ u v : n, A u v ≠ 0 → G.Adj v u := by
  rw [IsSupportedOnDigraph]

@[simp]
theorem isSupportedOnDigraph_iff [Zero R] {G : Digraph n} {A : Matrix n n R} :
    IsSupportedOnDigraph G A ↔ ∀ u v : n, A u v ≠ 0 → G.Adj v u := .rfl

/-- Every square matrix `A` is supported on its own influence digraph `influenceDigraph A`. -/
theorem isSupportedOnDigraph_influenceDigraph [Zero R] (A : Matrix n n R) :
    IsSupportedOnDigraph (influenceDigraph A) A :=
  fun u v h ↦ (influenceDigraph_adj A v u).mpr h

/-- The set of vertices sensed by an output matrix `C`, i.e., columns of `C` having at least one
nonzero entry. -/
def sensedVertices [Zero R] (C : Matrix m n R) : Set n :=
  {v : n | ∃ i : m, C i v ≠ 0}

lemma sensedVertices_def [Zero R] (C : Matrix m n R) :
    sensedVertices C = {v : n | ∃ i : m, C i v ≠ 0} := by
  rw [sensedVertices]

@[simp]
theorem mem_sensedVertices_iff [Zero R] {C : Matrix m n R} {v : n} :
    v ∈ sensedVertices C ↔ ∃ i : m, C i v ≠ 0 := .rfl

/-- A digraph `G` is structurally full-rank if it admits a spanning `1`-factor `σ`, i.e., a
permutation `σ` of its vertex set with `G.Adj v (σ v)` for every vertex `v`. -/
def IsStructurallyFullRank (G : Digraph n) : Prop :=
  ∃ σ : Equiv.Perm n, ∀ v : n, G.Adj v (σ v)

lemma isStructurallyFullRank_def (G : Digraph n) :
    IsStructurallyFullRank G = ∃ σ : Equiv.Perm n, ∀ v : n, G.Adj v (σ v) := by
  rw [IsStructurallyFullRank]

@[simp]
theorem isStructurallyFullRank_iff {G : Digraph n} :
    IsStructurallyFullRank G ↔ ∃ σ : Equiv.Perm n, ∀ v : n, G.Adj v (σ v) := .rfl

/-- Every reflexive digraph is structurally full-rank via the identity permutation. -/
theorem isStructurallyFullRank_of_isReflexive {G : Digraph n} (h : G.IsReflexive) :
    IsStructurallyFullRank G :=
  ⟨1, fun v ↦ h.adj_self v⟩

/-- A finite digraph is structurally full-rank if and only if it supports a real matrix with
nonzero determinant. -/
theorem isStructurallyFullRank_iff_exists_det_ne_zero [Fintype n] [DecidableEq n]
    (G : Digraph n) :
    IsStructurallyFullRank G ↔
      ∃ A : Matrix n n ℝ, IsSupportedOnDigraph G A ∧ A.det ≠ 0 := by
  constructor
  · rintro ⟨σ, hσ⟩
    let P : Matrix n n ℝ := Matrix.of fun u v ↦ if u = σ v then (1 : ℝ) else 0
    refine ⟨P, fun u v huv ↦ ?_, ?_⟩
    · simp only [P, Matrix.of_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
        Classical.not_not] at huv
      subst huv; exact hσ v
    · rw [Matrix.det_apply, Finset.sum_eq_single σ]
      · have h1 : (∏ i : n, P (σ i) i) = 1 := Finset.prod_eq_one fun i _ ↦
          (Matrix.of_apply _ _ _).trans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
        rw [h1]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      · intro τ _ hτ
        obtain ⟨i, hi⟩ : ∃ i : n, τ i ≠ σ i := by
          by_contra hall; push Not at hall; exact hτ (Equiv.ext hall)
        have h0 : P (τ i) i = 0 :=
          (Matrix.of_apply _ _ _).trans (ite_eq_right_iff.mpr fun h ↦ absurd h hi)
        rw [Finset.prod_eq_zero (f := fun j ↦ P (τ j) j) (Finset.mem_univ i) h0, smul_zero]
      · intro h; exact absurd (Finset.mem_univ σ) h
  · rintro ⟨A, hsupp, hdet⟩
    rw [Matrix.det_apply] at hdet
    obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
    refine ⟨σ, fun v ↦ ?_⟩
    have hprod : (∏ i : n, A (σ i) i) ≠ 0 := fun hz ↦ hσ (by rw [hz, smul_zero])
    exact hsupp (σ v) v fun hz ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ v) hz)

/-- A digraph `G` paired with a real sensing matrix `C` is structurally observable if there exists
a real state matrix `A` supported on `G` such that `(A, C)` is observable. -/
def IsStructurallyObservable [Fintype n] [DecidableEq n] (G : Digraph n)
    (C : Matrix m n ℝ) : Prop :=
  ∃ A : Matrix n n ℝ, IsSupportedOnDigraph G A ∧ A.IsObservable C

lemma isStructurallyObservable_def [Fintype n] [DecidableEq n] (G : Digraph n)
    (C : Matrix m n ℝ) :
    IsStructurallyObservable G C =
      ∃ A : Matrix n n ℝ, IsSupportedOnDigraph G A ∧ A.IsObservable C := by
  rw [IsStructurallyObservable]

@[simp]
theorem isStructurallyObservable_iff [Fintype n] [DecidableEq n] {G : Digraph n}
    {C : Matrix m n ℝ} :
    IsStructurallyObservable G C ↔
      ∃ A : Matrix n n ℝ, IsSupportedOnDigraph G A ∧ A.IsObservable C := .rfl

end CoreDefs

/-! ### Real Popov–Belevitch–Hautus (PBH) Observability Criterion -/

section PBH

private lemma map_mul_pow_eq {n m : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (C : Matrix m n ℝ) (k : ℕ) :
    C.map (algebraMap ℝ ℂ) * (A.map (algebraMap ℝ ℂ)) ^ k =
      (C * A ^ k).map (algebraMap ℝ ℂ) := by
  have hpow : (A.map (algebraMap ℝ ℂ)) ^ k = (A ^ k).map (algebraMap ℝ ℂ) := by
    simpa only [RingHom.mapMatrix_apply] using (map_pow (algebraMap ℝ ℂ).mapMatrix A k).symm
  rw [hpow]
  ext i j
  simp [Matrix.mul_apply]

private lemma map_mulVec_re {n m : Type*} [Fintype n] (M : Matrix m n ℝ) (z : n → ℂ) (i : m) :
    ((M.map (algebraMap ℝ ℂ) *ᵥ z) i).re = (M *ᵥ (fun v ↦ (z v).re)) i := by
  simp [Matrix.mulVec, dotProduct, Complex.re_sum]

private lemma map_mulVec_im {n m : Type*} [Fintype n] (M : Matrix m n ℝ) (z : n → ℂ) (i : m) :
    ((M.map (algebraMap ℝ ℂ) *ᵥ z) i).im = (M *ᵥ (fun v ↦ (z v).im)) i := by
  simp [Matrix.mulVec, dotProduct, Complex.im_sum]

private lemma isObservable_complex_iff_real {n m : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (C : Matrix m n ℝ) :
    IsObservable (A.map (algebraMap ℝ ℂ)) (C.map (algebraMap ℝ ℂ)) ↔ IsObservable A C := by
  rw [Matrix.isObservable_iff_forall_eq_zero, Matrix.isObservable_iff_forall_eq_zero]
  constructor
  · intro hC x hx
    let z : n → ℂ := fun v ↦ (x v : ℂ)
    have hz : z = 0 := hC z fun k ↦ by
      rw [map_mul_pow_eq]
      ext i
      apply Complex.ext
      · rw [map_mulVec_re, Pi.zero_apply, Complex.zero_re]
        exact congr_fun (hx k) i
      · rw [map_mulVec_im, Pi.zero_apply, Complex.zero_im]
        change ((C * A ^ k) *ᵥ (0 : n → ℝ)) i = 0
        rw [Matrix.mulVec_zero, Pi.zero_apply]
    ext v
    exact Complex.ofReal_injective (congr_fun hz v)
  · intro hR z hz
    have hre : (fun v ↦ (z v).re) = 0 := hR _ fun k ↦ by
      ext i
      rw [← map_mulVec_re, ← map_mul_pow_eq, hz k, Pi.zero_apply, Complex.zero_re, Pi.zero_apply]
    have him : (fun v ↦ (z v).im) = 0 := hR _ fun k ↦ by
      ext i
      rw [← map_mulVec_im, ← map_mul_pow_eq, hz k, Pi.zero_apply, Complex.zero_im, Pi.zero_apply]
    ext v
    exact Complex.ext (congr_fun hre v) (congr_fun him v)

/-- **Real Popov–Belevitch–Hautus (PBH) observability criterion**: for real matrices `A` and `C`,
`(A, C)` is observable over `ℝ` if and only if no nonzero complex right eigenvector of
`A.map (algebraMap ℝ ℂ)` lies in the kernel of `C.map (algebraMap ℝ ℂ)`. -/
theorem isObservable_real_iff_pbh {n m : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {C : Matrix m n ℝ} :
    IsObservable A C ↔
      ∀ (lam : ℂ) (v : n → ℂ),
        v ≠ 0 → (A.map (algebraMap ℝ ℂ)) *ᵥ v = lam • v → (C.map (algebraMap ℝ ℂ)) *ᵥ v ≠ 0 := by
  rw [← isObservable_complex_iff_real A C]
  let Ac := A.map (algebraMap ℝ ℂ)
  let Cc := C.map (algebraMap ℝ ℂ)
  change IsObservable Ac Cc ↔ ∀ (lam : ℂ) (v : n → ℂ), v ≠ 0 → Ac *ᵥ v = lam • v → Cc *ᵥ v ≠ 0
  refine ⟨fun hobs lam v hv hAv hCv ↦ hv ?_, fun hpbh ↦ ?_⟩
  · have hpow : ∀ k : ℕ, Ac ^ k *ᵥ v = (lam ^ k) • v := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hAv, smul_smul, mul_comm, pow_succ']
    refine Matrix.isObservable_iff_forall_eq_zero.mp hobs v fun k ↦ ?_
    rw [← mulVec_mulVec, hpow k, mulVec_smul, hCv, smul_zero]
  · rw [Matrix.isObservable_iff]
    by_contra hne
    let U : Submodule ℂ (n → ℂ) := unobservableSubmodule Ac Cc
    have _ : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hne
    let fU : Module.End ℂ U :=
      Ac.mulVecLin.restrict fun x hx ↦ map_mulVecLin_unobservableSubmodule_le Ac Cc ⟨x, hx, rfl⟩
    obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue fU
    obtain ⟨⟨v, hvU⟩, hv_eig⟩ := hlam.exists_hasEigenvector
    have hv_ne : v ≠ 0 := fun h0 ↦ hv_eig.2 (Subtype.ext h0)
    have hAv : Ac *ᵥ v = lam • v := congrArg Subtype.val hv_eig.apply_eq_smul
    have hCv : Cc *ᵥ v = 0 := by simpa using (Matrix.mem_unobservableSubmodule_iff.mp hvU) 0
    exact hpbh lam v hv_ne hAv hCv

end PBH

/-! ### Spanning Reachability In-Forests -/

/-- A spanning in-forest of a digraph `G` rooted at a target vertex set `U`: every vertex `a` has
a nonnegative distance `dist a` to `U` (zero precisely on `U`), and every vertex `a ∉ U` has a
parent `parent a` along an outgoing arc of `G` strictly decreasing `dist` by `1`. -/
structure ReachabilityForest {V : Type*} (G : Digraph V) (U : Set V) where
  /-- Shortest-path distance from each vertex to the root set `U`. -/
  dist : V → ℕ
  /-- Parent pointer along an outgoing arc of `G` for vertices outside `U`. -/
  parent : V → V
  /-- Distance is zero if and only if the vertex belongs to `U`. -/
  dist_eq_zero_iff : ∀ a, dist a = 0 ↔ a ∈ U
  /-- For every vertex outside `U`, there is a directed arc to its parent. -/
  parent_adj : ∀ {a}, a ∉ U → G.Adj a (parent a)
  /-- Stepping to the parent strictly decreases distance by `1`. -/
  dist_parent : ∀ {a}, a ∉ U → dist (parent a) + 1 = dist a

private def ReachIn {V : Type*} (G : Digraph V) : ℕ → V → V → Prop
  | 0, a, b => a = b
  | n + 1, a, b => ∃ c, G.Adj a c ∧ ReachIn G n c b

private lemma exists_reachIn {V : Type*} (G : Digraph V) (U : Set V)
    (hreach : ∀ a : V, ∃ u ∈ U, Relation.ReflTransGen G.Adj a u) (a : V) :
    ∃ n : ℕ, ∃ u ∈ U, ReachIn G n a u := by
  obtain ⟨u, hu, h⟩ := hreach a
  suffices ∀ {x y : V}, Relation.ReflTransGen G.Adj x y → ∃ n, ReachIn G n x y from
    let ⟨n, hn⟩ := this h; ⟨n, u, hu, hn⟩
  intro x y hxy; induction hxy using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | head hac _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, _, hac, hn⟩

/-- Every digraph `G` in which every vertex reaches a target set `U` admits a spanning
reachability in-forest rooted at `U`. -/
theorem exists_reachabilityForest {V : Type*} (G : Digraph V) (U : Set V)
    (hreach : ∀ a : V, ∃ u ∈ U, Relation.ReflTransGen G.Adj a u) :
    Nonempty (ReachabilityForest G U) := by
  classical
  let d : V → ℕ := fun a ↦ Nat.find (exists_reachIn G U hreach a)
  have hd0 : ∀ a, d a = 0 ↔ a ∈ U := fun a ↦ by
    refine ⟨fun h0 ↦ ?_, fun ha ↦ Nat.le_zero.mp (Nat.find_min' _ ⟨a, ha, rfl⟩)⟩
    have hspec := Nat.find_spec (exists_reachIn G U hreach a)
    rw [show Nat.find (exists_reachIn G U hreach a) = 0 from h0] at hspec
    obtain ⟨u, hu, heq⟩ := hspec; exact heq ▸ hu
  have hex : ∀ {a : V}, a ∉ U → ∃ c : V, G.Adj a c ∧ d c + 1 = d a := fun {a} ha ↦ by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by rwa [ne_eq, hd0])
    have hspec : ∃ u ∈ U, ReachIn G (d a) a u := Nat.find_spec (exists_reachIn G U hreach a)
    rw [hk] at hspec; obtain ⟨u, hu, c, hac, hcu⟩ := hspec
    refine ⟨c, hac, ?_⟩
    have hle : d c ≤ k := Nat.find_min' _ ⟨u, hu, hcu⟩
    have hge : k ≤ d c := by
      by_contra hlt; push Not at hlt
      obtain ⟨w, hw, hcw⟩ := Nat.find_spec (exists_reachIn G U hreach c)
      have : d a ≤ d c + 1 := Nat.find_min' _ ⟨w, hw, c, hac, hcw⟩
      omega
    omega
  let p : V → V := fun a ↦ if h : a ∉ U then (hex h).choose else a
  refine ⟨⟨d, p, hd0, fun {a} ha ↦ ?_, fun {a} ha ↦ ?_⟩⟩
  · simp only [p, ha, not_false_eq_true, ↓reduceDIte]; exact (hex ha).choose_spec.1
  · simp only [p, ha, not_false_eq_true, ↓reduceDIte]; exact (hex ha).choose_spec.2

namespace ReachabilityForest

variable {V : Type*} {G : Digraph V} {U : Set V} (F : ReachabilityForest G U)

theorem dist_iterate_parent (a : V) :
    ∀ j ≤ F.dist a, F.dist (F.parent^[j] a) + j = F.dist a := by
  intro j; induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj; have hprev := ih (Nat.le_of_succ_le hj)
    have hne : F.parent^[j] a ∉ U := fun hm ↦ by
      have h0 := (F.dist_eq_zero_iff _).mpr hm; omega
    rw [Function.iterate_succ_apply']
    have := F.dist_parent hne; omega

theorem iterate_parent_mem (a : V) : F.parent^[F.dist a] a ∈ U := by
  rw [← F.dist_eq_zero_iff]
  have := F.dist_iterate_parent a _ le_rfl; omega

theorem iterate_parent_not_mem {a : V} {j : ℕ} (hj : j < F.dist a) :
    F.parent^[j] a ∉ U := fun hm ↦ by
  have h0 := (F.dist_eq_zero_iff _).mpr hm
  have := F.dist_iterate_parent a j hj.le; omega

/-- The directed forest path from `a₀` to its root in `U`. -/
def path (a₀ : V) : Set V :=
  {w : V | ∃ j ≤ F.dist a₀, F.parent^[j] a₀ = w}

lemma path_def (a₀ : V) :
    F.path a₀ = {w : V | ∃ j ≤ F.dist a₀, F.parent^[j] a₀ = w} := by
  rw [path]

@[simp]
theorem mem_path_iff (a₀ w : V) :
    w ∈ F.path a₀ ↔ ∃ j ≤ F.dist a₀, F.parent^[j] a₀ = w := .rfl

theorem self_mem_path (a₀ : V) : a₀ ∈ F.path a₀ :=
  ⟨0, Nat.zero_le _, rfl⟩

theorem child_not_mem_path {a₀ w v : V} (hw : w ∉ F.path a₀) (hv : v ∉ U)
    (hp : F.parent v = w) : v ∉ F.path a₀ := by
  rintro ⟨j, hj, rfl⟩
  have hdj := F.dist_iterate_parent a₀ j hj
  have hpos : F.dist (F.parent^[j] a₀) ≠ 0 := by rwa [ne_eq, F.dist_eq_zero_iff]
  exact hw ⟨j + 1, by omega, by rw [Function.iterate_succ_apply', hp]⟩

theorem unique_child_on_path {a₀ : V} {j : ℕ} (hj : j < F.dist a₀) {v : V} (hv : v ∉ U)
    (hp : F.parent v = F.parent^[j + 1] a₀) (hmem : v ∈ F.path a₀) :
    v = F.parent^[j] a₀ := by
  obtain ⟨m, hm, rfl⟩ := hmem
  have hdm := F.dist_iterate_parent a₀ m hm
  have hdj1 := F.dist_iterate_parent a₀ (j + 1) hj
  have hstep := F.dist_parent hv
  rw [hp] at hstep; exact congrArg (fun n ↦ F.parent^[n] a₀) (by omega)

theorem eq_root_of_mem_target_of_mem_path {a₀ u : V} (hu : u ∈ U) (hmem : u ∈ F.path a₀) :
    u = F.parent^[F.dist a₀] a₀ := by
  obtain ⟨m, hm, rfl⟩ := hmem
  have hdm := F.dist_iterate_parent a₀ m hm
  have hd0 := (F.dist_eq_zero_iff _).mpr hu
  exact congrArg (fun n ↦ F.parent^[n] a₀) (by omega)

theorem downward_induction [Finite V] (a₀ : V) (P : V → Prop)
    (hstep : ∀ w : V, w ∉ F.path a₀ → (∀ v : V, v ∉ U → F.parent v = w → P v) → P w) :
    ∀ w : V, w ∉ F.path a₀ → P w := by
  have : Fintype V := Fintype.ofFinite V
  let M := Finset.univ.sup F.dist
  have hbound : ∀ v : V, F.dist v ≤ M :=
    fun v ↦ Finset.le_sup (f := F.dist) (Finset.mem_univ v)
  suffices haux : ∀ k : ℕ, ∀ w : V, M - F.dist w = k → w ∉ F.path a₀ → P w from
    fun w hw ↦ haux _ w rfl hw
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro w hk hw; refine hstep w hw fun v hv hpar ↦ ?_
    have hd := F.dist_parent hv; rw [hpar] at hd; have := hbound v
    exact ih _ (by omega) v rfl (F.child_not_mem_path hw hv hpar)

end ReachabilityForest

/-! ### Cycle-Orbit and Cauchy-Bound Helpers -/

private lemma det_ne_zero_of_mulVec_injective {V K : Type*} [Fintype V] [DecidableEq V] [Field K]
    {A : Matrix V V K} (hinj : Function.Injective A.mulVec) : A.det ≠ 0 := fun hdet ↦ by
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hv (hinj (by rw [hAv, Matrix.mulVec_zero]))

section CycleHelpers

variable {V : Type*} (σ : Equiv.Perm V)
include σ

private def permCycleSetoid : Setoid V where
  r := σ.SameCycle
  iseqv := ⟨Equiv.Perm.SameCycle.refl σ, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

private lemma sameCycle_iterate (k : ℕ) (v : V) : σ.SameCycle (σ^[k] v) v :=
  Equiv.Perm.SameCycle.symm ⟨(k : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩

private lemma minimalPeriod_pos_of_finite [Finite V] (v : V) :
    0 < Function.minimalPeriod σ v := by
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite fun k : ℕ ↦ σ^[k] v
  suffices h : ∃ k > 0, Function.IsPeriodicPt σ k v by
    obtain ⟨k, hk, hper⟩ := h
    exact Nat.pos_of_ne_zero fun h0 ↦
      absurd hper.minimalPeriod_dvd (by rw [h0, zero_dvd_iff]; exact hk.ne')
  rcases lt_or_gt_of_ne hab with h | h
  · refine ⟨b - a, Nat.sub_pos_of_lt h, ?_⟩
    change σ^[b - a] v = v
    exact σ.injective.iterate a (by rw [← Function.iterate_add_apply, Nat.add_sub_of_le h.le, heq])
  · refine ⟨a - b, Nat.sub_pos_of_lt h, ?_⟩
    change σ^[a - b] v = v
    exact σ.injective.iterate b (by rw [← Function.iterate_add_apply, Nat.add_sub_of_le h.le, heq])

private lemma iterate_mul_minimalPeriod (q : ℕ) (v : V) :
    σ^[q * Function.minimalPeriod σ v] v = v := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih]
    exact Function.isPeriodicPt_minimalPeriod σ v

private lemma mem_cycle_iff_exists_lt_minimalPeriod [Finite V] (v w : V) :
    σ.SameCycle v w ↔ ∃ j < Function.minimalPeriod σ v, σ^[j] v = w := by
  constructor
  · rintro ⟨k, rfl⟩
    let L := Function.minimalPeriod σ v
    have hLpos : 0 < L := minimalPeriod_pos_of_finite σ v
    let N := k.natAbs
    have hnn : 0 ≤ k + ((N * L : ℕ) : ℤ) := by
      have h1 : (N : ℤ) ≤ (N * L : ℕ) :=
        Nat.cast_le.mpr (Nat.le_mul_of_pos_right N hLpos)
      linarith [neg_le_abs k, show (N : ℤ) = |k| from Int.natCast_natAbs k]
    let m : ℕ := (k + ((N * L : ℕ) : ℤ)).toNat
    have hm_coe : (m : ℤ) = k + ((N * L : ℕ) : ℤ) := Int.toNat_of_nonneg hnn
    have hm_eq : σ^[m] v = (σ ^ k) v := by
      rw [← Equiv.Perm.coe_pow, ← zpow_natCast, hm_coe, _root_.zpow_add, Equiv.Perm.coe_mul,
        Function.comp_apply, zpow_natCast, Equiv.Perm.coe_pow, iterate_mul_minimalPeriod]
    refine ⟨m % L, Nat.mod_lt m hLpos, ?_⟩
    rw [← hm_eq]
    conv_rhs => rw [← Nat.div_add_mod m L, mul_comm L (m / L), add_comm, Function.iterate_add_apply,
      iterate_mul_minimalPeriod]
  · rintro ⟨j, _, rfl⟩
    exact (sameCycle_iterate σ j v).symm

private lemma minimalPeriod_eq_of_sameCycle [Finite V] {v w : V} (h : σ.SameCycle v w) :
    Function.minimalPeriod σ v = Function.minimalPeriod σ w := by
  have hle : ∀ {x y : V}, σ.SameCycle x y →
      Function.minimalPeriod σ y ≤ Function.minimalPeriod σ x := by
    intro x y hxy
    obtain ⟨j, _, rfl⟩ := (mem_cycle_iff_exists_lt_minimalPeriod σ x y).mp hxy
    have hper : Function.IsPeriodicPt σ (Function.minimalPeriod σ x) (σ^[j] x) := by
      change σ^[Function.minimalPeriod σ x] (σ^[j] x) = σ^[j] x
      rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply,
        Function.isPeriodicPt_minimalPeriod]
    exact Nat.le_of_dvd (minimalPeriod_pos_of_finite σ x) hper.minimalPeriod_dvd
  exact le_antisymm (hle h.symm) (hle h)

private lemma iterate_inj_lt_minimalPeriod (v : V) {j₁ j₂ : ℕ}
    (h₁ : j₁ < Function.minimalPeriod σ v) (h₂ : j₂ < Function.minimalPeriod σ v)
    (heq : σ^[j₁] v = σ^[j₂] v) : j₁ = j₂ := by
  have hsub : ∀ {a b : ℕ}, a ≤ b → b < Function.minimalPeriod σ v →
      σ^[a] v = σ^[b] v → a = b := by
    intro a b hab hb he
    have hper : Function.IsPeriodicPt σ (b - a) v := by
      change σ^[b - a] v = v
      exact σ.injective.iterate a
        (by rw [← Function.iterate_add_apply, Nat.add_sub_of_le hab, ← he])
    have h0 : b - a = 0 :=
      Nat.eq_zero_of_dvd_of_lt hper.minimalPeriod_dvd (by omega)
    omega
  rcases le_total j₁ j₂ with h | h
  · exact hsub h h₂ heq
  · exact (hsub h h₁ heq.symm).symm

private lemma sum_cycle_eq_sum_range {M : Type*} [Finite V] [AddCommMonoid M] (v₀ : V)
    (s : Finset V) (hs : ∀ v, v ∈ s ↔ σ.SameCycle v₀ v) (g : V → M) :
    ∑ v ∈ s, g v = ∑ j ∈ Finset.range (Function.minimalPeriod σ v₀), g (σ^[j] v₀) :=
  (Finset.sum_bij (fun j _ ↦ σ^[j] v₀)
    (fun j hj ↦ (hs _).mpr ((mem_cycle_iff_exists_lt_minimalPeriod σ v₀ _).mpr
      ⟨j, Finset.mem_range.mp hj, rfl⟩))
    (fun _ h₁ _ h₂ ↦ iterate_inj_lt_minimalPeriod σ v₀ (Finset.mem_range.mp h₁)
      (Finset.mem_range.mp h₂))
    (fun v hv ↦
      let ⟨j, hj, h⟩ := (mem_cycle_iff_exists_lt_minimalPeriod σ v₀ v).mp ((hs v).mp hv)
      ⟨j, Finset.mem_range.mpr hj, h⟩)
    (fun _ _ ↦ rfl)).symm

private lemma prod_cycle_eq_prod_range {M : Type*} [Finite V] [CommMonoid M] (v₀ : V)
    (s : Finset V) (hs : ∀ v, v ∈ s ↔ σ.SameCycle v₀ v) (g : V → M) :
    ∏ v ∈ s, g v = ∏ j ∈ Finset.range (Function.minimalPeriod σ v₀), g (σ^[j] v₀) :=
  (Finset.prod_bij (fun j _ ↦ σ^[j] v₀)
    (fun j hj ↦ (hs _).mpr ((mem_cycle_iff_exists_lt_minimalPeriod σ v₀ _).mpr
      ⟨j, Finset.mem_range.mp hj, rfl⟩))
    (fun _ h₁ _ h₂ ↦ iterate_inj_lt_minimalPeriod σ v₀ (Finset.mem_range.mp h₁)
      (Finset.mem_range.mp h₂))
    (fun v hv ↦
      let ⟨j, hj, h⟩ := (mem_cycle_iff_exists_lt_minimalPeriod σ v₀ v).mp ((hs v).mp hv)
      ⟨j, Finset.mem_range.mpr hj, h⟩)
    (fun _ _ ↦ rfl)).symm

private lemma cycle_unforced_recurrence (w : V → ℝ) (x : V → ℂ) (lam : ℂ) (v₀ : V) (N : ℕ)
    (heq : ∀ j < N, (w (σ^[j] v₀) : ℂ) * x (σ^[j] v₀) = lam * x (σ^[j + 1] v₀)) :
    ∀ j ≤ N, lam ^ j * x (σ^[j] v₀) =
      ((∏ t ∈ Finset.range j, w (σ^[t] v₀) : ℝ) : ℂ) * x v₀ := by
  intro j; induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj; have hprev := ih (Nat.le_of_succ_le hj); have hstep := heq j hj
    calc lam ^ (j + 1) * x (σ^[j + 1] v₀)
        = lam ^ j * ((w (σ^[j] v₀) : ℂ) * x (σ^[j] v₀)) := by
            rw [pow_succ, mul_assoc, ← hstep]
      _ = (w (σ^[j] v₀) : ℂ) *
            (((∏ t ∈ Finset.range j, w (σ^[t] v₀) : ℝ) : ℂ) * x v₀) := by
            rw [← hprev]; ring
      _ = ((∏ t ∈ Finset.range (j + 1), w (σ^[t] v₀) : ℝ) : ℂ) * x v₀ := by
            rw [Finset.prod_range_succ, Complex.ofReal_mul]; ring

private lemma cycle_forced_recurrence [Finite V] (w : V → ℝ) (x : V → ℂ) (lam c : ℂ) (v₀ : V)
    (R : ℝ)
    (hprod : ∏ t ∈ Finset.range (Function.minimalPeriod σ v₀), w (σ^[t] v₀) =
      R ^ (Function.minimalPeriod σ v₀)) (hlam : lam ≠ 0)
    (hstep : ∀ j < Function.minimalPeriod σ v₀ - 1,
      (w (σ^[j] v₀) : ℂ) * x (σ^[j] v₀) = lam * x (σ^[j + 1] v₀))
    (hlast : (w (σ^[Function.minimalPeriod σ v₀ - 1] v₀) : ℂ) *
        x (σ^[Function.minimalPeriod σ v₀ - 1] v₀) + c = lam * x v₀) :
    ∀ j < Function.minimalPeriod σ v₀,
      (lam ^ (Function.minimalPeriod σ v₀) - (R : ℂ) ^ (Function.minimalPeriod σ v₀)) *
        x (σ^[j] v₀) =
        ((∏ t ∈ Finset.range j, w (σ^[t] v₀) : ℝ) : ℂ) *
          lam ^ (Function.minimalPeriod σ v₀ - 1 - j) * c := by
  let L := Function.minimalPeriod σ v₀
  have hLpos : 0 < L := minimalPeriod_pos_of_finite σ v₀
  have hrec := cycle_unforced_recurrence σ w x lam v₀ (L - 1) hstep
  have hbase : (lam ^ L - (R : ℂ) ^ L) * x v₀ = lam ^ (L - 1) * c := by
    have hL1 : L - 1 + 1 = L := Nat.sub_add_cancel hLpos
    have hprod' : (w (σ^[L - 1] v₀) : ℂ) *
        ((∏ t ∈ Finset.range (L - 1), w (σ^[t] v₀) : ℝ) : ℂ) = (R : ℂ) ^ L := by
      rw [← Complex.ofReal_mul, mul_comm, ← Finset.prod_range_succ, hL1, hprod,
        Complex.ofReal_pow]
    have hmul := congrArg (lam ^ (L - 1) * ·) hlast
    have hpow : lam ^ (L - 1) * lam = lam ^ L := by rw [← pow_succ, hL1]
    have h1 := hrec (L - 1) le_rfl
    linear_combination -hmul + (w (σ^[L - 1] v₀) : ℂ) * h1 + x v₀ * hprod' - x v₀ * hpow
  intro j hj
  have hpowj : lam ^ j * lam ^ (L - 1 - j) = lam ^ (L - 1) := by
    rw [← pow_add]; congr 1; omega
  have h1 := hrec j (by omega)
  refine mul_left_cancel₀ (pow_ne_zero j hlam) ?_
  linear_combination (lam ^ L - (R : ℂ) ^ L) * h1 +
    ((∏ t ∈ Finset.range j, w (σ^[t] v₀) : ℝ) : ℂ) * hbase -
    ((∏ t ∈ Finset.range j, w (σ^[t] v₀) : ℝ) : ℂ) * c * hpowj

end CycleHelpers

private lemma prod_sensed_pattern {L : ℕ} (hL : 2 ≤ L) {eps R : ℝ} (heps : eps ≠ 0) :
    ∏ j ∈ Finset.range L, (if j = 0 then eps else if j = L - 1 then R ^ L / eps else 1) =
      R ^ L := by
  have hsplit : Finset.range L = insert (L - 1) (Finset.range (L - 1)) := by
    rw [← Finset.range_add_one, Nat.sub_add_cancel (by omega)]
  rw [hsplit, Finset.prod_insert (by simp), Finset.prod_eq_single 0]
  · simp [show L - 1 ≠ 0 by omega]; field_simp [heps]
  · intro j hj hj0; have := Finset.mem_range.mp hj; simp [hj0, this.ne]
  · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0

private lemma poly_sum_ne_zero_of_cauchy {L j₀ : ℕ} (c : ℕ → ℝ) (lam : ℂ)
    (hj₀ : j₀ < L) (hc₀ : c j₀ ≠ 0) (hmin : ∀ j < j₀, c j = 0) (hlam1 : 1 < ‖lam‖)
    (hcauchy : (∑ j ∈ Finset.range L, |c j|) / |c j₀| < ‖lam‖) :
    ∑ j ∈ Finset.range L, (c j : ℂ) * lam ^ (L - 1 - j) ≠ 0 := by
  intro hpoly0
  have ha₀_pos : 0 < |c j₀| := abs_pos.mpr hc₀
  have hlam_ne : lam ≠ 0 := norm_pos_iff.mp (by linarith)
  have hsplit : ∑ j ∈ Finset.range L, (c j : ℂ) * lam ^ (L - 1 - j) =
      (c j₀ : ℂ) * lam ^ (L - 1 - j₀) +
        ∑ j ∈ (Finset.range L).filter (j₀ < ·), (c j : ℂ) * lam ^ (L - 1 - j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hj₀)]; congr 1; symm
    refine Finset.sum_subset (fun j hj ↦ by
      rw [Finset.mem_filter] at hj; exact Finset.mem_erase.mpr ⟨hj.2.ne', hj.1⟩) fun j hj hn ↦ by
      rw [Finset.mem_erase, Finset.mem_range] at hj
      have hlt : j < j₀ := by
        by_contra hge
        exact hn (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj.2, by omega⟩)
      simp [hmin j hlt]
  rw [hsplit] at hpoly0
  have hnorm_eq : |c j₀| * ‖lam‖ ^ (L - 1 - j₀) =
      ‖∑ j ∈ (Finset.range L).filter (j₀ < ·), (c j : ℂ) * lam ^ (L - 1 - j)‖ := by
    simpa [norm_mul, norm_pow, Complex.norm_real] using
      congrArg norm (eq_neg_of_add_eq_zero_left hpoly0)
  by_cases hlast : j₀ = L - 1
  · have hemp : (Finset.range L).filter (j₀ < ·) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
      omega
    rw [hemp, Finset.sum_empty, norm_zero] at hnorm_eq
    linarith [mul_pos ha₀_pos (pow_pos (norm_pos_iff.mpr hlam_ne) (L - 1 - j₀))]
  · have htail :
        ‖∑ j ∈ (Finset.range L).filter (j₀ < ·), (c j : ℂ) * lam ^ (L - 1 - j)‖ ≤
          (∑ j ∈ (Finset.range L).filter (j₀ < ·), |c j|) * ‖lam‖ ^ (L - 2 - j₀) := by
      calc _ ≤ ∑ j ∈ (Finset.range L).filter (j₀ < ·),
              ‖(c j : ℂ) * lam ^ (L - 1 - j)‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ (Finset.range L).filter (j₀ < ·), |c j| * ‖lam‖ ^ (L - 2 - j₀) :=
            Finset.sum_le_sum fun j hj ↦ by
              rw [Finset.mem_filter, Finset.mem_range] at hj
              rw [norm_mul, norm_pow, Complex.norm_real]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ hlam1.le (by omega)) (abs_nonneg _)
        _ = _ := (Finset.sum_mul _ _ _).symm
    have hsub : ∑ j ∈ (Finset.range L).filter (j₀ < ·), |c j| ≤
        ∑ j ∈ Finset.range L, |c j| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
    have hlt : ∑ j ∈ Finset.range L, |c j| < |c j₀| * ‖lam‖ := by
      rwa [div_lt_iff₀ ha₀_pos, mul_comm] at hcauchy
    have hpow : ‖lam‖ ^ (L - 1 - j₀) = ‖lam‖ * ‖lam‖ ^ (L - 2 - j₀) := by
      rw [show L - 1 - j₀ = (L - 2 - j₀) + 1 by omega, pow_succ']
    have hstr : (∑ j ∈ (Finset.range L).filter (j₀ < ·), |c j|) * ‖lam‖ ^ (L - 2 - j₀) <
        |c j₀| * ‖lam‖ ^ (L - 1 - j₀) := by
      rw [hpow, ← mul_assoc]
      exact mul_lt_mul_of_pos_right (lt_of_le_of_lt hsub hlt) (pow_pos (by linarith) _)
    linarith

/-! ### General Lin-Type Structural Observability Sufficiency -/

/-- **General Lin-type structural observability**: every structurally full-rank finite digraph in
which every vertex reaches a sensed vertex admits a nonsingular real state matrix `A` supported on
`G` such that `(A, H)` is observable. -/
theorem exists_det_ne_zero_isObservable_of_isStructurallyFullRank_of_reachable
    {S V : Type*} [Fintype V] [DecidableEq V] [Finite S] {G : Digraph V} {H : Matrix S V ℝ}
    (hrank : IsStructurallyFullRank G)
    (hreach : ∀ v : V, ∃ u ∈ sensedVertices H, Relation.ReflTransGen G.Adj v u) :
    ∃ A : Matrix V V ℝ, IsSupportedOnDigraph G A ∧ A.det ≠ 0 ∧ A.IsObservable H := by
  classical
  by_cases hV : IsEmpty V
  · exact ⟨1, isSupportedOnDigraph_iff.mpr fun u ↦ hV.elim u, by simp,
      isObservable_real_iff_pbh.mpr fun _ v hv ↦ absurd (funext fun u ↦ hV.elim u) hv⟩
  have : Nonempty V := not_isEmpty_iff.mp hV; have : Fintype S := Fintype.ofFinite S
  obtain ⟨σ, hσ⟩ := isStructurallyFullRank_iff.mp hrank
  let Q := Quotient (permCycleSetoid σ); let π : V → Q := Quotient.mk (permCycleSetoid σ)
  have : Fintype Q := Fintype.ofSurjective π Quotient.mk_surjective
  have hpi_iter : ∀ (v : V) (k : ℕ), π (σ^[k] v) = π v :=
    fun v k ↦ Quotient.sound (sameCycle_iterate σ k v)
  have hpi_apply : ∀ v : V, π (σ v) = π v := fun v ↦ hpi_iter v 1
  let G_Q : Digraph Q := ⟨fun q₁ q₂ ↦ ∃ u v : V, π u = q₁ ∧ π v = q₂ ∧ G.Adj u v⟩
  let U_Q : Set Q := {q : Q | ∃ v : V, π v = q ∧ v ∈ sensedVertices H}
  have hreachQ : ∀ q : Q, ∃ q' ∈ U_Q, Relation.ReflTransGen G_Q.Adj q q' := fun q ↦ by
    obtain ⟨v, rfl⟩ := Quotient.exists_rep q; obtain ⟨u, hu, hvu⟩ := hreach v
    refine ⟨π u, ⟨u, rfl, hu⟩, ?_⟩
    induction hvu using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | head hab _ ih => exact .head ⟨_, _, rfl, rfl, hab⟩ ih
  obtain ⟨F⟩ := exists_reachabilityForest G_Q U_Q hreachQ
  have hbridge_ex : ∀ q : Q, q ∉ U_Q →
      ∃ p : V × V, π p.1 = q ∧ π p.2 = F.parent q ∧ G.Adj p.1 p.2 :=
    fun q hq ↦ let ⟨u, v, hu, hv, hadj⟩ := F.parent_adj hq; ⟨(u, v), hu, hv, hadj⟩
  let src : Q → V := fun q ↦
    if h : q ∉ U_Q then (hbridge_ex q h).choose.1 else Classical.arbitrary V
  let dst : Q → V := fun q ↦
    if h : q ∉ U_Q then (hbridge_ex q h).choose.2 else Classical.arbitrary V
  have hsrc_pi : ∀ {q : Q}, q ∉ U_Q → π (src q) = q := fun hq ↦ by
    simp only [src, hq, not_false_eq_true, ↓reduceDIte]; exact (hbridge_ex _ hq).choose_spec.1
  have hdst_pi : ∀ {q : Q}, q ∉ U_Q → π (dst q) = F.parent q := fun hq ↦ by
    simp only [dst, hq, not_false_eq_true, ↓reduceDIte]; exact (hbridge_ex _ hq).choose_spec.2.1
  have hsd_adj : ∀ {q : Q}, q ∉ U_Q → G.Adj (src q) (dst q) := fun hq ↦ by
    simp only [src, dst, hq, not_false_eq_true, ↓reduceDIte]
    exact (hbridge_ex _ hq).choose_spec.2.2
  have hsensed_ex : ∀ q : Q, q ∈ U_Q → ∃ p : V × S, π p.1 = q ∧ H p.2 p.1 ≠ 0 :=
    fun _ ⟨v, hv, hs⟩ ↦ let ⟨i, hi⟩ := mem_sensedVertices_iff.mp hs; ⟨(v, i), hv, hi⟩
  let eqQ : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let R_sensed : Q → ℝ := fun q ↦ (eqQ q : ℕ) + 1
  have hRs_ge1 : ∀ q : Q, 1 ≤ R_sensed q := fun q ↦ by
    dsimp only [R_sensed]; linarith [Nat.cast_nonneg (α := ℝ) (eqQ q : ℕ)]
  let MH : ℝ := ∑ i : S, ∑ v : V, |H i v|
  have hMH_nn : 0 ≤ MH :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let epsOf : ∀ q : Q, q ∈ U_Q → ℝ := fun q hq ↦
    |H (hsensed_ex q hq).choose.2 (hsensed_ex q hq).choose.1| / (2 * MH + 1)
  have heps_pos : ∀ (q : Q) (hq : q ∈ U_Q), 0 < epsOf q hq := fun q hq ↦
    div_pos (abs_pos.mpr (hsensed_ex q hq).choose_spec.2) (by linarith)
  let w_sensed : V → ℝ := fun v ↦
    if hq : π v ∈ U_Q then
      let u₀ := (hsensed_ex (π v) hq).choose.1; let L := Function.minimalPeriod σ u₀
      if L = 1 then R_sensed (π v) else if v = u₀ then epsOf (π v) hq
      else if σ v = u₀ then (R_sensed (π v)) ^ L / epsOf (π v) hq else 1
    else 1
  have hws_pos : ∀ v : V, 0 < w_sensed v := fun v ↦ by
    dsimp only [w_sensed]; split_ifs with hq
    · linarith [hRs_ge1 (π v)]
    · exact heps_pos _ hq
    · exact div_pos (pow_pos (by linarith [hRs_ge1 (π v)]) _) (heps_pos _ hq)
    · norm_num
    · norm_num
  let cauchyTerm : V → S → ℝ := fun v₀ i ↦
    if hex : ∃ j < Function.minimalPeriod σ v₀, H i (σ^[j] v₀) ≠ 0 then
      let j₀ := Nat.find hex
      (∑ j ∈ Finset.range (Function.minimalPeriod σ v₀),
        |H i (σ^[j] v₀) * ∏ t ∈ Finset.range j, w_sensed (σ^[t] v₀)|) /
        |H i (σ^[j₀] v₀) * ∏ t ∈ Finset.range j₀, w_sensed (σ^[t] v₀)|
    else 0
  have hcauchy_nn : ∀ v₀ i, 0 ≤ cauchyTerm v₀ i := fun v₀ i ↦ by
    dsimp only [cauchyTerm]; split_ifs
    · exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (abs_nonneg _)
    · exact le_rfl
  let M : ℝ := 1 + (∑ q : Q, R_sensed q) + ∑ v₀ : V, ∑ i : S, cauchyTerm v₀ i
  have hsum_Rs_nn : 0 ≤ ∑ q : Q, R_sensed q :=
    Finset.sum_nonneg fun q _ ↦ by linarith [hRs_ge1 q]
  have hsum_c_nn : 0 ≤ ∑ v₀ : V, ∑ i : S, cauchyTerm v₀ i :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hcauchy_nn _ _
  have hM_ge1 : 1 ≤ M := by dsimp only [M]; linarith
  have hRs_lt_M : ∀ q : Q, R_sensed q < M := fun q ↦ by
    have := Finset.single_le_sum (f := R_sensed)
      (fun q' _ ↦ by linarith [hRs_ge1 q']) (Finset.mem_univ q)
    dsimp only [M]; linarith
  have hcauchy_lt_M : ∀ v₀ i, cauchyTerm v₀ i < M := fun v₀ i ↦ by
    have := Finset.single_le_sum (f := fun j ↦ cauchyTerm v₀ j)
      (fun j _ ↦ hcauchy_nn v₀ j) (Finset.mem_univ i)
    have := Finset.single_le_sum (f := fun v ↦ ∑ j : S, cauchyTerm v j)
      (fun v _ ↦ Finset.sum_nonneg fun j _ ↦ hcauchy_nn v j) (Finset.mem_univ v₀)
    dsimp only [M]; linarith
  let R : Q → ℝ := fun q ↦ if q ∈ U_Q then R_sensed q else M + (eqQ q : ℕ) + 1
  have hR_pos : ∀ q : Q, 0 < R q := fun q ↦ by
    dsimp only [R]; split_ifs
    · linarith [hRs_ge1 q]
    · linarith [hM_ge1, Nat.cast_nonneg (α := ℝ) (eqQ q : ℕ)]
  have hR_gt_M : ∀ {q : Q}, q ∉ U_Q → M < R q := fun {q} hq ↦ by
    dsimp only [R]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq]
    linarith [Nat.cast_nonneg (α := ℝ) (eqQ q : ℕ)]
  have hR_inj : Function.Injective R := fun q₁ q₂ heq ↦ by
    by_cases h₁ : q₁ ∈ U_Q <;> by_cases h₂ : q₂ ∈ U_Q
    · simp only [R, h₁, h₂, ↓reduceIte, R_sensed] at heq
      exact eqQ.injective (Fin.ext (by exact_mod_cast add_right_cancel heq))
    · have : R q₁ < R q₂ := by
        simp only [R, h₁, ↓reduceIte]; exact (hRs_lt_M q₁).trans (hR_gt_M h₂)
      linarith
    · have : R q₂ < R q₁ := by
        simp only [R, h₂, ↓reduceIte]; exact (hRs_lt_M q₂).trans (hR_gt_M h₁)
      linarith
    · simp only [R, h₁, h₂, ↓reduceIte] at heq
      have hcast : ((eqQ q₁ : ℕ) : ℝ) = ((eqQ q₂ : ℕ) : ℝ) := by linarith
      exact eqQ.injective (Fin.ext (by exact_mod_cast hcast))
  let w : V → ℝ := fun v ↦ if π v ∈ U_Q then w_sensed v else R (π v)
  have hw_pos : ∀ v : V, 0 < w v := fun v ↦ by
    dsimp only [w]; split_ifs
    · exact hws_pos v
    · exact hR_pos _
  have hw_sensed_iter : ∀ (q : Q) (hq : q ∈ U_Q),
      let u₀ := (hsensed_ex q hq).choose.1; let L := Function.minimalPeriod σ u₀
      L ≠ 1 → ∀ j < L, w (σ^[j] u₀) =
        if j = 0 then epsOf q hq
        else if j = L - 1 then (R_sensed q) ^ L / epsOf q hq else 1 := by
    intro q hq u₀ L hL1 j hj
    have hu₀_pi : π u₀ = q := (hsensed_ex q hq).choose_spec.1
    have hpi : π (σ^[j] u₀) = q := (hpi_iter u₀ j).trans hu₀_pi
    have hLpos : 0 < L := minimalPeriod_pos_of_finite σ u₀
    have h1 : w (σ^[j] u₀) = if σ^[j] u₀ = u₀ then epsOf q hq
        else if σ (σ^[j] u₀) = u₀ then (R_sensed q) ^ L / epsOf q hq else 1 := by
      simp only [w, w_sensed, hpi, hq, ↓reduceDIte, ↓reduceIte]
      change (if L = 1 then R_sensed q else _) = _
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hL1]
    rw [h1]; by_cases hj0 : j = 0
    · subst hj0; simp
    · have hne0 : σ^[j] u₀ ≠ u₀ := fun h ↦ hj0 (iterate_inj_lt_minimalPeriod σ u₀ hj hLpos h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hj0)]
      by_cases hjl : j = L - 1
      · subst hjl
        have hsig : σ (σ^[L - 1] u₀) = u₀ := by
          rw [← Function.iterate_succ_apply' σ (L - 1) u₀, show (L - 1).succ = L by omega]
          exact Function.isPeriodicPt_minimalPeriod σ u₀
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsig h),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      · have hnesig : σ (σ^[j] u₀) ≠ u₀ := by
          rw [← Function.iterate_succ_apply' σ j u₀]
          intro h; have := iterate_inj_lt_minimalPeriod σ u₀ (by omega) hLpos h; omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnesig),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hjl)]
  have hcycle_prod : ∀ v₀ : V,
      ∏ j ∈ Finset.range (Function.minimalPeriod σ v₀), w (σ^[j] v₀) =
        R (π v₀) ^ (Function.minimalPeriod σ v₀) := fun v₀ ↦ by
    by_cases hq : π v₀ ∈ U_Q
    · let u₀ := (hsensed_ex (π v₀) hq).choose.1
      have hu₀_pi : π u₀ = π v₀ := (hsensed_ex (π v₀) hq).choose_spec.1
      have hsc : σ.SameCycle v₀ u₀ := (Quotient.exact hu₀_pi).symm
      let s : Finset V := Finset.univ.filter fun v ↦ σ.SameCycle v₀ v
      rw [← prod_cycle_eq_prod_range σ v₀ s (fun _ ↦ by simp [s]) w,
        prod_cycle_eq_prod_range σ u₀ s (fun v ↦ by
          simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ hsc.symm.trans h, fun h ↦ hsc.trans h⟩) w,
        minimalPeriod_eq_of_sameCycle σ hsc,
        show R (π v₀) = R_sensed (π v₀) by simp only [R, hq, ↓reduceIte]]
      by_cases hL1 : Function.minimalPeriod σ u₀ = 1
      · rw [hL1, Finset.prod_range_one, pow_one, Function.iterate_zero_apply]
        simp only [w, w_sensed, hu₀_pi, hq, ↓reduceDIte, ↓reduceIte]
        change (if Function.minimalPeriod σ u₀ = 1 then R_sensed (π v₀) else _) = _
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hL1 h]
      · have hLge2 : 2 ≤ Function.minimalPeriod σ u₀ := by
          have := minimalPeriod_pos_of_finite σ u₀; omega
        rw [Finset.prod_congr rfl fun j hj ↦
          hw_sensed_iter (π v₀) hq hL1 j (Finset.mem_range.mp hj)]
        exact prod_sensed_pattern hLge2 (heps_pos _ hq).ne'
    · have hterm : ∀ j : ℕ, w (σ^[j] v₀) = R (π v₀) := fun j ↦ by
        simp only [w, hpi_iter v₀ j, hq, ↓reduceIte]
      simp [hterm]
  let A : Matrix V V ℝ := Matrix.of fun u v ↦ (if u = σ v then w v else 0) +
    (if π v ∉ U_Q ∧ v = src (π v) ∧ u = dst (π v) then 1 else 0)
  have hsupp : IsSupportedOnDigraph G A := isSupportedOnDigraph_iff.mpr fun u v huv ↦ by
    change (if u = σ v then w v else 0) +
      (if π v ∉ U_Q ∧ v = src (π v) ∧ u = dst (π v) then 1 else 0) ≠ 0 at huv
    by_cases h1 : u = σ v
    · subst h1; exact hσ v
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, zero_add] at huv
      split_ifs at huv with h2
      · rw [h2.2.1, h2.2.2]; exact hsd_adj h2.1
      · exact absurd rfl huv
  have hAmul : ∀ (x : V → ℂ) (v : V), (A.map (algebraMap ℝ ℂ) *ᵥ x) (σ v) = (w v : ℂ) * x v +
      ∑ v' : V, (if π v' ∉ U_Q ∧ v' = src (π v') ∧ σ v = dst (π v') then x v' else 0) := by
    intro x v
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, A, Matrix.of_apply,
      Complex.coe_algebraMap, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single v]
      · simp
      · intro v' _ hv'
        have hne : σ v ≠ σ v' := fun h ↦ hv' (σ.injective h).symm
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, Complex.ofReal_zero, zero_mul]
      · intro hv; exact absurd (Finset.mem_univ v) hv
    · refine Finset.sum_congr rfl fun v' _ ↦ ?_; split_ifs <;> simp
  have hpbh : ∀ (lam : ℂ) (x : V → ℂ), x ≠ 0 → (A.map (algebraMap ℝ ℂ)) *ᵥ x = lam • x →
      lam ≠ 0 ∧ (H.map (algebraMap ℝ ℂ)) *ᵥ x ≠ 0 := by
    intro lam x hx heig
    let nzQ : Finset Q := Finset.univ.filter fun q ↦ ∃ v : V, π v = q ∧ x v ≠ 0
    have hnzQ : nzQ.Nonempty := by
      obtain ⟨v, hv⟩ : ∃ v, x v ≠ 0 := by
        by_contra hall; push Not at hall; exact hx (funext hall)
      exact ⟨π v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, rfl, hv⟩⟩
    obtain ⟨q₀, hq₀, hmax⟩ := Finset.exists_max_image nzQ F.dist hnzQ
    obtain ⟨v₀, hv₀_pi, hxv₀⟩ := (Finset.mem_filter.mp hq₀).2
    have hrec_of_zero_in : ∀ (q : Q),
        (∀ v' : V, π v' ∉ U_Q → F.parent (π v') = q → x v' = 0) →
        ∀ v : V, π v = q → (w v : ℂ) * x v = lam * x (σ v) := fun q hch v hv ↦ by
      have h1 := congr_fun heig (σ v); rw [hAmul, Pi.smul_apply, smul_eq_mul] at h1
      have hsum0 : ∑ v' : V,
          (if π v' ∉ U_Q ∧ v' = src (π v') ∧ σ v = dst (π v') then x v' else 0) = 0 :=
        Finset.sum_eq_zero fun v' _ ↦ by
          split_ifs with hc
          · exact hch v' hc.1 (by rw [← hdst_pi hc.1, ← hc.2.2, hpi_apply v, hv])
          · rfl
      rw [hsum0, add_zero] at h1; exact h1
    have hunforced_zero : ∀ (q : Q) (u : V), π u = q → ‖lam‖ ≠ R q →
        (∀ v : V, π v = q → (w v : ℂ) * x v = lam * x (σ v)) → ∀ v : V, π v = q → x v = 0 := by
      intro q u hu hnorm hrec v hv
      by_cases hlam0 : lam = 0
      · have h1 := hrec v hv; rw [hlam0, zero_mul] at h1
        exact (mul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr (hw_pos v).ne')
      · let L := Function.minimalPeriod σ u
        have hLpos : 0 < L := minimalPeriod_pos_of_finite σ u
        have hiter := cycle_unforced_recurrence σ w x lam u L fun j _ ↦ by
          rw [Function.iterate_succ_apply']; exact hrec (σ^[j] u) ((hpi_iter u j).trans hu)
        have hL := hiter L le_rfl
        rw [Function.isPeriodicPt_minimalPeriod σ u, hcycle_prod u, hu, Complex.ofReal_pow] at hL
        have hpow_ne : lam ^ L ≠ (R q : ℂ) ^ L := fun hpeq ↦ by
          have hn := congrArg norm hpeq
          rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hR_pos q).le] at hn
          exact hnorm ((pow_left_inj₀ (norm_nonneg lam) (hR_pos q).le hLpos.ne').mp hn)
        have hxu0 : x u = 0 := (mul_eq_zero.mp (by linear_combination hL :
          (lam ^ L - (R q : ℂ) ^ L) * x u = 0)).resolve_left (sub_ne_zero.mpr hpow_ne)
        obtain ⟨j, hj, rfl⟩ :=
          (mem_cycle_iff_exists_lt_minimalPeriod σ u v).mp (Quotient.exact (hu.trans hv.symm))
        have hj_eq := hiter j hj.le; rw [hxu0, mul_zero] at hj_eq
        exact (mul_eq_zero.mp hj_eq).resolve_left (pow_ne_zero j hlam0)
    have hq₀_unforced : ∀ v : V, π v = q₀ → (w v : ℂ) * x v = lam * x (σ v) :=
      hrec_of_zero_in q₀ fun v' hnot hpar ↦ by
        have hs := F.dist_parent hnot; rw [hpar] at hs
        by_contra hvne
        have := hmax (π v') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v', rfl, hvne⟩); omega
    have hnorm_lam : ‖lam‖ = R q₀ := by
      by_contra hne; exact hxv₀ (hunforced_zero q₀ v₀ hv₀_pi hne hq₀_unforced v₀ hv₀_pi)
    have hlam_ne : lam ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hnorm_lam; linarith [hR_pos q₀]
    refine ⟨hlam_ne, ?_⟩
    have hoff : ∀ v : V, π v ∉ F.path q₀ → x v = 0 := by
      have hoffQ := F.downward_induction q₀ (fun q ↦ ∀ v : V, π v = q → x v = 0)
        fun q hq hch v hv ↦
          hunforced_zero q v hv (by
            rw [hnorm_lam]; exact fun heq ↦ by
              have hq0 : q = q₀ := hR_inj heq.symm
              subst hq0; exact hq (F.self_mem_path q))
            (hrec_of_zero_in q fun v' hnot hpar ↦ hch (π v') hnot hpar v' rfl) v hv
      exact fun v hv ↦ hoffQ (π v) hv v rfl
    have hsum_on_cycle : ∀ (u_b : V) (i₀ : S),
        (∀ v : V, ¬ σ.SameCycle u_b v → (H i₀ v : ℂ) * x v = 0) →
        ∑ v : V, (H i₀ v : ℂ) * x v = ∑ j ∈ Finset.range (Function.minimalPeriod σ u_b),
          (H i₀ (σ^[j] u_b) : ℂ) * x (σ^[j] u_b) := fun u_b i₀ hout ↦ by
      let s : Finset V := Finset.univ.filter fun v ↦ σ.SameCycle u_b v
      rw [show ∑ v : V, (H i₀ v : ℂ) * x v = ∑ v ∈ s, (H i₀ v : ℂ) * x v from
        (Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv ↦
          hout v fun hsc ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hsc⟩)).symm]
      exact sum_cycle_eq_sum_range σ u_b s (fun _ ↦ by simp [s]) _
    by_cases hcd0 : F.dist q₀ = 0
    · have hq₀U : q₀ ∈ U_Q := (F.dist_eq_zero_iff q₀).mp hcd0
      let u₀ := (hsensed_ex q₀ hq₀U).choose.1; let i₀ := (hsensed_ex q₀ hq₀U).choose.2
      have hu₀_pi : π u₀ = q₀ := (hsensed_ex q₀ hq₀U).choose_spec.1
      have hi₀ : H i₀ u₀ ≠ 0 := (hsensed_ex q₀ hq₀U).choose_spec.2
      let L := Function.minimalPeriod σ u₀
      have hLpos : 0 < L := minimalPeriod_pos_of_finite σ u₀
      have hiter := cycle_unforced_recurrence σ w x lam u₀ L fun j _ ↦ by
        rw [Function.iterate_succ_apply']; exact hq₀_unforced _ ((hpi_iter u₀ j).trans hu₀_pi)
      have hxu₀ : x u₀ ≠ 0 := fun h0 ↦ by
        obtain ⟨j, hj, rfl⟩ := (mem_cycle_iff_exists_lt_minimalPeriod σ u₀ v₀).mp
          (Quotient.exact (hu₀_pi.trans hv₀_pi.symm))
        have hj_eq := hiter j hj.le; rw [h0, mul_zero] at hj_eq
        exact hxv₀ ((mul_eq_zero.mp hj_eq).resolve_left (pow_ne_zero j hlam_ne))
      intro hHx; have h0 := congr_fun hHx i₀
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
        Pi.zero_apply] at h0
      rw [hsum_on_cycle u₀ i₀ fun v hnot ↦ by
        rw [hoff v fun hmem ↦ by
          obtain ⟨j, hj, heq⟩ := (F.mem_path_iff q₀ (π v)).mp hmem
          have hj0 : j = 0 := by omega
          subst hj0; exact hnot (Quotient.exact (hu₀_pi.trans heq)), mul_zero]] at h0
      change ∑ j ∈ Finset.range L, (H i₀ (σ^[j] u₀) : ℂ) * x (σ^[j] u₀) = 0 at h0
      by_cases hL1 : L = 1
      · rw [hL1, Finset.sum_range_one, Function.iterate_zero_apply] at h0
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hi₀) hxu₀ h0
      · let eps := epsOf q₀ hq₀U
        have hnorm_lam' : 1 ≤ ‖lam‖ := by
          rw [hnorm_lam]; simp only [R, hq₀U, ↓reduceIte]; exact hRs_ge1 q₀
        have hp_eps : ∀ j ∈ (Finset.range L).erase 0,
            ∏ t ∈ Finset.range j, w (σ^[t] u₀) = eps := by
          intro j hj; rw [Finset.mem_erase, Finset.mem_range] at hj
          obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.1; rw [Finset.prod_range_succ']
          have hw0 : w (σ^[0] u₀) = eps := by
            have h := hw_sensed_iter q₀ hq₀U hL1 0 hLpos; simp only [↓reduceIte] at h; exact h
          have hw1 : ∏ k ∈ Finset.range j', w (σ^[k + 1] u₀) = 1 :=
            Finset.prod_eq_one fun k hk ↦ by
              have hlt : k < j' := Finset.mem_range.mp hk
              have h := hw_sensed_iter q₀ hq₀U hL1 (k + 1) (show k + 1 < L by omega)
              change w (σ^[k + 1] u₀) =
                if k + 1 = 0 then eps else if k + 1 = L - 1 then _ else 1 at h
              rw [ite_eq_right_iff.mpr fun e ↦ absurd e (Nat.succ_ne_zero k),
                ite_eq_right_iff.mpr fun e ↦ absurd e (by omega)] at h
              exact h
          rw [hw0, hw1, one_mul]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hLpos),
          Function.iterate_zero_apply] at h0
        have hnorm_eq : |H i₀ u₀| * ‖x u₀‖ =
            ‖∑ j ∈ (Finset.range L).erase 0, (H i₀ (σ^[j] u₀) : ℂ) * x (σ^[j] u₀)‖ := by
          simpa [norm_mul, Complex.norm_real] using
            congrArg norm (eq_neg_of_add_eq_zero_left h0)
        let s : Finset V := Finset.univ.filter fun v ↦ σ.SameCycle u₀ v
        have hsum_le_MH : ∑ j ∈ (Finset.range L).erase 0, |H i₀ (σ^[j] u₀)| ≤ MH :=
          calc _ ≤ ∑ j ∈ Finset.range L, |H i₀ (σ^[j] u₀)| :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                  fun _ _ _ ↦ abs_nonneg _
            _ = ∑ v ∈ s, |H i₀ v| :=
                (sum_cycle_eq_sum_range σ u₀ s (fun _ ↦ by simp [s]) fun v ↦ |H i₀ v|).symm
            _ ≤ ∑ v : V, |H i₀ v| :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
                  fun _ _ _ ↦ abs_nonneg _
            _ ≤ MH := Finset.single_le_sum (f := fun i ↦ ∑ v : V, |H i v|)
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i₀)
        have htail_le :
            ‖∑ j ∈ (Finset.range L).erase 0, (H i₀ (σ^[j] u₀) : ℂ) * x (σ^[j] u₀)‖ ≤
              eps * MH * ‖x u₀‖ :=
          calc _ ≤ ∑ j ∈ (Finset.range L).erase 0,
                ‖(H i₀ (σ^[j] u₀) : ℂ) * x (σ^[j] u₀)‖ := norm_sum_le _ _
            _ ≤ ∑ j ∈ (Finset.range L).erase 0, |H i₀ (σ^[j] u₀)| * (eps * ‖x u₀‖) :=
                Finset.sum_le_sum fun j hj ↦ by
                  rw [norm_mul, Complex.norm_real]
                  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                  have h1 := congrArg norm
                    (hiter j (Finset.mem_range.mp (Finset.mem_of_mem_erase hj)).le)
                  rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, hp_eps j hj,
                    Real.norm_of_nonneg (heps_pos q₀ hq₀U).le] at h1
                  have : 1 ≤ ‖lam‖ ^ j := one_le_pow₀ hnorm_lam'
                  nlinarith [norm_nonneg (x (σ^[j] u₀))]
            _ = (∑ j ∈ (Finset.range L).erase 0, |H i₀ (σ^[j] u₀)|) * (eps * ‖x u₀‖) :=
                (Finset.sum_mul _ _ _).symm
            _ ≤ MH * (eps * ‖x u₀‖) := mul_le_mul_of_nonneg_right hsum_le_MH
                (mul_nonneg (heps_pos q₀ hq₀U).le (norm_nonneg _))
            _ = eps * MH * ‖x u₀‖ := by ring
        have hstrict : eps * MH < |H i₀ u₀| := by
          have hdiv : eps * MH = |H i₀ u₀| * MH / (2 * MH + 1) := by
            simp only [eps, epsOf, u₀, i₀]; ring
          rw [hdiv, div_lt_iff₀ (by linarith)]; nlinarith [abs_pos.mpr hi₀]
        nlinarith [norm_pos_iff.mpr hxu₀]
    · have hcd_pos : 0 < F.dist q₀ := Nat.pos_of_ne_zero hcd0
      have hq₀_notU : q₀ ∉ U_Q := fun h ↦ hcd0 ((F.dist_eq_zero_iff q₀).mpr h)
      have hlam_gt_M : M < ‖lam‖ := by rw [hnorm_lam]; exact hR_gt_M hq₀_notU
      have hstep_forced : ∀ (j : ℕ) (hj : j < F.dist q₀),
          let qprev := F.parent^[j] q₀; let qcur := F.parent^[j + 1] q₀; let u_in := dst qprev
          ∀ k < Function.minimalPeriod σ u_in,
            (lam ^ Function.minimalPeriod σ u_in -
              (R qcur : ℂ) ^ Function.minimalPeriod σ u_in) * x (σ^[k] u_in) =
              ((∏ t ∈ Finset.range k, w (σ^[t] u_in) : ℝ) : ℂ) *
                lam ^ (Function.minimalPeriod σ u_in - 1 - k) * x (src qprev) := by
        intro j hj qprev qcur u_in
        have hqprev_notU : qprev ∉ U_Q := F.iterate_parent_not_mem hj
        have hu_pi : π u_in = qcur := by
          rw [hdst_pi hqprev_notU, ← Function.iterate_succ_apply' F.parent j q₀]
        have hbridge : ∀ u : V, π u = qcur →
            ∑ v' : V, (if π v' ∉ U_Q ∧ v' = src (π v') ∧ u = dst (π v') then x v' else 0) =
              if u = u_in then x (src qprev) else 0 := fun u hu ↦ by
          rw [Finset.sum_eq_single (src qprev)]
          · simp [hsrc_pi hqprev_notU, hqprev_notU, u_in]
          · intro v' _ hvne; split_ifs with hc
            · have hpar : F.parent (π v') = qcur := by rw [← hdst_pi hc.1, ← hc.2.2, hu]
              exact hoff v' fun hm ↦ hvne (hc.2.1.trans (congrArg src
                (F.unique_child_on_path hj hc.1 hpar hm)))
            · rfl
          · intro hm; exact absurd (Finset.mem_univ _) hm
        let L := Function.minimalPeriod σ u_in
        have hLpos : 0 < L := minimalPeriod_pos_of_finite σ u_in
        refine cycle_forced_recurrence σ w x lam (x (src qprev)) u_in (R qcur)
          (by rw [hcycle_prod u_in, hu_pi]) hlam_ne (fun k hk ↦ ?_) ?_
        · have h1 := congr_fun heig (σ (σ^[k] u_in))
          rw [hAmul, Pi.smul_apply, smul_eq_mul, ← Function.iterate_succ_apply' σ k u_in,
            hbridge _ ((hpi_iter u_in (k + 1)).trans hu_pi)] at h1
          have hne : σ^[k + 1] u_in ≠ u_in := fun h ↦ by
            have := iterate_inj_lt_minimalPeriod σ u_in (by omega) hLpos h; omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, add_zero] at h1; exact h1
        · have h1 := congr_fun heig (σ (σ^[L - 1] u_in))
          rw [hAmul, Pi.smul_apply, smul_eq_mul,
            ← Function.iterate_succ_apply' σ (L - 1) u_in] at h1
          have hper : σ^[(L - 1).succ] u_in = u_in := by
            rw [show (L - 1).succ = L by omega]; exact Function.isPeriodicPt_minimalPeriod σ u_in
          rw [hper, hbridge u_in hu_pi, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h1; exact h1
      have hon_src : ∀ j < F.dist q₀, x (src (F.parent^[j] q₀)) ≠ 0 := by
        intro j; induction j with
        | zero =>
          intro _
          have hiter := cycle_unforced_recurrence σ w x lam v₀ (Function.minimalPeriod σ v₀)
            fun k _ ↦ by
              rw [Function.iterate_succ_apply']
              exact hq₀_unforced _ ((hpi_iter v₀ k).trans hv₀_pi)
          obtain ⟨k, hk, hkeq⟩ := (mem_cycle_iff_exists_lt_minimalPeriod σ v₀ (src q₀)).mp
            (Quotient.exact (hv₀_pi.trans (hsrc_pi hq₀_notU).symm))
          have hke := hiter k hk.le; rw [hkeq] at hke
          intro hz; simp only [Function.iterate_zero_apply] at hz; rw [hz, mul_zero] at hke
          exact mul_ne_zero
            (Complex.ofReal_ne_zero.mpr (Finset.prod_pos fun _ _ ↦ hw_pos _).ne')
            hxv₀ hke.symm
        | succ j ih =>
          intro hj; have hcne := ih (Nat.lt_of_succ_lt hj)
          let qprev := F.parent^[j] q₀; let qcur := F.parent^[j + 1] q₀
          have hu_pi : π (dst qprev) = qcur := by
            rw [hdst_pi (F.iterate_parent_not_mem (Nat.lt_of_succ_lt hj)),
              ← Function.iterate_succ_apply' F.parent j q₀]
          obtain ⟨k, hk, hkeq⟩ :=
            (mem_cycle_iff_exists_lt_minimalPeriod σ (dst qprev) (src qcur)).mp
              (Quotient.exact (hu_pi.trans
                (hsrc_pi (F.iterate_parent_not_mem hj)).symm))
          have hfk := hstep_forced j (Nat.lt_of_succ_lt hj) k hk; rw [hkeq] at hfk
          intro hz; rw [hz, mul_zero] at hfk
          exact mul_ne_zero (mul_ne_zero
            (Complex.ofReal_ne_zero.mpr (Finset.prod_pos fun _ _ ↦ hw_pos _).ne')
            (pow_ne_zero _ hlam_ne)) hcne hfk.symm
      let m := F.dist q₀; let qprev := F.parent^[m - 1] q₀
      let qm := F.parent^[m] q₀; let u_in := dst qprev
      have hqmU : qm ∈ U_Q := F.iterate_parent_mem q₀
      have hcne : x (src qprev) ≠ 0 := hon_src (m - 1) (by omega)
      have hu_pi : π u_in = qm := by
        rw [hdst_pi (F.iterate_parent_not_mem (by omega)),
          ← Function.iterate_succ_apply' F.parent (m - 1) q₀, show (m - 1).succ = m by omega]
      have hforced := hstep_forced (m - 1) (by omega); rw [Nat.sub_add_cancel hcd_pos] at hforced
      let L := Function.minimalPeriod σ u_in
      obtain ⟨v_s, hv_s_pi, hvs_sensed⟩ := hqmU
      obtain ⟨i₀, hi₀_vs⟩ := mem_sensedVertices_iff.mp hvs_sensed
      have hex_j : ∃ j < L, H i₀ (σ^[j] u_in) ≠ 0 :=
        let ⟨j, hj, heq⟩ := (mem_cycle_iff_exists_lt_minimalPeriod σ u_in v_s).mp
          (Quotient.exact (hu_pi.trans hv_s_pi.symm)); ⟨j, hj, heq ▸ hi₀_vs⟩
      let j₀ := Nat.find hex_j
      have hj₀_spec : j₀ < L ∧ H i₀ (σ^[j₀] u_in) ≠ 0 := Nat.find_spec hex_j
      have hj₀_min : ∀ j < j₀, H i₀ (σ^[j] u_in) = 0 := fun j hj ↦ by
        by_contra hne; exact Nat.find_min hex_j hj ⟨lt_trans hj hj₀_spec.1, hne⟩
      intro hHx; have h0 := congr_fun hHx i₀
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
        Pi.zero_apply] at h0
      rw [hsum_on_cycle u_in i₀ fun v hnot ↦ by
        by_cases hvU : π v ∈ U_Q
        · rw [hoff v fun hm ↦ hnot (Quotient.exact (hu_pi.trans
            (F.eq_root_of_mem_target_of_mem_path hvU hm).symm)), mul_zero]
        · have hH0 : H i₀ v = 0 := by
            by_contra hne; exact hvU ⟨v, rfl, mem_sensedVertices_iff.mpr ⟨i₀, hne⟩⟩
          rw [hH0, Complex.ofReal_zero, zero_mul]] at h0
      let coeff : ℕ → ℝ := fun j ↦
        H i₀ (σ^[j] u_in) * ∏ t ∈ Finset.range j, w_sensed (σ^[t] u_in)
      have hpoly0 : ∑ j ∈ Finset.range L, (coeff j : ℂ) * lam ^ (L - 1 - j) = 0 := by
        have hmul0 : (lam ^ L - (R qm : ℂ) ^ L) *
            ∑ j ∈ Finset.range L, (H i₀ (σ^[j] u_in) : ℂ) * x (σ^[j] u_in) = 0 := by
          rw [h0, mul_zero]
        rw [Finset.mul_sum] at hmul0
        have hrew : ∑ j ∈ Finset.range L,
            (lam ^ L - (R qm : ℂ) ^ L) * ((H i₀ (σ^[j] u_in) : ℂ) * x (σ^[j] u_in)) =
            x (src qprev) * ∑ j ∈ Finset.range L, (coeff j : ℂ) * lam ^ (L - 1 - j) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hfj := hforced j (Finset.mem_range.mp hj)
          have hw_eq : ∏ t ∈ Finset.range j, w (σ^[t] u_in) =
              ∏ t ∈ Finset.range j, w_sensed (σ^[t] u_in) := Finset.prod_congr rfl fun t _ ↦ by
            have hm : π (σ^[t] u_in) ∈ U_Q := by
              rw [(hpi_iter u_in t).trans hu_pi]
              exact ⟨v_s, hv_s_pi, mem_sensedVertices_iff.mpr ⟨i₀, hi₀_vs⟩⟩
            simp only [w, hm, ↓reduceIte]
          rw [hw_eq] at hfj
          calc _ = (H i₀ (σ^[j] u_in) : ℂ) *
                ((lam ^ L - (R qm : ℂ) ^ L) * x (σ^[j] u_in)) := by ring
            _ = (H i₀ (σ^[j] u_in) : ℂ) *
                  (((∏ t ∈ Finset.range j, w_sensed (σ^[t] u_in) : ℝ) : ℂ) *
                    lam ^ (L - 1 - j) * x (src qprev)) := by rw [hfj]
            _ = x (src qprev) * ((coeff j : ℂ) * lam ^ (L - 1 - j)) := by
                simp only [coeff, Complex.ofReal_mul]; ring
        rw [hrew] at hmul0; exact (mul_eq_zero.mp hmul0).resolve_left hcne
      have hcauchy_eq : cauchyTerm u_in i₀ = (∑ j ∈ Finset.range L, |coeff j|) / |coeff j₀| := by
        dsimp only [cauchyTerm]; split_ifs with h
        · rfl
        · exact absurd hex_j h
      exact poly_sum_ne_zero_of_cauchy coeff lam hj₀_spec.1
        (mul_ne_zero hj₀_spec.2 (Finset.prod_pos fun _ _ ↦ hws_pos _).ne')
        (fun j hj ↦ by simp [coeff, hj₀_min j hj]) (by linarith)
        (by rw [← hcauchy_eq]; exact (hcauchy_lt_M u_in i₀).trans hlam_gt_M) hpoly0
  refine ⟨A, hsupp, det_ne_zero_of_mulVec_injective fun x y hxy ↦ by
    by_contra hne
    have hsub : A *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    let z : V → ℂ := fun v ↦ ((x - y) v : ℂ)
    have hz : z ≠ 0 := fun h0 ↦
      hne (sub_eq_zero.mp (funext fun v ↦ Complex.ofReal_injective (congr_fun h0 v)))
    have hAz : (A.map (algebraMap ℝ ℂ)) *ᵥ z = (0 : ℂ) • z := by
      ext u
      simpa [Matrix.mulVec, dotProduct, z] using congrArg (algebraMap ℝ ℂ) (congr_fun hsub u)
    exact (hpbh 0 z hz hAz).1 rfl,
    isObservable_real_iff_pbh.mpr fun lam x hx heig ↦ (hpbh lam x hx heig).2⟩

/-- Any structurally full-rank finite digraph in which every vertex reaches a sensed vertex is
structurally observable. -/
theorem isStructurallyObservable_of_isStructurallyFullRank_of_reachable
    {S V : Type*} [Fintype V] [DecidableEq V] [Finite S] {G : Digraph V} {H : Matrix S V ℝ}
    (hrank : IsStructurallyFullRank G)
    (hreach : ∀ v : V, ∃ u ∈ sensedVertices H, Relation.ReflTransGen G.Adj v u) :
    IsStructurallyObservable G H :=
  let ⟨A, hsupp, _, hobs⟩ :=
    exists_det_ne_zero_isObservable_of_isStructurallyFullRank_of_reachable hrank hreach
  isStructurallyObservable_iff.mpr ⟨A, hsupp, hobs⟩

/-- Any structurally full-rank finite digraph in which every sink strongly connected component
contains a sensed vertex is structurally observable. -/
theorem isStructurallyObservable_of_scc_sensed
    {S V : Type*} [Fintype V] [DecidableEq V] [Finite S] {G : Digraph V} {H : Matrix S V ℝ}
    (hrank : IsStructurallyFullRank G)
    (hsink : ∀ C : G.SCC, C.IsSink → (C.carrier ∩ sensedVertices H).Nonempty) :
    IsStructurallyObservable G H := by
  refine isStructurallyObservable_of_isStructurallyFullRank_of_reachable hrank fun v ↦ ?_
  obtain ⟨C, hCsink, hle⟩ := G.exists_isSink_le (G.toSCC v)
  obtain ⟨u, huC, huS⟩ := hsink C hCsink
  exact ⟨u, huS, by rw [← Digraph.toSCC_le_iff, Digraph.SCC.mem_carrier.mp huC]; exact hle⟩

/-! ### Sink-SCC Necessity -/

/-- If a sink strongly connected component `C` of `G` contains no sensed vertex of `H`, then no
matrix `A` supported on `G` can make `(A, H)` observable. -/
theorem not_isObservable_of_sink_scc_unsensed
    {S V R : Type*} [Fintype V] [DecidableEq V] [CommRing R] [Nontrivial R]
    {G : Digraph V} {H : Matrix S V R} {A : Matrix V V R} (hsupp : IsSupportedOnDigraph G A)
    {C : G.SCC} (hC : C.IsSink) (hunsensed : Disjoint C.carrier (sensedVertices H)) :
    ¬ A.IsObservable H := fun hobs ↦ by
  rw [Matrix.isObservable_iff_forall_eq_zero] at hobs
  obtain ⟨v₀, hv₀⟩ := C.carrier_nonempty; let x : V → R := Pi.single v₀ 1
  have hinv : ∀ k : ℕ, ∀ v : V, v ∉ C.carrier → ((A ^ k) *ᵥ x) v = 0 := by
    intro k; induction k with
    | zero =>
      intro v hv; simp only [pow_zero, Matrix.one_mulVec, x]
      exact Pi.single_eq_of_ne (fun h ↦ hv (by subst h; exact hv₀)) 1
    | succ k ih =>
      intro u hu; rw [pow_succ', ← Matrix.mulVec_mulVec]
      change ∑ v : V, A u v * ((A ^ k) *ᵥ x) v = 0
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      by_cases hv : v ∈ C.carrier
      · have hA0 : A u v = 0 := by
          by_contra hne; exact hu (hC.mem_carrier_of_adj hv (hsupp u v hne))
        rw [hA0, zero_mul]
      · rw [ih v hv, mul_zero]
  have hzero : ∀ k : ℕ, (H * A ^ k) *ᵥ x = 0 := fun k ↦ by
    ext i; rw [← Matrix.mulVec_mulVec, Pi.zero_apply]
    change ∑ v : V, H i v * ((A ^ k) *ᵥ x) v = 0
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hv : v ∈ C.carrier
    · have hH0 : H i v = 0 := by by_contra hne; exact Set.disjoint_left.mp hunsensed hv ⟨i, hne⟩
      rw [hH0, zero_mul]
    · rw [hinv k v hv, mul_zero]
  have h10 := congr_fun (hobs x hzero) v₀
  simp only [x, Pi.single_eq_same, Pi.zero_apply] at h10; exact one_ne_zero h10

/-- If a sink strongly connected component `C` of `G` contains no sensed vertex of `H`, then
`(G, H)` is not structurally observable. -/
theorem not_isStructurallyObservable_of_sink_scc_unsensed
    {S V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V} {H : Matrix S V ℝ}
    {C : G.SCC} (hC : C.IsSink) (hunsensed : Disjoint C.carrier (sensedVertices H)) :
    ¬ IsStructurallyObservable G H := fun ⟨_, hsupp, hobs⟩ ↦
  not_isObservable_of_sink_scc_unsensed hsupp hC hunsensed hobs

end Papers.arxiv_2505_01757
