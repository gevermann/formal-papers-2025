module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongzhang Li, M. Kanat Camlibel,
   "Data-driven Synchronization for Network Systems with Noiseless Data", arXiv:2512.06136 (v1),
   https://arxiv.org/abs/2512.06136. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06136.Defs

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Order.Compact

/-!
# Network Dynamics, Schur Stability Bridges, and Interconnection Topology Spectrum

This module develops the foundational network trajectory, discrete-time Schur stability bridge, and
interconnection topology spectral results for homogeneous multi-agent linear time-invariant (LTI)
network systems from Yongzhang Li and M. Kanat Camlibel, *Data-driven Synchronization for Network
Systems with Noiseless Data* (`arXiv:2512.06136v1`), under standard Lean axioms.

We establish four groups of results:

1. **All-ones vector nonvanishing and canonical Schur stability bridges**: `onesVec_ne_zero`,
   the complex open-unit-disk eigenvalue characterization `isSchurStable_iff_spectrum` on
   `Matrix.IsSchurStable`, and Stein's discrete-time Lyapunov sufficiency criterion
   `isSchurStable_of_posDef_stein`.
2. **Closed-loop network trajectories and synchronization characterizations**: realization of
   network evolution as an unforced `Matrix.controlTrajectory` via `networkTrajectory` (with
   definitional, step, and power formulas), the agent-level coupling equivalence
   `networkMatrix_step_iff`, single-agent forced trajectory extraction
   `agentState_networkTrajectory`, recurrence-to-power equivalence
   `forall_step_eq_mulVec_iff_forall_eq_pow_mulVec`, and initial-state / power characterizations
   `isSynchronized_iff_forall_init` and `isSynchronized_iff_forall_pow`.
3. **Interconnection topology spectral properties**: consequences of `IsInterconnectionTopology C μ`
   including positive agent count (`IsInterconnectionTopology.pos`), eigenvalue membership
   (`IsInterconnectionTopology.mem_spectrum`), strict positivity of non-synchronization eigenvalues
   (`IsInterconnectionTopology.pos_of_mem_spectrum_diff`), finiteness of
   $\sigma(C) \setminus \{\mu\}$ (`IsInterconnectionTopology.finite_spectrum_diff`), complete real
   splitting (`IsInterconnectionTopology.card_roots_charpoly`), erased root multiset membership
   (`IsInterconnectionTopology.mem_erase_roots_iff`), and nonemptiness iff $2 \le p$
   (`IsInterconnectionTopology.spectrum_diff_nonempty_iff`).
4. **Complete-graph Laplacian instantiation**: `completeGraphLaplacian` together with
   `isInterconnectionTopology_completeGraphLaplacian` for every positive agent count `0 < p`.

## Main declarations

- `Papers.«arxiv-2512.06136».onesVec_ne_zero`,
  `Papers.«arxiv-2512.06136».isSchurStable_iff_spectrum`,
  `Papers.«arxiv-2512.06136».isSchurStable_of_posDef_stein`
- `Papers.«arxiv-2512.06136».networkTrajectory`,
  `Papers.«arxiv-2512.06136».networkMatrix_step_iff`,
  `Papers.«arxiv-2512.06136».forall_step_eq_mulVec_iff_forall_eq_pow_mulVec`,
  `Papers.«arxiv-2512.06136».agentState_networkTrajectory`,
  `Papers.«arxiv-2512.06136».isSynchronized_iff_forall_init`,
  `Papers.«arxiv-2512.06136».isSynchronized_iff_forall_pow`
- `Papers.«arxiv-2512.06136».IsInterconnectionTopology.pos`,
  `Papers.«arxiv-2512.06136».IsInterconnectionTopology.mem_spectrum`,
  `Papers.«arxiv-2512.06136».IsInterconnectionTopology.pos_of_mem_spectrum_diff`,
  `Papers.«arxiv-2512.06136».IsInterconnectionTopology.finite_spectrum_diff`,
  `Papers.«arxiv-2512.06136».IsInterconnectionTopology.card_roots_charpoly`,
  `Papers.«arxiv-2512.06136».IsInterconnectionTopology.mem_erase_roots_iff`,
  `Papers.«arxiv-2512.06136».IsInterconnectionTopology.spectrum_diff_nonempty_iff`
- `Papers.«arxiv-2512.06136».completeGraphLaplacian`,
  `Papers.«arxiv-2512.06136».isInterconnectionTopology_completeGraphLaplacian`

## Source correspondence

- Notation paragraph (`ifacconf.tex`, line 143): `onesVec_ne_zero`,
  `isSchurStable_iff_spectrum`, `isSchurStable_of_posDef_stein`.
- Interconnected LTI dynamics and synchronization definition (`ifacconf.tex`, lines 148–172):
  `networkTrajectory`, `networkMatrix_step_iff`,
  `forall_step_eq_mulVec_iff_forall_eq_pow_mulVec`, `agentState_networkTrajectory`,
  `isSynchronized_iff_forall_init`, `isSynchronized_iff_forall_pow`.
- Blanket interconnection topology assumption (`ifacconf.tex`, lines 174–179):
  `IsInterconnectionTopology` spectral lemmas, `completeGraphLaplacian`, and
  `isInterconnectionTopology_completeGraphLaplacian`.

## Formalization notes

None.
-/

public section

open Filter Polynomial
open scoped Topology Matrix Kronecker

namespace Papers.arxiv_2512_06136

/-! ### All-Ones Vector and Schur Stability Bridges -/

/-- For `0 < p`, the all-ones vector `onesVec p` is nonzero. -/
theorem onesVec_ne_zero {p : ℕ} (hp : 0 < p) : onesVec p ≠ 0 := by
  intro h
  have h0 := congrFun h ⟨0, hp⟩
  simp at h0

/-- Spectral characterization of Schur stability: `A.IsSchurStable` holds if and only if all
complex eigenvalues of `A` lie strictly inside the open unit disk
$\{z \in \mathbb{C} : \|z\| < 1\}$. -/
theorem isSchurStable_iff_spectrum {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} :
    A.IsSchurStable ↔ ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), ‖z‖ < 1 :=
  Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one

/-- Stein discrete-time Lyapunov sufficiency criterion: if `P` and `P - Aᵀ * P * A` are both
positive definite, then `A` is Schur stable. -/
theorem isSchurStable_of_posDef_stein {n : Type*} [Fintype n] [DecidableEq n]
    {A P : Matrix n n ℝ} (hP : P.PosDef) (hStein : (P - Aᵀ * P * A).PosDef) :
    A.IsSchurStable :=
  Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr
    ⟨P, P - Aᵀ * P * A, hP, hStein, Matrix.steinLinearMap_apply A P⟩

/-! ### Network Trajectories and Synchronization Characterizations -/

/-- Closed-loop network state trajectory starting from `x₀ : (Fin p × Fin n) → ℝ`, defined via
`Matrix.controlTrajectory` under `networkMatrix A B C K` with zero external input. -/
def networkTrajectory {p n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin p) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (x₀ : (Fin p × Fin n) → ℝ) :
    ℕ → (Fin p × Fin n) → ℝ :=
  Matrix.controlTrajectory (networkMatrix A B C K)
    (0 : Matrix (Fin p × Fin n) (Fin 0) ℝ) x₀ 0

/-- Definitional formula for `networkTrajectory`. -/
theorem networkTrajectory_def {p n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin p) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (x₀ : (Fin p × Fin n) → ℝ) :
    networkTrajectory A B C K x₀ =
      Matrix.controlTrajectory (networkMatrix A B C K)
        (0 : Matrix (Fin p × Fin n) (Fin 0) ℝ) x₀ 0 := by
  rfl

/-- At time step `0`, `networkTrajectory A B C K x₀` equals the initial state `x₀`. -/
@[simp, grind =]
theorem networkTrajectory_zero {p n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin p) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (x₀ : (Fin p × Fin n) → ℝ) :
    networkTrajectory A B C K x₀ 0 = x₀ := by
  rfl

/-- One-step state transition equation for `networkTrajectory`. -/
@[simp, grind =]
theorem networkTrajectory_succ {p n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin p) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (x₀ : (Fin p × Fin n) → ℝ) (k : ℕ) :
    networkTrajectory A B C K x₀ (k + 1) =
      networkMatrix A B C K *ᵥ networkTrajectory A B C K x₀ k := by
  rw [networkTrajectory_def, Matrix.controlTrajectory_succ, Pi.zero_apply,
    Matrix.mulVec_zero, add_zero]

/-- Explicit matrix-power formula
`networkTrajectory A B C K x₀ k = (networkMatrix A B C K ^ k) *ᵥ x₀`. -/
theorem networkTrajectory_eq_pow {p n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin p) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (x₀ : (Fin p × Fin n) → ℝ) (k : ℕ) :
    networkTrajectory A B C K x₀ k = (networkMatrix A B C K ^ k) *ᵥ x₀ := by
  rw [networkTrajectory_def, Matrix.controlTrajectory_zero_control]

private lemma ext_agentState_iff {p n : ℕ} {x y : (Fin p × Fin n) → ℝ} :
    x = y ↔ ∀ i : Fin p, agentState x i = agentState y i := by
  refine ⟨fun h _ ↦ h ▸ rfl, fun h ↦ ?_⟩
  ext ⟨i, r⟩
  simpa only [agentState_apply] using congrFun (h i) r

private lemma agentState_kronecker_mulVec {p q n l : ℕ} (P : Matrix (Fin p) (Fin q) ℝ)
    (M : Matrix (Fin n) (Fin l) ℝ) (x : (Fin q × Fin l) → ℝ) (i : Fin p) :
    agentState ((P ⊗ₖ M) *ᵥ x) i = ∑ j : Fin q, P i j • (M *ᵥ agentState x j) := by
  ext r
  simp only [agentState_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- Equivalence between the compact Kronecker state update
$x(k + 1) = (I_p \otimes A + C \otimes B K) x(k)$ and the interconnected agent-level LTI dynamics
$x_i(k + 1) = A x_i(k) + B K \sum_{j=1}^p c_{ij} x_j(k)$ for all $i \in \{1, \dots, p\}$. -/
theorem networkMatrix_step_iff {p n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin p) (Fin p) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {x : ℕ → (Fin p × Fin n) → ℝ} {k : ℕ} :
    x (k + 1) = networkMatrix A B C K *ᵥ x k ↔
      ∀ i : Fin p,
        agentState (x (k + 1)) i =
          A *ᵥ agentState (x k) i + B *ᵥ (K *ᵥ ∑ j : Fin p, C i j • agentState (x k) j) := by
  rw [ext_agentState_iff]
  refine forall_congr' fun i ↦ ?_
  have hRHS : agentState (networkMatrix A B C K *ᵥ x k) i =
      A *ᵥ agentState (x k) i + B *ᵥ (K *ᵥ ∑ j : Fin p, C i j • agentState (x k) j) := by
    have hadd : agentState (networkMatrix A B C K *ᵥ x k) i =
        agentState (((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ A) *ᵥ x k) i +
          agentState ((C ⊗ₖ (B * K)) *ᵥ x k) i := by
      ext r
      simp [networkMatrix_def, Matrix.add_mulVec]
    rw [hadd, agentState_kronecker_mulVec, agentState_kronecker_mulVec]
    have h1 : (∑ j : Fin p, (1 : Matrix (Fin p) (Fin p) ℝ) i j • (A *ᵥ agentState (x k) j)) =
        A *ᵥ agentState (x k) i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Matrix.one_apply_ne (Ne.symm hji)]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have h2 : (∑ j : Fin p, C i j • ((B * K) *ᵥ agentState (x k) j)) =
        B *ᵥ (K *ᵥ ∑ j : Fin p, C i j • agentState (x k) j) := by
      rw [Matrix.mulVec_sum, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    rw [h1, h2]
  rw [hRHS]

/-- A discrete-time sequence $x : \mathbb{N} \to \iota \to \mathbb{R}$ satisfies the linear
recurrence $x(k + 1) = M x(k)$ for all $k \in \mathbb{N}$ if and only if $x(k) = M^k x(0)$ for all
$k \in \mathbb{N}$. -/
theorem forall_step_eq_mulVec_iff_forall_eq_pow_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x : ℕ → ι → ℝ) :
    (∀ k : ℕ, x (k + 1) = M *ᵥ x k) ↔ ∀ k : ℕ, x k = (M ^ k) *ᵥ x 0 := by
  refine ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
  · induction k with
    | zero => simp
    | succ k ih => rw [h k, ih, Matrix.mulVec_mulVec, ← pow_succ']
  · rw [h (k + 1), h k, pow_succ', Matrix.mulVec_mulVec]

/-- Along `networkTrajectory A B C K x₀`, the `i`-th agent state trajectory equals
`Matrix.controlTrajectory A B (agentState x₀ i)` driven by the distributed coupling input
$t \mapsto K \sum_{j=1}^p c_{ij} x_j(t)$. -/
theorem agentState_networkTrajectory {p n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin p) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (x₀ : (Fin p × Fin n) → ℝ) (k : ℕ) (i : Fin p) :
    agentState (networkTrajectory A B C K x₀ k) i =
      Matrix.controlTrajectory A B (agentState x₀ i)
        (fun t ↦ K *ᵥ ∑ j : Fin p, C i j • agentState (networkTrajectory A B C K x₀ t) j)
        k := by
  induction k with
  | zero =>
    rw [networkTrajectory_zero, Matrix.controlTrajectory_zero]
  | succ k ih =>
    have hstep := (networkMatrix_step_iff (x := networkTrajectory A B C K x₀) (k := k)).mp
      (networkTrajectory_succ A B C K x₀ k) i
    rw [hstep, ih, Matrix.controlTrajectory_succ]

/-- Initial-condition characterization of `IsSynchronized` in terms of `networkTrajectory`. -/
theorem isSynchronized_iff_forall_init {p n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin p) (Fin p) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} :
    IsSynchronized A B C K ↔
      ∀ x₀ : (Fin p × Fin n) → ℝ, ∀ i j : Fin p,
        Tendsto (fun k : ℕ ↦
          agentState (networkTrajectory A B C K x₀ k) i -
            agentState (networkTrajectory A B C K x₀ k) j) atTop (𝓝 0) := by
  rw [isSynchronized_iff]
  refine ⟨fun h x₀ i j ↦ h (networkTrajectory A B C K x₀) (networkTrajectory_succ A B C K x₀) i j,
    fun h x hx i j ↦ ?_⟩
  have htraj : ∀ k : ℕ, x k = networkTrajectory A B C K (x 0) k := by
    intro k
    induction k with
    | zero => rw [networkTrajectory_zero]
    | succ k ih => rw [hx k, ih, networkTrajectory_succ]
  exact (h (x 0) i j).congr fun k ↦ by rw [htraj k]

/-- Initial-condition characterization of `IsSynchronized` in terms of powers of `networkMatrix`. -/
theorem isSynchronized_iff_forall_pow {p n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin p) (Fin p) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} :
    IsSynchronized A B C K ↔
      ∀ x₀ : (Fin p × Fin n) → ℝ, ∀ i j : Fin p,
        Tendsto (fun k : ℕ ↦
          agentState ((networkMatrix A B C K ^ k) *ᵥ x₀) i -
            agentState ((networkMatrix A B C K ^ k) *ᵥ x₀) j) atTop (𝓝 0) := by
  rw [isSynchronized_iff_forall_init]
  simp_rw [networkTrajectory_eq_pow]

/-! ### Interconnection Topology Spectral Structure -/

private lemma ofReal_mem_spectrum_complex_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (r : ℝ) :
    (r : ℂ) ∈ spectrum ℂ (M.map Complex.ofRealHom) ↔ r ∈ spectrum ℝ M := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly,
    Matrix.charpoly_map, Polynomial.IsRoot.def, Polynomial.IsRoot.def,
    show (r : ℂ) = Complex.ofRealHom r from rfl, Polynomial.eval_map_apply]
  exact Complex.ofReal_eq_zero

private lemma mem_spectrum_real_iff_mem_roots_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (r : ℝ) :
    r ∈ spectrum ℝ M ↔ r ∈ M.charpoly.roots := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
    Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero]

/-- Any matrix satisfying `IsInterconnectionTopology C μ` acts on a strictly positive number of
agents (`0 < p`). -/
theorem IsInterconnectionTopology.pos {p : ℕ} {C : Matrix (Fin p) (Fin p) ℝ} {μ : ℝ}
    (hC : IsInterconnectionTopology C μ) : 0 < p := by
  by_contra! hp
  obtain rfl : p = 0 := Nat.le_zero.mp hp
  have hchar : C.charpoly = 1 :=
    Polynomial.eq_one_of_monic_natDegree_zero (Matrix.charpoly_monic C) (by simp)
  have hmult := hC.rootMultiplicity_eq_one
  rw [hchar, Polynomial.rootMultiplicity_eq_zero (by simp : ¬ (1 : ℝ[X]).IsRoot μ)] at hmult
  exact zero_ne_one hmult

/-- Under `IsInterconnectionTopology C μ`, $\mu$ lies in the real spectrum of $C$. -/
theorem IsInterconnectionTopology.mem_spectrum {p : ℕ} {C : Matrix (Fin p) (Fin p) ℝ} {μ : ℝ}
    (hC : IsInterconnectionTopology C μ) : μ ∈ spectrum ℝ C := by
  have heig : Module.End.HasEigenvalue (Matrix.toLinAlgEquiv' C) μ := by
    rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
    refine ⟨onesVec p, Module.End.mem_eigenspace_iff.mpr ?_, onesVec_ne_zero hC.pos⟩
    simpa using hC.mulVec_onesVec
  rw [← AlgEquiv.spectrum_eq (Matrix.toLinAlgEquiv' (R := ℝ) (n := Fin p)) C]
  exact heig.mem_spectrum

/-- Under `IsInterconnectionTopology C μ`, every real eigenvalue of $C$ distinct from $\mu$ is
strictly positive. -/
theorem IsInterconnectionTopology.pos_of_mem_spectrum_diff {p : ℕ}
    {C : Matrix (Fin p) (Fin p) ℝ} {μ r : ℝ} (hC : IsInterconnectionTopology C μ)
    (hr : r ∈ spectrum ℝ C \ {μ}) :
    0 < r := by
  have hrC : (r : ℂ) ∈ spectrum ℂ (C.map Complex.ofRealHom) :=
    (ofReal_mem_spectrum_complex_iff C r).mpr hr.1
  have hne : (r : ℂ) ≠ (μ : ℂ) := by
    intro h
    exact hr.2 (Complex.ofReal_injective h)
  simpa using (hC.other_eigenvalues_real_pos (r : ℂ) hrC hne).2

/-- Under `IsInterconnectionTopology C μ`, the set $\sigma(C) \setminus \{\mu\}$ of
non-synchronization eigenvalues is finite. -/
theorem IsInterconnectionTopology.finite_spectrum_diff {p : ℕ}
    {C : Matrix (Fin p) (Fin p) ℝ} {μ : ℝ} (_hC : IsInterconnectionTopology C μ) :
    (spectrum ℝ C \ {μ}).Finite := by
  refine (C.charpoly.roots.toFinset.finite_toSet.subset fun r hr ↦ ?_).sdiff
  simpa [mem_spectrum_real_iff_mem_roots_charpoly] using hr

/-- Under `IsInterconnectionTopology C μ`, the characteristic polynomial of $C$ factors completely
into linear factors over $\mathbb{R}$, so its real root multiset has cardinality $p$. -/
theorem IsInterconnectionTopology.card_roots_charpoly {p : ℕ}
    {C : Matrix (Fin p) (Fin p) ℝ} {μ : ℝ} (hC : IsInterconnectionTopology C μ) :
    C.charpoly.roots.card = p := by
  let q : ℝ[X] := C.charpoly
  let qℂ : ℂ[X] := q.map Complex.ofRealHom
  have hq_monic : q.Monic := Matrix.charpoly_monic C
  have hqℂ_monic : qℂ.Monic := hq_monic.map Complex.ofRealHom
  have hqℂ_splits : qℂ.Splits := IsAlgClosed.splits qℂ
  have hqℂ_prod : qℂ = (qℂ.roots.map fun z ↦ X - Polynomial.C z).prod :=
    hqℂ_splits.eq_prod_roots_of_monic hqℂ_monic
  have hz_real : ∀ z ∈ qℂ.roots, ((z.re : ℝ) : ℂ) = z := by
    intro z hz
    have hspec : z ∈ spectrum ℂ (C.map Complex.ofRealHom) := by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map]
      exact Polynomial.isRoot_of_mem_roots hz
    by_cases hzμ : z = (μ : ℂ)
    · subst hzμ; simp
    · have him := (hC.other_eigenvalues_real_pos z hspec hzμ).1
      exact Complex.ext rfl him.symm
  let s : Multiset ℝ := qℂ.roots.map Complex.re
  have hmap_eq : ((s.map fun a ↦ X - Polynomial.C a).prod).map Complex.ofRealHom = qℂ := by
    change Polynomial.mapRingHom Complex.ofRealHom (s.map fun a ↦ X - Polynomial.C a).prod = qℂ
    rw [map_multiset_prod, Multiset.map_map, Multiset.map_map]
    conv_rhs => rw [hqℂ_prod]
    congr 1
    refine Multiset.map_congr rfl fun z hz ↦ ?_
    simp [Polynomial.mapRingHom, hz_real z hz]
  have hq_eq : q = (s.map fun a ↦ X - Polynomial.C a).prod :=
    Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective (hmap_eq.symm ▸ rfl)
  have hroots : q.roots = s := by
    rw [hq_eq, Polynomial.roots_multiset_prod_X_sub_C]
  change q.roots.card = p
  rw [hroots, Multiset.card_map, ← hqℂ_splits.natDegree_eq_card_roots,
    hq_monic.natDegree_map, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- Under `IsInterconnectionTopology C μ`, membership in `C.charpoly.roots.erase μ` coincides with
membership in $\sigma(C) \setminus \{\mu\}$. -/
theorem IsInterconnectionTopology.mem_erase_roots_iff {p : ℕ}
    {C : Matrix (Fin p) (Fin p) ℝ} {μ : ℝ} (hC : IsInterconnectionTopology C μ) (a : ℝ) :
    a ∈ C.charpoly.roots.erase μ ↔ a ∈ spectrum ℝ C \ {μ} := by
  have hcount : C.charpoly.roots.count μ = 1 := by
    rw [Polynomial.count_roots, hC.rootMultiplicity_eq_one]
  have hμ_mem : μ ∈ C.charpoly.roots := Multiset.count_pos.mp (by omega)
  have hcons : μ ::ₘ C.charpoly.roots.erase μ = C.charpoly.roots :=
    Multiset.cons_erase hμ_mem
  have hcount_erase : (C.charpoly.roots.erase μ).count μ = 0 := by
    rw [Multiset.count_erase_self, hcount]
  have hμ_not_mem : μ ∉ C.charpoly.roots.erase μ := Multiset.count_eq_zero.mp hcount_erase
  rw [Set.mem_sdiff, Set.mem_singleton_iff, mem_spectrum_real_iff_mem_roots_charpoly]
  refine ⟨fun ha ↦ ⟨hcons ▸ Multiset.mem_cons_of_mem ha, fun h ↦ hμ_not_mem (h ▸ ha)⟩,
    fun ⟨ha, hne⟩ ↦ ?_⟩
  rw [← hcons] at ha
  rcases Multiset.mem_cons.mp ha with rfl | ha'
  · exact absurd rfl hne
  · exact ha'

/-- Under `IsInterconnectionTopology C μ`, the set $\sigma(C) \setminus \{\mu\}$ is nonempty if and
only if $2 \le p$. -/
theorem IsInterconnectionTopology.spectrum_diff_nonempty_iff {p : ℕ}
    {C : Matrix (Fin p) (Fin p) ℝ} {μ : ℝ} (hC : IsInterconnectionTopology C μ) :
    (spectrum ℝ C \ {μ}).Nonempty ↔ 2 ≤ p := by
  have hp : 0 < p := hC.pos
  have hcount : C.charpoly.roots.count μ = 1 := by
    rw [Polynomial.count_roots, hC.rootMultiplicity_eq_one]
  have hμ_mem : μ ∈ C.charpoly.roots := Multiset.count_pos.mp (by omega)
  have hcard_erase : (C.charpoly.roots.erase μ).card = p - 1 := by
    have hcons := congrArg Multiset.card (Multiset.cons_erase hμ_mem)
    rw [Multiset.card_cons, hC.card_roots_charpoly] at hcons
    omega
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun hp2 ↦ ?_⟩
  · have ha_mem : a ∈ C.charpoly.roots.erase μ := (hC.mem_erase_roots_iff a).mpr ha
    have hpos : 0 < (C.charpoly.roots.erase μ).card :=
      Multiset.card_pos_iff_exists_mem.mpr ⟨a, ha_mem⟩
    omega
  · have hpos : 0 < (C.charpoly.roots.erase μ).card := by omega
    obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
    exact ⟨a, (hC.mem_erase_roots_iff a).mp ha⟩

/-! ### Complete-Graph Laplacian Instantiation -/

/-- The undirected complete-graph Laplacian
$\mathcal{L}_p = p I_p - \mathbbm{1}_p \mathbbm{1}_p^\top$ on $p$ vertices. -/
def completeGraphLaplacian (p : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  (p : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) - Matrix.of fun _ _ ↦ 1

/-- Definitional formula for `completeGraphLaplacian`. -/
theorem completeGraphLaplacian_def (p : ℕ) :
    completeGraphLaplacian p =
      (p : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) - Matrix.of fun _ _ ↦ 1 := by
  rfl

/-- Entrywise evaluation of `completeGraphLaplacian`. -/
@[simp, grind =]
theorem completeGraphLaplacian_apply (p : ℕ) (i j : Fin p) :
    completeGraphLaplacian p i j =
      (p : ℝ) * (1 : Matrix (Fin p) (Fin p) ℝ) i j - 1 := by
  rfl

/-- For every positive agent count `0 < p`, the complete-graph Laplacian $\mathcal{L}_p$ satisfies
`IsInterconnectionTopology (completeGraphLaplacian p) 0`, with simple synchronization eigenvalue
$\mu = 0$ and remaining eigenvalue $p > 0$ of multiplicity $p - 1$. -/
theorem isInterconnectionTopology_completeGraphLaplacian {p : ℕ} (hp : 0 < p) :
    IsInterconnectionTopology (completeGraphLaplacian p) 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  let L := completeGraphLaplacian (d + 1)
  have hones : L *ᵥ onesVec (d + 1) = (0 : ℝ) • onesVec (d + 1) := by
    ext i
    simp [L, completeGraphLaplacian_def, Matrix.mulVec, dotProduct, Matrix.one_apply]
  let v : Fin (d + 1) → (Fin (d + 1) → ℝ) :=
    Fin.cases (onesVec (d + 1)) fun r ↦ Pi.single r.succ 1
  have hv_li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : c 0 = 0 := by
      have hci := congrFun hc 0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Fin.sum_univ_succ] at hci
      simpa [v] using hci
    refine Fin.cases h0 (fun r ↦ ?_) i
    have hcr := congrFun hc r.succ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fin.sum_univ_succ] at hcr
    simpa [v, h0, Pi.single_apply] using hcr
  have hv_span : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    intro x _
    have hx : x = x 0 • v 0 + ∑ r : Fin d, (x r.succ - x 0) • v r.succ := by
      ext i
      refine Fin.cases ?_ (fun s ↦ ?_) i
      · simp [v]
      · simp [v, Pi.single_apply]
    rw [hx]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.sum_mem _ fun r _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨r.succ, rfl⟩))
  let b : Module.Basis (Fin (d + 1)) ℝ (Fin (d + 1) → ℝ) := Module.Basis.mk hv_li hv_span
  have hb0 : b 0 = onesVec (d + 1) := by simp [b, v]
  have hbs : ∀ r : Fin d, b r.succ = Pi.single r.succ 1 := fun r ↦ by simp [b, v]
  let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := LinearMap.toMatrix b b (Matrix.toLin' L)
  have hM_col0 : ∀ i : Fin (d + 1), M i 0 = 0 := by
    intro i
    have hL0 : Matrix.toLin' L (b 0) = 0 := by simpa [hb0] using hones
    simp [M, LinearMap.toMatrix_apply, hL0]
  have hM_cols : ∀ (i : Fin (d + 1)) (r : Fin d),
      M i r.succ = if i = r.succ then ((d + 1 : ℕ) : ℝ) else if i = 0 then -1 else 0 := by
    intro i r
    have hLr : Matrix.toLin' L (b r.succ) =
        ((d + 1 : ℕ) : ℝ) • b r.succ - b 0 := by
      ext s
      simp [L, completeGraphLaplacian_def, hb0, hbs r]
    dsimp only [M]
    rw [LinearMap.toMatrix_apply, hLr, map_sub, map_smul, Module.Basis.repr_self,
      Module.Basis.repr_self]
    simp only [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_apply]
    by_cases hi1 : i = r.succ
    · subst hi1
      simp [(Fin.succ_ne_zero r).symm]
    · by_cases hi2 : i = 0
      · subst hi2
        simp [(Fin.succ_ne_zero r).symm]
      · simp [hi1, hi2, eq_comm]
  have hM_tri : M.IsUpperTriangular := by
    intro i j hij
    cases j using Fin.cases with
    | zero => exact hM_col0 i
    | succ r =>
      rw [hM_cols i r]
      have hne1 : i ≠ r.succ := Fin.ne_of_gt hij
      have hne2 : i ≠ 0 := fun h ↦ by subst h; exact absurd hij (Fin.not_lt_zero _)
      simp [hne1, hne2]
  have hM00 : M 0 0 = 0 := hM_col0 0
  have hM_diag : ∀ r : Fin d, M r.succ r.succ = ((d + 1 : ℕ) : ℝ) := by
    intro r
    simp [hM_cols r.succ r]
  have hL_char : L.charpoly = X * (X - Polynomial.C ((d + 1 : ℕ) : ℝ)) ^ d := by
    rw [← Matrix.charpoly_toLin' L, ← LinearMap.charpoly_toMatrix _ b]
    change M.charpoly = _
    rw [Matrix.charpoly_of_isUpperTriangular M hM_tri, Fin.prod_univ_succ, hM00]
    simp [hM_diag]
  have hp_real : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hp
  refine ⟨hones, ?_, ?_⟩
  · rw [hL_char, Polynomial.rootMultiplicity_mul (mul_ne_zero X_ne_zero
      (pow_ne_zero _ (X_sub_C_ne_zero _))),
      show (X : ℝ[X]) = X - Polynomial.C 0 by simp, Polynomial.rootMultiplicity_X_sub_C,
      Polynomial.rootMultiplicity_eq_zero]
    · simp
    · simp only [Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, zero_sub, pow_eq_zero_iff', ne_eq]
      rintro ⟨h0, -⟩
      linarith
  · intro z hz hz0
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, hL_char] at hz
    simp only [Polynomial.IsRoot.def, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_pow,
      Polynomial.map_sub, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_C, mul_eq_zero, pow_eq_zero_iff',
      ne_eq] at hz
    have hz_ne : z ≠ 0 := by simpa using hz0
    have hzp : z = ((d + 1 : ℕ) : ℂ) := sub_eq_zero.mp ((hz.resolve_left hz_ne).1)
    subst hzp
    exact ⟨by simp, by simpa using hp_real⟩

end Papers.arxiv_2512_06136
