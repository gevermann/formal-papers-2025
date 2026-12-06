module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan S. Mihai, Florin Stoican, Martin
   Monnigmann, Bogdan D. Ciubotaru, "Explicit MPC for the constrained zonotope case with
   low-rank matrix updates", arXiv:2511.02433 (v2), https://arxiv.org/abs/2511.02433. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02433.PolyhedraAndZonotopes
public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Condensed MPC Rollout, Quadratic Cost, and Lifted Constrained Zonotope mpQP

Formalization of Section 3 (Equations (9)–(26), Lemma 3.1) and
Section 6 (Equation (71) benchmark dynamics and feasibility) of Mihai, Stoican,
Mönnigmann, and Ciubotaru, "Explicit MPC for the constrained zonotope case with low-rank matrix
updates" (`arXiv:2511.02433v2`), strictly inside `namespace Papers.arxiv_2511_02433`, under
standard Lean axioms.

## Formalization Notes

- In `arXiv:2511.02433v2` (`main.tex`, Equations (18b) and (19), lines 619–629),
  $\theta_{2,\mathcal{D}}$ is printed as
  $[\tilde{A}_{[0:N]}^\top \; \mathbf{0}^\top]^\top$, flipping the sign of $x_0$ in
  $F_{\mathcal{D}} \xi - \theta_{1,\mathcal{D}} - \theta_{2,\mathcal{D}} x_0 = 0$ relative to
  Equation (26) (`main.tex:644`). `czTheta2D` uses
  $[-\tilde{A}_{[0:N]}^\top \; \mathbf{0}^\top]^\top$, while `czTheta2DPrinted` preserves the
  printed matrix and `czTheta2DPrinted_sign_erratum_counterexample` refutes it.
-/

public section

namespace Papers.arxiv_2511_02433

open Matrix Convex

/-! ### Condensed discrete-time LTI MPC prediction matrices and rollout -/

section CondensedMPC

variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- Condensed stage state-evolution matrix $\tilde{A}_{[0:N-1]}$ stacking $A_d^i$ ($i < N$). -/
def mpcStateMatrixStage (N : ℕ) (Ad : Matrix n n ℝ) : Matrix (Fin N × n) n ℝ :=
  Matrix.of fun p c ↦ (Ad ^ (p.1 : ℕ)) p.2 c
theorem mpcStateMatrixStage_def (N : ℕ) (Ad : Matrix n n ℝ) :
    mpcStateMatrixStage N Ad = Matrix.of fun p c ↦ (Ad ^ (p.1 : ℕ)) p.2 c := by rfl
@[simp, grind =] theorem mpcStateMatrixStage_apply (N : ℕ) (Ad : Matrix n n ℝ)
    (p : Fin N × n) (c : n) : mpcStateMatrixStage N Ad p c = (Ad ^ (p.1 : ℕ)) p.2 c := by rfl

/-- Condensed terminal state-evolution matrix $\tilde{A}_N = A_d^N$. -/
def mpcStateMatrixTerminal (N : ℕ) (Ad : Matrix n n ℝ) : Matrix n n ℝ := Ad ^ N
theorem mpcStateMatrixTerminal_def (N : ℕ) (Ad : Matrix n n ℝ) :
    mpcStateMatrixTerminal N Ad = Ad ^ N := by rfl
@[simp, grind =] theorem mpcStateMatrixTerminal_apply (N : ℕ) (Ad : Matrix n n ℝ) (i j : n) :
    mpcStateMatrixTerminal N Ad i j = (Ad ^ N) i j := by rfl

/-- Condensed stage input-to-state matrix $\tilde{B}_{[0:N-1]}$ with $(i, j)$ block
$A_d^{i - 1 - j} B_d$ when $j < i$ and $0$ otherwise. -/
def mpcInputMatrixStage (N : ℕ) (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) :
    Matrix (Fin N × n) (Fin N × m) ℝ := Matrix.of fun p q ↦
  if (q.1 : ℕ) < (p.1 : ℕ) then ((Ad ^ ((p.1 : ℕ) - 1 - (q.1 : ℕ))) * Bd) p.2 q.2 else 0
theorem mpcInputMatrixStage_def (N : ℕ) (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) :
    mpcInputMatrixStage N Ad Bd = Matrix.of fun p q ↦ if (q.1 : ℕ) < (p.1 : ℕ) then
      ((Ad ^ ((p.1 : ℕ) - 1 - (q.1 : ℕ))) * Bd) p.2 q.2 else 0 := by rfl
@[simp, grind =] theorem mpcInputMatrixStage_apply (N : ℕ) (Ad : Matrix n n ℝ)
    (Bd : Matrix n m ℝ) (p : Fin N × n) (q : Fin N × m) : mpcInputMatrixStage N Ad Bd p q =
      if (q.1 : ℕ) < (p.1 : ℕ) then
        ((Ad ^ ((p.1 : ℕ) - 1 - (q.1 : ℕ))) * Bd) p.2 q.2 else 0 := by rfl

/-- Condensed terminal input-to-state matrix $\tilde{B}_N = [A_d^{N - 1} B_d \; \cdots \; B_d]$. -/
def mpcInputMatrixTerminal (N : ℕ) (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) :
    Matrix n (Fin N × m) ℝ := Matrix.of fun r q ↦ ((Ad ^ (N - 1 - (q.1 : ℕ))) * Bd) r q.2
theorem mpcInputMatrixTerminal_def (N : ℕ) (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) :
    mpcInputMatrixTerminal N Ad Bd =
      Matrix.of fun r q ↦ ((Ad ^ (N - 1 - (q.1 : ℕ))) * Bd) r q.2 := by rfl
@[simp, grind =] theorem mpcInputMatrixTerminal_apply (N : ℕ) (Ad : Matrix n n ℝ)
    (Bd : Matrix n m ℝ) (r : n) (q : Fin N × m) :
    mpcInputMatrixTerminal N Ad Bd r q = ((Ad ^ (N - 1 - (q.1 : ℕ))) * Bd) r q.2 := by rfl

/-- Full condensed state-evolution matrix
$\tilde{A}_{[0:N]} = [\tilde{A}_{[0:N-1]}^\top \; \tilde{A}_N^\top]^\top$. -/
def mpcStateMatrixFull (N : ℕ) (Ad : Matrix n n ℝ) : Matrix ((Fin N × n) ⊕ n) n ℝ :=
  Matrix.fromRows (mpcStateMatrixStage N Ad) (mpcStateMatrixTerminal N Ad)
theorem mpcStateMatrixFull_def (N : ℕ) (Ad : Matrix n n ℝ) : mpcStateMatrixFull N Ad =
    Matrix.fromRows (mpcStateMatrixStage N Ad) (mpcStateMatrixTerminal N Ad) := by rfl
@[simp, grind =] theorem mpcStateMatrixFull_apply (N : ℕ) (Ad : Matrix n n ℝ)
    (i : (Fin N × n) ⊕ n) (c : n) : mpcStateMatrixFull N Ad i c = Sum.elim
      (mpcStateMatrixStage N Ad) (mpcStateMatrixTerminal N Ad) i c := by rcases i with p | r <;> rfl
@[simp] theorem mpcStateMatrixFull_mulVec (N : ℕ) (Ad : Matrix n n ℝ) (x : n → ℝ) :
    mpcStateMatrixFull N Ad *ᵥ x =
      Sum.elim (mpcStateMatrixStage N Ad *ᵥ x) (mpcStateMatrixTerminal N Ad *ᵥ x) := by
  rw [mpcStateMatrixFull_def, Matrix.fromRows_mulVec]

/-- Full condensed input-to-state matrix
$\tilde{B}_{[0:N]} = [\tilde{B}_{[0:N-1]}^\top \; \tilde{B}_N^\top]^\top$. -/
def mpcInputMatrixFull (N : ℕ) (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) :
    Matrix ((Fin N × n) ⊕ n) (Fin N × m) ℝ :=
  Matrix.fromRows (mpcInputMatrixStage N Ad Bd) (mpcInputMatrixTerminal N Ad Bd)
theorem mpcInputMatrixFull_def (N : ℕ) (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) :
    mpcInputMatrixFull N Ad Bd =
      Matrix.fromRows (mpcInputMatrixStage N Ad Bd) (mpcInputMatrixTerminal N Ad Bd) := by rfl
@[simp, grind =] theorem mpcInputMatrixFull_apply (N : ℕ) (Ad : Matrix n n ℝ)
    (Bd : Matrix n m ℝ) (i : (Fin N × n) ⊕ n) (q : Fin N × m) : mpcInputMatrixFull N Ad Bd i q =
      Sum.elim (mpcInputMatrixStage N Ad Bd) (mpcInputMatrixTerminal N Ad Bd) i q := by
  rcases i with p | r <;> rfl
@[simp] theorem mpcInputMatrixFull_mulVec [Fintype m] (N : ℕ) (Ad : Matrix n n ℝ)
    (Bd : Matrix n m ℝ) (u : Fin N × m → ℝ) : mpcInputMatrixFull N Ad Bd *ᵥ u =
      Sum.elim (mpcInputMatrixStage N Ad Bd *ᵥ u) (mpcInputMatrixTerminal N Ad Bd *ᵥ u) := by
  rw [mpcInputMatrixFull_def, Matrix.fromRows_mulVec]

/-- Condensed stage rollout identity agreeing with `Matrix.controlTrajectory` for $i < N$. -/
theorem mpcRollout_stage [Fintype m] (N : ℕ) (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) (i : Fin N) (r : n) : (mpcStateMatrixStage N Ad *ᵥ x₀ +
      mpcInputMatrixStage N Ad Bd *ᵥ fun p : Fin N × m ↦ u p.1 p.2) (i, r) =
      controlTrajectory Ad Bd x₀ u i r := by
  rw [Pi.add_apply, controlTrajectory_eq_pow_add_sum, Pi.add_apply]
  have hA : (mpcStateMatrixStage N Ad *ᵥ x₀) (i, r) = ((Ad ^ (i : ℕ)) *ᵥ x₀) r := by
    simp [mulVec, dotProduct]
  have hB : (mpcInputMatrixStage N Ad Bd *ᵥ fun p : Fin N × m ↦ u p.1 p.2) (i, r) =
      (∑ k ∈ Finset.range (i : ℕ), (Ad ^ ((i : ℕ) - 1 - k) * Bd) *ᵥ u k) r := by
    rw [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply]
    have hstep : ∀ k : Fin N, (∑ j : m, mpcInputMatrixStage N Ad Bd (i, r) (k, j) * u k j) =
        if (k : ℕ) < (i : ℕ) then ((Ad ^ ((i : ℕ) - 1 - (k : ℕ)) * Bd) *ᵥ u k) r else 0 := by
      intro k; by_cases hki : (k : ℕ) < (i : ℕ) <;> simp [hki, mulVec, dotProduct]
    simp_rw [hstep, ← Finset.sum_filter]; symm
    exact Finset.sum_bij (fun k hk ↦ ⟨k, (Finset.mem_range.mp hk).trans i.isLt⟩)
      (fun _ hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩)
      (fun _ _ _ _ hab ↦ congrArg Fin.val hab)
      (fun k hk ↦ ⟨(k : ℕ), Finset.mem_range.mpr (Finset.mem_filter.mp hk).2, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hA, hB]

/-- Condensed terminal rollout identity agreeing with `Matrix.controlTrajectory` at step $N$. -/
theorem mpcRollout_terminal [Fintype m] (N : ℕ) (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) (r : n) : (mpcStateMatrixTerminal N Ad *ᵥ x₀ +
      mpcInputMatrixTerminal N Ad Bd *ᵥ fun p : Fin N × m ↦ u p.1 p.2) r =
      controlTrajectory Ad Bd x₀ u N r := by
  rw [Pi.add_apply, controlTrajectory_eq_pow_add_sum, Pi.add_apply]
  have hB : (mpcInputMatrixTerminal N Ad Bd *ᵥ fun p : Fin N × m ↦ u p.1 p.2) r =
      (∑ k ∈ Finset.range N, (Ad ^ (N - 1 - k) * Bd) *ᵥ u k) r := by
    rw [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply]; symm
    exact Finset.sum_bij (fun k hk ↦ ⟨k, Finset.mem_range.mp hk⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ hab ↦ congrArg Fin.val hab)
      (fun k _ ↦ ⟨(k : ℕ), Finset.mem_range.mpr k.isLt, Fin.ext rfl⟩)
      (fun k _ ↦ by simp [mulVec, dotProduct])
  rw [hB]; rfl

end CondensedMPC

/-! ### Kronecker products, finite-horizon MPC cost, and condensed mpQP -/

section KroneckerAndMPCCost

/-- Kronecker-stacked constant vector $\mathbf{1}_N \otimes c$. -/
def kronOnesVec (N : ℕ) {k : Type*} (c : k → ℝ) : Fin N × k → ℝ := fun p ↦ c p.2
theorem kronOnesVec_def (N : ℕ) {k : Type*} (c : k → ℝ) :
    kronOnesVec N c = fun p ↦ c p.2 := by rfl
@[simp, grind =] theorem kronOnesVec_apply (N : ℕ) {k : Type*} (c : k → ℝ) (i : Fin N) (r : k) :
    kronOnesVec N c (i, r) = c r := by rfl

/-- Block-diagonal Kronecker product $I_N \otimes G$. -/
def kronIdMat (N : ℕ) {k g : Type*} (G : Matrix k g ℝ) : Matrix (Fin N × k) (Fin N × g) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then G p.2 q.2 else 0
theorem kronIdMat_def (N : ℕ) {k g : Type*} (G : Matrix k g ℝ) :
    kronIdMat N G = Matrix.of fun p q ↦ if p.1 = q.1 then G p.2 q.2 else 0 := by rfl
@[simp, grind =] theorem kronIdMat_apply (N : ℕ) {k g : Type*} (G : Matrix k g ℝ)
    (p : Fin N × k) (q : Fin N × g) :
    kronIdMat N G p q = if p.1 = q.1 then G p.2 q.2 else 0 := by rfl

@[simp, grind =] theorem kronIdMat_mulVec (N : ℕ) {k g : Type*} [Fintype g] (G : Matrix k g ℝ)
    (v : Fin N × g → ℝ) (i : Fin N) (r : k) :
    (kronIdMat N G *ᵥ v) (i, r) = (G *ᵥ fun j ↦ v (i, j)) r := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  have hrow : ∀ a : Fin N, (∑ j : g, kronIdMat N G (i, r) (a, j) * v (a, j)) =
      if a = i then (G *ᵥ fun j ↦ v (i, j)) r else 0 := by
    intro a; by_cases hai : a = i <;> simp [hai, Ne.symm, mulVec, dotProduct]
  simp_rw [hrow, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

@[simp] theorem kronIdMat_transpose (N : ℕ) {k g : Type*} (G : Matrix k g ℝ) :
    (kronIdMat N G)ᵀ = kronIdMat N Gᵀ := by
  ext p q; simp only [transpose_apply, kronIdMat_apply, eq_comm]

theorem kronIdMat_isSymm (N : ℕ) {k : Type*} {G : Matrix k k ℝ} (hG : G.IsSymm) :
    (kronIdMat N G).IsSymm := by rw [Matrix.IsSymm, kronIdMat_transpose, hG.eq]

private lemma dotProduct_kronIdMat_mulVec (N : ℕ) {k : Type*} [Fintype k]
    (M : Matrix k k ℝ) (x y : Fin N × k → ℝ) :
    x ⬝ᵥ (kronIdMat N M *ᵥ y) = ∑ i : Fin N, (fun r ↦ x (i, r)) ⬝ᵥ (M *ᵥ fun r ↦ y (i, r)) := by
  rw [dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [kronIdMat_mulVec, dotProduct]

/-- Positive semidefiniteness of `kronIdMat N G` when `G` is positive semidefinite. -/
theorem kronIdMat_posSemidef (N : ℕ) {k : Type*} [Finite k] {G : Matrix k k ℝ}
    (hG : G.PosSemidef) : (kronIdMat N G).PosSemidef := by
  cases nonempty_fintype k
  have hGsymm : G.IsSymm := by
    simpa only [IsSymm, IsHermitian, conjTranspose_eq_transpose_of_trivial] using hG.isHermitian
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨by rw [IsHermitian,
    conjTranspose_eq_transpose_of_trivial]; exact (kronIdMat_isSymm N hGsymm).eq, fun x ↦ ?_⟩
  rw [star_trivial, dotProduct_kronIdMat_mulVec]
  exact Finset.sum_nonneg fun i _ ↦ by simpa using hG.dotProduct_mulVec_nonneg fun r ↦ x (i, r)

/-- Positive definiteness of `kronIdMat N G` when `G` is positive definite. -/
theorem kronIdMat_posDef (N : ℕ) {k : Type*} [Finite k] {G : Matrix k k ℝ}
    (hG : G.PosDef) : (kronIdMat N G).PosDef := by
  cases nonempty_fintype k; rw [posDef_iff_dotProduct_mulVec]
  refine ⟨(kronIdMat_posSemidef N hG.posSemidef).isHermitian, fun x hx ↦ ?_⟩
  obtain ⟨⟨i₀, r₀⟩, hr₀⟩ := Function.ne_iff.mp hx
  have hpos : 0 < (fun r ↦ x (i₀, r)) ⬝ᵥ (G *ᵥ fun r ↦ x (i₀, r)) := by
    simpa using hG.dotProduct_mulVec_pos fun h0 ↦ hr₀ (congr_fun h0 r₀)
  have hle := Finset.single_le_sum (fun i _ ↦ by
    simpa using hG.posSemidef.dotProduct_mulVec_nonneg fun r ↦ x (i, r)) (Finset.mem_univ i₀)
  rw [star_trivial, dotProduct_kronIdMat_mulVec]; linarith

section MPCCost

variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- Finite-horizon MPC quadratic cost
$x_N^\top S x_N + \sum_{i=0}^{N-1} (x_i^\top Q x_i + u_i^\top R u_i)$. -/
noncomputable def mpcCost [Fintype m] (N : ℕ) (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ)
    (Q S : Matrix n n ℝ) (R : Matrix m m ℝ) (x₀ : n → ℝ) (u : Fin N × m → ℝ) : ℝ :=
  let xStage := mpcStateMatrixStage N Ad *ᵥ x₀ + mpcInputMatrixStage N Ad Bd *ᵥ u
  let xTerm := mpcStateMatrixTerminal N Ad *ᵥ x₀ + mpcInputMatrixTerminal N Ad Bd *ᵥ u
  xTerm ⬝ᵥ (S *ᵥ xTerm) + ∑ i : Fin N, ((fun r ↦ xStage (i, r)) ⬝ᵥ
    (Q *ᵥ fun r ↦ xStage (i, r)) + (fun j ↦ u (i, j)) ⬝ᵥ (R *ᵥ fun j ↦ u (i, j)))
theorem mpcCost_def [Fintype m] (N : ℕ) (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ)
    (Q S : Matrix n n ℝ) (R : Matrix m m ℝ) (x₀ : n → ℝ) (u : Fin N × m → ℝ) :
    mpcCost N Ad Bd Q S R x₀ u =
      (mpcStateMatrixTerminal N Ad *ᵥ x₀ + mpcInputMatrixTerminal N Ad Bd *ᵥ u) ⬝ᵥ
          (S *ᵥ (mpcStateMatrixTerminal N Ad *ᵥ x₀ + mpcInputMatrixTerminal N Ad Bd *ᵥ u)) +
        ∑ i : Fin N, ((fun r ↦ (mpcStateMatrixStage N Ad *ᵥ x₀ +
            mpcInputMatrixStage N Ad Bd *ᵥ u) (i, r)) ⬝ᵥ (Q *ᵥ fun r ↦
            (mpcStateMatrixStage N Ad *ᵥ x₀ + mpcInputMatrixStage N Ad Bd *ᵥ u) (i, r)) +
          (fun j ↦ u (i, j)) ⬝ᵥ (R *ᵥ fun j ↦ u (i, j))) := by rfl

/-- Agreement between `mpcCost` and the trajectory-based finite-horizon sum along
`Matrix.controlTrajectory`. -/
theorem mpcCost_eq_controlTrajectory_sum [Fintype m] (N : ℕ) (Ad : Matrix n n ℝ)
    (Bd : Matrix n m ℝ) (Q S : Matrix n n ℝ) (R : Matrix m m ℝ)
    (x₀ : n → ℝ) (u : Fin N × m → ℝ) :
    let uSeq : ℕ → m → ℝ := fun k j ↦ if hk : k < N then u (⟨k, hk⟩, j) else 0
    mpcCost N Ad Bd Q S R x₀ u =
      controlTrajectory Ad Bd x₀ uSeq N ⬝ᵥ (S *ᵥ controlTrajectory Ad Bd x₀ uSeq N) +
        ∑ i : Fin N, (controlTrajectory Ad Bd x₀ uSeq i ⬝ᵥ
          (Q *ᵥ controlTrajectory Ad Bd x₀ uSeq i) + uSeq i ⬝ᵥ (R *ᵥ uSeq i)) := by
  intro uSeq
  have hu_eq : (fun p : Fin N × m ↦ uSeq p.1 p.2) = u := by ext ⟨i, j⟩; simp [uSeq, i.isLt]
  have hStage : ∀ i : Fin N, (fun r ↦ (mpcStateMatrixStage N Ad *ᵥ x₀ +
      mpcInputMatrixStage N Ad Bd *ᵥ u) (i, r)) = controlTrajectory Ad Bd x₀ uSeq i := by
    intro i; ext r; simpa [hu_eq] using mpcRollout_stage N Ad Bd x₀ uSeq i r
  have hTerm : mpcStateMatrixTerminal N Ad *ᵥ x₀ + mpcInputMatrixTerminal N Ad Bd *ᵥ u =
      controlTrajectory Ad Bd x₀ uSeq N := by
    ext r; simpa [hu_eq] using mpcRollout_terminal N Ad Bd x₀ uSeq r
  rw [mpcCost_def, hTerm]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hStage i]; have hu : (fun j ↦ u (i, j)) = uSeq i := by ext j; simp [uSeq, i.isLt]
  rw [hu]

/-- Condensed mpQP quadratic Hessian $\tilde{Q}$. -/
noncomputable def mpcCondensedQ (N : ℕ) (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ)
    (Q S : Matrix n n ℝ) (R : Matrix m m ℝ) : Matrix (Fin N × m) (Fin N × m) ℝ :=
  (2 : ℝ) • (kronIdMat N R + (mpcInputMatrixStage N Ad Bd)ᵀ * kronIdMat N Q *
    mpcInputMatrixStage N Ad Bd +
    (mpcInputMatrixTerminal N Ad Bd)ᵀ * S * mpcInputMatrixTerminal N Ad Bd)
theorem mpcCondensedQ_def (N : ℕ) (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ)
    (Q S : Matrix n n ℝ) (R : Matrix m m ℝ) : mpcCondensedQ N Ad Bd Q S R = (2 : ℝ) •
      (kronIdMat N R + (mpcInputMatrixStage N Ad Bd)ᵀ * kronIdMat N Q *
        mpcInputMatrixStage N Ad Bd +
      (mpcInputMatrixTerminal N Ad Bd)ᵀ * S * mpcInputMatrixTerminal N Ad Bd) := by rfl

/-- Condensed mpQP cross-coupling matrix $\tilde{H}$. -/
noncomputable def mpcCondensedH (N : ℕ) (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ)
    (Q S : Matrix n n ℝ) : Matrix n (Fin N × m) ℝ :=
  (2 : ℝ) • ((mpcStateMatrixStage N Ad)ᵀ * kronIdMat N Q * mpcInputMatrixStage N Ad Bd +
    (mpcStateMatrixTerminal N Ad)ᵀ * S * mpcInputMatrixTerminal N Ad Bd)
theorem mpcCondensedH_def (N : ℕ) (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ)
    (Q S : Matrix n n ℝ) : mpcCondensedH N Ad Bd Q S = (2 : ℝ) •
      ((mpcStateMatrixStage N Ad)ᵀ * kronIdMat N Q * mpcInputMatrixStage N Ad Bd +
        (mpcStateMatrixTerminal N Ad)ᵀ * S * mpcInputMatrixTerminal N Ad Bd) := by rfl

/-- Initial-state constant term of the finite-horizon MPC objective. -/
noncomputable def mpcCostConst (N : ℕ) (Ad : Matrix n n ℝ) (Q S : Matrix n n ℝ)
    (x₀ : n → ℝ) : ℝ := x₀ ⬝ᵥ (((mpcStateMatrixStage N Ad)ᵀ * kronIdMat N Q *
  mpcStateMatrixStage N Ad +
    (mpcStateMatrixTerminal N Ad)ᵀ * S * mpcStateMatrixTerminal N Ad) *ᵥ x₀)
theorem mpcCostConst_def (N : ℕ) (Ad : Matrix n n ℝ) (Q S : Matrix n n ℝ) (x₀ : n → ℝ) :
    mpcCostConst N Ad Q S x₀ =
      x₀ ⬝ᵥ (((mpcStateMatrixStage N Ad)ᵀ * kronIdMat N Q * mpcStateMatrixStage N Ad +
        (mpcStateMatrixTerminal N Ad)ᵀ * S * mpcStateMatrixTerminal N Ad) *ᵥ x₀) := by rfl

/-- Symmetry of `mpcCondensedQ` when `Q`, `S`, and `R` are symmetric. -/
theorem mpcCondensedQ_isSymm (N : ℕ) (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ)
    {Q S : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.IsSymm) (hS : S.IsSymm) (hR : R.IsSymm) :
    (mpcCondensedQ N Ad Bd Q S R).IsSymm := by
  simp only [mpcCondensedQ_def, Matrix.IsSymm, transpose_smul, transpose_add, transpose_mul,
    transpose_transpose, kronIdMat_transpose, hQ.eq, hS.eq, hR.eq, Matrix.mul_assoc]

/-- Positive definiteness of `mpcCondensedQ` when $Q \succeq 0$, $S \succeq 0$, and $R \succ 0$. -/
theorem mpcCondensedQ_posDef [Finite m] (N : ℕ) (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ)
    {Q S : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hS : S.PosSemidef) (hR : R.PosDef) :
    (mpcCondensedQ N Ad Bd Q S R).PosDef := by
  rw [mpcCondensedQ_def, add_assoc]
  have h1 : ((mpcInputMatrixStage N Ad Bd)ᵀ * kronIdMat N Q *
      mpcInputMatrixStage N Ad Bd).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      (kronIdMat_posSemidef N hQ).conjTranspose_mul_mul_same (mpcInputMatrixStage N Ad Bd)
  have h2 : ((mpcInputMatrixTerminal N Ad Bd)ᵀ * S *
      mpcInputMatrixTerminal N Ad Bd).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      hS.conjTranspose_mul_mul_same (mpcInputMatrixTerminal N Ad Bd)
  exact ((kronIdMat_posDef N hR).add_posSemidef (h1.add h2)).smul (by norm_num : (0 : ℝ) < 2)

end MPCCost

/-- Condensed multi-parametric QP objective
$\frac{1}{2} \mathbf{u}^\top \tilde{Q} \mathbf{u} + x_0^\top \tilde{H} \mathbf{u}$. -/
noncomputable def mpqpObj {n k : Type*} [Fintype n] [Fintype k]
    (Qtilde : Matrix k k ℝ) (Htilde : Matrix n k ℝ) (x₀ : n → ℝ) (u : k → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (u ⬝ᵥ (Qtilde *ᵥ u)) + x₀ ⬝ᵥ (Htilde *ᵥ u)
theorem mpqpObj_def {n k : Type*} [Fintype n] [Fintype k]
    (Qtilde : Matrix k k ℝ) (Htilde : Matrix n k ℝ) (x₀ : n → ℝ) (u : k → ℝ) :
    mpqpObj Qtilde Htilde x₀ u =
      (1 / 2 : ℝ) * (u ⬝ᵥ (Qtilde *ᵥ u)) + x₀ ⬝ᵥ (Htilde *ᵥ u) := by rfl

/-- Equivalence between `mpqpObj` and `Optimization.qpObj`. -/
theorem mpqpObj_eq_qpObj {n k : Type*} [Fintype n] [Fintype k]
    (Qtilde : Matrix k k ℝ) (Htilde : Matrix n k ℝ) (x₀ : n → ℝ) (u : k → ℝ) :
    mpqpObj Qtilde Htilde x₀ u = Optimization.qpObj Qtilde (Htildeᵀ *ᵥ x₀) u := by
  rw [mpqpObj_def, Optimization.qpObj_def, dotProduct_mulVec x₀ Htilde u,
    ← mulVec_transpose Htilde x₀, add_comm]

private lemma dotProduct_mulVec_mul_mulVec {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : Matrix β α ℝ) (M : Matrix β β ℝ) (Q' : Matrix β γ ℝ) (v₁ : α → ℝ) (v₂ : γ → ℝ) :
    (P *ᵥ v₁) ⬝ᵥ (M *ᵥ (Q' *ᵥ v₂)) = v₁ ⬝ᵥ ((Pᵀ * M * Q') *ᵥ v₂) := by
  rw [mulVec_mulVec, dotProduct_comm (P *ᵥ v₁), dotProduct_mulVec, ← mulVec_transpose,
    mulVec_mulVec, Matrix.mul_assoc, dotProduct_comm]

private lemma quadForm_affine_expand {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {M : Matrix β β ℝ} (hM : M.IsSymm) (A : Matrix β α ℝ) (B : Matrix β γ ℝ)
    (x : α → ℝ) (u : γ → ℝ) : (A *ᵥ x + B *ᵥ u) ⬝ᵥ (M *ᵥ (A *ᵥ x + B *ᵥ u)) =
      u ⬝ᵥ ((Bᵀ * M * B) *ᵥ u) + 2 * (x ⬝ᵥ ((Aᵀ * M * B) *ᵥ u)) +
        x ⬝ᵥ ((Aᵀ * M * A) *ᵥ x) := by
  have hcross : (B *ᵥ u) ⬝ᵥ (M *ᵥ (A *ᵥ x)) = (A *ᵥ x) ⬝ᵥ (M *ᵥ (B *ᵥ u)) := by
    conv_lhs => rw [dotProduct_comm, ← hM.eq, mulVec_transpose, ← dotProduct_mulVec]
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hcross,
    dotProduct_mulVec_mul_mulVec, dotProduct_mulVec_mul_mulVec, dotProduct_mulVec_mul_mulVec]
  ring

/-- Exact decomposition of `mpcCost` into `mpqpObj` plus `mpcCostConst`
(Equations (10a)–(11a)). -/
theorem mpcCost_eq_mpqpObj_add_const {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (N : ℕ) (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) {Q S : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.IsSymm) (hS : S.IsSymm) (hR : R.IsSymm) (x₀ : n → ℝ) (u : Fin N × m → ℝ) :
    mpcCost N Ad Bd Q S R x₀ u = mpqpObj (mpcCondensedQ N Ad Bd Q S R)
      (mpcCondensedH N Ad Bd Q S) x₀ u + mpcCostConst N Ad Q S x₀ := by
  let As := mpcStateMatrixStage N Ad; let Bs := mpcInputMatrixStage N Ad Bd
  let At := mpcStateMatrixTerminal N Ad; let Bt := mpcInputMatrixTerminal N Ad Bd
  let Qb := kronIdMat N Q; let Rb := kronIdMat N R
  have hRu : u ⬝ᵥ (Rb *ᵥ u) = (1 / 2 : ℝ) * (u ⬝ᵥ (Rb *ᵥ u) + u ⬝ᵥ (Rbᵀ *ᵥ u)) := by
    rw [(kronIdMat_isSymm N hR).eq]; ring
  have hstage : ∑ i : Fin N, ((fun r ↦ (As *ᵥ x₀ + Bs *ᵥ u) (i, r)) ⬝ᵥ
      (Q *ᵥ fun r ↦ (As *ᵥ x₀ + Bs *ᵥ u) (i, r)) +
      (fun j ↦ u (i, j)) ⬝ᵥ (R *ᵥ fun j ↦ u (i, j))) =
      (As *ᵥ x₀ + Bs *ᵥ u) ⬝ᵥ (Qb *ᵥ (As *ᵥ x₀ + Bs *ᵥ u)) + u ⬝ᵥ (Rb *ᵥ u) := by
    rw [Finset.sum_add_distrib, ← dotProduct_kronIdMat_mulVec, ← dotProduct_kronIdMat_mulVec]
  rw [mpcCost_def]; change (At *ᵥ x₀ + Bt *ᵥ u) ⬝ᵥ (S *ᵥ (At *ᵥ x₀ + Bt *ᵥ u)) + _ = _
  rw [hstage, quadForm_affine_expand hS At Bt x₀ u,
    quadForm_affine_expand (kronIdMat_isSymm N hQ) As Bs x₀ u,
    mpqpObj_def, mpcCondensedQ_def, mpcCondensedH_def, mpcCostConst_def]
  simp only [smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul]
  rw [hRu]; ring

/-- Minimizing `mpcCost` over any set `Ω` is equivalent to minimizing
`mpqpObj (mpcCondensedQ ...) (mpcCondensedH ...) x₀` over `Ω`. -/
theorem isMinOn_mpcCost_iff_isMinOn_mpqpObj {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (N : ℕ) (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ) {Q S : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.IsSymm) (hS : S.IsSymm) (hR : R.IsSymm) (x₀ : n → ℝ)
    (Ω : Set (Fin N × m → ℝ)) (uStar : Fin N × m → ℝ) : IsMinOn (mpcCost N Ad Bd Q S R x₀) Ω uStar ↔
      IsMinOn (mpqpObj (mpcCondensedQ N Ad Bd Q S R) (mpcCondensedH N Ad Bd Q S) x₀) Ω uStar := by
  refine forall₂_congr fun u _ ↦ ?_
  change mpcCost N Ad Bd Q S R x₀ uStar ≤ mpcCost N Ad Bd Q S R x₀ u ↔
    mpqpObj (mpcCondensedQ N Ad Bd Q S R) (mpcCondensedH N Ad Bd Q S) x₀ uStar ≤
      mpqpObj (mpcCondensedQ N Ad Bd Q S R) (mpcCondensedH N Ad Bd Q S) x₀ u
  rw [mpcCost_eq_mpqpObj_add_const N Ad Bd hQ hS hR x₀ uStar,
    mpcCost_eq_mpqpObj_add_const N Ad Bd hQ hS hR x₀ u, add_le_add_iff_right]

end KroneckerAndMPCCost

/-! ### Kronecker-stacked zonotopes and lifted CZ-mpQP reformulation (Lemma 3.1) -/

section CZMPCReformulation

private lemma toLp_add_toLp_eq_toLp_iff {ι : Type*} (a b c : ι → ℝ) :
    WithLp.toLp 2 a + WithLp.toLp 2 b = WithLp.toLp 2 c ↔ a + b = c := by
  rw [PiLp.ext_iff, funext_iff]; rfl

/-- Stagewise membership characterization for Kronecker-stacked centered zonotopes
$\langle \mathbf{1}_N \otimes c, I_N \otimes G \rangle$ (Equations (15)–(16)). -/
theorem mem_centeredZonotope_kron {N : ℕ} {k g : Type*} [Fintype g]
    {c : k → ℝ} {G : Matrix k g ℝ} {v : Fin N × k → ℝ} :
    WithLp.toLp 2 v ∈
        (CenteredZonotope.mk (WithLp.toLp 2 (kronOnesVec N c)) (kronIdMat N G)).toSet ↔
      ∀ i : Fin N, WithLp.toLp 2 (fun r ↦ v (i, r)) ∈
        (CenteredZonotope.mk (WithLp.toLp 2 c) G).toSet := by
  simp only [CenteredZonotope.mem_toSet_iff, Convex.mem_unitBox_iff, toLp_add_toLp_eq_toLp_iff]
  constructor
  · rintro ⟨β, hβ, hv⟩ i
    exact ⟨fun j ↦ β (i, j), fun j ↦ hβ (i, j), by ext r; simpa using congr_fun hv (i, r)⟩
  · intro hv
    classical
    choose β hβ hvβ using hv
    exact ⟨fun p ↦ β p.1 p.2, fun p ↦ hβ p.1 p.2, by ext ⟨i, r⟩; simpa using congr_fun (hvβ i) r⟩

/-- Index type for lifted constrained-zonotope generator variables
$\xi = (\xi_{\mathcal{U}}, \xi_{\mathcal{X}}, \xi_{\mathcal{T}})$ of dimension
$N(g_{\mathcal{U}} + g_{\mathcal{X}}) + g_{\mathcal{T}}$. -/
abbrev czGenIdx (N : ℕ) (gU gX gT : Type*) := ((Fin N × gU) ⊕ (Fin N × gX)) ⊕ gT

/-- Index type for equality constraints of the lifted constrained-zonotope mpQP of dimension
$(N + 1)n + c_{\mathcal{T}}$. -/
abbrev czEqIdx (N : ℕ) (n cT : Type*) := ((Fin N × n) ⊕ n) ⊕ cT

/-- Lifted center $c_{\mathcal{D}} = \mathbf{1}_N \otimes c_{\mathcal{U}}$. -/
def czCenterD (N : ℕ) {m : Type*} (cU : m → ℝ) : Fin N × m → ℝ := kronOnesVec N cU
theorem czCenterD_def (N : ℕ) {m : Type*} (cU : m → ℝ) :
    czCenterD N cU = kronOnesVec N cU := by rfl
@[simp, grind =] theorem czCenterD_apply (N : ℕ) {m : Type*} (cU : m → ℝ) (i : Fin N) (j : m) :
    czCenterD N cU (i, j) = cU j := by rfl

/-- Lifted generator matrix $G_{\mathcal{D}} = [I_N \otimes G_{\mathcal{U}} \;\; 0]$. -/
def czGenD (N : ℕ) {m gU : Type*} (gX gT : Type*) (GU : Matrix m gU ℝ) :
    Matrix (Fin N × m) (czGenIdx N gU gX gT) ℝ := Matrix.fromCols
  (Matrix.fromCols (kronIdMat N GU) (0 : Matrix (Fin N × m) (Fin N × gX) ℝ))
  (0 : Matrix (Fin N × m) gT ℝ)
theorem czGenD_def (N : ℕ) {m gU : Type*} (gX gT : Type*) (GU : Matrix m gU ℝ) :
    czGenD N gX gT GU = Matrix.fromCols (Matrix.fromCols (kronIdMat N GU)
      (0 : Matrix (Fin N × m) (Fin N × gX) ℝ)) (0 : Matrix (Fin N × m) gT ℝ) := by rfl
@[simp, grind =] theorem czGenD_apply (N : ℕ) {m gU : Type*} (gX gT : Type*)
    (GU : Matrix m gU ℝ) (p : Fin N × m) (q : czGenIdx N gU gX gT) : czGenD N gX gT GU p q =
      Sum.elim (Sum.elim (fun j ↦ kronIdMat N GU p j) (fun (_ : Fin N × gX) ↦ (0 : ℝ)))
        (fun (_ : gT) ↦ (0 : ℝ)) q := by rcases q with (q | q) | q <;> rfl
@[simp, grind =] theorem czGenD_mulVec (N : ℕ) {m gU gX gT : Type*} [Fintype gU]
    [Fintype gX] [Fintype gT] (GU : Matrix m gU ℝ) (ξU : Fin N × gU → ℝ)
    (ξX : Fin N × gX → ℝ) (ξT : gT → ℝ) :
    czGenD N gX gT GU *ᵥ Sum.elim (Sum.elim ξU ξX) ξT = kronIdMat N GU *ᵥ ξU := by
  rw [czGenD_def, fromCols_mulVec_sumElim, fromCols_mulVec_sumElim, zero_mulVec, zero_mulVec,
    add_zero, add_zero]

section CZLiftedFormulation

variable {n m gU gX gT cT : Type*} [Fintype n] [DecidableEq n] [Fintype m]

section Defs

variable (N : ℕ) (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ)

/-- Lifted equality constraint matrix $F_{\mathcal{D}}$. -/
def czConMatD (GU : Matrix m gU ℝ) (GX : Matrix n gX ℝ) (GT : Matrix n gT ℝ)
    (FT : Matrix cT gT ℝ) : Matrix (czEqIdx N n cT) (czGenIdx N gU gX gT) ℝ :=
  let B := mpcInputMatrixStage N Ad Bd * kronIdMat N GU
  let Bt := mpcInputMatrixTerminal N Ad Bd * kronIdMat N GU
  Matrix.fromRows (Matrix.fromRows (Matrix.fromCols (Matrix.fromCols B (-kronIdMat N GX))
    (0 : Matrix (Fin N × n) gT ℝ)) (Matrix.fromCols (Matrix.fromCols Bt
    (0 : Matrix n (Fin N × gX) ℝ)) (-GT))) (Matrix.fromCols (Matrix.fromCols
    (0 : Matrix cT (Fin N × gU) ℝ) (0 : Matrix cT (Fin N × gX) ℝ)) FT)
theorem czConMatD_def (GU : Matrix m gU ℝ) (GX : Matrix n gX ℝ) (GT : Matrix n gT ℝ)
    (FT : Matrix cT gT ℝ) : czConMatD N Ad Bd GU GX GT FT = Matrix.fromRows (Matrix.fromRows
      (Matrix.fromCols (Matrix.fromCols (mpcInputMatrixStage N Ad Bd * kronIdMat N GU)
        (-kronIdMat N GX)) (0 : Matrix (Fin N × n) gT ℝ))
      (Matrix.fromCols (Matrix.fromCols (mpcInputMatrixTerminal N Ad Bd * kronIdMat N GU)
        (0 : Matrix n (Fin N × gX) ℝ)) (-GT)))
      (Matrix.fromCols (Matrix.fromCols (0 : Matrix cT (Fin N × gU) ℝ)
        (0 : Matrix cT (Fin N × gX) ℝ)) FT) := by rfl
@[simp] theorem czConMatD_mulVec_sumElim [Fintype gU] [Fintype gX] [Fintype gT]
    (GU : Matrix m gU ℝ) (GX : Matrix n gX ℝ) (GT : Matrix n gT ℝ) (FT : Matrix cT gT ℝ)
    (ξU : Fin N × gU → ℝ) (ξX : Fin N × gX → ℝ) (ξT : gT → ℝ) :
    czConMatD N Ad Bd GU GX GT FT *ᵥ Sum.elim (Sum.elim ξU ξX) ξT = Sum.elim (Sum.elim
      (mpcInputMatrixStage N Ad Bd *ᵥ (kronIdMat N GU *ᵥ ξU) - kronIdMat N GX *ᵥ ξX)
      (mpcInputMatrixTerminal N Ad Bd *ᵥ (kronIdMat N GU *ᵥ ξU) - GT *ᵥ ξT)) (FT *ᵥ ξT) := by
  rw [czConMatD_def, fromRows_mulVec, fromRows_mulVec]
  simp only [fromCols_mulVec_sumElim, zero_mulVec, add_zero, zero_add,
    Matrix.mulVec_mulVec, neg_mulVec, sub_eq_add_neg]

/-- Constant affine right-hand side vector $\theta_{1,\mathcal{D}}$. -/
def czTheta1D (cU : m → ℝ) (cX : n → ℝ) (cTvec : n → ℝ) (θT : cT → ℝ) : czEqIdx N n cT → ℝ :=
  Sum.elim (Sum.elim (kronOnesVec N cX) cTvec) θT -
    Matrix.fromRows (mpcInputMatrixFull N Ad Bd) (0 : Matrix cT (Fin N × m) ℝ) *ᵥ
      kronOnesVec N cU
theorem czTheta1D_def (cU : m → ℝ) (cX : n → ℝ) (cTvec : n → ℝ) (θT : cT → ℝ) :
    czTheta1D N Ad Bd cU cX cTvec θT = Sum.elim (Sum.elim (kronOnesVec N cX) cTvec) θT -
      Matrix.fromRows (mpcInputMatrixFull N Ad Bd) (0 : Matrix cT (Fin N × m) ℝ) *ᵥ
        kronOnesVec N cU := by rfl
@[simp, grind =] theorem czTheta1D_apply (cU : m → ℝ) (cX : n → ℝ) (cTvec : n → ℝ)
    (θT : cT → ℝ) (i : czEqIdx N n cT) : czTheta1D N Ad Bd cU cX cTvec θT i =
      Sum.elim (Sum.elim (kronOnesVec N cX) cTvec) θT i -
        Sum.elim (Sum.elim (mpcInputMatrixStage N Ad Bd *ᵥ kronOnesVec N cU)
          (mpcInputMatrixTerminal N Ad Bd *ᵥ kronOnesVec N cU)) (0 : cT → ℝ) i := by
  rw [czTheta1D_def, Pi.sub_apply, fromRows_mulVec, mpcInputMatrixFull_mulVec, zero_mulVec]

/-- Sign-repaired initial-state parameter matrix
$\theta_{2,\mathcal{D}} = [-\tilde{A}_{[0:N]}^\top \; 0]^\top$. -/
def czTheta2D (cT : Type*) : Matrix (czEqIdx N n cT) n ℝ :=
  Matrix.fromRows (-mpcStateMatrixFull N Ad) (0 : Matrix cT n ℝ)
theorem czTheta2D_def (cT : Type*) :
    czTheta2D N Ad cT = Matrix.fromRows (-mpcStateMatrixFull N Ad) (0 : Matrix cT n ℝ) := by rfl
@[simp, grind =] theorem czTheta2D_apply (cT : Type*) (i : czEqIdx N n cT) (j : n) :
    czTheta2D N Ad cT i j = Sum.elim (Sum.elim (fun p c ↦ -mpcStateMatrixStage N Ad p c)
      (fun r c ↦ -mpcStateMatrixTerminal N Ad r c)) (fun (_ : cT) (_ : n) ↦ (0 : ℝ)) i j := by
  rcases i with (p | r) | k <;> rfl

/-- Printed initial-state parameter matrix
$\theta_{2,\mathcal{D}}^{\mathrm{printed}} = [\tilde{A}_{[0:N]}^\top \; 0]^\top$. -/
def czTheta2DPrinted (cT : Type*) : Matrix (czEqIdx N n cT) n ℝ :=
  Matrix.fromRows (mpcStateMatrixFull N Ad) (0 : Matrix cT n ℝ)
theorem czTheta2DPrinted_def (cT : Type*) : czTheta2DPrinted N Ad cT =
    Matrix.fromRows (mpcStateMatrixFull N Ad) (0 : Matrix cT n ℝ) := by rfl
@[simp, grind =] theorem czTheta2DPrinted_apply (cT : Type*) (i : czEqIdx N n cT) (j : n) :
    czTheta2DPrinted N Ad cT i j = Sum.elim (Sum.elim (fun p c ↦ mpcStateMatrixStage N Ad p c)
      (fun r c ↦ mpcStateMatrixTerminal N Ad r c)) (fun (_ : cT) (_ : n) ↦ (0 : ℝ)) i j := by
  rcases i with (p | r) | k <;> rfl

section FeasibleSetDefs

variable [Fintype gU] [Fintype gX] [Fintype gT]
  (cU : m → ℝ) (GU : Matrix m gU ℝ) (cX : n → ℝ) (GX : Matrix n gX ℝ)
  (cTvec : n → ℝ) (GT : Matrix n gT ℝ) (FT : Matrix cT gT ℝ) (θT : cT → ℝ) (x₀ : n → ℝ)

/-- Condensed MPC feasible control-sequence domain $\tilde{\mathcal{X}} \cap \tilde{\mathcal{U}}
\cap \tilde{\mathcal{T}}$ parameterized by $x_0$. -/
def czMpcFeasibleSet : Set (Fin N × m → ℝ) :=
  {u | WithLp.toLp 2 (mpcStateMatrixStage N Ad *ᵥ x₀ + mpcInputMatrixStage N Ad Bd *ᵥ u) ∈
        (CenteredZonotope.mk (WithLp.toLp 2 (kronOnesVec N cX)) (kronIdMat N GX)).toSet ∧
      WithLp.toLp 2 u ∈
        (CenteredZonotope.mk (WithLp.toLp 2 (kronOnesVec N cU)) (kronIdMat N GU)).toSet ∧
      WithLp.toLp 2 (mpcStateMatrixTerminal N Ad *ᵥ x₀ + mpcInputMatrixTerminal N Ad Bd *ᵥ u) ∈
        (ConstrainedZonotope.mk (WithLp.toLp 2 cTvec) GT FT θT).toSet}
theorem czMpcFeasibleSet_def : czMpcFeasibleSet N Ad Bd cU GU cX GX cTvec GT FT θT x₀ =
    {u | WithLp.toLp 2 (mpcStateMatrixStage N Ad *ᵥ x₀ + mpcInputMatrixStage N Ad Bd *ᵥ u) ∈
          (CenteredZonotope.mk (WithLp.toLp 2 (kronOnesVec N cX)) (kronIdMat N GX)).toSet ∧
        WithLp.toLp 2 u ∈
          (CenteredZonotope.mk (WithLp.toLp 2 (kronOnesVec N cU)) (kronIdMat N GU)).toSet ∧
        WithLp.toLp 2 (mpcStateMatrixTerminal N Ad *ᵥ x₀ + mpcInputMatrixTerminal N Ad Bd *ᵥ u) ∈
          (ConstrainedZonotope.mk (WithLp.toLp 2 cTvec) GT FT θT).toSet} := by rfl

/-- Lifted constrained-zonotope generator feasible set. -/
def czLiftedFeasibleSet [DecidableEq gU] [DecidableEq gX] [DecidableEq gT] :
    Set (czGenIdx N gU gX gT → ℝ) :=
  {ξ | czConMatD N Ad Bd GU GX GT FT *ᵥ ξ - czTheta1D N Ad Bd cU cX cTvec θT -
        czTheta2D N Ad cT *ᵥ x₀ = 0 ∧
      hypercubeMatrix (czGenIdx N gU gX gT) *ᵥ ξ - 1 ≤ 0}
theorem czLiftedFeasibleSet_def [DecidableEq gU] [DecidableEq gX] [DecidableEq gT] :
    czLiftedFeasibleSet N Ad Bd cU GU cX GX cTvec GT FT θT x₀ =
      {ξ | czConMatD N Ad Bd GU GX GT FT *ᵥ ξ - czTheta1D N Ad Bd cU cX cTvec θT -
            czTheta2D N Ad cT *ᵥ x₀ = 0 ∧
          hypercubeMatrix (czGenIdx N gU gX gT) *ᵥ ξ - 1 ≤ 0} := by rfl

end FeasibleSetDefs
end Defs

section FeasibleSetLemmas

variable [Fintype gU] [Fintype gX] [Fintype gT]
  {N : ℕ} {Ad : Matrix n n ℝ} {Bd : Matrix n m ℝ}
  {cU : m → ℝ} {GU : Matrix m gU ℝ} {cX : n → ℝ} {GX : Matrix n gX ℝ}
  {cTvec : n → ℝ} {GT : Matrix n gT ℝ} {FT : Matrix cT gT ℝ} {θT : cT → ℝ} {x₀ : n → ℝ}

@[simp, grind =]
theorem mem_czLiftedFeasibleSet_iff [DecidableEq gU] [DecidableEq gX] [DecidableEq gT]
    {ξ : czGenIdx N gU gX gT → ℝ} :
    ξ ∈ czLiftedFeasibleSet N Ad Bd cU GU cX GX cTvec GT FT θT x₀ ↔
      czConMatD N Ad Bd GU GX GT FT *ᵥ ξ - czTheta1D N Ad Bd cU cX cTvec θT -
          czTheta2D N Ad cT *ᵥ x₀ = 0 ∧
        hypercubeMatrix (czGenIdx N gU gX gT) *ᵥ ξ - 1 ≤ 0 := Iff.rfl

private lemma czConMatD_sub_eq_zero_iff (ξU : Fin N × gU → ℝ) (ξX : Fin N × gX → ℝ)
    (ξT : gT → ℝ) :
    czConMatD N Ad Bd GU GX GT FT *ᵥ Sum.elim (Sum.elim ξU ξX) ξT -
        czTheta1D N Ad Bd cU cX cTvec θT - czTheta2D N Ad cT *ᵥ x₀ = 0 ↔
      mpcStateMatrixStage N Ad *ᵥ x₀ +
          mpcInputMatrixStage N Ad Bd *ᵥ (kronOnesVec N cU + kronIdMat N GU *ᵥ ξU) =
          kronOnesVec N cX + kronIdMat N GX *ᵥ ξX ∧
        mpcStateMatrixTerminal N Ad *ᵥ x₀ +
          mpcInputMatrixTerminal N Ad Bd *ᵥ (kronOnesVec N cU + kronIdMat N GU *ᵥ ξU) =
          cTvec + GT *ᵥ ξT ∧ FT *ᵥ ξT = θT := by
  have h1 : czTheta1D N Ad Bd cU cX cTvec θT = Sum.elim (Sum.elim
      (kronOnesVec N cX - mpcInputMatrixStage N Ad Bd *ᵥ kronOnesVec N cU)
      (cTvec - mpcInputMatrixTerminal N Ad Bd *ᵥ kronOnesVec N cU)) θT := by
    ext ((p | r) | k) <;> simp
  have h2 : czTheta2D N Ad cT *ᵥ x₀ = Sum.elim (Sum.elim
      (-(mpcStateMatrixStage N Ad *ᵥ x₀)) (-(mpcStateMatrixTerminal N Ad *ᵥ x₀))) 0 := by
    rw [czTheta2D_def, fromRows_mulVec, neg_mulVec, mpcStateMatrixFull_mulVec]
    ext ((p | r) | k) <;> simp
  rw [czConMatD_mulVec_sumElim, h1, h2]
  constructor
  · intro h; refine ⟨?_, ?_, ?_⟩
    · ext p; have hp := congr_fun h (Sum.inl (Sum.inl p))
      simp only [Sum.elim_inl, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at hp
      simp only [mulVec_add, Pi.add_apply]; linarith
    · ext r; have hr := congr_fun h (Sum.inl (Sum.inr r))
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at hr
      simp only [mulVec_add, Pi.add_apply]; linarith
    · ext k; have hk := congr_fun h (Sum.inr k)
      simp only [Pi.sub_apply, Sum.elim_inr, Pi.zero_apply, sub_zero] at hk
      exact sub_eq_zero.mp hk
  · rintro ⟨hs, ht, he⟩; ext ((p | r) | k)
    · have hp := congr_fun hs p; simp only [mulVec_add, Pi.add_apply] at hp
      simp only [Sum.elim_inl, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply]; linarith
    · have hr := congr_fun ht r; simp only [mulVec_add, Pi.add_apply] at hr
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply]; linarith
    · simp [congr_fun he k]

/-- **Lemma 3.1 (Feasibility equivalence)**: $\mathbf{u} \in \mathrm{czMpcFeasibleSet}$ iff
$\mathbf{u} = c_{\mathcal{D}} + G_{\mathcal{D}} \xi$ for some $\xi \in [-1, 1]^{\bar{D}}$ with
$F_{\mathcal{D}} \xi - \theta_{1,\mathcal{D}} - \theta_{2,\mathcal{D}} x_0 = 0$. -/
theorem mem_czMpcFeasibleSet_iff
    [DecidableEq gU] [DecidableEq gX] [DecidableEq gT] {u : Fin N × m → ℝ} :
    u ∈ czMpcFeasibleSet N Ad Bd cU GU cX GX cTvec GT FT θT x₀ ↔
      ∃ ξ : czGenIdx N gU gX gT → ℝ,
        u = czCenterD N cU + czGenD N gX gT GU *ᵥ ξ ∧
        czConMatD N Ad Bd GU GX GT FT *ᵥ ξ -
          czTheta1D N Ad Bd cU cX cTvec θT - czTheta2D N Ad cT *ᵥ x₀ = 0 ∧
        hypercubeMatrix (czGenIdx N gU gX gT) *ᵥ ξ - 1 ≤ 0 := by
  rw [czMpcFeasibleSet_def]; simp only [Set.mem_ofPred_eq, CenteredZonotope.mem_toSet_iff,
    ConstrainedZonotope.mem_toSet_iff, toLp_add_toLp_eq_toLp_iff]
  constructor
  · rintro ⟨⟨ξX, hξX, hst⟩, ⟨ξU, hξU, hu⟩, ⟨ξT, hξT, hFT, hterm⟩⟩
    refine ⟨Sum.elim (Sum.elim ξU ξX) ξT, by rw [czCenterD_def, czGenD_mulVec, hu], ?_, ?_⟩
    · rw [← hu] at hst hterm
      exact (czConMatD_sub_eq_zero_iff ξU ξX ξT).mpr ⟨hst.symm, hterm.symm, hFT⟩
    · exact mem_unitBox_iff_hypercubeMatrix_mulVec_sub_one_le_zero.mp
        (Convex.sumElim_mem_unitBox_iff.mpr ⟨Convex.sumElim_mem_unitBox_iff.mpr ⟨hξU, hξX⟩, hξT⟩)
  · rintro ⟨ξ, rfl, heq, hineq⟩
    have hcube := (Convex.mem_unitBox_iff).mp
      (mem_unitBox_iff_hypercubeMatrix_mulVec_sub_one_le_zero.mpr hineq)
    let ξU : Fin N × gU → ℝ := fun p ↦ ξ (Sum.inl (Sum.inl p))
    let ξX : Fin N × gX → ℝ := fun p ↦ ξ (Sum.inl (Sum.inr p))
    let ξT : gT → ℝ := fun p ↦ ξ (Sum.inr p)
    have hξ_eq : ξ = Sum.elim (Sum.elim ξU ξX) ξT := by ext ((p | p) | p) <;> rfl
    rw [hξ_eq] at heq; have hdecomp := (czConMatD_sub_eq_zero_iff ξU ξX ξT).mp heq
    rw [hξ_eq, czCenterD_def, czGenD_mulVec]
    exact ⟨⟨ξX, Convex.mem_unitBox_iff.mpr fun p ↦ hcube _, hdecomp.1.symm⟩,
      ⟨ξU, Convex.mem_unitBox_iff.mpr fun p ↦ hcube _, rfl⟩,
      ⟨ξT, Convex.mem_unitBox_iff.mpr fun p ↦ hcube _, hdecomp.2.2, hdecomp.2.1.symm⟩⟩

end FeasibleSetLemmas

end CZLiftedFormulation

section LiftedObjective

variable {n m gU gX gT : Type*} [Fintype n] [Fintype m] [Fintype gU] [Fintype gX] [Fintype gT]

/-- Lifted generator-space QP objective corresponding to substituting
$\mathbf{u} = c_{\mathcal{D}} + G_{\mathcal{D}} \xi$ into `mpqpObj` (Equation (18a)). -/
noncomputable def czLiftedObj (N : ℕ) (Qtilde : Matrix (Fin N × m) (Fin N × m) ℝ)
    (Htilde : Matrix n (Fin N × m) ℝ) (cU : m → ℝ) (GU : Matrix m gU ℝ) (x₀ : n → ℝ)
    (ξ : czGenIdx N gU gX gT → ℝ) : ℝ :=
  let cD := czCenterD N cU; let GD := czGenD N gX gT GU
  (1 / 2 : ℝ) * (ξ ⬝ᵥ ((GDᵀ * Qtilde * GD) *ᵥ ξ)) + cD ⬝ᵥ ((Qtilde * GD) *ᵥ ξ) +
    x₀ ⬝ᵥ ((Htilde * GD) *ᵥ ξ) + x₀ ⬝ᵥ (Htilde *ᵥ cD) + (1 / 2 : ℝ) * (cD ⬝ᵥ (Qtilde *ᵥ cD))
theorem czLiftedObj_def (N : ℕ) (Qtilde : Matrix (Fin N × m) (Fin N × m) ℝ)
    (Htilde : Matrix n (Fin N × m) ℝ) (cU : m → ℝ) (GU : Matrix m gU ℝ) (x₀ : n → ℝ)
    (ξ : czGenIdx N gU gX gT → ℝ) : czLiftedObj N Qtilde Htilde cU GU x₀ ξ =
      (1 / 2 : ℝ) * (ξ ⬝ᵥ (((czGenD N gX gT GU)ᵀ * Qtilde * czGenD N gX gT GU) *ᵥ ξ)) +
        czCenterD N cU ⬝ᵥ ((Qtilde * czGenD N gX gT GU) *ᵥ ξ) +
        x₀ ⬝ᵥ ((Htilde * czGenD N gX gT GU) *ᵥ ξ) + x₀ ⬝ᵥ (Htilde *ᵥ czCenterD N cU) +
        (1 / 2 : ℝ) * (czCenterD N cU ⬝ᵥ (Qtilde *ᵥ czCenterD N cU)) := by rfl

/-- Substitution of $\mathbf{u} = c_{\mathcal{D}} + G_{\mathcal{D}} \xi$ into `mpqpObj` yields
`czLiftedObj` when $\tilde{Q}$ is symmetric. -/
theorem mpqpObj_subst_czGenerator {N : ℕ} {Qtilde : Matrix (Fin N × m) (Fin N × m) ℝ}
    (hQ : Qtilde.IsSymm) (Htilde : Matrix n (Fin N × m) ℝ) (cU : m → ℝ) (GU : Matrix m gU ℝ)
    (x₀ : n → ℝ) (ξ : czGenIdx N gU gX gT → ℝ) :
    mpqpObj Qtilde Htilde x₀ (czCenterD N cU + czGenD N gX gT GU *ᵥ ξ) =
      czLiftedObj N Qtilde Htilde cU GU x₀ ξ := by
  let cD := czCenterD N cU; let GD := czGenD N gX gT GU
  have hsym : (GD *ᵥ ξ) ⬝ᵥ (Qtilde *ᵥ cD) = cD ⬝ᵥ ((Qtilde * GD) *ᵥ ξ) := by
    conv_lhs => rw [dotProduct_comm, ← hQ.eq, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec]
  rw [mpqpObj_def, czLiftedObj_def]
  change (1 / 2 : ℝ) * ((cD + GD *ᵥ ξ) ⬝ᵥ (Qtilde *ᵥ (cD + GD *ᵥ ξ))) +
      x₀ ⬝ᵥ (Htilde *ᵥ (cD + GD *ᵥ ξ)) = _
  rw [mulVec_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_add,
    hsym, dotProduct_mulVec_mul_mulVec GD Qtilde GD ξ ξ, mulVec_mulVec, mulVec_mulVec]; ring

end LiftedObjective

section LiftedQPAndEquivalence

variable {n m gU gX gT cT : Type*} [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq gU] [DecidableEq gX] [DecidableEq gT]

/-- Stacked linear-inequality matrix `[F_D; -F_D; Y]` rewriting the lifted constraints in
standard `Optimization.IsQPFeasible` form $A \xi \le b$. -/
def czLiftedQPMatrix (N : ℕ) (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ)
    (GU : Matrix m gU ℝ) (GX : Matrix n gX ℝ) (GT : Matrix n gT ℝ) (FT : Matrix cT gT ℝ) :
    Matrix ((czEqIdx N n cT ⊕ czEqIdx N n cT) ⊕ (czGenIdx N gU gX gT ⊕ czGenIdx N gU gX gT))
      (czGenIdx N gU gX gT) ℝ :=
  Matrix.fromRows (Matrix.fromRows (czConMatD N Ad Bd GU GX GT FT)
    (-czConMatD N Ad Bd GU GX GT FT)) (hypercubeMatrix (czGenIdx N gU gX gT))
theorem czLiftedQPMatrix_def (N : ℕ) (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ)
    (GU : Matrix m gU ℝ) (GX : Matrix n gX ℝ) (GT : Matrix n gT ℝ) (FT : Matrix cT gT ℝ) :
    czLiftedQPMatrix N Ad Bd GU GX GT FT = Matrix.fromRows (Matrix.fromRows
      (czConMatD N Ad Bd GU GX GT FT) (-czConMatD N Ad Bd GU GX GT FT))
      (hypercubeMatrix (czGenIdx N gU gX gT)) := by rfl
@[simp, grind =] theorem czLiftedQPMatrix_apply (N : ℕ) (Ad : Matrix n n ℝ)
    (Bd : Matrix n m ℝ) (GU : Matrix m gU ℝ) (GX : Matrix n gX ℝ) (GT : Matrix n gT ℝ)
    (FT : Matrix cT gT ℝ)
    (i : (czEqIdx N n cT ⊕ czEqIdx N n cT) ⊕ (czGenIdx N gU gX gT ⊕ czGenIdx N gU gX gT))
    (j : czGenIdx N gU gX gT) : czLiftedQPMatrix N Ad Bd GU GX GT FT i j =
      Sum.elim (Sum.elim (fun r c ↦ czConMatD N Ad Bd GU GX GT FT r c)
        (fun r c ↦ -czConMatD N Ad Bd GU GX GT FT r c))
        (fun r c ↦ hypercubeMatrix (czGenIdx N gU gX gT) r c) i j := by
  rcases i with (i | i) | i <;> rfl

/-- Stacked right-hand side vector for `czLiftedQPMatrix`. -/
def czLiftedQPRHS (N : ℕ) (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ)
    (cU : m → ℝ) (cX : n → ℝ) (cTvec : n → ℝ) (θT : cT → ℝ) (x₀ : n → ℝ)
    (gU gX gT : Type*) :
    (czEqIdx N n cT ⊕ czEqIdx N n cT) ⊕ (czGenIdx N gU gX gT ⊕ czGenIdx N gU gX gT) → ℝ :=
  let rhs := czTheta1D N Ad Bd cU cX cTvec θT + czTheta2D N Ad cT *ᵥ x₀
  Sum.elim (Sum.elim rhs (-rhs)) 1
theorem czLiftedQPRHS_def (N : ℕ) (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ)
    (cU : m → ℝ) (cX : n → ℝ) (cTvec : n → ℝ) (θT : cT → ℝ) (x₀ : n → ℝ)
    (gU gX gT : Type*) : czLiftedQPRHS N Ad Bd cU cX cTvec θT x₀ gU gX gT =
      Sum.elim (Sum.elim (czTheta1D N Ad Bd cU cX cTvec θT + czTheta2D N Ad cT *ᵥ x₀)
        (-(czTheta1D N Ad Bd cU cX cTvec θT + czTheta2D N Ad cT *ᵥ x₀))) 1 := by rfl
@[simp, grind =] theorem czLiftedQPRHS_apply (N : ℕ) (Ad : Matrix n n ℝ)
    (Bd : Matrix n m ℝ) (cU : m → ℝ) (cX : n → ℝ) (cTvec : n → ℝ) (θT : cT → ℝ)
    (x₀ : n → ℝ) (gU gX gT : Type*)
    (i : (czEqIdx N n cT ⊕ czEqIdx N n cT) ⊕ (czGenIdx N gU gX gT ⊕ czGenIdx N gU gX gT)) :
    czLiftedQPRHS N Ad Bd cU cX cTvec θT x₀ gU gX gT i =
      Sum.elim (Sum.elim (czTheta1D N Ad Bd cU cX cTvec θT + czTheta2D N Ad cT *ᵥ x₀)
        (-(czTheta1D N Ad Bd cU cX cTvec θT + czTheta2D N Ad cT *ᵥ x₀))) 1 i := by rfl

section FintypeEquiv

variable [Fintype gU] [Fintype gX] [Fintype gT]

/-- **Lemma 3.1 (Global optimality equivalence)**: $\mathbf{u}^\star$ minimizes `mpqpObj` over
`czMpcFeasibleSet` iff $\mathbf{u}^\star = c_{\mathcal{D}} + G_{\mathcal{D}} \xi^\star$ for a
minimizer $\xi^\star$ of `czLiftedObj` over `czLiftedFeasibleSet`. -/
theorem isMinOn_mpqpObj_iff_exists_czGenerator {N : ℕ} {Ad : Matrix n n ℝ} {Bd : Matrix n m ℝ}
    {Qtilde : Matrix (Fin N × m) (Fin N × m) ℝ} (hQ : Qtilde.IsSymm)
    {Htilde : Matrix n (Fin N × m) ℝ} {cU : m → ℝ} {GU : Matrix m gU ℝ}
    {cX : n → ℝ} {GX : Matrix n gX ℝ} {cTvec : n → ℝ} {GT : Matrix n gT ℝ}
    {FT : Matrix cT gT ℝ} {θT : cT → ℝ} {x₀ : n → ℝ} {uStar : Fin N × m → ℝ} :
    (uStar ∈ czMpcFeasibleSet N Ad Bd cU GU cX GX cTvec GT FT θT x₀ ∧
        IsMinOn (mpqpObj Qtilde Htilde x₀)
          (czMpcFeasibleSet N Ad Bd cU GU cX GX cTvec GT FT θT x₀) uStar) ↔
      ∃ ξStar ∈ czLiftedFeasibleSet N Ad Bd cU GU cX GX cTvec GT FT θT x₀,
        IsMinOn (czLiftedObj N Qtilde Htilde cU GU x₀)
          (czLiftedFeasibleSet N Ad Bd cU GU cX GX cTvec GT FT θT x₀) ξStar ∧
        uStar = czCenterD N cU + czGenD N gX gT GU *ᵥ ξStar := by
  constructor
  · rintro ⟨hu_feas, hu_min⟩
    obtain ⟨ξStar, rfl, heq, hineq⟩ := mem_czMpcFeasibleSet_iff.mp hu_feas
    refine ⟨ξStar, ⟨heq, hineq⟩, fun ξ hξ ↦ ?_, rfl⟩
    change czLiftedObj N Qtilde Htilde cU GU x₀ ξStar ≤ czLiftedObj N Qtilde Htilde cU GU x₀ ξ
    rw [← mpqpObj_subst_czGenerator hQ Htilde cU GU x₀ ξStar,
      ← mpqpObj_subst_czGenerator hQ Htilde cU GU x₀ ξ]
    exact hu_min (mem_czMpcFeasibleSet_iff.mpr ⟨ξ, rfl, hξ.1, hξ.2⟩)
  · rintro ⟨ξStar, hξ_feas, hξ_min, rfl⟩
    refine ⟨mem_czMpcFeasibleSet_iff.mpr ⟨ξStar, rfl, hξ_feas.1, hξ_feas.2⟩, fun u hu ↦ ?_⟩
    obtain ⟨ξ, rfl, heq, hineq⟩ := mem_czMpcFeasibleSet_iff.mp hu
    change mpqpObj Qtilde Htilde x₀ (czCenterD N cU + czGenD N gX gT GU *ᵥ ξStar) ≤
      mpqpObj Qtilde Htilde x₀ (czCenterD N cU + czGenD N gX gT GU *ᵥ ξ)
    rw [mpqpObj_subst_czGenerator hQ Htilde cU GU x₀ ξStar,
      mpqpObj_subst_czGenerator hQ Htilde cU GU x₀ ξ]
    exact hξ_min ⟨heq, hineq⟩

/-- Equivalence between lifted constrained-zonotope feasibility and `Optimization.IsQPFeasible`. -/
theorem mem_czLiftedFeasibleSet_iff_isQPFeasible
    {N : ℕ} {Ad : Matrix n n ℝ} {Bd : Matrix n m ℝ}
    {cU : m → ℝ} {GU : Matrix m gU ℝ} {cX : n → ℝ} {GX : Matrix n gX ℝ}
    {cTvec : n → ℝ} {GT : Matrix n gT ℝ} {FT : Matrix cT gT ℝ} {θT : cT → ℝ}
    {x₀ : n → ℝ} {ξ : czGenIdx N gU gX gT → ℝ} :
    ξ ∈ czLiftedFeasibleSet N Ad Bd cU GU cX GX cTvec GT FT θT x₀ ↔
      Optimization.IsQPFeasible (czLiftedQPMatrix N Ad Bd GU GX GT FT)
        (czLiftedQPRHS N Ad Bd cU cX cTvec θT x₀ gU gX gT) ξ := by
  rw [mem_czLiftedFeasibleSet_iff, Optimization.isQPFeasible_iff, czLiftedQPMatrix_def,
    czLiftedQPRHS_def, funext_iff]
  refine ⟨fun ⟨heq, hineq⟩ x ↦ ?_, fun h ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · rcases x with (i | i) | j
    · have hi := heq i; simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hi
      simp only [fromRows_mulVec, Sum.elim_inl, Pi.add_apply]; linarith
    · have hi := heq i; simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hi
      simp only [fromRows_mulVec, Sum.elim_inl, Sum.elim_inr, neg_mulVec, Pi.neg_apply,
        neg_le_neg_iff, Pi.add_apply]; linarith
    · simpa using hineq j
  · have h1 := h (Sum.inl (Sum.inl i)); have h2 := h (Sum.inl (Sum.inr i))
    simp only [fromRows_mulVec, Sum.elim_inl, Sum.elim_inr, neg_mulVec, Pi.neg_apply,
      neg_le_neg_iff, Pi.add_apply] at h1 h2
    simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero]; linarith
  · simpa using h (Sum.inr j)

/-- Equivalence between lifted generator optimality and `Optimization.IsQPPrimalOpt`. -/
theorem isMinOn_mpqpObj_iff_exists_isQPPrimalOpt
    {N : ℕ} {Ad : Matrix n n ℝ} {Bd : Matrix n m ℝ}
    {Qtilde : Matrix (Fin N × m) (Fin N × m) ℝ} (hQ : Qtilde.IsSymm)
    {Htilde : Matrix n (Fin N × m) ℝ} {cU : m → ℝ} {GU : Matrix m gU ℝ}
    {cX : n → ℝ} {GX : Matrix n gX ℝ} {cTvec : n → ℝ} {GT : Matrix n gT ℝ}
    {FT : Matrix cT gT ℝ} {θT : cT → ℝ} {x₀ : n → ℝ} {uStar : Fin N × m → ℝ} :
    (uStar ∈ czMpcFeasibleSet N Ad Bd cU GU cX GX cTvec GT FT θT x₀ ∧
        IsMinOn (mpqpObj Qtilde Htilde x₀)
          (czMpcFeasibleSet N Ad Bd cU GU cX GX cTvec GT FT θT x₀) uStar) ↔
      ∃ ξStar, Optimization.IsQPPrimalOpt
          ((czGenD N gX gT GU)ᵀ * Qtilde * czGenD N gX gT GU)
          ((Qtilde * czGenD N gX gT GU)ᵀ *ᵥ czCenterD N cU +
            (Htilde * czGenD N gX gT GU)ᵀ *ᵥ x₀)
          (czLiftedQPMatrix N Ad Bd GU GX GT FT)
          (czLiftedQPRHS N Ad Bd cU cX cTvec θT x₀ gU gX gT) ξStar ∧
        uStar = czCenterD N cU + czGenD N gX gT GU *ᵥ ξStar := by
  let Hqp := (czGenD N gX gT GU)ᵀ * Qtilde * czGenD N gX gT GU
  let gqp := (Qtilde * czGenD N gX gT GU)ᵀ *ᵥ czCenterD N cU +
    (Htilde * czGenD N gX gT GU)ᵀ *ᵥ x₀
  let c₀ := x₀ ⬝ᵥ (Htilde *ᵥ czCenterD N cU) +
    (1 / 2 : ℝ) * (czCenterD N cU ⬝ᵥ (Qtilde *ᵥ czCenterD N cU))
  have hobj (ξ : czGenIdx N gU gX gT → ℝ) :
      czLiftedObj N Qtilde Htilde cU GU x₀ ξ = Optimization.qpObj Hqp gqp ξ + c₀ := by
    rw [czLiftedObj_def, Optimization.qpObj_def]; dsimp only [Hqp, gqp, c₀]
    rw [add_dotProduct, mulVec_transpose, mulVec_transpose, ← dotProduct_mulVec,
      ← dotProduct_mulVec]; ring
  rw [isMinOn_mpqpObj_iff_exists_czGenerator hQ]; simp only [← and_assoc]
  refine exists_congr fun ξStar ↦ and_congr_left fun _ ↦ ?_
  rw [Optimization.isQPPrimalOpt_iff_isMinOn]
  have hmem : ∀ ξ, ξ ∈ czLiftedFeasibleSet N Ad Bd cU GU cX GX cTvec GT FT θT x₀ ↔
      ξ ∈ Optimization.qpFeasibleSet (czLiftedQPMatrix N Ad Bd GU GX GT FT)
        (czLiftedQPRHS N Ad Bd cU cX cTvec θT x₀ gU gX gT) :=
    fun _ ↦ mem_czLiftedFeasibleSet_iff_isQPFeasible
  refine ⟨fun ⟨hξ, hmin⟩ ↦ ⟨(hmem ξStar).mp hξ, fun ξ hξ' ↦ ?_⟩,
    fun ⟨hξ, hmin⟩ ↦ ⟨(hmem ξStar).mpr hξ, fun ξ hξ' ↦ ?_⟩⟩
  · have hle : czLiftedObj N Qtilde Htilde cU GU x₀ ξStar ≤
        czLiftedObj N Qtilde Htilde cU GU x₀ ξ := hmin ((hmem ξ).mpr hξ')
    change Optimization.qpObj Hqp gqp ξStar ≤ Optimization.qpObj Hqp gqp ξ
    linarith [hobj ξStar, hobj ξ]
  · have hle : Optimization.qpObj Hqp gqp ξStar ≤ Optimization.qpObj Hqp gqp ξ :=
      hmin ((hmem ξ).mp hξ')
    change czLiftedObj N Qtilde Htilde cU GU x₀ ξStar ≤ czLiftedObj N Qtilde Htilde cU GU x₀ ξ
    linarith [hobj ξStar, hobj ξ]

end FintypeEquiv
end LiftedQPAndEquivalence

/-- **Sign discrepancy counterexample (Equations (18b) and (19))**: refutes the printed
$\theta_{2,\mathcal{D}}^{\mathrm{printed}} = [\tilde{A}_{[0:N]}^\top \; 0]^\top$ on a
non-degenerate $N = 1, n = 1, m = 1$ LTI system satisfying $Q \succeq 0$, $S \succ 0$, $R \succ 0$,
$\mathcal{X} = [0, 2]$, $\mathcal{U} = [-1, 1]$, and $\mathcal{T} = [-2, 2]$ at
$x_0 = 2 \in \mathcal{X}$. -/
theorem czTheta2DPrinted_sign_erratum_counterexample :
    ∃ (Ad Q S : Matrix (Fin 1) (Fin 1) ℝ) (Bd R : Matrix (Fin 1) (Fin 1) ℝ)
      (cU : Fin 1 → ℝ) (GU : Matrix (Fin 1) (Fin 1) ℝ)
      (cX : Fin 1 → ℝ) (GX : Matrix (Fin 1) (Fin 1) ℝ)
      (cTvec : Fin 1 → ℝ) (GT : Matrix (Fin 1) (Fin 1) ℝ)
      (FT : Matrix (Fin 1) (Fin 1) ℝ) (θT : Fin 1 → ℝ)
      (x₀ : Fin 1 → ℝ) (u : Fin 1 × Fin 1 → ℝ),
      Q.PosSemidef ∧ S.PosDef ∧ R.PosDef ∧
      WithLp.toLp 2 x₀ ∈ (CenteredZonotope.mk (WithLp.toLp 2 cX) GX).toSet ∧
      WithLp.toLp 2 (fun _ : Fin 1 ↦ u (0, 0)) ∈
        (CenteredZonotope.mk (WithLp.toLp 2 cU) GU).toSet ∧
      u ∈ czMpcFeasibleSet 1 Ad Bd cU GU cX GX cTvec GT FT θT x₀ ∧
      (∃ ξ, ξ ∈ czLiftedFeasibleSet 1 Ad Bd cU GU cX GX cTvec GT FT θT x₀) ∧
      ¬ ∃ ξ : czGenIdx 1 (Fin 1) (Fin 1) (Fin 1) → ℝ,
        czConMatD 1 Ad Bd GU GX GT FT *ᵥ ξ - czTheta1D 1 Ad Bd cU cX cTvec θT -
          czTheta2DPrinted 1 Ad (Fin 1) *ᵥ x₀ = 0 ∧
        hypercubeMatrix (czGenIdx 1 (Fin 1) (Fin 1) (Fin 1)) *ᵥ ξ - 1 ≤ 0 := by
  let Ad : Matrix (Fin 1) (Fin 1) ℝ := 1; let Bd : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Q : Matrix (Fin 1) (Fin 1) ℝ := 1; let S : Matrix (Fin 1) (Fin 1) ℝ := 1
  let R : Matrix (Fin 1) (Fin 1) ℝ := 1; let cU : Fin 1 → ℝ := 0
  let GU : Matrix (Fin 1) (Fin 1) ℝ := 1; let cX : Fin 1 → ℝ := 1
  let GX : Matrix (Fin 1) (Fin 1) ℝ := 1; let cTvec : Fin 1 → ℝ := 0
  let GT : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1; let FT : Matrix (Fin 1) (Fin 1) ℝ := 0
  let θT : Fin 1 → ℝ := 0; let x₀ : Fin 1 → ℝ := fun _ ↦ 2
  let u : Fin 1 × Fin 1 → ℝ := fun _ ↦ -1
  have hx₀ : WithLp.toLp 2 x₀ ∈ (CenteredZonotope.mk (WithLp.toLp 2 cX) GX).toSet := by
    rw [CenteredZonotope.mem_toSet_iff]; simp_rw [Convex.mem_unitBox_iff]
    exact ⟨fun _ ↦ 1, fun _ ↦ by norm_num, by ext i; simp [x₀, cX, GX]; norm_num⟩
  have hu_in_U : WithLp.toLp 2 (fun _ : Fin 1 ↦ u (0, 0)) ∈
      (CenteredZonotope.mk (WithLp.toLp 2 cU) GU).toSet := by
    rw [CenteredZonotope.mem_toSet_iff]; simp_rw [Convex.mem_unitBox_iff]
    exact ⟨fun _ ↦ -1, fun _ ↦ by norm_num, by ext i; simp [u, cU, GU]⟩
  have hu_feas : u ∈ czMpcFeasibleSet 1 Ad Bd cU GU cX GX cTvec GT FT θT x₀ := by
    rw [czMpcFeasibleSet_def]; simp only [Set.mem_ofPred_eq, CenteredZonotope.mem_toSet_iff,
      ConstrainedZonotope.mem_toSet_iff, Convex.mem_unitBox_iff]
    refine ⟨⟨fun _ ↦ 1, fun _ ↦ by norm_num, ?_⟩, ⟨fun _ ↦ -1, fun _ ↦ by norm_num, ?_⟩,
      ⟨fun _ ↦ 1 / 2, fun _ ↦ by norm_num, by simp [FT, θT], ?_⟩⟩
    · ext ⟨i, r⟩; fin_cases i; fin_cases r
      simp [Ad, Bd, cX, GX, x₀, u, mulVec, dotProduct, Fintype.sum_prod_type]; norm_num
    · ext ⟨i, r⟩; fin_cases i; fin_cases r; simp [cU, GU, u]
    · ext r; fin_cases r
      simp [Ad, Bd, cTvec, GT, x₀, u, mulVec, dotProduct, Fintype.sum_prod_type]; norm_num
  obtain ⟨ξ₀, _, hξ₀eq, hξ₀ineq⟩ := mem_czMpcFeasibleSet_iff.mp hu_feas
  refine ⟨Ad, Q, S, Bd, R, cU, GU, cX, GX, cTvec, GT, FT, θT, x₀, u, Matrix.PosSemidef.one,
    Matrix.PosDef.one, Matrix.PosDef.one, hx₀, hu_in_U, hu_feas, ⟨ξ₀, hξ₀eq, hξ₀ineq⟩, ?_⟩
  rintro ⟨ξ, heq, hineq⟩
  have hcube := (Convex.mem_unitBox_iff).mp
    (mem_unitBox_iff_hypercubeMatrix_mulVec_sub_one_le_zero.mpr hineq)
  have hrow := congr_fun heq (Sum.inl (Sum.inl (0, 0)))
  have hξ_eq : ξ = Sum.elim (Sum.elim ((ξ ∘ Sum.inl) ∘ Sum.inl) ((ξ ∘ Sum.inl) ∘ Sum.inr))
      (ξ ∘ Sum.inr) := by ext ((p | p) | p) <;> rfl
  rw [hξ_eq] at hrow
  simp only [Ad, Bd, cU, GU, cX, GX, x₀, Pi.sub_apply, czConMatD_mulVec_sumElim, Sum.elim_inl,
    czTheta1D_apply, mulVec, dotProduct, Fintype.sum_prod_type, Finset.univ_unique,
    Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, czTheta2DPrinted_apply,
    mpcStateMatrixStage_apply, Fin.val_zero, pow_zero, Matrix.one_apply_eq, one_mul,
    mpcInputMatrixStage_apply, lt_self_iff_false, ↓reduceIte, zero_mul, kronIdMat_apply,
    kronOnesVec_apply, sub_zero, Pi.one_apply, Pi.zero_apply, Function.comp_apply] at hrow
  linarith [(abs_le.mp (hcube (Sum.inl (Sum.inr (0, 0))))).1]

end CZMPCReformulation

/-! ### Benchmark four-state two-input LTI system (Section 6, Equation (71)) -/

section SimulationBenchmark

/-- State transition matrix $A \in \mathbb{R}^{4 \times 4}$ of the benchmark LTI system
(Equation (71)). -/
noncomputable def simMatrixA : Matrix (Fin 4) (Fin 4) ℝ :=
  !![84 / 100, 2 / 100, 0, -2 / 100; 1 / 100, 88 / 100, -3 / 100, -2 / 100;
     4 / 100, -8 / 100, 86 / 100, -2 / 100; -9 / 100, -2 / 100, -2 / 100, 88 / 100]
theorem simMatrixA_def : simMatrixA =
    !![84 / 100, 2 / 100, 0, -2 / 100; 1 / 100, 88 / 100, -3 / 100, -2 / 100;
       4 / 100, -8 / 100, 86 / 100, -2 / 100; -9 / 100, -2 / 100, -2 / 100, 88 / 100] := by rfl
@[simp, grind =] theorem simMatrixA_apply (i j : Fin 4) : simMatrixA i j =
    ![![84 / 100, 2 / 100, 0, -2 / 100], ![1 / 100, 88 / 100, -3 / 100, -2 / 100],
      ![4 / 100, -8 / 100, 86 / 100, -2 / 100],
      ![-9 / 100, -2 / 100, -2 / 100, 88 / 100]] i j := by rfl

/-- Input matrix $B \in \mathbb{R}^{4 \times 2}$ of the benchmark LTI system (Equation (71)). -/
noncomputable def simMatrixB : Matrix (Fin 4) (Fin 2) ℝ :=
  !![-10 / 100, 3 / 100; -7 / 100, -7 / 100; -27 / 100, 13 / 100; 1 / 100, 0]
theorem simMatrixB_def : simMatrixB =
    !![-10 / 100, 3 / 100; -7 / 100, -7 / 100; -27 / 100, 13 / 100; 1 / 100, 0] := by rfl
@[simp, grind =] theorem simMatrixB_apply (i : Fin 4) (j : Fin 2) : simMatrixB i j =
    ![![-10 / 100, 3 / 100], ![-7 / 100, -7 / 100],
      ![-27 / 100, 13 / 100], ![1 / 100, 0]] i j := by rfl

/-- Stage state weighting matrix $Q = I_4$ of the benchmark MPC problem. -/
def simQ : Matrix (Fin 4) (Fin 4) ℝ := 1
theorem simQ_def : simQ = 1 := by rfl
@[simp, grind =] theorem simQ_apply (i j : Fin 4) :
    simQ i j = if i = j then 1 else 0 := by simp only [simQ_def, Matrix.one_apply]

/-- Terminal state weighting matrix $S = I_4$ of the benchmark MPC problem. -/
def simS : Matrix (Fin 4) (Fin 4) ℝ := 1
theorem simS_def : simS = 1 := by rfl
@[simp, grind =] theorem simS_apply (i j : Fin 4) :
    simS i j = if i = j then 1 else 0 := by simp only [simS_def, Matrix.one_apply]

/-- Stage input weighting matrix $R = 0.1 \cdot I_2$ of the benchmark MPC problem. -/
noncomputable def simR : Matrix (Fin 2) (Fin 2) ℝ := (1 / 10 : ℝ) • 1
theorem simR_def : simR = (1 / 10 : ℝ) • 1 := by rfl
@[simp, grind =] theorem simR_apply (i j : Fin 2) :
    simR i j = if i = j then 1 / 10 else 0 := by
  simp only [simR_def, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- Positive semidefiniteness of `simQ`. -/
theorem simQ_posSemidef : simQ.PosSemidef := Matrix.PosSemidef.one
/-- Positive definiteness of `simS`. -/
theorem simS_posDef : simS.PosDef := Matrix.PosDef.one
/-- Positive definiteness of `simR`. -/
theorem simR_posDef : simR.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 10)
/-- Positive definiteness of the condensed MPC Hessian for the Section 6 benchmark system. -/
theorem simCondensedQ_posDef (N : ℕ) :
    (mpcCondensedQ N simMatrixA simMatrixB simQ simS simR).PosDef :=
  mpcCondensedQ_posDef N simMatrixA simMatrixB simQ_posSemidef simS_posDef.posSemidef simR_posDef

/-- State constraint zonotope $\{x \in \mathbb{R}^4 \mid |x| \le 10 \cdot \mathbf{1}_4\}$. -/
noncomputable def simStateZono : Convex.CenteredZonotope (Fin 4) (Fin 4) :=
  ⟨0, (10 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)⟩
theorem simStateZono_def :
    simStateZono = ⟨0, (10 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)⟩ := by rfl
@[simp, grind =] theorem simStateZono_center : simStateZono.center = 0 := by rfl
@[simp, grind =] theorem simStateZono_gen :
    simStateZono.gen = (10 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by rfl

/-- Input constraint zonotope $\{u \in \mathbb{R}^2 \mid |u| \le \mathbf{1}_2\}$. -/
def simInputZono : Convex.CenteredZonotope (Fin 2) (Fin 2) := ⟨0, (1 : Matrix (Fin 2) (Fin 2) ℝ)⟩
theorem simInputZono_def : simInputZono = ⟨0, (1 : Matrix (Fin 2) (Fin 2) ℝ)⟩ := by rfl
@[simp, grind =] theorem simInputZono_center : simInputZono.center = 0 := by rfl
@[simp, grind =] theorem simInputZono_gen :
    simInputZono.gen = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

/-- Membership characterization for `simStateZono`: $x \in \mathcal{X}$ iff $|x_i| \le 10$. -/
theorem mem_simStateZono_iff {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ simStateZono.toSet ↔ ∀ i : Fin 4, |x i| ≤ 10 := by
  have h : simStateZono = CenteredZonotope.hypercubeZonotope 0 10 := by ext <;> simp
  rw [h, CenteredZonotope.toSet_hypercubeZonotope 0 (by norm_num), Convex.mem_hypercubeSet_iff]
  simp

/-- Membership characterization for `simInputZono`: $u \in \mathcal{U}$ iff $|u_i| \le 1$. -/
theorem mem_simInputZono_iff {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ simInputZono.toSet ↔ ∀ i : Fin 2, |u i| ≤ 1 := by
  have h : simInputZono = CenteredZonotope.hypercubeZonotope 0 1 := by ext <;> simp
  rw [h, CenteredZonotope.toSet_hypercubeZonotope 0 zero_le_one, Convex.mem_hypercubeSet_iff]
  simp

/-- The zero control sequence $\mathbf{u} = 0$ is feasible for the benchmark LTI system
at $x_0 = 0$. -/
theorem zero_mem_simBenchmark_czMpcFeasibleSet (N : ℕ) :
    (0 : Fin N × Fin 2 → ℝ) ∈
      czMpcFeasibleSet N simMatrixA simMatrixB 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
        0 ((10 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))
        0 ((10 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))
        (0 : Matrix Empty (Fin 4) ℝ) 0 0 := by
  rw [czMpcFeasibleSet_def]; simp only [Set.mem_ofPred_eq, CenteredZonotope.mem_toSet_iff,
    ConstrainedZonotope.mem_toSet_iff, mulVec_zero, add_zero]
  refine ⟨⟨0, Convex.zero_mem_unitBox _, ?_⟩, ⟨0, Convex.zero_mem_unitBox _, ?_⟩,
    ⟨0, Convex.zero_mem_unitBox _, by simp, ?_⟩⟩
  · ext ⟨i, r⟩; simp
  · ext ⟨i, j⟩; simp
  · ext r; simp

/-- The zero lifted generator vector $\xi = 0$ belongs to `czLiftedFeasibleSet` at $x_0 = 0$. -/
theorem zero_mem_simBenchmark_czLiftedFeasibleSet (N : ℕ) :
    (0 : czGenIdx N (Fin 2) (Fin 4) (Fin 4) → ℝ) ∈
      czLiftedFeasibleSet N simMatrixA simMatrixB 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
        0 ((10 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))
        0 ((10 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))
        (0 : Matrix Empty (Fin 4) ℝ) 0 0 := by
  rw [mem_czLiftedFeasibleSet_iff]; refine ⟨?_, ?_⟩
  · rw [czTheta1D_def, mulVec_zero, mulVec_zero, sub_zero]
    have h0 : kronOnesVec N (0 : Fin 2 → ℝ) = 0 := by ext p; rfl
    rw [h0, mulVec_zero, sub_zero, sub_eq_zero]
    ext ((p | r) | k) <;> [rfl; rfl; exact Empty.elim k]
  · rw [← mem_unitBox_iff_hypercubeMatrix_mulVec_sub_one_le_zero]; exact Convex.zero_mem_unitBox _

end SimulationBenchmark

attribute [nolint defsWithUnderscore]
  mpcStateMatrixStage mpcStateMatrixTerminal mpcInputMatrixStage mpcInputMatrixTerminal
  mpcStateMatrixFull mpcInputMatrixFull kronOnesVec kronIdMat mpcCost mpcCondensedQ
  mpcCondensedH mpcCostConst mpqpObj czGenIdx czEqIdx czCenterD czGenD czConMatD
  czTheta1D czTheta2D czTheta2DPrinted czMpcFeasibleSet czLiftedFeasibleSet czLiftedObj
  czLiftedQPMatrix czLiftedQPRHS simMatrixA simMatrixB simQ simS simR simStateZono
  simInputZono

end Papers.arxiv_2511_02433
