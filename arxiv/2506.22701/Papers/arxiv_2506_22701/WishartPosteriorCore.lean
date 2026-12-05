module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi Jie Yu, "Lower bounds for trace
   estimation via Block Krylov and other methods", arXiv:2506.22701,
   https://arxiv.org/abs/2506.22701. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Block
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2506_22701.AdaptiveQuery

import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.SuccPred
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Probability.Distributions.MatrixNormal.Basic

/-!
# Recursive Householder Decomposition for the Wishart Posterior

Constructs the measurable recursive Householder orthogonalization (`postV`, `postY1`, `postY2`,
`postWtilde`) for orthonormal adaptive matrix-vector query protocols and establishes its
deterministic positive-definite block identity (`postData_block_eq`) together with the single-step
Gaussian invariance lemmas used in `Papers.«arxiv-2506.22701».WishartPosterior` to prove
Braverman et al. (2020) Lemma 3.4 (`\label{prop:wishart_posterior}`) in Shi Jie Yu,
*Lower bounds for trace estimation via Block Krylov and other methods* (`arXiv:2506.22701`).

## Main declarations

- `Papers.«arxiv-2506.22701».orthToZero`
- `Papers.«arxiv-2506.22701».inducedSubLift`
- `Papers.«arxiv-2506.22701».inducedSubProtocol`
- `Papers.«arxiv-2506.22701».postV`, `postY1`, `postY2`, `postWtilde`, `postWtilde_zero`
- `Papers.«arxiv-2506.22701».inducedSubLift_responsesUpTo`
- `Papers.«arxiv-2506.22701».postWtilde_succ_apply`
- `Papers.«arxiv-2506.22701».postData_block_eq`

## Source correspondence

- `main.tex` (`arXiv:2506.22701`, Section `\label{sec:wishart}`):
  recursive block decomposition underlying `\label{prop:wishart_posterior}`
  (Braverman et al. 2020, Lemma 3.4).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real Set
open scoped BigOperators ENNReal MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2506_22701

/-! ### 0. Shared measurability helpers -/

section MeasHelpers

private lemma measurable_dotProduct_fun {α : Type*} [MeasurableSpace α] {d : ℕ}
    {f g : α → Fin d → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a ↦ f a ⬝ᵥ g a := by
  simp only [dotProduct]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_pi_apply i).comp hf).mul ((measurable_pi_apply i).comp hg)

private lemma measurable_smul_vec_fun {α : Type*} [MeasurableSpace α] {d : ℕ}
    {c : α → ℝ} {v : α → Fin d → ℝ} (hc : Measurable c) (hv : Measurable v) :
    Measurable fun a ↦ c a • v a :=
  measurable_pi_iff.mpr fun i ↦ hc.mul ((measurable_pi_apply i).comp hv)

private lemma measurable_mulVec_fun {α : Type*} [MeasurableSpace α] {m n : ℕ}
    {M : α → Matrix (Fin m) (Fin n) ℝ} {v : α → Fin n → ℝ}
    (hM : Measurable M) (hv : Measurable v) :
    Measurable fun a ↦ M a *ᵥ v a := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    ((Matrix.measurable_apply (i := i) (j := j)).comp hM).mul ((measurable_pi_apply j).comp hv)

private lemma measurable_snoc_fun {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {k : ℕ}
    {f : α → Fin k → β} {g : α → β} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a ↦ (Fin.snoc (f a) (g a) : Fin (k + 1) → β) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  induction i using Fin.lastCases with
  | last =>
    simpa only [Fin.snoc_last] using hg
  | cast j =>
    change Measurable fun a ↦ (Fin.snoc (f a) (g a) : Fin (k + 1) → β) j.castSucc
    simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp hf

private lemma measurable_cons_fun {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {k : ℕ}
    {g : α → β} {f : α → Fin k → β} (hg : Measurable g) (hf : Measurable f) :
    Measurable fun a ↦ (Fin.cons (g a) (f a) : Fin (k + 1) → β) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  induction i using Fin.cases with
  | zero =>
    simpa only [Fin.cons_zero] using hg
  | succ j =>
    change Measurable fun a ↦ (Fin.cons (g a) (f a) : Fin (k + 1) → β) j.succ
    simp only [Fin.cons_succ]
    exact (measurable_pi_apply j).comp hf

private lemma measurable_finInit {β : Type*} [MeasurableSpace β] {k : ℕ} :
    Measurable (Fin.init : (Fin (k + 1) → β) → (Fin k → β)) :=
  measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc

end MeasHelpers


/-! ### 3. Wishart Posterior Decomposition (`\label{prop:wishart_posterior}`) -/

section WishartHelpers

/-- Orthogonal Householder matrix mapping `x` to `(‖x‖, 0, …, 0)`. -/
def orthToZero {m : ℕ} (x : Fin (m + 1) → ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  let H := Matrix.householder (Matrix.householderElimVec 0 (WithLp.toLp 2 x))
  Matrix.diagonal (Fin.cases (-Matrix.householderPhase (x 0)) (fun _ ↦ (1 : ℝ))) * H

private lemma householderPhase_sq (r : ℝ) : (Matrix.householderPhase r) ^ 2 = 1 := by
  have h1 : ‖Matrix.householderPhase r‖ = 1 := Matrix.norm_householderPhase r
  rw [Real.norm_eq_abs] at h1
  have h2 := congrArg (fun t : ℝ ↦ t ^ 2) h1
  simpa [sq_abs] using h2

/-- Orthogonality `orthToZero x * (orthToZero x)ᵀ = 1`. -/
lemma orthToZero_mul_transpose {m : ℕ} (x : Fin (m + 1) → ℝ) :
    orthToZero x * (orthToZero x)ᵀ = 1 := by
  dsimp only [orthToZero]
  set H := Matrix.householder (Matrix.householderElimVec 0 (WithLp.toLp 2 x))
  set D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.diagonal (Fin.cases (-Matrix.householderPhase (x 0)) (fun _ ↦ (1 : ℝ)))
  have hD : D * Dᵀ = 1 := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin (m + 1)) (α := ℝ) with i
    cases i using Fin.cases with
    | zero => simpa [sq] using householderPhase_sq (x 0)
    | succ _ => simp
  have hH : H * Hᵀ = 1 := by
    have hc : Hᴴ = H := Matrix.conjTranspose_householder _
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hc
    rw [hc]; exact Matrix.householder_mul_self _
  calc (D * H) * (D * H)ᵀ = D * (H * Hᵀ) * Dᵀ := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hH, Matrix.mul_one, hD]

/-- Left orthogonality `(orthToZero x)ᵀ * orthToZero x = 1`. -/
lemma transpose_mul_orthToZero {m : ℕ} (x : Fin (m + 1) → ℝ) :
    (orthToZero x)ᵀ * orthToZero x = 1 :=
  mul_eq_one_comm.mp (orthToZero_mul_transpose x)

/-- Action of `orthToZero x` on `x`. -/
lemma orthToZero_mulVec {m : ℕ} (x : Fin (m + 1) → ℝ) :
    orthToZero x *ᵥ x = Pi.single 0 (Real.sqrt (x ⬝ᵥ x)) := by
  dsimp only [orthToZero]
  set xL : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 x
  set H := Matrix.householder (Matrix.householderElimVec 0 xL)
  set ω := -Matrix.householderPhase (x 0)
  set D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.diagonal (Fin.cases ω (fun _ ↦ (1 : ℝ)))
  have hHx : H *ᵥ x = (ω * ‖xL‖) • Pi.single 0 1 := by
    have h0 := congrArg WithLp.ofLp (Matrix.householder_householderElimVec_toEuclideanLin 0 xL)
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.householderTarget_def] at h0
    simpa [H, xL, ω, WithLp.ofLp_smul] using h0
  have hnorm : ‖xL‖ = Real.sqrt (x ⬝ᵥ x) := by
    rw [EuclideanSpace.norm_eq]; simp [xL, dotProduct, Real.norm_eq_abs, sq]
  rw [← Matrix.mulVec_mulVec, hHx]
  ext i; cases i using Fin.cases with
  | zero =>
    simp only [D, Matrix.mulVec_diagonal, Fin.cases_zero, Pi.smul_apply, Pi.single_eq_same,
      smul_eq_mul, mul_one, ω, hnorm]
    have hsq := householderPhase_sq (x 0)
    calc -Matrix.householderPhase (x 0) * (-Matrix.householderPhase (x 0) * Real.sqrt (x ⬝ᵥ x))
        = (Matrix.householderPhase (x 0)) ^ 2 * Real.sqrt (x ⬝ᵥ x) := by ring
      _ = Real.sqrt (x ⬝ᵥ x) := by rw [hsq, one_mul]
  | succ j => simp [D, Matrix.mulVec_diagonal]

private lemma orthToZero_row0 {m : ℕ} {u : Fin (m + 1) → ℝ} (hu : u ⬝ᵥ u = 1) (j : Fin (m + 1)) :
    orthToZero u 0 j = u j := by
  have hmul : ((orthToZero u)ᵀ * orthToZero u) *ᵥ u = u := by
    rw [transpose_mul_orthToZero u, Matrix.one_mulVec]
  have heq : (orthToZero u)ᵀ *ᵥ Pi.single 0 1 = u := by
    have h1 := orthToZero_mulVec u
    rw [hu, Real.sqrt_one] at h1
    rwa [← Matrix.mulVec_mulVec, h1] at hmul
  simpa [Matrix.mulVec_single, Matrix.transpose_apply] using congrFun heq j

/-- Measurability of `orthToZero`. -/
lemma measurable_orthToZero {m : ℕ} : Measurable (orthToZero (m := m)) := by
  classical
  have hxL : Measurable (fun x : Fin (m + 1) → ℝ ↦
      (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin (m + 1)))) := WithLp.measurable_toLp 2 _
  have hphase : Measurable (fun x : Fin (m + 1) → ℝ ↦ Matrix.householderPhase (x 0)) := by
    have hx0 : Measurable (fun x : Fin (m + 1) → ℝ ↦ x 0) := measurable_pi_apply 0
    have hpeq : (fun x : Fin (m + 1) → ℝ ↦ Matrix.householderPhase (x 0)) =
        fun x ↦ if x 0 = 0 then 1 else x 0 / ‖x 0‖ :=
      funext fun x ↦ Matrix.householderPhase_def _
    rw [hpeq]
    exact Measurable.ite (measurableSet_eq_fun hx0 measurable_const) measurable_const
      (hx0.div hx0.norm)
  have hD : Measurable (fun x : Fin (m + 1) → ℝ ↦
      Matrix.diagonal (Fin.cases (-Matrix.householderPhase (x 0)) (fun _ : Fin m ↦ (1 : ℝ)))) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    change Measurable fun x : Fin (m + 1) → ℝ ↦
      Matrix.diagonal (Fin.cases (-Matrix.householderPhase (x 0)) (fun _ : Fin m ↦ (1 : ℝ))) i j
    cases i using Fin.cases with
    | zero =>
      by_cases hj : (0 : Fin (m + 1)) = j
      · subst hj
        simp only [Matrix.diagonal_apply_eq, Fin.cases_zero]; exact hphase.neg
      · simp [Matrix.diagonal_apply_ne _ hj]
    | succ i' =>
      by_cases hj : i'.succ = j
      · subst hj; simp
      · simp [Matrix.diagonal_apply_ne _ hj]
  have hv : Measurable (fun x : Fin (m + 1) → ℝ ↦
      Matrix.householderElimVec 0 (WithLp.toLp 2 x)) := by
    rw [show (fun x : Fin (m + 1) → ℝ ↦ Matrix.householderElimVec 0 (WithLp.toLp 2 x)) =
        fun x ↦ WithLp.toLp 2 x - (-Matrix.householderPhase (x 0) * ‖WithLp.toLp 2 x‖) •
          (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 1))) from funext fun x ↦ by
      rw [Matrix.householderElimVec_def, Matrix.householderTarget_def]; rfl]
    exact hxL.sub (((measurable_neg.comp hphase).mul hxL.norm).smul_const _)
  have hH : Measurable (fun x : Fin (m + 1) → ℝ ↦
      Matrix.householder (Matrix.householderElimVec 0 (WithLp.toLp 2 x))) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    have hvi := ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)).comp hv
    have hvj := ((measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 _)).comp hv
    rw [show (fun x : Fin (m + 1) → ℝ ↦
          Matrix.householder (Matrix.householderElimVec 0 (WithLp.toLp 2 x)) i j) =
        fun x ↦ if Matrix.householderElimVec 0 (WithLp.toLp 2 x) = 0
          then (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j
          else (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j -
            (2 / ‖Matrix.householderElimVec 0 (WithLp.toLp 2 x)‖ ^ 2 : ℝ) •
              ((Matrix.householderElimVec 0 (WithLp.toLp 2 x)).ofLp i *
                star ((Matrix.householderElimVec 0 (WithLp.toLp 2 x)).ofLp j)) from
      funext fun x ↦ Matrix.householder_apply _ i j]
    exact Measurable.ite (measurableSet_eq_fun hv measurable_const) measurable_const
      (measurable_const.sub ((measurable_const.div (hv.norm.pow_const 2)).mul (hvi.mul hvj)))
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  change Measurable fun x : Fin (m + 1) → ℝ ↦
    (Matrix.diagonal (Fin.cases (-Matrix.householderPhase (x 0)) (fun _ : Fin m ↦ (1 : ℝ))) *
      Matrix.householder (Matrix.householderElimVec 0 (WithLp.toLp 2 x))) i j
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    ((Matrix.measurable_apply (i := i) (j := k)).comp hD).mul
      ((Matrix.measurable_apply (i := k) (j := j)).comp hH)

private lemma measurePreserving_mul_right_stdGaussianMatrix' {m n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q * Qᵀ = 1) :
    MeasurePreserving (fun G : Matrix (Fin m) (Fin n) ℝ ↦ G * Q)
      (TauCeti.Probability.stdGaussianMatrix m n) (TauCeti.Probability.stdGaussianMatrix m n) :=
  TauCeti.Probability.measurePreserving_mul_right_stdGaussianMatrix (mul_eq_one_comm.mp hQ)

/-- Left orthogonal invariance of `stdGaussianMatrix`. -/
lemma measurePreserving_mul_left_stdGaussianMatrix' {m n : ℕ}
    {U : Matrix (Fin m) (Fin m) ℝ} (hU : U * Uᵀ = 1) :
    MeasurePreserving (fun G : Matrix (Fin m) (Fin n) ℝ ↦ U * G)
      (TauCeti.Probability.stdGaussianMatrix m n) (TauCeti.Probability.stdGaussianMatrix m n) :=
  TauCeti.Probability.measurePreserving_mul_left_stdGaussianMatrix (mul_eq_one_comm.mp hU)

/-- Splitting row `0` from the remaining rows of `stdGaussianMatrix` is measure-preserving. -/
lemma map_splitRow0_stdGaussianMatrix {m k : ℕ} :
    MeasurePreserving
      (fun G : Matrix (Fin (m + 1)) (Fin k) ℝ ↦
        ((fun j : Fin k ↦ G 0 j), G.submatrix Fin.succ id))
      (TauCeti.Probability.stdGaussianMatrix (m + 1) k)
      ((Measure.pi fun _ : Fin k ↦ gaussianReal 0 1).prod
        (TauCeti.Probability.stdGaussianMatrix m k)) := by
  let P0 : Fin (m + 1) × Fin k ≃ Fin k ⊕ (Fin m × Fin k) :=
    { toFun := fun p ↦ Fin.cases (Sum.inl p.2) (fun i' ↦ Sum.inr (i', p.2)) p.1
      invFun := Sum.elim (fun j ↦ (0, j)) (fun q ↦ (q.1.succ, q.2))
      left_inv := fun ⟨i, j⟩ ↦ by cases i using Fin.cases <;> rfl
      right_inv := fun s ↦ by cases s with | inl j => rfl | inr q => rfl }
  let g₁ := TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix (m + 1) k
  let g₂ := MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : Fin k ⊕ (Fin m × Fin k) ↦ gaussianReal 0 1) P0
  let g₃ := MeasureTheory.measurePreserving_sumPiEquivProdPi
    (fun _ : Fin k ⊕ (Fin m × Fin k) ↦ gaussianReal 0 1)
  let g₄ := (MeasurePreserving.id (Measure.pi fun _ : Fin k ↦ gaussianReal 0 1)).prod
    (TauCeti.Probability.measurePreserving_of_pi_stdGaussianMatrix m k)
  have hcomp := g₄.comp (g₃.comp (g₂.comp g₁))
  convert hcomp using 1
  funext G; refine Prod.ext ?_ ?_ <;> [ext j; ext i j] <;>
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft,
      MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi, P0]

/-- Splitting column `0` from the remaining columns of `stdGaussianMatrix` is measure-preserving. -/
lemma map_splitCol0_stdGaussianMatrix {m k : ℕ} :
    MeasurePreserving
      (fun G : Matrix (Fin m) (Fin (k + 1)) ℝ ↦
        ((fun i : Fin m ↦ G i 0), G.submatrix id Fin.succ))
      (TauCeti.Probability.stdGaussianMatrix m (k + 1))
      ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
        (TauCeti.Probability.stdGaussianMatrix m k)) := by
  have htr : MeasurePreserving (Matrix.transpose : Matrix (Fin m) (Fin (k + 1)) ℝ →
      Matrix (Fin (k + 1)) (Fin m) ℝ)
      (TauCeti.Probability.stdGaussianMatrix m (k + 1))
      (TauCeti.Probability.stdGaussianMatrix (k + 1) m) :=
    ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
        Matrix.measurable_apply (i := j) (j := i),
      TauCeti.Probability.map_transpose_stdGaussianMatrix m (k + 1)⟩
  have hprod : MeasurePreserving
      (fun p : (Fin m → ℝ) × Matrix (Fin k) (Fin m) ℝ ↦ (p.1, p.2ᵀ))
      ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
        (TauCeti.Probability.stdGaussianMatrix k m))
      ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
        (TauCeti.Probability.stdGaussianMatrix m k)) :=
    (MeasurePreserving.id _).prod
      ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
          Matrix.measurable_apply (i := j) (j := i),
        TauCeti.Probability.map_transpose_stdGaussianMatrix k m⟩
  exact hprod.comp (map_splitRow0_stdGaussianMatrix.comp htr)

/-- Right multiplication of an independent Gaussian matrix by an `α`-measurable orthogonal matrix
preserves the product measure. -/
lemma measurePreserving_prod_rightOrth_stdGaussianMatrix
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {m k : ℕ} (Q : α → Matrix (Fin k) (Fin k) ℝ)
    (hQm : Measurable Q) (hQ : ∀ a, Q a * (Q a)ᵀ = 1) :
    MeasurePreserving (fun p : α × Matrix (Fin m) (Fin k) ℝ ↦ (p.1, p.2 * Q p.1))
      (μ.prod (TauCeti.Probability.stdGaussianMatrix m k))
      (μ.prod (TauCeti.Probability.stdGaussianMatrix m k)) := by
  let f : α × Matrix (Fin m) (Fin k) ℝ → α × Matrix (Fin m) (Fin k) ℝ :=
    fun p ↦ (p.1, p.2 * Q p.1)
  have hf : Measurable f := by
    refine measurable_fst.prodMk (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_)
    change Measurable fun p : α × Matrix (Fin m) (Fin k) ℝ ↦ ∑ r : Fin k, p.2 i r * Q p.1 r j
    exact Finset.measurable_sum Finset.univ fun r _ ↦
      ((Matrix.measurable_apply (i := i) (j := r)).comp measurable_snd).mul
        (((Matrix.measurable_apply (i := r) (j := j)).comp hQm).comp measurable_fst)
  refine ⟨hf, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hf hs, MeasureTheory.Measure.prod_apply hs,
    MeasureTheory.Measure.prod_apply (hs.preimage hf)]
  refine lintegral_congr fun a ↦ ?_
  have hmp := measurePreserving_mul_right_stdGaussianMatrix' (m := m) (hQ a)
  have hpre : Prod.mk a ⁻¹' (f ⁻¹' s) = (fun G ↦ G * Q a) ⁻¹' (Prod.mk a ⁻¹' s) := rfl
  rw [hpre]
  have hs_a : MeasurableSet (Prod.mk a ⁻¹' s) := hs.preimage (measurable_const.prodMk measurable_id)
  rw [← Measure.map_apply hmp.measurable hs_a, hmp.map_eq]

end WishartHelpers

section WishartDecomposition

private def split1Equiv (k : ℕ) : Fin 1 ⊕ Fin k ≃ Fin (k + 1) :=
  { toFun := Sum.elim (fun _ ↦ 0) Fin.succ
    invFun := Fin.cases (Sum.inl 0) Sum.inr
    left_inv := fun s ↦ by cases s with | inl i => fin_cases i; rfl | inr j => rfl
    right_inv := fun i ↦ by cases i using Fin.cases <;> rfl }

/-- Equivalence splitting `Fin m` into `Fin n ⊕ Fin (m - n)` for `n ≤ m`. -/
def splitAddEquiv (n m : ℕ) (hn : n ≤ m) : Fin n ⊕ Fin (m - n) ≃ Fin m :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))

/-- Definitional unfolding of `splitAddEquiv`. -/
lemma splitAddEquiv_def (n m : ℕ) (hn : n ≤ m) :
    splitAddEquiv n m hn = finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn)) := by
  unfold splitAddEquiv; rfl

/-- Lifts a length-`r` reduced response history to a length-`(r + 1)` response history of `P`. -/
def inducedSubLift {m n : ℕ} (P : AdaptiveQueryProtocol (m + 1) (n + 1))
    (V₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (a₀ : ℝ) (y₀ : Fin m → ℝ) :
    ∀ r : ℕ, r ≤ n → (Fin r → Fin m → ℝ) → (Fin (r + 1) → Fin (m + 1) → ℝ)
  | 0, _, _ => fun _ ↦ V₀ᵀ *ᵥ Fin.cons (a₀ ^ 2) (a₀ • y₀)
  | r + 1, hr, hist =>
    let prev := inducedSubLift P V₀ a₀ y₀ r (Nat.le_of_succ_le hr) (Fin.init hist)
    let qr := P.query ⟨r + 1, Nat.succ_lt_succ hr⟩ prev
    let vr : Fin m → ℝ := fun i ↦ (V₀ *ᵥ qr) i.succ
    let cr : ℝ := y₀ ⬝ᵥ vr
    Fin.snoc prev (V₀ᵀ *ᵥ Fin.cons (a₀ * cr) (cr • y₀ + hist (Fin.last r)))

private lemma inducedSubLift_castLE {m n : ℕ} (P : AdaptiveQueryProtocol (m + 1) (n + 1))
    (V₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (a₀ : ℝ) (y₀ : Fin m → ℝ) :
    ∀ {r₁ r₂ : ℕ} (h12 : r₁ ≤ r₂) (hr₂ : r₂ ≤ n) (hist : Fin r₂ → Fin m → ℝ) (i : Fin (r₁ + 1)),
      inducedSubLift P V₀ a₀ y₀ r₂ hr₂ hist ⟨i.1, by omega⟩ =
        inducedSubLift P V₀ a₀ y₀ r₁ (le_trans h12 hr₂)
          (fun j : Fin r₁ ↦ hist ⟨j.1, lt_of_lt_of_le j.2 h12⟩) i
  | r₁, 0, h12, _, _, i => by
    have hr1 : r₁ = 0 := Nat.eq_zero_of_le_zero h12
    subst hr1; rfl
  | r₁, r₂ + 1, h12, hr₂, hist, i => by
    by_cases hlt : r₁ ≤ r₂
    · have hi : i.1 < r₂ + 1 := by omega
      have hcast : (⟨i.1, by omega⟩ : Fin (r₂ + 2)) = Fin.castSucc ⟨i.1, hi⟩ := rfl
      rw [inducedSubLift, hcast, Fin.snoc_castSucc]
      exact inducedSubLift_castLE P V₀ a₀ y₀ hlt (Nat.le_of_succ_le hr₂) (Fin.init hist) i
    · have heq : r₁ = r₂ + 1 := by omega
      subst heq; rfl

/-- Parameterized measurability of `inducedSubLift`. -/
lemma measurable_inducedSubLift {α : Type*} [MeasurableSpace α] {m n : ℕ}
    (P : α → AdaptiveQueryProtocol (m + 1) (n + 1))
    (hP : ∀ k : Fin (n + 1),
      Measurable (fun p : α × (Fin k.1 → Fin (m + 1) → ℝ) ↦ (P p.1).query k p.2))
    {V₀ : α → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {a₀ : α → ℝ} {y₀ : α → Fin m → ℝ}
    (hV : Measurable V₀) (ha : Measurable a₀) (hy : Measurable y₀) :
    ∀ (r : ℕ) (hr : r ≤ n) {hist : α → Fin r → Fin m → ℝ}, Measurable hist →
      Measurable fun a ↦ inducedSubLift (P a) (V₀ a) (a₀ a) (y₀ a) r hr (hist a)
  | 0, _, _, _ => by
    have hVt : Measurable fun a ↦ (V₀ a)ᵀ := measurable_pi_iff.mpr fun i ↦
      measurable_pi_iff.mpr fun j ↦ (Matrix.measurable_apply (i := j) (j := i)).comp hV
    exact measurable_pi_iff.mpr fun _ ↦ measurable_mulVec_fun hVt
      (measurable_cons_fun (ha.pow_const 2) (measurable_smul_vec_fun ha hy))
  | r + 1, hr, hist, hhist => by
    have hVt : Measurable fun a ↦ (V₀ a)ᵀ := measurable_pi_iff.mpr fun i ↦
      measurable_pi_iff.mpr fun j ↦ (Matrix.measurable_apply (i := j) (j := i)).comp hV
    have hprev := measurable_inducedSubLift P hP hV ha hy r (Nat.le_of_succ_le hr)
      (measurable_finInit.comp hhist)
    have hqr := (hP ⟨r + 1, Nat.succ_lt_succ hr⟩).comp (measurable_id.prodMk hprev)
    have hvr : Measurable fun a (i : Fin m) ↦ (V₀ a *ᵥ (P a).query ⟨r + 1, Nat.succ_lt_succ hr⟩
        (inducedSubLift (P a) (V₀ a) (a₀ a) (y₀ a) r (Nat.le_of_succ_le hr) (Fin.init (hist a))))
        i.succ :=
      measurable_pi_iff.mpr fun i ↦
        (measurable_pi_apply i.succ).comp (measurable_mulVec_fun hV hqr)
    have hcr := measurable_dotProduct_fun hy hvr
    have hlast := (measurable_pi_apply (Fin.last r)).comp hhist
    have hnew := measurable_mulVec_fun hVt
      (measurable_cons_fun (ha.mul hcr) ((measurable_smul_vec_fun hcr hy).add hlast))
    exact measurable_snoc_fun hprev hnew

/-- Induced `n`-query sub-protocol on the `m`-dimensional orthogonal complement after one step. -/
def inducedSubProtocol {m n : ℕ} (u₀ : Fin (m + 1) → ℝ) (a₀ : ℝ) (y₀ : Fin m → ℝ)
    (P : AdaptiveQueryProtocol (m + 1) (n + 1)) : AdaptiveQueryProtocol m n where
  query k hist :=
    let V₀ := orthToZero u₀
    fun i : Fin m ↦ (V₀ *ᵥ P.query k.succ (inducedSubLift P V₀ a₀ y₀ k.1 k.2.le hist)) i.succ
  measurable_query k := by
    let V₀ := orthToZero u₀
    have hlift := measurable_inducedSubLift (fun _ : Fin k.1 → Fin m → ℝ ↦ P)
      (fun j ↦ (P.measurable_query j).comp measurable_snd)
      (measurable_const (a := V₀)) (measurable_const (a := a₀)) (measurable_const (a := y₀))
      k.1 k.2.le measurable_id
    have hq := (P.measurable_query k.succ).comp hlift
    exact measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.succ).comp
      ((measurable_mulVec_fun (measurable_const (a := V₀)) measurable_id).comp hq)

/-- If `P` is orthonormal with first query `u₀`, then `inducedSubProtocol` is orthonormal. -/
lemma inducedSubProtocol_isOrthonormal {m n : ℕ} {u₀ : Fin (m + 1) → ℝ}
    (hu₀ : u₀ ⬝ᵥ u₀ = 1) (a₀ : ℝ) (y₀ : Fin m → ℝ)
    {P : AdaptiveQueryProtocol (m + 1) (n + 1)} (hu0 : P.query 0 Fin.elim0 = u₀)
    (hP : P.IsOrthonormal) :
    (inducedSubProtocol u₀ a₀ y₀ P).IsOrthonormal := by
  rw [AdaptiveQueryProtocol.isOrthonormal_iff] at hP ⊢
  intro k hist
  let V₀ := orthToZero u₀
  have hVtV : V₀ᵀ * V₀ = 1 := transpose_mul_orthToZero u₀
  have hV₀q_0 : ∀ (kr : Fin (n + 1)) (hkr0 : 0 < kr.1) (hr : Fin (kr.1 - 1) → Fin m → ℝ),
      (V₀ *ᵥ P.query kr
        (fun i ↦ inducedSubLift P V₀ a₀ y₀ (kr.1 - 1) (by omega) hr ⟨i.1, by omega⟩)) 0 = 0 := by
    intro kr hkr0 hr
    have horth0 := (hP kr (fun i ↦ inducedSubLift P V₀ a₀ y₀ (kr.1 - 1) (by omega) hr
      ⟨i.1, by omega⟩)).2 ⟨0, hkr0⟩
    have hq0 : P.query ⟨0, Nat.lt_trans hkr0 kr.2⟩
        (fun i : Fin 0 ↦ inducedSubLift P V₀ a₀ y₀ (kr.1 - 1) (by omega) hr ⟨i.1, by omega⟩) =
        u₀ := by
      refine Eq.trans ?_ hu0
      congr 1
      funext i
      exact Fin.elim0 i
    rw [hq0] at horth0
    have hrow : V₀ 0 = u₀ := funext (orthToZero_row0 hu₀)
    simpa [Matrix.mulVec, dotProduct, hrow, mul_comm] using horth0
  have hdot_lift : ∀ (v w : Fin (m + 1) → ℝ),
      (V₀ *ᵥ v) 0 = 0 → (V₀ *ᵥ w) 0 = 0 →
      (fun i : Fin m ↦ (V₀ *ᵥ v) i.succ) ⬝ᵥ (fun i : Fin m ↦ (V₀ *ᵥ w) i.succ) = v ⬝ᵥ w := by
    intro v w hv0 hw0
    have h1 : (V₀ *ᵥ v) ⬝ᵥ (V₀ *ᵥ w) = v ⬝ᵥ w := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        hVtV, Matrix.one_mulVec]
    simpa [dotProduct, Fin.sum_univ_succ, hv0, zero_mul, zero_add] using h1
  let q := P.query k.succ (inducedSubLift P V₀ a₀ y₀ k.1 k.2.le hist)
  have hq0 : (V₀ *ᵥ q) 0 = 0 := hV₀q_0 k.succ (Nat.succ_pos k.1) hist
  refine ⟨?_, fun j ↦ ?_⟩
  · change (fun i : Fin m ↦ (V₀ *ᵥ q) i.succ) ⬝ᵥ (fun i : Fin m ↦ (V₀ *ᵥ q) i.succ) = 1
    rw [hdot_lift q q hq0 hq0]; exact (hP k.succ (inducedSubLift P V₀ a₀ y₀ k.1 k.2.le hist)).1
  · let hpref : Fin j.1 → Fin m → ℝ := fun i ↦ hist ⟨i.1, lt_trans i.2 j.2⟩
    let qj := P.query ⟨j.1 + 1, lt_trans (Nat.succ_lt_succ j.2) k.succ.2⟩
      (inducedSubLift P V₀ a₀ y₀ j.1 (lt_trans j.2 k.2).le hpref)
    have hqj0 : (V₀ *ᵥ qj) 0 = 0 :=
      hV₀q_0 ⟨j.1 + 1, lt_trans (Nat.succ_lt_succ j.2) k.succ.2⟩ (Nat.succ_pos j.1) hpref
    have hj_lt : j.1 + 1 < k.succ.1 := Nat.succ_lt_succ j.2
    have horth := (hP k.succ (inducedSubLift P V₀ a₀ y₀ k.1 k.2.le hist)).2 ⟨j.1 + 1, hj_lt⟩
    have heq_hist : (fun i : Fin (j.1 + 1) ↦
        inducedSubLift P V₀ a₀ y₀ k.1 k.2.le hist ⟨i.1, lt_trans i.2 hj_lt⟩) =
        inducedSubLift P V₀ a₀ y₀ j.1 (lt_trans j.2 k.2).le hpref :=
      funext fun r ↦ inducedSubLift_castLE P V₀ a₀ y₀ j.2.le k.2.le hist r
    change (fun i : Fin m ↦ (V₀ *ᵥ q) i.succ) ⬝ᵥ (fun i : Fin m ↦ (V₀ *ᵥ qj) i.succ) = 0
    rw [hdot_lift q qj hq0 hqj0]
    simpa [q, qj, heq_hist] using horth

private def postStepA0 {m : ℕ} (u₀ t0 : Fin (m + 1) → ℝ) : ℝ :=
  Real.sqrt (max (u₀ ⬝ᵥ t0) 0)

private def postStepY0 {m : ℕ} (V₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (a₀ : ℝ) (t0 : Fin (m + 1) → ℝ) : Fin m → ℝ :=
  if a₀ = 0 then 0 else fun i ↦ a₀⁻¹ * (V₀ *ᵥ t0) i.succ

private def postStepTrem {m n : ℕ} (P : AdaptiveQueryProtocol (m + 1) (n + 1))
    (V₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (y₀ : Fin m → ℝ) (t : Fin (n + 1) → Fin (m + 1) → ℝ) : Fin n → Fin m → ℝ :=
  fun j ↦
    let qj := P.query j.succ (fun r : Fin (j.1 + 1) ↦ t ⟨r.1, lt_trans r.2 j.succ.2⟩)
    let cj := y₀ ⬝ᵥ fun r : Fin m ↦ (V₀ *ᵥ qj) r.succ
    fun i ↦ (V₀ *ᵥ t j.succ) i.succ - cj * y₀ i

private lemma measurable_postStepA0 {α : Type*} [MeasurableSpace α] {m : ℕ}
    {u₀ t0 : α → Fin (m + 1) → ℝ} (hu : Measurable u₀) (ht : Measurable t0) :
    Measurable fun a ↦ postStepA0 (u₀ a) (t0 a) :=
  ((measurable_dotProduct_fun hu ht).max
    (measurable_const : Measurable fun _ : α ↦ (0 : ℝ))).sqrt

private lemma measurable_postStepY0 {α : Type*} [MeasurableSpace α] {m : ℕ}
    {V₀ : α → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {a₀ : α → ℝ} {t0 : α → Fin (m + 1) → ℝ}
    (hV : Measurable V₀) (ha : Measurable a₀) (ht : Measurable t0) :
    Measurable fun a ↦ postStepY0 (V₀ a) (a₀ a) (t0 a) :=
  Measurable.ite (measurableSet_eq_fun ha measurable_const) measurable_const
    (measurable_pi_iff.mpr fun i ↦
      ha.inv.mul ((measurable_pi_apply i.succ).comp (measurable_mulVec_fun hV ht)))

private lemma measurable_postStepTrem {α : Type*} [MeasurableSpace α] {m n : ℕ}
    (P : α → AdaptiveQueryProtocol (m + 1) (n + 1))
    (hP : ∀ k : Fin (n + 1),
      Measurable (fun p : α × (Fin k.1 → Fin (m + 1) → ℝ) ↦ (P p.1).query k p.2))
    {V₀ : α → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {y₀ : α → Fin m → ℝ}
    {t : α → Fin (n + 1) → Fin (m + 1) → ℝ}
    (hV : Measurable V₀) (hy : Measurable y₀) (ht : Measurable t) :
    Measurable fun a ↦ postStepTrem (P a) (V₀ a) (y₀ a) (t a) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  have hpref : Measurable fun a (r : Fin (j.1 + 1)) ↦ t a ⟨r.1, lt_trans r.2 j.succ.2⟩ :=
    measurable_pi_iff.mpr fun r ↦
      (measurable_pi_apply (⟨r.1, lt_trans r.2 j.succ.2⟩ : Fin (n + 1))).comp ht
  have hqj := (hP j.succ).comp (measurable_id.prodMk hpref)
  have hvr : Measurable fun a (r : Fin m) ↦
      (V₀ a *ᵥ (P a).query j.succ (fun s : Fin (j.1 + 1) ↦ t a ⟨s.1, lt_trans s.2 j.succ.2⟩))
        r.succ :=
    measurable_pi_iff.mpr fun r ↦ (measurable_pi_apply r.succ).comp (measurable_mulVec_fun hV hqj)
  have hcj := measurable_dotProduct_fun hy hvr
  have hv := measurable_mulVec_fun hV ((measurable_pi_apply j.succ).comp ht)
  have hvs : Measurable fun a (i : Fin m) ↦ (V₀ a *ᵥ t a j.succ) i.succ :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.succ).comp hv
  exact hvs.sub (measurable_smul_vec_fun hcj hy)

private noncomputable def postData :
    ∀ {d n : ℕ}, n ≤ d → AdaptiveQueryProtocol d n → (Fin n → Fin d → ℝ) →
      Matrix (Fin d) (Fin d) ℝ × Matrix (Fin n) (Fin n) ℝ × Matrix (Fin (d - n)) (Fin n) ℝ
  | _, 0, _, _, _ => (1, 0, 0)
  | 0, _ + 1, hn, _, _ => absurd hn (by omega)
  | m + 1, n + 1, hn, P, t =>
    let u₀ := P.query 0 Fin.elim0
    let V₀ := orthToZero u₀
    let a₀ := postStepA0 u₀ (t 0)
    let y₀ := postStepY0 V₀ a₀ (t 0)
    let P_rem := inducedSubProtocol u₀ a₀ y₀ P
    let t_rem := postStepTrem P V₀ y₀ t
    let rec_res := postData (Nat.le_of_succ_le_succ hn) P_rem t_rem
    let V₁ := rec_res.1
    let Y₁_rem := rec_res.2.1
    let Y₂_rem := rec_res.2.2
    let V := Matrix.reindex (split1Equiv m) (split1Equiv m)
      (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 V₁) * V₀
    let y₁ := V₁ *ᵥ y₀
    let y₁_top : Matrix (Fin n) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ y₁ ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le_succ hn)⟩
    let Y₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.reindex (split1Equiv n) (split1Equiv n)
        (Matrix.fromBlocks (Matrix.of fun _ _ ↦ a₀) 0 y₁_top Y₁_rem)
    let Y₂ : Matrix (Fin (m + 1 - (n + 1))) (Fin (n + 1)) ℝ :=
      Matrix.of fun i j ↦ Fin.cases (y₁ ⟨n + i.1, by omega⟩)
        (fun j' ↦ Y₂_rem ⟨i.1, by omega⟩ j') j
    (V, Y₁, Y₂)

/-- Orthogonal rotation matrix constructed recursively from the adaptive query responses. -/
def postV {d n : ℕ} (hn : n ≤ d) (P : AdaptiveQueryProtocol d n)
    (t : Fin n → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ := (postData hn P t).1

/-- Upper-left Cholesky factor `Y₁` constructed recursively from the adaptive query responses. -/
def postY1 {d n : ℕ} (hn : n ≤ d) (P : AdaptiveQueryProtocol d n)
    (t : Fin n → Fin d → ℝ) : Matrix (Fin n) (Fin n) ℝ := (postData hn P t).2.1

/-- Off-diagonal block `Y₂` constructed recursively from the adaptive query responses. -/
def postY2 {d n : ℕ} (hn : n ≤ d) (P : AdaptiveQueryProtocol d n)
    (t : Fin n → Fin d → ℝ) : Matrix (Fin (d - n)) (Fin n) ℝ := (postData hn P t).2.2

/-- Symmetric Schur-complement residual matrix `Wtilde` of size `(d - n) × (d - n)`. -/
def postWtilde {d n : ℕ} (hn : n ≤ d) (P : AdaptiveQueryProtocol d n)
    (W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) :
    selfAdjoint.submodule ℝ (Matrix (Fin (d - n)) (Fin (d - n)) ℝ) :=
  let t := P.responses (W : Matrix (Fin d) (Fin d) ℝ)
  let V := postV hn P t
  let Y₂ := postY2 hn P t
  let e := splitAddEquiv n d hn
  let M : Matrix (Fin (d - n)) (Fin (d - n)) ℝ :=
    ((V * (W : Matrix (Fin d) (Fin d) ℝ) * Vᵀ).reindex e.symm e.symm).toBlocks₂₂ - Y₂ * Y₂ᵀ
  ⟨(1 / 2 : ℝ) • (M + Mᵀ), Matrix.isHermitian_iff_isSelfAdjoint.mp (by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_smul,
      Matrix.transpose_add, Matrix.transpose_transpose, add_comm])⟩

private lemma postData_succ {m n : ℕ} (hn : n + 1 ≤ m + 1)
    (P : AdaptiveQueryProtocol (m + 1) (n + 1)) (t : Fin (n + 1) → Fin (m + 1) → ℝ) :
    postData hn P t =
      let u₀ := P.query 0 Fin.elim0
      let V₀ := orthToZero u₀
      let a₀ := postStepA0 u₀ (t 0)
      let y₀ := postStepY0 V₀ a₀ (t 0)
      let rec_res := postData (Nat.le_of_succ_le_succ hn) (inducedSubProtocol u₀ a₀ y₀ P)
        (postStepTrem P V₀ y₀ t)
      let V := Matrix.reindex (split1Equiv m) (split1Equiv m)
        (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 rec_res.1) * V₀
      let y₁ := rec_res.1 *ᵥ y₀
      let Y₁ := Matrix.reindex (split1Equiv n) (split1Equiv n)
        (Matrix.fromBlocks (Matrix.of fun _ _ ↦ a₀) 0
          (Matrix.of fun i _ ↦ y₁ ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le_succ hn)⟩)
          rec_res.2.1)
      let Y₂ := Matrix.of fun i j ↦ Fin.cases (y₁ ⟨n + i.1, by omega⟩)
        (fun j' ↦ rec_res.2.2 ⟨i.1, by omega⟩ j') j
      (V, Y₁, Y₂) := rfl

/-- The recursively constructed matrix `postV` is orthogonal (`V * Vᵀ = 1`). -/
lemma postV_mul_transpose :
    ∀ {d n : ℕ} (hn : n ≤ d) (P : AdaptiveQueryProtocol d n) (t : Fin n → Fin d → ℝ),
      postV hn P t * (postV hn P t)ᵀ = 1
  | _, 0, _, _, _ => by simp [postV, postData]
  | 0, _ + 1, hn, _, _ => absurd hn (by omega)
  | m + 1, n + 1, hn, P, t => by
    let u₀ := P.query 0 Fin.elim0
    let V₀ := orthToZero u₀
    let a₀ := postStepA0 u₀ (t 0)
    let y₀ := postStepY0 V₀ a₀ (t 0)
    let P_rem := inducedSubProtocol u₀ a₀ y₀ P
    let t_rem := postStepTrem P V₀ y₀ t
    have ih := postV_mul_transpose (Nat.le_of_succ_le_succ hn) P_rem t_rem
    set V₁ := postV (Nat.le_of_succ_le_succ hn) P_rem t_rem
    let L := Matrix.reindex (split1Equiv m) (split1Equiv m)
      (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 V₁)
    have hL : L * Lᵀ = 1 := by
      have hLT : Lᵀ = Matrix.reindex (split1Equiv m) (split1Equiv m)
          (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 V₁ᵀ) := by
        simp [L, Matrix.fromBlocks_transpose]
      rw [hLT]
      simp only [L, Matrix.reindex_apply]
      rw [Matrix.submatrix_mul_equiv _ _ _ (split1Equiv m).symm, Matrix.fromBlocks_multiply]
      simp [ih, Matrix.fromBlocks_one]
    change (L * V₀) * (L * V₀)ᵀ = 1
    calc (L * V₀) * (L * V₀)ᵀ = L * (V₀ * V₀ᵀ) * Lᵀ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [orthToZero_mul_transpose u₀, Matrix.mul_one, hL]

private lemma measurable_postData_param :
    ∀ {α : Type*} [MeasurableSpace α] {d n : ℕ} (hn : n ≤ d)
      (P : α → AdaptiveQueryProtocol d n),
      (∀ k : Fin n, Measurable (fun p : α × (Fin k.1 → Fin d → ℝ) ↦ (P p.1).query k p.2)) →
      ∀ (t : α → Fin n → Fin d → ℝ), Measurable t →
      Measurable (fun a ↦ postData hn (P a) (t a))
  | _, _, _, 0, _, _, _, _, _ => by simp only [postData]; exact measurable_const
  | _, _, 0, _ + 1, hn, _, _, _, _ => absurd hn (by omega)
  | α, _, m + 1, n + 1, hn, P, hP, t, ht => by
    have hu₀ : Measurable (fun a ↦ (P a).query 0 Fin.elim0) :=
      (hP 0).comp (measurable_id.prodMk measurable_const)
    have hV₀ := measurable_orthToZero.comp hu₀
    have hw₀ := (measurable_pi_apply (0 : Fin (n + 1))).comp ht
    have ha₀ := measurable_postStepA0 hu₀ hw₀
    have hy₀ := measurable_postStepY0 hV₀ ha₀ hw₀
    let t_remFn : α → Fin n → Fin m → ℝ := fun a ↦
      postStepTrem (P a) (orthToZero ((P a).query 0 Fin.elim0))
        (postStepY0 (orthToZero ((P a).query 0 Fin.elim0))
          (postStepA0 ((P a).query 0 Fin.elim0) (t a 0)) (t a 0)) (t a)
    have ht_rem : Measurable t_remFn := measurable_postStepTrem P hP hV₀ hy₀ ht
    let P_rem : α → AdaptiveQueryProtocol m n := fun a ↦
      inducedSubProtocol ((P a).query 0 Fin.elim0)
        (postStepA0 ((P a).query 0 Fin.elim0) (t a 0))
        (postStepY0 (orthToZero ((P a).query 0 Fin.elim0))
          (postStepA0 ((P a).query 0 Fin.elim0) (t a 0)) (t a 0)) (P a)
    have hP_rem : ∀ k : Fin n, Measurable (fun p : α × (Fin k.1 → Fin m → ℝ) ↦
        (P_rem p.1).query k p.2) := fun k ↦ by
      have hlift := measurable_inducedSubLift (fun p : α × (Fin k.1 → Fin m → ℝ) ↦ P p.1)
        (fun j ↦ (hP j).comp (measurable_fst.comp measurable_fst |>.prodMk measurable_snd))
        (hV₀.comp measurable_fst) (ha₀.comp measurable_fst) (hy₀.comp measurable_fst)
        k.1 k.2.le measurable_snd
      exact measurable_pi_iff.mpr fun r ↦ (measurable_pi_apply r.succ).comp
        (measurable_mulVec_fun (hV₀.comp measurable_fst)
          ((hP k.succ).comp (measurable_fst.prodMk hlift)))
    have hrec := measurable_postData_param (Nat.le_of_succ_le_succ hn) P_rem hP_rem t_remFn ht_rem
    have hV₁ : Measurable fun a ↦ (postData (Nat.le_of_succ_le_succ hn) (P_rem a) (t_remFn a)).1 :=
      measurable_fst.comp hrec
    have hY₁r : Measurable fun a ↦
        (postData (Nat.le_of_succ_le_succ hn) (P_rem a) (t_remFn a)).2.1 :=
      measurable_fst.comp (measurable_snd.comp hrec)
    have hY₂r : Measurable fun a ↦
        (postData (Nat.le_of_succ_le_succ hn) (P_rem a) (t_remFn a)).2.2 :=
      measurable_snd.comp (measurable_snd.comp hrec)
    have hL : Measurable (fun a ↦ Matrix.reindex (split1Equiv m) (split1Equiv m)
        (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
          (postData (Nat.le_of_succ_le_succ hn) (P_rem a) (t_remFn a)).1)) := by
      refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
      change Measurable fun a ↦ (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 _)
        ((split1Equiv m).symm i) ((split1Equiv m).symm j)
      rcases (split1Equiv m).symm i with i' | i' <;> rcases (split1Equiv m).symm j with j' | j' <;>
        first
        | exact measurable_const
        | exact (Matrix.measurable_apply (i := i') (j := j')).comp hV₁
    have hV : Measurable (fun a ↦
        Matrix.reindex (split1Equiv m) (split1Equiv m)
          (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
            (postData (Nat.le_of_succ_le_succ hn) (P_rem a) (t_remFn a)).1) *
          orthToZero ((P a).query 0 Fin.elim0)) := by
      refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
      simp only [Matrix.mul_apply]
      exact Finset.measurable_sum Finset.univ fun r _ ↦
        ((Matrix.measurable_apply (i := i) (j := r)).comp hL).mul
          ((Matrix.measurable_apply (i := r) (j := j)).comp hV₀)
    have hy₁ : Measurable fun a ↦
        (postData (Nat.le_of_succ_le_succ hn) (P_rem a) (t_remFn a)).1 *ᵥ
          postStepY0 (orthToZero ((P a).query 0 Fin.elim0))
            (postStepA0 ((P a).query 0 Fin.elim0) (t a 0)) (t a 0) :=
      measurable_mulVec_fun hV₁ hy₀
    have hY₁ : Measurable (fun a ↦ Matrix.reindex (split1Equiv n) (split1Equiv n)
        (Matrix.fromBlocks
          (Matrix.of fun _ _ ↦ postStepA0 ((P a).query 0 Fin.elim0) (t a 0)) 0
          (Matrix.of fun i _ ↦ ((postData (Nat.le_of_succ_le_succ hn) (P_rem a)
            (t_remFn a)).1 *ᵥ postStepY0 (orthToZero ((P a).query 0 Fin.elim0))
              (postStepA0 ((P a).query 0 Fin.elim0) (t a 0)) (t a 0))
            ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le_succ hn)⟩)
          (postData (Nat.le_of_succ_le_succ hn) (P_rem a) (t_remFn a)).2.1)) := by
      refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
      change Measurable fun a ↦ (Matrix.fromBlocks _ _ _ _)
        ((split1Equiv n).symm i) ((split1Equiv n).symm j)
      rcases (split1Equiv n).symm i with i' | i' <;> rcases (split1Equiv n).symm j with j' | j'
      · exact ha₀
      · exact measurable_const
      · exact (measurable_pi_apply ⟨i'.1, lt_of_lt_of_le i'.2 (Nat.le_of_succ_le_succ hn)⟩).comp hy₁
      · exact (Matrix.measurable_apply (i := i') (j := j')).comp hY₁r
    have hY₂ : Measurable (fun a ↦ Matrix.of fun (i : Fin (m + 1 - (n + 1))) (j : Fin (n + 1)) ↦
        (Fin.cases (motive := fun _ ↦ ℝ)
          (((postData (Nat.le_of_succ_le_succ hn) (P_rem a) (t_remFn a)).1 *ᵥ
            postStepY0 (orthToZero ((P a).query 0 Fin.elim0))
              (postStepA0 ((P a).query 0 Fin.elim0) (t a 0)) (t a 0))
            ⟨n + i.1, by omega⟩)
          (fun j' ↦ (postData (Nat.le_of_succ_le_succ hn) (P_rem a) (t_remFn a)).2.2
            ⟨i.1, by omega⟩ j') j)) := by
      refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
      induction j using Fin.cases with
      | zero =>
        change Measurable fun a ↦ ((postData (Nat.le_of_succ_le_succ hn) (P_rem a)
          (t_remFn a)).1 *ᵥ postStepY0 (orthToZero ((P a).query 0 Fin.elim0))
            (postStepA0 ((P a).query 0 Fin.elim0) (t a 0)) (t a 0)) ⟨n + i.1, by omega⟩
        exact (measurable_pi_apply ⟨n + i.1, by omega⟩).comp hy₁
      | succ j' =>
        change Measurable fun a ↦
          (postData (Nat.le_of_succ_le_succ hn) (P_rem a) (t_remFn a)).2.2 ⟨i.1, by omega⟩ j'
        exact (Matrix.measurable_apply (i := ⟨i.1, by omega⟩) (j := j')).comp hY₂r
    simp_rw [postData_succ]
    exact hV.prodMk (hY₁.prodMk hY₂)

/-- Measurability of `postV` in the response history. -/
lemma measurable_postV {d n : ℕ} (hn : n ≤ d) (P : AdaptiveQueryProtocol d n) :
    Measurable (postV hn P) :=
  measurable_fst.comp (measurable_postData_param hn (fun _ ↦ P)
    (fun k ↦ (P.measurable_query k).comp measurable_snd) (fun t ↦ t) measurable_id)

/-- Measurability of `postY1` in the response history. -/
lemma measurable_postY1 {d n : ℕ} (hn : n ≤ d) (P : AdaptiveQueryProtocol d n) :
    Measurable (postY1 hn P) :=
  measurable_fst.comp (measurable_snd.comp (measurable_postData_param hn (fun _ ↦ P)
    (fun k ↦ (P.measurable_query k).comp measurable_snd) (fun t ↦ t) measurable_id))

/-- Measurability of `postY2` in the response history. -/
lemma measurable_postY2 {d n : ℕ} (hn : n ≤ d) (P : AdaptiveQueryProtocol d n) :
    Measurable (postY2 hn P) :=
  measurable_snd.comp (measurable_snd.comp (measurable_postData_param hn (fun _ ↦ P)
    (fun k ↦ (P.measurable_query k).comp measurable_snd) (fun t ↦ t) measurable_id))

/-- Measurability of the residual symmetric matrix `postWtilde`. -/
lemma measurable_postWtilde {d n : ℕ} (hn : n ≤ d) (P : AdaptiveQueryProtocol d n) :
    Measurable (postWtilde hn P) := by
  have hW : Measurable (fun W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
      (W : Matrix (Fin d) (Fin d) ℝ)) := measurable_subtype_coe
  have ht := P.measurable_responses.comp hW
  have hV := (measurable_postV hn P).comp ht
  have hY₂ := (measurable_postY2 hn P).comp ht
  have hVWVt : Measurable (fun W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
      postV hn P (P.responses (W : Matrix (Fin d) (Fin d) ℝ)) * (W : Matrix (Fin d) (Fin d) ℝ) *
        (postV hn P (P.responses (W : Matrix (Fin d) (Fin d) ℝ)))ᵀ) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      (Finset.measurable_sum Finset.univ fun r _ ↦
        ((Matrix.measurable_apply (i := i) (j := r)).comp hV).mul
          ((Matrix.measurable_apply (i := r) (j := k)).comp hW)).mul
        ((Matrix.measurable_apply (i := j) (j := k)).comp hV)
  have hM : Measurable (fun W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
      (((postV hn P (P.responses (W : Matrix (Fin d) (Fin d) ℝ)) *
        (W : Matrix (Fin d) (Fin d) ℝ) *
        (postV hn P (P.responses (W : Matrix (Fin d) (Fin d) ℝ)))ᵀ).reindex
          (splitAddEquiv n d hn).symm (splitAddEquiv n d hn).symm).toBlocks₂₂ -
        postY2 hn P (P.responses (W : Matrix (Fin d) (Fin d) ℝ)) *
          (postY2 hn P (P.responses (W : Matrix (Fin d) (Fin d) ℝ)))ᵀ)) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    have h1 := (Matrix.measurable_apply
      (i := splitAddEquiv n d hn (Sum.inr i)) (j := splitAddEquiv n d hn (Sum.inr j))).comp hVWVt
    have h2 : Measurable (fun W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
        (postY2 hn P (P.responses (W : Matrix (Fin d) (Fin d) ℝ)) *
          (postY2 hn P (P.responses (W : Matrix (Fin d) (Fin d) ℝ)))ᵀ) i j) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.measurable_sum Finset.univ fun k _ ↦
        ((Matrix.measurable_apply (i := i) (j := k)).comp hY₂).mul
          ((Matrix.measurable_apply (i := j) (j := k)).comp hY₂)
    exact h1.sub h2
  have hS : Measurable (fun W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
      (postWtilde hn P W : Matrix (Fin (d - n)) (Fin (d - n)) ℝ)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      measurable_const.mul (((Matrix.measurable_apply (i := i) (j := j)).comp hM).add
        ((Matrix.measurable_apply (i := j) (j := i)).comp hM))
  exact hS.subtype_mk

/-! ### 4. Algebraic Block Decomposition -/

/-- One-step Bartlett block matrix `[a₀², a₀ y₀ᵀ; a₀ y₀, y₀ y₀ᵀ + W_rem]`. -/
def block1Matrix {m : ℕ} (a₀ : ℝ) (y₀ : Fin m → ℝ) (W_rem : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases (a₀ ^ 2) (fun j' ↦ a₀ * y₀ j') j)
      (fun i' ↦ Fin.cases (a₀ * y₀ i') (fun j' ↦ y₀ i' * y₀ j' + W_rem i' j') j) i

/-- Entrywise characterization of `block1Matrix`. -/
lemma block1Matrix_apply {m : ℕ} (a₀ : ℝ) (y₀ : Fin m → ℝ) (W_rem : Matrix (Fin m) (Fin m) ℝ)
    (i j : Fin (m + 1)) :
    block1Matrix a₀ y₀ W_rem i j =
      Fin.cases (Fin.cases (a₀ ^ 2) (fun j' ↦ a₀ * y₀ j') j)
        (fun i' ↦ Fin.cases (a₀ * y₀ i') (fun j' ↦ y₀ i' * y₀ j' + W_rem i' j') j) i := by
  unfold block1Matrix; rfl

private lemma block1Matrix_mulVec_single_zero {m : ℕ} (a₀ : ℝ) (y₀ : Fin m → ℝ)
    (W_rem : Matrix (Fin m) (Fin m) ℝ) :
    block1Matrix a₀ y₀ W_rem *ᵥ Pi.single 0 1 = Fin.cons (a₀ ^ 2) (a₀ • y₀) := by
  ext i
  cases i using Fin.cases <;> simp [block1Matrix, Matrix.mulVec_single, Function.swap]

private lemma block1Matrix_mulVec_cons_zero {m : ℕ} (a₀ : ℝ) (y₀ : Fin m → ℝ)
    (W_rem : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) :
    block1Matrix a₀ y₀ W_rem *ᵥ Fin.cons 0 v =
      Fin.cons (a₀ * (y₀ ⬝ᵥ v)) ((y₀ ⬝ᵥ v) • y₀ + W_rem *ᵥ v) := by
  ext i
  cases i using Fin.cases with
  | zero =>
    simp [block1Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Finset.mul_sum, mul_assoc]
  | succ i' =>
    simp only [block1Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, mul_zero, zero_add,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma block1Matrix_conj_fromBlocks {m : ℕ} (a₀ : ℝ) (y₀ : Fin m → ℝ)
    (W_rem V₁ : Matrix (Fin m) (Fin m) ℝ) :
    let L := Matrix.reindex (split1Equiv m) (split1Equiv m)
      (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 V₁)
    L * block1Matrix a₀ y₀ W_rem * Lᵀ = block1Matrix a₀ (V₁ *ᵥ y₀) (V₁ * W_rem * V₁ᵀ) := by
  intro L
  have hL00 : L 0 0 = 1 := by simp [L, split1Equiv]
  have hL0s : ∀ k : Fin m, L 0 k.succ = 0 := fun k ↦ by simp [L, split1Equiv]
  have hLs0 : ∀ k : Fin m, L k.succ 0 = 0 := fun k ↦ by simp [L, split1Equiv]
  have hLss : ∀ i j : Fin m, L i.succ j.succ = V₁ i j := fun i j ↦ by simp [L, split1Equiv]
  ext i j
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero =>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, hL00, hL0s, block1Matrix]
    | succ j' =>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, hL00, hL0s, hLs0,
        hLss, block1Matrix, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Matrix.mulVec,
        dotProduct, Finset.mul_sum, one_mul, zero_mul, mul_zero, zero_add, add_zero,
        Finset.sum_const_zero]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
  | succ i' =>
    cases j using Fin.cases with
    | zero =>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, hL00, hL0s, hLs0,
        hLss, block1Matrix, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Matrix.mulVec,
        dotProduct, Finset.mul_sum, mul_one, zero_mul, mul_zero, zero_add, add_zero,
        Finset.sum_const_zero]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    | succ j' =>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, hLs0, hLss,
        zero_mul, zero_add, mul_zero, block1Matrix, Matrix.of_apply, Fin.cases_succ,
        Matrix.mulVec, dotProduct]
      simp_rw [mul_add, Finset.sum_add_distrib, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_mul]
      calc ∑ k : Fin m, (∑ r : Fin m, V₁ i' r * (y₀ r * y₀ k)) * V₁ j' k
          = ∑ k : Fin m, ∑ r : Fin m, V₁ i' r * y₀ r * (V₁ j' k * y₀ k) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ ↦ by ring
        _ = ∑ r : Fin m, ∑ k : Fin m, V₁ i' r * y₀ r * (V₁ j' k * y₀ k) := Finset.sum_comm
        _ = ∑ r : Fin m, V₁ i' r * y₀ r * ∑ k : Fin m, V₁ j' k * y₀ k := by
            refine Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum ..).symm

private lemma block1Matrix_of_posDef {m : ℕ} {W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hW : W.PosDef) {u₀ : Fin (m + 1) → ℝ} (hu₀ : u₀ ⬝ᵥ u₀ = 1) :
    let V₀ := orthToZero u₀
    let a₀ := postStepA0 u₀ (W *ᵥ u₀)
    let y₀ := postStepY0 V₀ a₀ (W *ᵥ u₀)
    let M := V₀ * W * V₀ᵀ
    let W_rem : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ M i.succ j.succ - y₀ i * y₀ j
    0 < a₀ ∧ M = block1Matrix a₀ y₀ W_rem ∧ W_rem.PosDef := by
  intro V₀ a₀ y₀ M W_rem
  have hV₀ : V₀ * V₀ᵀ = 1 := orthToZero_mul_transpose u₀
  have hVtV : V₀ᵀ * V₀ = 1 := transpose_mul_orthToZero u₀
  have hM_pd : M.PosDef := by
    have hV_inj : Function.Injective (fun v : Fin (m + 1) → ℝ ↦ v ᵥ* V₀) := by
      intro x y hxy
      have := congrArg (· ᵥ* V₀ᵀ) hxy
      simpa [Matrix.vecMul_vecMul, hV₀] using this
    simpa [M, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hW.mul_mul_conjTranspose_same hV_inj
  have hV₀u : V₀ *ᵥ u₀ = Pi.single 0 1 := by
    simpa [V₀, hu₀] using orthToZero_mulVec u₀
  have hu_ne : u₀ ≠ 0 := by
    intro h0; simp [h0] at hu₀
  have hquad_pos : 0 < u₀ ⬝ᵥ (W *ᵥ u₀) := by
    simpa [star_trivial] using hW.dotProduct_mulVec_pos hu_ne
  have ha₀_pos : 0 < a₀ := by
    simp only [a₀, postStepA0, max_eq_left hquad_pos.le]
    exact Real.sqrt_pos.mpr hquad_pos
  have ha₀_sq : a₀ ^ 2 = u₀ ⬝ᵥ (W *ᵥ u₀) := by
    simp only [a₀, postStepA0, max_eq_left hquad_pos.le]
    exact Real.sq_sqrt hquad_pos.le
  have hM_col0 : ∀ i : Fin (m + 1), M i 0 = (V₀ *ᵥ (W *ᵥ u₀)) i := fun i ↦ by
    have h1 : M *ᵥ Pi.single 0 1 = V₀ *ᵥ (W *ᵥ u₀) := by
      calc M *ᵥ Pi.single 0 1 = (V₀ * W * V₀ᵀ) *ᵥ (V₀ *ᵥ u₀) := by rw [← hV₀u]
        _ = (V₀ * W * (V₀ᵀ * V₀)) *ᵥ u₀ := by rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = V₀ *ᵥ (W *ᵥ u₀) := by rw [hVtV, Matrix.mul_one, Matrix.mulVec_mulVec]
    simpa [Matrix.mulVec_single] using congrFun h1 i
  have hM00 : M 0 0 = a₀ ^ 2 := by
    rw [hM_col0 0, ha₀_sq]
    have hrow : V₀ 0 = u₀ := funext (orthToZero_row0 hu₀)
    simp [Matrix.mulVec, dotProduct, hrow]
  have hy₀_eq : ∀ i : Fin m, y₀ i = a₀⁻¹ * M i.succ 0 := fun i ↦ by
    simp only [y₀, postStepY0, ite_eq_right_iff.mpr (fun h ↦ absurd h ha₀_pos.ne'), hM_col0]
  have hM_symm : Mᵀ = M := by
    have h := hM_pd.isHermitian.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hM_eq : M = block1Matrix a₀ y₀ W_rem := by
    ext i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simpa [block1Matrix] using hM00
      | succ j' =>
        have hsym : M 0 j'.succ = M j'.succ 0 := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hM_symm.symm 0) j'.succ
        simp only [block1Matrix, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, hy₀_eq, hsym]
        field_simp [ha₀_pos.ne']
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        simp only [block1Matrix, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, hy₀_eq]
        field_simp [ha₀_pos.ne']
      | succ j' =>
        simp only [block1Matrix, W_rem, Matrix.of_apply, Fin.cases_succ]
        ring
  have hW_rem_herm : W_rem.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
    ext i j
    have hsym : M j.succ i.succ = M i.succ j.succ := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hM_symm i.succ) j.succ
    simp only [W_rem, Matrix.transpose_apply, Matrix.of_apply, hsym]
    ring
  have hW_rem_pd : W_rem.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hW_rem_herm, fun z hz ↦ ?_⟩
    let c : ℝ := -(a₀⁻¹ * (y₀ ⬝ᵥ z))
    let x : Fin (m + 1) → ℝ := Fin.cons c z
    have hx_ne : x ≠ 0 := by
      intro hx0
      apply hz
      funext i
      simpa [x] using congrFun hx0 i.succ
    have hpos := hM_pd.dotProduct_mulVec_pos hx_ne
    have hquad : star x ⬝ᵥ (M *ᵥ x) = star z ⬝ᵥ (W_rem *ᵥ z) := by
      have hx_split : x = c • Pi.single 0 1 + Fin.cons 0 z := by
        ext i; cases i using Fin.cases <;> simp [x]
      have hMx : M *ᵥ x = Fin.cons (a₀ ^ 2 * c + a₀ * (y₀ ⬝ᵥ z))
          ((a₀ * c + (y₀ ⬝ᵥ z)) • y₀ + W_rem *ᵥ z) := by
        rw [hM_eq, hx_split, Matrix.mulVec_add, Matrix.mulVec_smul,
          block1Matrix_mulVec_single_zero, block1Matrix_mulVec_cons_zero]
        ext i; cases i using Fin.cases <;> simp [add_smul, add_assoc] <;> ring
      have hc1 : a₀ * c + (y₀ ⬝ᵥ z) = 0 := by
        simp only [c]; field_simp [ha₀_pos.ne']; ring
      have hc2 : a₀ ^ 2 * c + a₀ * (y₀ ⬝ᵥ z) = 0 := by
        calc a₀ ^ 2 * c + a₀ * (y₀ ⬝ᵥ z) = a₀ * (a₀ * c + (y₀ ⬝ᵥ z)) := by ring
          _ = 0 := by rw [hc1, mul_zero]
      rw [hMx, hc1, hc2, zero_smul, zero_add]
      simp [x, dotProduct, Fin.sum_univ_succ]
    rwa [hquad] at hpos
  exact ⟨ha₀_pos, hM_eq, hW_rem_pd⟩

/-- Under a one-step block decomposition, `P`'s responses equal `inducedSubLift` of `P_rem`'s. -/
lemma inducedSubLift_responsesUpTo {m n : ℕ} (_hn : n + 1 ≤ m + 1)
    (P : AdaptiveQueryProtocol (m + 1) (n + 1)) (hP : P.IsOrthonormal)
    {a₀ : ℝ} {y₀ : Fin m → ℝ}
    {W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {W_rem : Matrix (Fin m) (Fin m) ℝ}
    (hblock : orthToZero (P.query 0 Fin.elim0) * W * (orthToZero (P.query 0 Fin.elim0))ᵀ =
      block1Matrix a₀ y₀ W_rem) :
    let u₀ := P.query 0 Fin.elim0
    let V₀ := orthToZero u₀
    let P_rem := inducedSubProtocol u₀ a₀ y₀ P
    ∀ (r : ℕ) (hr : r ≤ n),
      P.responsesUpTo W (r + 1) (Nat.succ_le_succ hr) =
        inducedSubLift P V₀ a₀ y₀ r hr (P_rem.responsesUpTo W_rem r hr) := by
  intro u₀ V₀ P_rem
  have hP' := (AdaptiveQueryProtocol.isOrthonormal_iff P).mp hP
  have hu₀ : u₀ ⬝ᵥ u₀ = 1 := (hP' 0 Fin.elim0).1
  have hVtV : V₀ᵀ * V₀ = 1 := transpose_mul_orthToZero u₀
  have hV₀u : V₀ *ᵥ u₀ = Pi.single 0 1 := by simpa [V₀, hu₀] using orthToZero_mulVec u₀
  have hrow0 : V₀ 0 = u₀ := funext (orthToZero_row0 hu₀)
  intro r hr
  induction r with
  | zero =>
    funext i; fin_cases i
    change (Fin.snoc (α := fun _ : Fin 1 ↦ Fin (m + 1) → ℝ) Fin.elim0 (W *ᵥ u₀)) 0 =
      V₀ᵀ *ᵥ Fin.cons (a₀ ^ 2) (a₀ • y₀)
    have h0 : (0 : Fin 1) = Fin.last 0 := rfl
    rw [h0, Fin.snoc_last]
    calc W *ᵥ u₀ = V₀ᵀ *ᵥ ((V₀ * W * V₀ᵀ) *ᵥ (V₀ *ᵥ u₀)) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hVtV, Matrix.mul_one]
          rw [← Matrix.mul_assoc, hVtV, Matrix.one_mul]
      _ = V₀ᵀ *ᵥ Fin.cons (a₀ ^ 2) (a₀ • y₀) := by
          rw [hblock, hV₀u, block1Matrix_mulVec_single_zero]
  | succ r ih =>
    have hr' : r ≤ n := Nat.le_of_succ_le hr
    have hih := ih hr'
    have hinit : Fin.init (P_rem.responsesUpTo W_rem (r + 1) hr) =
        P_rem.responsesUpTo W_rem r hr' := by
      funext j
      change (Fin.snoc (α := fun _ : Fin (r + 1) ↦ Fin m → ℝ)
        (P_rem.responsesUpTo W_rem r hr') _) j.castSucc = _
      exact Fin.snoc_castSucc _ _ j
    let prevP := P.responsesUpTo W (r + 1) (Nat.succ_le_succ hr')
    let qr := P.query ⟨r + 1, Nat.succ_lt_succ hr⟩ prevP
    have horth0 : (V₀ *ᵥ qr) 0 = 0 := by
      have h0 := (hP' ⟨r + 1, Nat.succ_lt_succ hr⟩ prevP).2 ⟨0, Nat.succ_pos r⟩
      have hq0 : P.query ⟨0, Nat.lt_trans (Nat.succ_pos r) (Nat.succ_lt_succ hr)⟩
          (fun i : Fin 0 ↦ prevP ⟨i.1, lt_trans i.2 (Nat.succ_pos r)⟩) = u₀ := by
        refine Eq.trans ?_ rfl
        congr 1; funext i; exact Fin.elim0 i
      rw [hq0] at h0
      simpa [Matrix.mulVec, dotProduct, hrow0, mul_comm] using h0
    let vr : Fin m → ℝ := fun i ↦ (V₀ *ᵥ qr) i.succ
    have hV₀qr : V₀ *ᵥ qr = Fin.cons 0 vr := by
      ext i; cases i using Fin.cases with
      | zero => simpa using horth0
      | succ i' => rfl
    have hlast_rem : P_rem.responsesUpTo W_rem (r + 1) hr (Fin.last r) = W_rem *ᵥ vr := by
      change (Fin.snoc (α := fun _ : Fin (r + 1) ↦ Fin m → ℝ)
        (P_rem.responsesUpTo W_rem r hr') _) (Fin.last r) = W_rem *ᵥ vr
      rw [Fin.snoc_last]
      congr 1
      change (fun i : Fin m ↦ (V₀ *ᵥ P.query ⟨r + 1, Nat.succ_lt_succ hr⟩
        (inducedSubLift P V₀ a₀ y₀ r hr' (P_rem.responsesUpTo W_rem r hr'))) i.succ) = vr
      rw [← hih]
    have hWqr : W *ᵥ qr =
        V₀ᵀ *ᵥ Fin.cons (a₀ * (y₀ ⬝ᵥ vr)) ((y₀ ⬝ᵥ vr) • y₀ + W_rem *ᵥ vr) := by
      calc W *ᵥ qr = V₀ᵀ *ᵥ ((V₀ * W * V₀ᵀ) *ᵥ (V₀ *ᵥ qr)) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hVtV, Matrix.mul_one]
            rw [← Matrix.mul_assoc, hVtV, Matrix.one_mul]
        _ = V₀ᵀ *ᵥ Fin.cons (a₀ * (y₀ ⬝ᵥ vr)) ((y₀ ⬝ᵥ vr) • y₀ + W_rem *ᵥ vr) := by
            rw [hblock, hV₀qr, block1Matrix_mulVec_cons_zero]
    change Fin.snoc (α := fun _ : Fin (r + 2) ↦ Fin (m + 1) → ℝ) prevP (W *ᵥ qr) =
      Fin.snoc (α := fun _ : Fin (r + 2) ↦ Fin (m + 1) → ℝ)
        (inducedSubLift P V₀ a₀ y₀ r hr' (Fin.init (P_rem.responsesUpTo W_rem (r + 1) hr))) _
    rw [hinit, hlast_rem, ← hih, hWqr]

private lemma postStep_eq_of_block1 {m n : ℕ} (hn : n + 1 ≤ m + 1)
    (P : AdaptiveQueryProtocol (m + 1) (n + 1)) (hP : P.IsOrthonormal)
    {a₀ : ℝ} (ha₀ : 0 < a₀) {y₀ : Fin m → ℝ}
    {W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {W_rem : Matrix (Fin m) (Fin m) ℝ}
    (hblock : orthToZero (P.query 0 Fin.elim0) * W * (orthToZero (P.query 0 Fin.elim0))ᵀ =
      block1Matrix a₀ y₀ W_rem) :
    let u₀ := P.query 0 Fin.elim0
    let V₀ := orthToZero u₀
    let P_rem := inducedSubProtocol u₀ a₀ y₀ P
    let t := P.responses W
    t = inducedSubLift P V₀ a₀ y₀ n le_rfl (P_rem.responses W_rem) ∧
    postStepA0 u₀ (t 0) = a₀ ∧
    postStepY0 V₀ a₀ (t 0) = y₀ ∧
    postStepTrem P V₀ y₀ t = P_rem.responses W_rem := by
  intro u₀ V₀ P_rem t
  have hP' := (AdaptiveQueryProtocol.isOrthonormal_iff P).mp hP
  have hu₀ : u₀ ⬝ᵥ u₀ = 1 := (hP' 0 Fin.elim0).1
  have hV₀ : V₀ * V₀ᵀ = 1 := orthToZero_mul_transpose u₀
  have hVtV : V₀ᵀ * V₀ = 1 := transpose_mul_orthToZero u₀
  have hrow0 : V₀ 0 = u₀ := funext (orthToZero_row0 hu₀)
  have ht_eq : t = inducedSubLift P V₀ a₀ y₀ n le_rfl (P_rem.responses W_rem) :=
    inducedSubLift_responsesUpTo hn P hP hblock n le_rfl
  have ht0 : t 0 = V₀ᵀ *ᵥ Fin.cons (a₀ ^ 2) (a₀ • y₀) := by
    have h0 := congrFun (inducedSubLift_responsesUpTo hn P hP hblock 0 (Nat.zero_le n)) 0
    have hpref : P.responsesUpTo W 1 (Nat.succ_le_succ (Nat.zero_le n)) 0 = t 0 :=
      congrFun (P.responsesUpTo_eq_prefix W (Nat.succ_le_succ (Nat.zero_le n))) 0
    rw [← hpref, h0]; rfl
  have hV₀t0 : V₀ *ᵥ t 0 = Fin.cons (a₀ ^ 2) (a₀ • y₀) := by
    rw [ht0, Matrix.mulVec_mulVec, hV₀, Matrix.one_mulVec]
  have ha0_eq : postStepA0 u₀ (t 0) = a₀ := by
    have hu_t0 : u₀ ⬝ᵥ t 0 = a₀ ^ 2 := by
      have := congrFun hV₀t0 0
      simpa [Matrix.mulVec, dotProduct, hrow0] using this
    simp only [postStepA0, hu_t0, max_eq_left (sq_nonneg a₀), Real.sqrt_sq ha₀.le]
  have hy0_eq : postStepY0 V₀ a₀ (t 0) = y₀ := by
    funext i
    simp only [postStepY0, ite_eq_right_iff.mpr (fun h ↦ absurd h ha₀.ne'), hV₀t0, Fin.cons_succ,
      Pi.smul_apply, smul_eq_mul]
    field_simp [ha₀.ne']
  have htrem_eq : postStepTrem P V₀ y₀ t = P_rem.responses W_rem := by
    funext j i
    let qj := P.query j.succ (fun r : Fin (j.1 + 1) ↦ t ⟨r.1, lt_trans r.2 j.succ.2⟩)
    have ht_j : t j.succ = W *ᵥ qj := P.responses_apply W j.succ
    have horth0 : (V₀ *ᵥ qj) 0 = 0 := by
      have h0 := (hP' j.succ (fun r : Fin (j.1 + 1) ↦ t ⟨r.1, lt_trans r.2 j.succ.2⟩)).2
        ⟨0, Nat.succ_pos j.1⟩
      have hq0 : P.query ⟨0, Nat.lt_trans (Nat.succ_pos j.1) j.succ.2⟩
          (fun r : Fin 0 ↦ t ⟨r.1, lt_trans (lt_trans r.2 (Nat.succ_pos j.1)) j.succ.2⟩) = u₀ := by
        refine Eq.trans ?_ rfl; congr 1; funext r; exact Fin.elim0 r
      rw [hq0] at h0
      simpa [Matrix.mulVec, dotProduct, hrow0, mul_comm] using h0
    let vj : Fin m → ℝ := fun r ↦ (V₀ *ᵥ qj) r.succ
    have hV₀qj : V₀ *ᵥ qj = Fin.cons 0 vj := by
      ext r; cases r using Fin.cases with | zero => simpa using horth0 | succ r' => rfl
    have hV₀tj : V₀ *ᵥ t j.succ = Fin.cons (a₀ * (y₀ ⬝ᵥ vj)) ((y₀ ⬝ᵥ vj) • y₀ + W_rem *ᵥ vj) := by
      calc V₀ *ᵥ t j.succ = (V₀ * W * V₀ᵀ) *ᵥ (V₀ *ᵥ qj) := by
            rw [ht_j]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hVtV, Matrix.mul_one]
        _ = _ := by rw [hblock, hV₀qj, block1Matrix_mulVec_cons_zero]
    have hvj_eq : vj = P_rem.queries W_rem j := by
      funext r
      change (V₀ *ᵥ P.query j.succ (fun s : Fin (j.1 + 1) ↦ t ⟨s.1, _⟩)) r.succ =
        (V₀ *ᵥ P.query j.succ (inducedSubLift P V₀ a₀ y₀ j.1 j.2.le
          (fun s : Fin j.1 ↦ P_rem.responses W_rem ⟨s.1, lt_trans s.2 j.2⟩))) r.succ
      congr 2
      rw [ht_eq]
      funext s
      exact inducedSubLift_castLE P V₀ a₀ y₀ j.2.le le_rfl (P_rem.responses W_rem) s
    change (V₀ *ᵥ t j.succ) i.succ - (y₀ ⬝ᵥ vj) * y₀ i = P_rem.responses W_rem j i
    rw [hV₀tj, Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left,
      hvj_eq, P_rem.responses_apply]
  exact ⟨ht_eq, ha0_eq, hy0_eq, htrem_eq⟩

/-- One-step recursion for the residual symmetric matrix `postWtilde`. -/
lemma postWtilde_succ_apply {m n : ℕ} (hn : n + 1 ≤ m + 1)
    (P : AdaptiveQueryProtocol (m + 1) (n + 1)) (hP : P.IsOrthonormal)
    {a₀ : ℝ} (ha₀ : 0 < a₀) {y₀ : Fin m → ℝ}
    {W : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)}
    {W_rem : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)}
    (hblock : orthToZero (P.query 0 Fin.elim0) * (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *
        (orthToZero (P.query 0 Fin.elim0))ᵀ =
      block1Matrix a₀ y₀ (W_rem : Matrix (Fin m) (Fin m) ℝ))
    (i j : Fin (m + 1 - (n + 1))) :
    (postWtilde hn P W : Matrix (Fin (m + 1 - (n + 1))) (Fin (m + 1 - (n + 1))) ℝ) i j =
      (postWtilde (Nat.le_of_succ_le_succ hn)
        (inducedSubProtocol (P.query 0 Fin.elim0) a₀ y₀ P) W_rem :
          Matrix (Fin (m - n)) (Fin (m - n)) ℝ)
        (Fin.cast (Nat.succ_sub_succ m n) i) (Fin.cast (Nat.succ_sub_succ m n) j) := by
  let u₀ := P.query 0 Fin.elim0
  let V₀ := orthToZero u₀
  let P_rem := inducedSubProtocol u₀ a₀ y₀ P
  have hstep := postStep_eq_of_block1 hn P hP ha₀ hblock
  obtain ⟨_, ha0_eq, hy0_eq, htrem_eq⟩ := hstep
  have hhn : n ≤ m := Nat.le_of_succ_le_succ hn
  set rec_res := postData hhn P_rem (P_rem.responses (W_rem : Matrix (Fin m) (Fin m) ℝ))
  have hdata : postData hn P (P.responses (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) =
      let V := Matrix.reindex (split1Equiv m) (split1Equiv m)
        (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 rec_res.1) * V₀
      let y₁ := rec_res.1 *ᵥ y₀
      let Y₁ := Matrix.reindex (split1Equiv n) (split1Equiv n)
        (Matrix.fromBlocks (Matrix.of fun _ _ ↦ a₀) 0
          (Matrix.of fun i _ ↦ y₁ ⟨i.1, lt_of_lt_of_le i.2 hhn⟩) rec_res.2.1)
      let Y₂ := Matrix.of fun i j ↦ Fin.cases (y₁ ⟨n + i.1, by omega⟩)
        (fun j' ↦ rec_res.2.2 ⟨i.1, by omega⟩ j') j
      (V, Y₁, Y₂) := by
    rw [postData_succ]; simp only [u₀, V₀, P_rem, ha0_eq, hy0_eq, htrem_eq, rec_res]
  let L := Matrix.reindex (split1Equiv m) (split1Equiv m)
    (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 rec_res.1)
  have hV_eq : postV hn P (P.responses (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) = L * V₀ :=
    congrArg Prod.fst hdata
  have hY₂_eq : postY2 hn P (P.responses (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) =
      Matrix.of fun i j ↦ Fin.cases ((rec_res.1 *ᵥ y₀) ⟨n + i.1, by omega⟩)
        (fun j' ↦ rec_res.2.2 ⟨i.1, by omega⟩ j') j :=
    congrArg (Prod.snd ∘ Prod.snd) hdata
  have hVWVt : (L * V₀) * (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) * (L * V₀)ᵀ =
      block1Matrix a₀ (rec_res.1 *ᵥ y₀)
        (rec_res.1 * (W_rem : Matrix (Fin m) (Fin m) ℝ) * rec_res.1ᵀ) := by
    have hassoc : (L * V₀) * (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) * (L * V₀)ᵀ =
        L * (V₀ * (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) * V₀ᵀ) * Lᵀ := by
      rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [hassoc, hblock]
    exact block1Matrix_conj_fromBlocks a₀ y₀ (W_rem : Matrix (Fin m) (Fin m) ℝ) rec_res.1
  have hM_apply : ∀ a b : Fin (m + 1 - (n + 1)),
      ((((postV hn P (P.responses (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) *
        (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *
        (postV hn P (P.responses (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)))ᵀ).reindex
          (splitAddEquiv (n + 1) (m + 1) hn).symm
          (splitAddEquiv (n + 1) (m + 1) hn).symm).toBlocks₂₂ -
        postY2 hn P (P.responses (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) *
          (postY2 hn P (P.responses (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)))ᵀ) a b) =
      ((((postV hhn P_rem (P_rem.responses (W_rem : Matrix (Fin m) (Fin m) ℝ)) *
        (W_rem : Matrix (Fin m) (Fin m) ℝ) *
        (postV hhn P_rem (P_rem.responses (W_rem : Matrix (Fin m) (Fin m) ℝ)))ᵀ).reindex
          (splitAddEquiv n m hhn).symm (splitAddEquiv n m hhn).symm).toBlocks₂₂ -
        postY2 hhn P_rem (P_rem.responses (W_rem : Matrix (Fin m) (Fin m) ℝ)) *
          (postY2 hhn P_rem (P_rem.responses (W_rem : Matrix (Fin m) (Fin m) ℝ)))ᵀ)
        (Fin.cast (Nat.succ_sub_succ m n) a) (Fin.cast (Nat.succ_sub_succ m n) b)) := fun a b ↦ by
    rw [hV_eq, hVWVt, hY₂_eq]
    have he1 : splitAddEquiv (n + 1) (m + 1) hn (Sum.inr a) = Fin.succ ⟨n + a.1, by omega⟩ := by
      ext; simp [splitAddEquiv, finSumFinEquiv]; omega
    have he2 : splitAddEquiv (n + 1) (m + 1) hn (Sum.inr b) = Fin.succ ⟨n + b.1, by omega⟩ := by
      ext; simp [splitAddEquiv, finSumFinEquiv]; omega
    have he1' : splitAddEquiv n m hhn (Sum.inr (Fin.cast (Nat.succ_sub_succ m n) a)) =
        ⟨n + a.1, by omega⟩ := by
      ext; simp [splitAddEquiv, finSumFinEquiv]
    have he2' : splitAddEquiv n m hhn (Sum.inr (Fin.cast (Nat.succ_sub_succ m n) b)) =
        ⟨n + b.1, by omega⟩ := by
      ext; simp [splitAddEquiv, finSumFinEquiv]
    simp only [Matrix.sub_apply, Matrix.toBlocks₂₂, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, he1, he2, he1', he2', block1Matrix, Matrix.of_apply, Fin.cases_succ,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, Fin.cases_zero]
    have hca : (⟨a.1, by omega⟩ : Fin (m - n)) = Fin.cast (Nat.succ_sub_succ m n) a := rfl
    have hcb : (⟨b.1, by omega⟩ : Fin (m - n)) = Fin.cast (Nat.succ_sub_succ m n) b := rfl
    change (rec_res.1 *ᵥ y₀) ⟨n + a.1, _⟩ * (rec_res.1 *ᵥ y₀) ⟨n + b.1, _⟩ +
        (rec_res.1 * (W_rem : Matrix (Fin m) (Fin m) ℝ) * rec_res.1ᵀ) ⟨n + a.1, _⟩ ⟨n + b.1, _⟩ -
      ((rec_res.1 *ᵥ y₀) ⟨n + a.1, _⟩ * (rec_res.1 *ᵥ y₀) ⟨n + b.1, _⟩ +
        ∑ x : Fin n, rec_res.2.2 ⟨a.1, by omega⟩ x * rec_res.2.2 ⟨b.1, by omega⟩ x) =
      (rec_res.1 * (W_rem : Matrix (Fin m) (Fin m) ℝ) * rec_res.1ᵀ) ⟨n + a.1, _⟩ ⟨n + b.1, _⟩ -
        ∑ x : Fin n, rec_res.2.2 (Fin.cast (Nat.succ_sub_succ m n) a) x *
          rec_res.2.2 (Fin.cast (Nat.succ_sub_succ m n) b) x
    rw [hca, hcb]; ring
  simp only [postWtilde, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  rw [hM_apply i j, hM_apply j i]

/-- For zero queries, `postWtilde` is the identity on symmetric matrices. -/
lemma postWtilde_zero {d : ℕ} (hn : 0 ≤ d) (P : AdaptiveQueryProtocol d 0)
    (W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) :
    postWtilde hn P W = W := by
  apply Subtype.ext
  have hsymm : (W : Matrix (Fin d) (Fin d) ℝ)ᵀ = (W : Matrix (Fin d) (Fin d) ℝ) := by
    have h := (Matrix.isHermitian_iff_isSelfAdjoint.mpr W.2).eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  ext i j
  have he : ∀ k : Fin d, splitAddEquiv 0 d hn (Sum.inr k) = k := fun k ↦ by
    ext; simp [splitAddEquiv, finSumFinEquiv]
  simp only [postWtilde, postV, postY2, postData, Matrix.one_mul, Matrix.transpose_one,
    Matrix.mul_one, Matrix.zero_mul, sub_zero, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, Matrix.toBlocks₂₂, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, he, smul_eq_mul, Matrix.of_apply]
  have hij := congrFun (congrFun hsymm i) j
  simp only [Matrix.transpose_apply] at hij
  linarith

/-- Deterministic block decomposition `V W Vᵀ = [Y₁ Y₁ᵀ, Y₁ Y₂ᵀ; Y₂ Y₁ᵀ, Y₂ Y₂ᵀ + Wtilde]`. -/
lemma postData_block_eq :
    ∀ {d n : ℕ} (hn : n ≤ d) (P : AdaptiveQueryProtocol d n), P.IsOrthonormal →
      ∀ W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ),
        (W : Matrix (Fin d) (Fin d) ℝ).PosDef →
        let t := P.responses (W : Matrix (Fin d) (Fin d) ℝ)
        let V := postV hn P t
        let Y₁ := postY1 hn P t
        let Y₂ := postY2 hn P t
        let Wt := postWtilde hn P W
        (Wt : Matrix (Fin (d - n)) (Fin (d - n)) ℝ).PosDef ∧
        V * (W : Matrix (Fin d) (Fin d) ℝ) * Vᵀ =
          Matrix.reindex (splitAddEquiv n d hn) (splitAddEquiv n d hn)
            (Matrix.fromBlocks (Y₁ * Y₁ᵀ) (Y₁ * Y₂ᵀ) (Y₂ * Y₁ᵀ)
              (Y₂ * Y₂ᵀ + (Wt : Matrix (Fin (d - n)) (Fin (d - n)) ℝ)))
  | d, 0, hn, P, _, W, hW => by
    have hWt : postWtilde hn P W = W := postWtilde_zero hn P W
    refine ⟨by simpa [hWt] using hW, ?_⟩
    ext i j
    have he_inv : ∀ k : Fin d, (splitAddEquiv 0 d hn).symm k = Sum.inr k := fun k ↦ by
      apply (splitAddEquiv 0 d hn).injective
      rw [Equiv.apply_symm_apply]
      ext; simp [splitAddEquiv, finSumFinEquiv]
    simp [postV, postY1, postY2, postData, Matrix.reindex_apply, he_inv, hWt]
  | 0, _ + 1, hn, _, _, _, _ => absurd hn (by omega)
  | m + 1, n + 1, hn, P, hP, W, hW => by
    have hhn : n ≤ m := Nat.le_of_succ_le_succ hn
    let u₀ := P.query 0 Fin.elim0
    let V₀ := orthToZero u₀
    have hu₀ : u₀ ⬝ᵥ u₀ = 1 := ((AdaptiveQueryProtocol.isOrthonormal_iff P).mp hP 0 Fin.elim0).1
    obtain ⟨ha₀_pos, hblock, hW_rem_pd⟩ := block1Matrix_of_posDef hW hu₀
    let a₀ := postStepA0 u₀ ((W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ u₀)
    let y₀ := postStepY0 V₀ a₀ ((W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ u₀)
    let W_rem_mat : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of fun i j ↦ (V₀ * (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) * V₀ᵀ) i.succ j.succ -
        y₀ i * y₀ j
    let W_rem : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) :=
      ⟨W_rem_mat, Matrix.isHermitian_iff_isSelfAdjoint.mp hW_rem_pd.isHermitian⟩
    let P_rem := inducedSubProtocol u₀ a₀ y₀ P
    have hP_rem : P_rem.IsOrthonormal :=
      inducedSubProtocol_isOrthonormal hu₀ a₀ y₀ rfl hP
    have hblock' : orthToZero (P.query 0 Fin.elim0) *
        (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) * (orthToZero (P.query 0 Fin.elim0))ᵀ =
        block1Matrix a₀ y₀ (W_rem : Matrix (Fin m) (Fin m) ℝ) := hblock
    have hstep := postStep_eq_of_block1 hn P hP ha₀_pos hblock'
    obtain ⟨_, ha0_eq, hy0_eq, htrem_eq⟩ := hstep
    obtain ⟨hWt_rem_pd, hblock_rem⟩ := postData_block_eq hhn P_rem hP_rem W_rem hW_rem_pd
    have hWt_apply : ∀ a b : Fin (m + 1 - (n + 1)),
        (postWtilde hn P W : Matrix (Fin (m + 1 - (n + 1))) (Fin (m + 1 - (n + 1))) ℝ) a b =
          (postWtilde hhn P_rem W_rem : Matrix (Fin (m - n)) (Fin (m - n)) ℝ)
            (Fin.cast (Nat.succ_sub_succ m n) a) (Fin.cast (Nat.succ_sub_succ m n) b) :=
      postWtilde_succ_apply hn P hP ha₀_pos hblock'
    have hWt_pd : (postWtilde hn P W :
        Matrix (Fin (m + 1 - (n + 1))) (Fin (m + 1 - (n + 1))) ℝ).PosDef := by
      have hre : (postWtilde hn P W :
          Matrix (Fin (m + 1 - (n + 1))) (Fin (m + 1 - (n + 1))) ℝ) =
          (postWtilde hhn P_rem W_rem : Matrix (Fin (m - n)) (Fin (m - n)) ℝ).submatrix
            (Fin.cast (Nat.succ_sub_succ m n)) (Fin.cast (Nat.succ_sub_succ m n)) := by
        ext a b; exact hWt_apply a b
      rw [hre]
      exact Matrix.PosDef.submatrix hWt_rem_pd (finCongr (Nat.succ_sub_succ m n)).injective
    refine ⟨hWt_pd, ?_⟩
    set rec_res := postData hhn P_rem (P_rem.responses W_rem_mat)
    set L := Matrix.reindex (split1Equiv m) (split1Equiv m)
      (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 rec_res.1)
    set y₁ := rec_res.1 *ᵥ y₀; set Y₁r := rec_res.2.1; set Y₂r := rec_res.2.2
    set Y₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.reindex (split1Equiv n) (split1Equiv n)
        (Matrix.fromBlocks (Matrix.of fun _ _ ↦ a₀) 0
          (Matrix.of fun i _ ↦ y₁ ⟨i.1, lt_of_lt_of_le i.2 hhn⟩) Y₁r)
    set Y₂ : Matrix (Fin (m + 1 - (n + 1))) (Fin (n + 1)) ℝ :=
      Matrix.of fun i j ↦ Fin.cases (y₁ ⟨n + i.1, by omega⟩)
        (fun j' ↦ Y₂r ⟨i.1, by omega⟩ j') j
    have hdata : postData hn P (P.responses (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) =
        (L * V₀, Y₁, Y₂) := by
      rw [postData_succ]; simp only [ha0_eq, hy0_eq, htrem_eq]; rfl
    have hV_eq : postV hn P (P.responses (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) = L * V₀ :=
      congrArg Prod.fst hdata
    have hY₁_eq : postY1 hn P (P.responses (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) = Y₁ :=
      congrArg (Prod.fst ∘ Prod.snd) hdata
    have hY₂_eq : postY2 hn P (P.responses (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) = Y₂ :=
      congrArg (Prod.snd ∘ Prod.snd) hdata
    have hVWVt : (L * V₀) * (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) * (L * V₀)ᵀ =
        block1Matrix a₀ y₁ (rec_res.1 * W_rem_mat * rec_res.1ᵀ) := by
      have hassoc : (L * V₀) * (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) * (L * V₀)ᵀ =
          L * (V₀ * (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) * V₀ᵀ) * Lᵀ := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      rw [hassoc, hblock]
      exact block1Matrix_conj_fromBlocks a₀ y₀ W_rem_mat rec_res.1
    change postV hn P (P.responses (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) *
      (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *
      (postV hn P (P.responses (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)))ᵀ = _
    rw [hV_eq, hVWVt, hY₁_eq, hY₂_eq]
    have hY₁_0 : ∀ k : Fin (n + 1), Y₁ 0 k = Fin.cases a₀ (fun _ ↦ 0) k := fun k ↦ by
      cases k using Fin.cases <;> simp [Y₁, split1Equiv]
    have hY₁_s : ∀ (i : Fin n) (k : Fin (n + 1)),
        Y₁ i.succ k = Fin.cases (y₁ ⟨i.1, lt_of_lt_of_le i.2 hhn⟩) (fun k' ↦ Y₁r i k') k :=
      fun i k ↦ by cases k using Fin.cases <;> simp [Y₁, split1Equiv]
    have hY₂_a : ∀ (i : Fin (m + 1 - (n + 1))) (k : Fin (n + 1)),
        Y₂ i k = Fin.cases (y₁ ⟨n + i.1, by omega⟩) (fun k' ↦ Y₂r ⟨i.1, by omega⟩ k') k :=
      fun _ _ ↦ rfl
    have hsplit_inl : ∀ {a' : Fin m} {il : Fin n},
        (splitAddEquiv n m hhn).symm a' = Sum.inl il → a' = ⟨il.1, lt_of_lt_of_le il.2 hhn⟩ := by
      intro a' il h
      have ha' := (Equiv.symm_apply_eq (splitAddEquiv n m hhn)).mp h
      subst ha'; ext; simp [splitAddEquiv, finSumFinEquiv]
    have hsplit_inr : ∀ {a' : Fin m} {ir : Fin (m - n)},
        (splitAddEquiv n m hhn).symm a' = Sum.inr ir → a' = ⟨n + ir.1, by omega⟩ := by
      intro a' ir h
      have ha' := (Equiv.symm_apply_eq (splitAddEquiv n m hhn)).mp h
      subst ha'; ext; simp [splitAddEquiv, finSumFinEquiv]
    have hsplit_symm : ∀ a : Fin (m + 1),
        (splitAddEquiv (n + 1) (m + 1) hn).symm a =
          Fin.cases (Sum.inl 0)
            (fun a' ↦ Sum.map Fin.succ (Fin.cast (Nat.succ_sub_succ m n).symm)
              ((splitAddEquiv n m hhn).symm a')) a := fun a ↦ by
      apply (splitAddEquiv (n + 1) (m + 1) hn).injective
      rw [Equiv.apply_symm_apply]
      cases a using Fin.cases with
      | zero => ext; simp [splitAddEquiv, finSumFinEquiv]
      | succ a' =>
        rcases h : (splitAddEquiv n m hhn).symm a' with i' | j'
        · have ha' := hsplit_inl h
          simp only [Fin.cases_succ, h, Sum.map_inl]
          ext; simp [ha', splitAddEquiv, finSumFinEquiv]
        · have ha' := hsplit_inr h
          simp only [Fin.cases_succ, h, Sum.map_inr]
          ext; simp [ha', splitAddEquiv, finSumFinEquiv]; omega
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hsplit_symm]
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero =>
        simp [block1Matrix, Matrix.mul_apply, Fin.sum_univ_succ, hY₁_0, sq]
      | succ j' =>
        rcases hj : (splitAddEquiv n m hhn).symm j' with jl | jr
        · have hj' := hsplit_inl hj
          simp only [Fin.cases_zero, Fin.cases_succ, hj, Sum.map_inl, block1Matrix,
            Matrix.of_apply, Matrix.fromBlocks_apply₁₁, Matrix.mul_apply, Matrix.transpose_apply,
            Fin.sum_univ_succ, hY₁_0, hY₁_s]
          simp [hj']
        · have hj' := hsplit_inr hj
          simp only [Fin.cases_zero, Fin.cases_succ, hj, Sum.map_inr, block1Matrix,
            Matrix.of_apply, Matrix.fromBlocks_apply₁₂, Matrix.mul_apply, Matrix.transpose_apply,
            Fin.sum_univ_succ, hY₁_0, hY₂_a]
          simp [hj']
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        rcases hi : (splitAddEquiv n m hhn).symm i' with il | ir
        · have hi' := hsplit_inl hi
          simp only [Fin.cases_zero, Fin.cases_succ, hi, Sum.map_inl, block1Matrix,
            Matrix.of_apply, Matrix.fromBlocks_apply₁₁, Matrix.mul_apply, Matrix.transpose_apply,
            Fin.sum_univ_succ, hY₁_0, hY₁_s]
          rw [hi']; simp only [mul_zero, Finset.sum_const_zero, add_zero]; ring
        · have hi' := hsplit_inr hi
          simp only [Fin.cases_zero, Fin.cases_succ, hi, Sum.map_inr, block1Matrix,
            Matrix.of_apply, Matrix.fromBlocks_apply₂₁, Matrix.mul_apply, Matrix.transpose_apply,
            Fin.sum_univ_succ, hY₁_0, hY₂_a, Fin.val_cast]
          rw [hi']; simp only [mul_zero, Finset.sum_const_zero, add_zero]; ring
      | succ j' =>
        have hrem_ij : (rec_res.1 * W_rem_mat * rec_res.1ᵀ) i' j' =
            Matrix.fromBlocks (Y₁r * Y₁rᵀ) (Y₁r * Y₂rᵀ) (Y₂r * Y₁rᵀ)
              (Y₂r * Y₂rᵀ + (postWtilde hhn P_rem W_rem : Matrix (Fin (m - n)) (Fin (m - n)) ℝ))
              ((splitAddEquiv n m hhn).symm i') ((splitAddEquiv n m hhn).symm j') := by
          have h := congrFun (congrFun hblock_rem i') j'
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply] at h
          exact h
        rcases hi : (splitAddEquiv n m hhn).symm i' with il | ir <;>
          rcases hj : (splitAddEquiv n m hhn).symm j' with jl | jr
        · have hi' := hsplit_inl hi; have hj' := hsplit_inl hj
          rw [hi, hj] at hrem_ij
          simp only [Fin.cases_succ, hi, hj, Sum.map_inl, block1Matrix, Matrix.of_apply,
            Matrix.fromBlocks_apply₁₁]
          rw [hrem_ij]
          simp only [Matrix.fromBlocks_apply₁₁, Matrix.mul_apply, Matrix.transpose_apply,
            Fin.sum_univ_succ, hY₁_s, Fin.cases_zero, Fin.cases_succ, hi', hj']
        · have hi' := hsplit_inl hi; have hj' := hsplit_inr hj
          rw [hi, hj] at hrem_ij
          simp only [Fin.cases_succ, hi, hj, Sum.map_inl, Sum.map_inr, block1Matrix,
            Matrix.of_apply, Matrix.fromBlocks_apply₁₂]
          rw [hrem_ij]
          simp only [Matrix.fromBlocks_apply₁₂, Matrix.mul_apply, Matrix.transpose_apply,
            Fin.sum_univ_succ, hY₁_s, hY₂_a, Fin.cases_zero, Fin.cases_succ, Fin.val_cast,
            hi', hj']
        · have hi' := hsplit_inr hi; have hj' := hsplit_inl hj
          rw [hi, hj] at hrem_ij
          simp only [Fin.cases_succ, hi, hj, Sum.map_inl, Sum.map_inr, block1Matrix,
            Matrix.of_apply, Matrix.fromBlocks_apply₂₁]
          rw [hrem_ij]
          simp only [Matrix.fromBlocks_apply₂₁, Matrix.mul_apply, Matrix.transpose_apply,
            Fin.sum_univ_succ, hY₁_s, hY₂_a, Fin.cases_zero, Fin.cases_succ, Fin.val_cast,
            hi', hj']
        · have hi' := hsplit_inr hi; have hj' := hsplit_inr hj
          rw [hi, hj] at hrem_ij
          simp only [Fin.cases_succ, hi, hj, Sum.map_inr, block1Matrix, Matrix.of_apply,
            Matrix.fromBlocks_apply₂₂]
          rw [hrem_ij]
          simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.mul_apply,
            Matrix.transpose_apply, Fin.sum_univ_succ, hY₂_a, Fin.cases_zero, Fin.cases_succ,
            hWt_apply, Fin.val_cast, Fin.cast_cast, Fin.cast_refl, id_eq, hi', hj', add_assoc]

end WishartDecomposition

end Papers.arxiv_2506_22701
