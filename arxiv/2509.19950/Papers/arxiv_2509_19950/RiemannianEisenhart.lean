module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Kubů, Piergiulio Tempesta,
   "Stäckel and Eisenhart lifts, Haantjes geometry and Gravitation", arXiv:2509.19950,
   https://arxiv.org/abs/2509.19950, DOI: https://doi.org/10.1098/rspa.2025.1103. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2509_19950.StackelLift

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Quadratic Stäckel Geometry, Riemannian Eisenhart Lift, and Conformal Generalizations

This module formalizes classical quadratic Stäckel geometry, the equivalence between the
Riemannian Eisenhart lift and the Stäckel lift (including block Schur-complement inversion,
involution, Hamilton–Jacobi separation, and linear independence of differentials), the
Smorodinsky–Winternitz Cartesian lifts, and conformal Eisenhart lifts including the 2D Darboux III
oscillator under standard Lean axioms.

## Main declarations

* `quadStackelMetric`, `quadStackelPotential`, `quadStackelVec`, `quadStackelHamiltonians`:
  quadratic Stäckel Hamiltonians, equivalence with `stackelHamiltonians`, mutual involution, and
  Hamilton–Jacobi separation.
* `riemEisenhartLiftMatrix`, `inv_riemEisenhartLiftMatrix`, `riemEisenhartHamiltonians`:
  Riemannian Eisenhart lifting matrix `[S, -W; 0ᵀ, 1]`, Schur-complement inverse `[[S⁻¹, S⁻¹ W],
  [0ᵀ, 1]]`, lifted Hamiltonians `(H̃_1, ..., H̃_n, p_u²)`, geodesic metric correspondence,
  `p_u = 1` reduction, mutual involution, Hamilton–Jacobi separation, and linear independence of
  differentials `dH̃_j`.
* `swCartHamiltonians`, `swLiftMatrix`, `inv_swLiftMatrix`, `swLiftHamiltonians`:
  Smorodinsky–Winternitz Cartesian 2D system and its 3D Eisenhart–Stäckel lift.
* `conformalLiftMatrix`, `conformalFactor`, `det_conformalLiftMatrix`, `inv_conformalLiftMatrix`,
  `conformalLiftHamiltonians`: conformal Eisenhart lifting matrix `[S, -W; Cᵀ, 1]`, Schur-complement
  inverse, specialization `C(q) = c(q) e_0` giving `H̃_1 = Ω⁻¹ (...)`, mutual involution for
  constant `C`, and the explicit 2D Darboux III oscillator.

## Source correspondence

* Kubů and Tempesta, *Stäckel and Eisenhart lifts, Haantjes geometry and Gravitation*
  (`arXiv:2509.19950`): Section `\ref{sec:3.2}` (`\ref{eq:SM}`, `\ref{eq:stackel_data}`,
  `\ref{eq:1.9}`), Section `\ref{sec:3.5}` (`Theorem~\ref{theo:1}`, `\ref{eq:H}`,
  `\ref{eq:lifting-matrix}`, `\ref{eq:lifted-H}`, `\ref{eq:lifted-inverse}`), and Section
  `\ref{sec:3.6}` (`\ref{eq:3.18}`, `\ref{Stackel 1}`, `\ref{eq:Lor lift1}`,
  `Remark~\ref{rmk:conformal}`).

## Formalization notes

None.
-/

public section

noncomputable section

open scoped Manifold ContDiff InnerProductSpace Gradient Matrix

namespace Papers.arxiv_2509_19950

/-! ### 0. Internal calculus helpers -/

private def qProjCLM {n : ℕ} (i : Fin n) : PhaseSpace n →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.fst ℝ _ _)

private def pProjCLM {n : ℕ} (i : Fin n) : PhaseSpace n →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.snd ℝ _ _)

private theorem differentiableAt_qCoord {n : ℕ} (i : Fin n) (x : PhaseSpace n) :
    DifferentiableAt ℝ (fun y : PhaseSpace n ↦ y.1 i) x :=
  (qProjCLM i).differentiableAt

private theorem differentiableAt_pCoord {n : ℕ} (i : Fin n) (x : PhaseSpace n) :
    DifferentiableAt ℝ (fun y : PhaseSpace n ↦ y.2 i) x :=
  (pProjCLM i).differentiableAt

private theorem poissonBracket_stdOmega_linComb {n : ℕ} {ι : Type*} (s : Finset ι)
    {H : ι → PhaseSpace n → ℝ} {x : PhaseSpace n} (a b : ι → ℝ)
    (hH : ∀ k ∈ s, DifferentiableAt ℝ (H k) x)
    (hpb : ∀ i ∈ s, ∀ j ∈ s, (stdOmega n).poissonBracket (H i) (H j) x = 0) :
    (stdOmega n).poissonBracket (fun y ↦ ∑ i ∈ s, a i * H i y)
      (fun y ↦ ∑ j ∈ s, b j * H j y) x = 0 := by
  have hL : DifferentiableAt ℝ (fun y ↦ ∑ i ∈ s, a i * H i y) x :=
    DifferentiableAt.fun_sum fun i hi ↦ (hH i hi).const_mul (a i)
  have hR : DifferentiableAt ℝ (fun y ↦ ∑ j ∈ s, b j * H j y) x :=
    DifferentiableAt.fun_sum fun j hj ↦ (hH j hj).const_mul (b j)
  rw [poissonBracket_stdOmega_eq_sum hL hR]
  have hsum : ∀ r : Fin n,
      (pderivQ r (fun y ↦ ∑ i ∈ s, a i * H i y) x *
          pderivP r (fun y ↦ ∑ j ∈ s, b j * H j y) x -
        pderivP r (fun y ↦ ∑ i ∈ s, a i * H i y) x *
          pderivQ r (fun y ↦ ∑ j ∈ s, b j * H j y) x) =
      ∑ i ∈ s, ∑ j ∈ s, a i * b j *
        (pderivQ r (H i) x * pderivP r (H j) x -
          pderivP r (H i) x * pderivQ r (H j) x) := fun r ↦ by
    rw [pderivQ_sum s r (fun i hi ↦ (hH i hi).const_mul (a i)),
      pderivP_sum s r (fun j hj ↦ (hH j hj).const_mul (b j)),
      pderivP_sum s r (fun i hi ↦ (hH i hi).const_mul (a i)),
      pderivQ_sum s r (fun j hj ↦ (hH j hj).const_mul (b j))]
    rw [Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [pderivQ_const_mul r (a i) (hH i hi), pderivP_const_mul r (b j) (hH j hj),
      pderivP_const_mul r (a i) (hH i hi), pderivQ_const_mul r (b j) (hH j hj)]
    ring
  simp_rw [hsum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hij := hpb i hi j hj
  rw [poissonBracket_stdOmega_eq_sum (hH i hi) (hH j hj)] at hij
  simp_rw [← Finset.mul_sum, hij, mul_zero]

/-! ### 1. Section 3.2: Quadratic Stäckel geometry -/

/-- Diagonal contravariant metric coefficients `g_j^{kk}(q) = (S⁻¹)_{jk}`. -/
def quadStackelMetric {n : ℕ} (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (x : PhaseSpace n) (j k : Fin n) : ℝ := (S x)⁻¹ j k

/-- Unfolding lemma for `quadStackelMetric`. -/
theorem quadStackelMetric_def {n : ℕ} (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ) :
    quadStackelMetric S = fun x j k ↦ (S x)⁻¹ j k := by rfl

/-- Pointwise evaluation of `quadStackelMetric`. -/
@[simp] theorem quadStackelMetric_apply {n : ℕ} (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (x : PhaseSpace n) (j k : Fin n) : quadStackelMetric S x j k = (S x)⁻¹ j k := by rfl

/-- Stäckel scalar potentials `V_j(q) = ∑ i, g_j^{ii}(q) * W_i(q^i)`. -/
def quadStackelPotential {n : ℕ} (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (W : Fin n → ℝ → ℝ) (x : PhaseSpace n) (j : Fin n) : ℝ :=
  ∑ i : Fin n, quadStackelMetric S x j i * W i (x.1 i)

/-- Unfolding lemma for `quadStackelPotential`. -/
theorem quadStackelPotential_def {n : ℕ} (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (W : Fin n → ℝ → ℝ) : quadStackelPotential S W =
      fun x j ↦ ∑ i : Fin n, quadStackelMetric S x j i * W i (x.1 i) := by rfl

/-- Pointwise evaluation of `quadStackelPotential`. -/
@[simp] theorem quadStackelPotential_apply {n : ℕ} (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (W : Fin n → ℝ → ℝ) (x : PhaseSpace n) (j : Fin n) :
    quadStackelPotential S W x j = ∑ i : Fin n, quadStackelMetric S x j i * W i (x.1 i) := by rfl

/-- Separated quadratic Stäckel vector `f_i(q^i, p_i) = p_i² / 2 + W_i(q^i)`. -/
def quadStackelVec {n : ℕ} (W : Fin n → ℝ → ℝ) (x : PhaseSpace n) (i : Fin n) : ℝ :=
  (x.2 i) ^ 2 / 2 + W i (x.1 i)

/-- Unfolding lemma for `quadStackelVec`. -/
theorem quadStackelVec_def {n : ℕ} (W : Fin n → ℝ → ℝ) :
    quadStackelVec W = fun x i ↦ (x.2 i) ^ 2 / 2 + W i (x.1 i) := by rfl

/-- Pointwise evaluation of `quadStackelVec`. -/
@[simp] theorem quadStackelVec_apply {n : ℕ} (W : Fin n → ℝ → ℝ) (x : PhaseSpace n) (i : Fin n) :
    quadStackelVec W x i = (x.2 i) ^ 2 / 2 + W i (x.1 i) := by rfl

/-- `quadStackelVec W` is a generalized Stäckel vector. -/
theorem isSeparatedVec_quadStackelVec {n : ℕ} (W : Fin n → ℝ → ℝ) :
    IsSeparatedVec (quadStackelVec W) := by
  rw [isSeparatedVec_iff]; intro i x y hq hp; simp only [quadStackelVec_apply, hq, hp]

/-- Quadratic Stäckel Hamiltonians `H_j = (1 / 2) ∑ k, g_j^{kk}(q) p_k² + V_j(q)`. -/
def quadStackelHamiltonians {n : ℕ} (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (W : Fin n → ℝ → ℝ) (x : PhaseSpace n) (j : Fin n) : ℝ :=
  (1 / 2) * ∑ k : Fin n, quadStackelMetric S x j k * (x.2 k) ^ 2 + quadStackelPotential S W x j

/-- Unfolding lemma for `quadStackelHamiltonians`. -/
theorem quadStackelHamiltonians_def {n : ℕ} (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (W : Fin n → ℝ → ℝ) : quadStackelHamiltonians S W = fun x j ↦
      (1 / 2) * ∑ k : Fin n, quadStackelMetric S x j k * (x.2 k) ^ 2 +
        quadStackelPotential S W x j := by rfl

/-- Pointwise evaluation of `quadStackelHamiltonians`. -/
@[simp] theorem quadStackelHamiltonians_apply {n : ℕ} (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (W : Fin n → ℝ → ℝ) (x : PhaseSpace n) (j : Fin n) : quadStackelHamiltonians S W x j =
      (1 / 2) * ∑ k : Fin n, quadStackelMetric S x j k * (x.2 k) ^ 2 +
        quadStackelPotential S W x j := by rfl

/-- A configuration row-separated Stäckel matrix depends only on `x.1 = q`. -/
theorem IsConfigRowSeparated.stackelMatrix_eq_fst {n : ℕ}
    {S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ} (hS : IsConfigRowSeparated S)
    (x : PhaseSpace n) : S x = S (x.1, 0) := by
  ext i j; exact isConfigRowSeparated_iff.mp hS i j x (x.1, 0) rfl

/-- Equivalence between `quadStackelHamiltonians S W` and
`stackelHamiltonians S (quadStackelVec W)`. -/
theorem quadStackelHamiltonians_eq_stackelHamiltonians {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ) (W : Fin n → ℝ → ℝ) (x : PhaseSpace n)
    (j : Fin n) :
    quadStackelHamiltonians S W x j = stackelHamiltonians S (quadStackelVec W) x j := by
  simp only [quadStackelHamiltonians_apply, quadStackelPotential_apply, quadStackelMetric_apply,
    stackelHamiltonians_apply, quadStackelVec_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private theorem differentiableAt_quadStackelVec {n : ℕ} {W : Fin n → ℝ → ℝ}
    {x : PhaseSpace n} (hW : ∀ i, DifferentiableAt ℝ (W i) (x.1 i)) (i : Fin n) :
    DifferentiableAt ℝ (fun y ↦ quadStackelVec W y i) x := by
  have heq : (fun y : PhaseSpace n ↦ quadStackelVec W y i) =
      fun y ↦ (y.2 i) ^ 2 * (1 / 2 : ℝ) + W i (y.1 i) :=
    funext fun y ↦ by simp [quadStackelVec_apply, div_eq_mul_inv]
  rw [heq]; exact (((differentiableAt_pCoord i x).pow 2).mul_const _).add
    ((hW i).comp x (differentiableAt_qCoord i x))

/-- Mutual involution of `quadStackelHamiltonians` under `stdOmega n` and `paperOmega n`. -/
theorem poissonBracket_quadStackelHamiltonians_eq_zero {n : ℕ}
    {S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ} {W : Fin n → ℝ → ℝ} {x : PhaseSpace n}
    (hS_sep : IsConfigRowSeparated S)
    (hS_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ S y i j) x)
    (hW_diff : ∀ i, DifferentiableAt ℝ (W i) (x.1 i)) (hdet : (S x).det ≠ 0) (a b : Fin n) :
    (stdOmega n).poissonBracket
        (fun y ↦ quadStackelHamiltonians S W y a)
        (fun y ↦ quadStackelHamiltonians S W y b) x = 0 ∧
      (paperOmega n).poissonBracket
        (fun y ↦ quadStackelHamiltonians S W y a)
        (fun y ↦ quadStackelHamiltonians S W y b) x = 0 := by
  have heq : ∀ j, (fun y ↦ quadStackelHamiltonians S W y j) =
      fun y ↦ stackelHamiltonians S (quadStackelVec W) y j :=
    fun j ↦ funext fun y ↦ quadStackelHamiltonians_eq_stackelHamiltonians S W y j
  have hstd : (stdOmega n).poissonBracket (fun y ↦ quadStackelHamiltonians S W y a)
      (fun y ↦ quadStackelHamiltonians S W y b) x = 0 := by
    rw [heq a, heq b]
    exact poissonBracket_stackelHamiltonians_eq_zero hS_sep.isRowSeparated
      (isSeparatedVec_quadStackelVec W) hS_diff (differentiableAt_quadStackelVec hW_diff)
      hdet a b
  exact ⟨hstd, (poissonBracket_paperOmega_eq_zero_iff _ _ x).mpr hstd⟩

/-- Hamilton–Jacobi separation equivalence for quadratic Stäckel systems. -/
theorem hamiltonJacobi_quadStackel_iff_separation {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ) (W : Fin n → ℝ → ℝ)
    (W_HJ : EuclideanSpace ℝ (Fin n) → ℝ) (q : EuclideanSpace ℝ (Fin n)) (h : Fin n → ℝ)
    (hdet : (S (q, gradient W_HJ q)).det ≠ 0) :
    quadStackelHamiltonians S W (q, gradient W_HJ q) = h ↔
      ∀ i : Fin n,
        (gradient W_HJ q i) ^ 2 / 2 + W i (q i) -
          ∑ j : Fin n, S (q, gradient W_HJ q) i j * h j = 0 := by
  have heq : quadStackelHamiltonians S W (q, gradient W_HJ q) =
      stackelHamiltonians S (quadStackelVec W) (q, gradient W_HJ q) :=
    funext fun j ↦ quadStackelHamiltonians_eq_stackelHamiltonians S W (q, gradient W_HJ q) j
  rw [heq]; exact hamiltonJacobi_iff_separation S (quadStackelVec W) W_HJ q h hdet

/-! ### 2. Section 3.5 Theorem 1: Riemannian Eisenhart lift as a Stäckel lift -/

/-- The Riemannian Eisenhart lifting matrix `ℒ^{(n+1)} = [[S, -W], [0ᵀ, 1]]`. -/
def riemEisenhartLiftMatrix {n : ℕ} (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (W : Fin n → ℝ → ℝ) : PhaseSpace (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  stackelLiftMatrix S (fun i q _ ↦ -W i q) (fun _ _ ↦ 1)

/-- Unfolding lemma for `riemEisenhartLiftMatrix`. -/
theorem riemEisenhartLiftMatrix_def {n : ℕ} (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (W : Fin n → ℝ → ℝ) :
    riemEisenhartLiftMatrix S W = stackelLiftMatrix S (fun i q _ ↦ -W i q) (fun _ _ ↦ 1) := by rfl

/-- `riemEisenhartLiftMatrix` is configuration row-separated whenever `S` is. -/
theorem isConfigRowSeparated_riemEisenhartLiftMatrix {n : ℕ}
    {S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ} (hS : IsConfigRowSeparated S)
    (W : Fin n → ℝ → ℝ) : IsConfigRowSeparated (riemEisenhartLiftMatrix S W) :=
  isConfigRowSeparated_stackelLiftMatrix hS (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- Determinant of `riemEisenhartLiftMatrix`: `det ℒ^{(n+1)} = det S`. -/
@[simp] theorem det_riemEisenhartLiftMatrix {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ) (W : Fin n → ℝ → ℝ)
    (x : PhaseSpace (n + 1)) :
    (riemEisenhartLiftMatrix S W x).det = (S (dropLastPhase x)).det := by
  rw [riemEisenhartLiftMatrix_def, det_stackelLiftMatrix, one_mul]

/-- Explicit Schur-complement inverse of `riemEisenhartLiftMatrix`: `[[S⁻¹, S⁻¹ W], [0ᵀ, 1]]`. -/
theorem inv_riemEisenhartLiftMatrix {n : ℕ} (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (W : Fin n → ℝ → ℝ) (x : PhaseSpace (n + 1)) (hS : (S (dropLastPhase x)).det ≠ 0) :
    (riemEisenhartLiftMatrix S W x)⁻¹ =
      Matrix.of fun i j ↦ Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0) j)
        (fun i' ↦ Fin.lastCases (quadStackelPotential S W (dropLastPhase x) i')
          (fun j' ↦ quadStackelMetric S (dropLastPhase x) i' j') j) i := by
  rw [riemEisenhartLiftMatrix_def, inv_stackelLiftMatrix S _ _ x hS one_ne_zero]
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
    simp [quadStackelPotential_apply, quadStackelMetric_apply, Finset.mul_sum]

/-- Stäckel vector `(p_1² / 2, ..., p_n² / 2, p_u²)` for the Riemannian Eisenhart lift. -/
def riemEisenhartVec {n : ℕ} (x : PhaseSpace (n + 1)) : Fin (n + 1) → ℝ :=
  Fin.lastCases ((lastP x) ^ 2) (fun i ↦ (x.2 i.castSucc) ^ 2 / 2)

/-- Unfolding lemma for `riemEisenhartVec`. -/
theorem riemEisenhartVec_def {n : ℕ} : riemEisenhartVec (n := n) =
    fun x ↦ Fin.lastCases ((lastP x) ^ 2) (fun i ↦ (x.2 i.castSucc) ^ 2 / 2) := by rfl

/-- First `n` entries of `riemEisenhartVec`. -/
@[simp] theorem riemEisenhartVec_castSucc {n : ℕ} (x : PhaseSpace (n + 1)) (i : Fin n) :
    riemEisenhartVec x i.castSucc = (x.2 i.castSucc) ^ 2 / 2 := by simp [riemEisenhartVec_def]

/-- Last entry of `riemEisenhartVec`. -/
@[simp] theorem riemEisenhartVec_last {n : ℕ} (x : PhaseSpace (n + 1)) :
    riemEisenhartVec x (Fin.last n) = (lastP x) ^ 2 := by simp [riemEisenhartVec_def]

/-- `riemEisenhartVec` is a separated Stäckel vector. -/
theorem isSeparatedVec_riemEisenhartVec {n : ℕ} :
    IsSeparatedVec (riemEisenhartVec (n := n)) := by
  rw [isSeparatedVec_iff]; intro i x y _ hp
  cases i using Fin.lastCases with
  | last => simp [lastP_apply, hp]
  | cast i' => simp [hp]

/-- Lifted Hamiltonians `(H̃_1, ..., H̃_{n+1})` generated by the Riemannian Eisenhart Stäckel lift.
-/
def riemEisenhartHamiltonians {n : ℕ} (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (W : Fin n → ℝ → ℝ) (x : PhaseSpace (n + 1)) : Fin (n + 1) → ℝ :=
  stackelHamiltonians (riemEisenhartLiftMatrix S W) riemEisenhartVec x

/-- Unfolding lemma for `riemEisenhartHamiltonians`. -/
theorem riemEisenhartHamiltonians_def {n : ℕ} (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (W : Fin n → ℝ → ℝ) : riemEisenhartHamiltonians S W =
      stackelHamiltonians (riemEisenhartLiftMatrix S W) riemEisenhartVec := by rfl

/-- Explicit formula for the first `n` lifted Hamiltonians in Theorem 1:
`H̃_j = (1 / 2) ∑ i, g_j^{ii}(q) p_i² + V_j(q) p_u²`. -/
@[simp] theorem riemEisenhartHamiltonians_castSucc {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ) (W : Fin n → ℝ → ℝ)
    (x : PhaseSpace (n + 1)) (hS : (S (dropLastPhase x)).det ≠ 0) (j : Fin n) :
    riemEisenhartHamiltonians S W x j.castSucc =
      (1 / 2) * ∑ i : Fin n, quadStackelMetric S (dropLastPhase x) j i * (x.2 i.castSucc) ^ 2 +
        quadStackelPotential S W (dropLastPhase x) j * (lastP x) ^ 2 := by
  rw [riemEisenhartHamiltonians_def, riemEisenhartLiftMatrix_def,
    stackelLiftHamiltonians_castSucc S _ _ _ x hS one_ne_zero j]
  simp only [riemEisenhartVec_castSucc, riemEisenhartVec_last, quadStackelPotential_apply,
    quadStackelMetric_apply, inv_one, one_mul]
  rw [sub_eq_add_neg]
  have h1 : (∑ k : Fin n, (S (dropLastPhase x))⁻¹ j k * ((x.2 k.castSucc) ^ 2 / 2)) =
      (1 / 2) * ∑ i : Fin n, (S (dropLastPhase x))⁻¹ j i * (x.2 i.castSucc) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : -((∑ k : Fin n, (S (dropLastPhase x))⁻¹ j k * -W k (x.1 k.castSucc)) *
        (lastP x) ^ 2) =
      (∑ i : Fin n, (S (dropLastPhase x))⁻¹ j i * W i (x.1 i.castSucc)) * (lastP x) ^ 2 := by
    rw [← neg_mul, ← Finset.sum_neg_distrib]
    exact congrArg (· * (lastP x) ^ 2) (Finset.sum_congr rfl fun k _ ↦ by ring)
  rw [h1, h2]; simp only [dropLastPhase_fst_apply]

/-- Explicit formula for the `(n + 1)`-st lifted Hamiltonian in Theorem 1: `H̃_{n+1} = p_u²`. -/
@[simp] theorem riemEisenhartHamiltonians_last {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ) (W : Fin n → ℝ → ℝ)
    (x : PhaseSpace (n + 1)) (hS : (S (dropLastPhase x)).det ≠ 0) :
    riemEisenhartHamiltonians S W x (Fin.last n) = (lastP x) ^ 2 := by
  rw [riemEisenhartHamiltonians_def, riemEisenhartLiftMatrix_def,
    stackelLiftHamiltonians_last S _ _ _ x hS one_ne_zero]
  simp

/-- Diagonal contravariant metric `diag(g_j^{11}, ..., g_j^{nn}, 2 V_j)` on `PhaseSpace (n + 1)`
associated with `H̃_j` (`j = 0` gives the Riemannian Eisenhart metric with `A = 0`). -/
def riemEisenhartGeodesicMetric {n : ℕ} (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (W : Fin n → ℝ → ℝ) (j : Fin n) (x : PhaseSpace (n + 1)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.diagonal (Fin.lastCases (2 * quadStackelPotential S W (dropLastPhase x) j)
    (fun i ↦ quadStackelMetric S (dropLastPhase x) j i))

/-- Each lifted Hamiltonian `H̃_j` (`j < n`) is the geodesic quadratic form of
`riemEisenhartGeodesicMetric S W j`. -/
theorem riemEisenhartHamiltonians_eq_geodesicQuadForm {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ) (W : Fin n → ℝ → ℝ)
    (x : PhaseSpace (n + 1)) (hS : (S (dropLastPhase x)).det ≠ 0) (j : Fin n) :
    riemEisenhartHamiltonians S W x j.castSucc =
      (1 / 2) * ∑ μ : Fin (n + 1), ∑ ν : Fin (n + 1),
        riemEisenhartGeodesicMetric S W j x μ ν * x.2 μ * x.2 ν := by
  rw [riemEisenhartHamiltonians_castSucc S W x hS j]
  simp only [riemEisenhartGeodesicMetric, Matrix.diagonal_apply]
  let d : Fin (n + 1) → ℝ := Fin.lastCases
    (2 * quadStackelPotential S W (dropLastPhase x) j)
    (fun i ↦ quadStackelMetric S (dropLastPhase x) j i)
  change _ = (1 / 2) * ∑ μ : Fin (n + 1), ∑ ν : Fin (n + 1),
    (if μ = ν then d μ else 0) * x.2 μ * x.2 ν
  have hdiag : ∀ μ : Fin (n + 1),
      (∑ ν : Fin (n + 1), (if μ = ν then d μ else 0) * x.2 μ * x.2 ν) =
        d μ * (x.2 μ) ^ 2 := fun μ ↦ by
    have hinner : ∀ ν : Fin (n + 1), (if μ = ν then d μ else 0) * x.2 μ * x.2 ν =
        if μ = ν then d μ * (x.2 μ) ^ 2 else 0 := fun ν ↦ by
      by_cases hμν : μ = ν <;> simp [hμν]; ring
    simp only [hinner, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [hdiag, Fin.sum_univ_castSucc, d, Fin.lastCases_castSucc, Fin.lastCases_last,
    lastP_apply]
  ring

/-- Symplectic reduction at `p_u = 1` recovers the original quadratic Stäckel Hamiltonians. -/
theorem riemEisenhartHamiltonians_extendPhase_one {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ) (W : Fin n → ℝ → ℝ)
    (y : PhaseSpace n) (u : ℝ) (hS : (S y).det ≠ 0) (j : Fin n) :
    riemEisenhartHamiltonians S W (extendPhase y u 1) j.castSucc =
      quadStackelHamiltonians S W y j := by
  have hS' : (S (dropLastPhase (extendPhase y u 1))).det ≠ 0 := by
    simpa [dropLastPhase_extendPhase] using hS
  rw [riemEisenhartHamiltonians_castSucc S W (extendPhase y u 1) hS' j,
    dropLastPhase_extendPhase, lastP_extendPhase]
  simp [quadStackelHamiltonians_apply, extendPhase_def]

/-- Homogeneity of degree `2` in the momenta when `S` is configuration row-separated. -/
theorem riemEisenhartHamiltonians_smul_snd {n : ℕ}
    {S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ} (hS_sep : IsConfigRowSeparated S)
    (W : Fin n → ℝ → ℝ) (x : PhaseSpace (n + 1)) (hS : (S (dropLastPhase x)).det ≠ 0)
    (c : ℝ) (j : Fin (n + 1)) :
    riemEisenhartHamiltonians S W (x.1, c • x.2) j =
      c ^ 2 * riemEisenhartHamiltonians S W x j := by
  have hdrop : dropLastPhase (x.1, c • x.2) = ((dropLastPhase x).1, c • (dropLastPhase x).2) := by
    ext i <;> simp [dropLastPhase_def]
  have hS_eq : S (dropLastPhase (x.1, c • x.2)) = S (dropLastPhase x) := by
    rw [hdrop]
    exact (hS_sep.stackelMatrix_eq_fst ((dropLastPhase x).1, c • (dropLastPhase x).2)).trans
      (hS_sep.stackelMatrix_eq_fst (dropLastPhase x)).symm
  have hS' : (S (dropLastPhase (x.1, c • x.2))).det ≠ 0 := by rwa [hS_eq]
  refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · rw [riemEisenhartHamiltonians_last S W (x.1, c • x.2) hS',
      riemEisenhartHamiltonians_last S W x hS]
    simp only [lastP_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · rw [riemEisenhartHamiltonians_castSucc S W (x.1, c • x.2) hS' j',
      riemEisenhartHamiltonians_castSucc S W x hS j']
    simp only [quadStackelPotential_apply, quadStackelMetric_apply, lastP_apply, PiLp.smul_apply,
      smul_eq_mul]
    rw [hS_eq, hdrop]
    simp only [dropLastPhase_fst_apply]
    have hsum : (∑ i : Fin n, (S (dropLastPhase x))⁻¹ j' i * (c * x.2 i.castSucc) ^ 2) =
        c ^ 2 * ∑ i : Fin n, (S (dropLastPhase x))⁻¹ j' i * (x.2 i.castSucc) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]; ring

private theorem differentiableAt_riemEisenhartLiftMatrix {n : ℕ}
    {S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ} {W : Fin n → ℝ → ℝ}
    {x : PhaseSpace (n + 1)}
    (hS_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ S y i j) (dropLastPhase x))
    (hW_diff : ∀ i, DifferentiableAt ℝ (W i) (x.1 i.castSucc)) (i j : Fin (n + 1)) :
    DifferentiableAt ℝ (fun y ↦ riemEisenhartLiftMatrix S W y i j) x := by
  rw [riemEisenhartLiftMatrix_def]
  exact differentiableAt_stackelLiftMatrix hS_diff
    (fun k ↦ ((hW_diff k).comp x (differentiableAt_qCoord k.castSucc x)).neg)
    (differentiableAt_const (1 : ℝ)) i j

private theorem differentiableAt_riemEisenhartVec {n : ℕ} (x : PhaseSpace (n + 1))
    (i : Fin (n + 1)) : DifferentiableAt ℝ (fun y ↦ riemEisenhartVec y i) x := by
  cases i using Fin.lastCases with
  | last =>
    have heq : (fun y ↦ riemEisenhartVec y (Fin.last n)) = fun y ↦ (y.2 (Fin.last n)) ^ 2 :=
      funext fun y ↦ by simp
    rw [heq]; exact (differentiableAt_pCoord (Fin.last n) x).pow 2
  | cast i' =>
    have heq : (fun y ↦ riemEisenhartVec y i'.castSucc) =
        fun y ↦ (y.2 i'.castSucc) ^ 2 * (1 / 2 : ℝ) :=
      funext fun y ↦ by simp [div_eq_mul_inv]
    rw [heq]; exact ((differentiableAt_pCoord i'.castSucc x).pow 2).mul_const (1 / 2 : ℝ)

/-- Conservation of the lifted momentum `p_u`: `{H̃_a, p_u} = 0` under `stdOmega` and
`paperOmega`. -/
theorem poissonBracket_riemEisenhartHamiltonians_lastP_eq_zero {n : ℕ}
    {S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ} {W : Fin n → ℝ → ℝ}
    {x : PhaseSpace (n + 1)}
    (hS_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ S y i j) (dropLastPhase x))
    (hW_diff : ∀ i, DifferentiableAt ℝ (W i) (x.1 i.castSucc))
    (hdet : (S (dropLastPhase x)).det ≠ 0) (a : Fin (n + 1)) :
    (stdOmega (n + 1)).poissonBracket
        (fun y ↦ riemEisenhartHamiltonians S W y a) lastP x = 0 ∧
      (paperOmega (n + 1)).poissonBracket
        (fun y ↦ riemEisenhartHamiltonians S W y a) lastP x = 0 := by
  have hH_diff : DifferentiableAt ℝ (fun y ↦ riemEisenhartHamiltonians S W y a) x := by
    rw [riemEisenhartHamiltonians_def]
    exact differentiableAt_stackelHamiltonians
      (differentiableAt_riemEisenhartLiftMatrix hS_diff hW_diff)
      (differentiableAt_riemEisenhartVec x)
      (by simpa [det_riemEisenhartLiftMatrix] using hdet) a
  have hp_diff : DifferentiableAt ℝ (lastP (n := n)) x := by
    rw [lastP_def]; exact differentiableAt_pCoord (Fin.last n) x
  have hu_const : ∀ t : ℝ,
      riemEisenhartHamiltonians S W (x + t • qBasisVec (Fin.last n)) a =
        riemEisenhartHamiltonians S W x a := fun t ↦ by
    have hdrop : dropLastPhase (x + t • qBasisVec (Fin.last n)) = dropLastPhase x := by
      ext k <;> simp [dropLastPhase_def, qBasisVec_def, Fin.castSucc_ne_last]
    have hmat : riemEisenhartLiftMatrix S W (x + t • qBasisVec (Fin.last n)) =
        riemEisenhartLiftMatrix S W x := by
      ext i j; refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;>
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp [riemEisenhartLiftMatrix_def]
      · simp [riemEisenhartLiftMatrix_def]
      · simp [riemEisenhartLiftMatrix_def, qBasisVec_def, Fin.castSucc_ne_last]
      · simp only [riemEisenhartLiftMatrix_def, stackelLiftMatrix_castSucc_castSucc, hdrop]
    have hvec : riemEisenhartVec (x + t • qBasisVec (Fin.last n)) = riemEisenhartVec x := by
      ext i; cases i using Fin.lastCases <;> simp [qBasisVec_def]
    simp only [riemEisenhartHamiltonians_def, stackelHamiltonians_def, hmat, hvec]
  have hstd : (stdOmega (n + 1)).poissonBracket
      (fun y ↦ riemEisenhartHamiltonians S W y a) lastP x = 0 := by
    rw [poissonBracket_stdOmega_eq_sum hH_diff hp_diff]
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    have hlastP_eq : (lastP (n := n)) = pCoord (Fin.last n) :=
      funext fun y ↦ by simp [lastP_apply, pCoord_apply]
    rw [hlastP_eq, pderivQ_pCoord, mul_zero, sub_zero, pderivP_pCoord]
    by_cases hμ : Fin.last n = μ
    · subst hμ
      simp [pderivQ_eq_zero_of_const_along (F := fun y ↦ riemEisenhartHamiltonians S W y a)
        hu_const]
    · simp [hμ]
  exact ⟨hstd, (poissonBracket_paperOmega_eq_zero_iff _ _ x).mpr hstd⟩

/-- **Theorem 1 (Involution)**: `(H̃_1, ..., H̃_{n+1})` are pairwise in involution under both
`stdOmega (n + 1)` and `paperOmega (n + 1)`. -/
theorem poissonBracket_riemEisenhartHamiltonians_eq_zero {n : ℕ}
    {S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ} {W : Fin n → ℝ → ℝ}
    {x : PhaseSpace (n + 1)} (hS_sep : IsRowSeparated S)
    (hS_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ S y i j) (dropLastPhase x))
    (hW_diff : ∀ i, DifferentiableAt ℝ (W i) (x.1 i.castSucc))
    (hdet : (S (dropLastPhase x)).det ≠ 0) (a b : Fin (n + 1)) :
    (stdOmega (n + 1)).poissonBracket
        (fun y ↦ riemEisenhartHamiltonians S W y a)
        (fun y ↦ riemEisenhartHamiltonians S W y b) x = 0 ∧
      (paperOmega (n + 1)).poissonBracket
        (fun y ↦ riemEisenhartHamiltonians S W y a)
        (fun y ↦ riemEisenhartHamiltonians S W y b) x = 0 := by
  have hstd : (stdOmega (n + 1)).poissonBracket
      (fun y ↦ riemEisenhartHamiltonians S W y a)
      (fun y ↦ riemEisenhartHamiltonians S W y b) x = 0 := by
    simp only [riemEisenhartHamiltonians_def, riemEisenhartLiftMatrix_def]
    exact poissonBracket_stackelLiftHamiltonians_eq_zero hS_sep isSeparatedVec_riemEisenhartVec
      hS_diff (fun k ↦ ((hW_diff k).comp x (differentiableAt_qCoord k.castSucc x)).neg)
      (differentiableAt_const (1 : ℝ)) (differentiableAt_riemEisenhartVec x) hdet one_ne_zero a b
  exact ⟨hstd, (poissonBracket_paperOmega_eq_zero_iff _ _ x).mpr hstd⟩

/-- **Theorem 1 (Hamilton–Jacobi separation)**: time-independent Hamilton–Jacobi equations for
the Riemannian Eisenhart lifted Hamiltonians split into separated ODEs. -/
theorem hamiltonJacobi_riemEisenhart_iff_separation {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ) (W : Fin n → ℝ → ℝ)
    (W_HJ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (q : EuclideanSpace ℝ (Fin (n + 1))) (h : Fin (n + 1) → ℝ)
    (hdet : (S (dropLastPhase (q, gradient W_HJ q))).det ≠ 0) :
    riemEisenhartHamiltonians S W (q, gradient W_HJ q) = h ↔
      (∀ i : Fin n, (gradient W_HJ q i.castSucc) ^ 2 / 2 -
        ∑ j : Fin n, S (dropLastPhase (q, gradient W_HJ q)) i j * h j.castSucc +
        W i (q i.castSucc) * h (Fin.last n) = 0) ∧
      ((gradient W_HJ q (Fin.last n)) ^ 2 - h (Fin.last n) = 0) := by
  have hdetL : (riemEisenhartLiftMatrix S W (q, gradient W_HJ q)).det ≠ 0 := by
    simpa [det_riemEisenhartLiftMatrix] using hdet
  rw [riemEisenhartHamiltonians_def,
    hamiltonJacobi_iff_separation (riemEisenhartLiftMatrix S W) riemEisenhartVec W_HJ q h hdetL]
  constructor
  · intro H; refine ⟨fun i ↦ ?_, ?_⟩
    · have hi := H i.castSucc; rw [Fin.sum_univ_castSucc] at hi
      simp only [riemEisenhartVec_castSucc, riemEisenhartLiftMatrix_def,
        stackelLiftMatrix_castSucc_castSucc, stackelLiftMatrix_castSucc_last] at hi
      linarith
    · have hlast := H (Fin.last n); rw [Fin.sum_univ_castSucc] at hlast
      simp only [riemEisenhartVec_last, lastP_apply, riemEisenhartLiftMatrix_def,
        stackelLiftMatrix_last_castSucc, zero_mul, Finset.sum_const_zero, zero_add,
        stackelLiftMatrix_last_last, one_mul] at hlast
      exact hlast
  · rintro ⟨Hcast, Hlast⟩ i
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.sum_univ_castSucc]
      simp only [riemEisenhartVec_last, lastP_apply, riemEisenhartLiftMatrix_def,
        stackelLiftMatrix_last_castSucc, zero_mul, Finset.sum_const_zero, zero_add,
        stackelLiftMatrix_last_last, one_mul]
      exact Hlast
    | cast i' =>
      rw [Fin.sum_univ_castSucc]
      simp only [riemEisenhartVec_castSucc, riemEisenhartLiftMatrix_def,
        stackelLiftMatrix_castSucc_castSucc, stackelLiftMatrix_castSucc_last]
      linarith [Hcast i']

/-- **Theorem 1 (Linear independence of differentials)**: `dH̃_j` (`0 ≤ j ≤ n`) are linearly
independent wherever `det S ≠ 0`, `p_i ≠ 0` for all `i < n`, and `p_u ≠ 0`. -/
theorem linearIndependent_fderiv_riemEisenhartHamiltonians {n : ℕ}
    {S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ} {W : Fin n → ℝ → ℝ}
    {x : PhaseSpace (n + 1)} (hS_sep : IsConfigRowSeparated S)
    (hS_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ S y i j) (dropLastPhase x))
    (hW_diff : ∀ i, DifferentiableAt ℝ (W i) (x.1 i.castSucc))
    (hdet : (S (dropLastPhase x)).det ≠ 0)
    (hp : ∀ i : Fin n, x.2 i.castSucc ≠ 0) (hpu : lastP x ≠ 0) :
    LinearIndependent ℝ
      (fun j : Fin (n + 1) ↦ fderiv ℝ (fun y ↦ riemEisenhartHamiltonians S W y j) x) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  set L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := riemEisenhartLiftMatrix S W x
  have hL_sep := isConfigRowSeparated_riemEisenhartLiftMatrix hS_sep W
  have hL_diff := differentiableAt_riemEisenhartLiftMatrix hS_diff hW_diff
  have hL_det : L.det ≠ 0 := by simpa [L, det_riemEisenhartLiftMatrix] using hdet
  have hpderiv : ∀ r j : Fin (n + 1),
      pderivP r (fun y ↦ riemEisenhartHamiltonians S W y j) x =
        L⁻¹ j r * pderivP r (fun y ↦ riemEisenhartVec y r) x := fun r j ↦ by
    rw [riemEisenhartHamiltonians_def,
      pderivP_stackelHamiltonians hL_sep.isRowSeparated isSeparatedVec_riemEisenhartVec
        hL_diff (differentiableAt_riemEisenhartVec x) hL_det r j]
    have hzero : ∑ k : Fin (n + 1), pderivP r (fun y ↦ riemEisenhartLiftMatrix S W y r k) x *
        stackelHamiltonians (riemEisenhartLiftMatrix S W) riemEisenhartVec x k = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hL_sep.pderivP_eq_zero r r k x, zero_mul]
    rw [hzero, sub_zero]
  have hvec_ne : ∀ r : Fin (n + 1), pderivP r (fun y ↦ riemEisenhartVec y r) x ≠ 0 := fun r ↦ by
    cases r using Fin.lastCases with
    | last =>
      have heq : (fun y ↦ riemEisenhartVec y (Fin.last n)) =
          fun y ↦ pCoord (Fin.last n) y * pCoord (Fin.last n) y :=
        funext fun y ↦ by simp [sq]
      have hdp : DifferentiableAt ℝ (pCoord (Fin.last n)) x := by
        rw [pCoord_def]; exact differentiableAt_pCoord (Fin.last n) x
      rw [heq, pderivP_mul (Fin.last n) hdp hdp]
      simp only [pderivP_pCoord, ↓reduceIte, pCoord_apply, one_mul, mul_one]
      have h2 : x.2 (Fin.last n) + x.2 (Fin.last n) = 2 * x.2 (Fin.last n) := by ring
      rw [h2]; exact mul_ne_zero two_ne_zero (by simpa [lastP_apply] using hpu)
    | cast i =>
      have heq : (fun y ↦ riemEisenhartVec y i.castSucc) =
          fun y ↦ (1 / 2 : ℝ) * (pCoord i.castSucc y * pCoord i.castSucc y) :=
        funext fun y ↦ by simp [sq]; ring
      have hdp : DifferentiableAt ℝ (pCoord i.castSucc) x := by
        rw [pCoord_def]; exact differentiableAt_pCoord i.castSucc x
      rw [heq, pderivP_const_mul i.castSucc (1 / 2) (hdp.fun_mul hdp),
        pderivP_mul i.castSucc hdp hdp]
      simp only [pderivP_pCoord, ↓reduceIte, pCoord_apply, one_mul, mul_one]
      have hhalf : (1 / 2 : ℝ) * (x.2 i.castSucc + x.2 i.castSucc) = x.2 i.castSucc := by ring
      rw [hhalf]; exact hp i
  have hlin : ∀ r : Fin (n + 1), ∑ j : Fin (n + 1), c j * L⁻¹ j r = 0 := fun r ↦ by
    have happly := congrArg (fun T : PhaseSpace (n + 1) →L[ℝ] ℝ ↦ T (pBasisVec r)) hc
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      zero_apply] at happly
    have hsum : ∑ j : Fin (n + 1), c j * fderiv ℝ (fun y ↦ riemEisenhartHamiltonians S W y j) x
        (pBasisVec r) =
        (∑ j : Fin (n + 1), c j * L⁻¹ j r) * pderivP r (fun y ↦ riemEisenhartVec y r) x := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← pderivP_def, hpderiv r j, mul_assoc]
    rw [hsum] at happly
    exact (mul_eq_zero.mp happly).resolve_right (hvec_ne r)
  intro k
  have hmul : ∑ r : Fin (n + 1), (∑ j : Fin (n + 1), c j * L⁻¹ j r) * L r k = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by rw [hlin r, zero_mul]
  have hswap : (∑ r : Fin (n + 1), (∑ j : Fin (n + 1), c j * L⁻¹ j r) * L r k) =
      ∑ j : Fin (n + 1), c j * (L⁻¹ * L) j k := by
    simp only [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ by simp only [Matrix.mul_apply, Finset.mul_sum]
  rw [hswap, Matrix.nonsing_inv_mul L (IsUnit.mk0 _ hL_det)] at hmul
  simpa [Matrix.one_apply] using hmul

/-! ### 3. Section 3.6: Smorodinsky–Winternitz systems and conformal Eisenhart lifts -/

/-- Constant 2D Cartesian Stäckel base matrix `[[0, 1/2], [1, -1/2]]`. -/
def swCartBase2D (_x : PhaseSpace 2) : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1 / 2; 1, -(1 / 2)]

/-- Unfolding lemma for `swCartBase2D`. -/
theorem swCartBase2D_def (x : PhaseSpace 2) :
    swCartBase2D x = !![0, 1 / 2; 1, -(1 / 2)] := by rfl

/-- Determinant of `swCartBase2D`. -/
@[simp] theorem det_swCartBase2D (x : PhaseSpace 2) : (swCartBase2D x).det = -(1 / 2) := by
  rw [swCartBase2D_def, Matrix.det_fin_two_of]; norm_num

/-- Inverse of `swCartBase2D`. -/
@[simp] theorem inv_swCartBase2D (x : PhaseSpace 2) : (swCartBase2D x)⁻¹ = !![1, 1; 2, 0] := by
  ext i j
  rw [Matrix.inv_def, Ring.inverse_eq_inv', det_swCartBase2D, swCartBase2D_def,
    Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp

/-- `swCartBase2D` is configuration row-separated. -/
theorem isConfigRowSeparated_swCartBase2D : IsConfigRowSeparated swCartBase2D := by
  rw [isConfigRowSeparated_iff]; intro _ _ _ _ _; rfl

/-- Smorodinsky–Winternitz 2D Cartesian Hamiltonians. -/
def swCartHamiltonians (V₁ V₂ : ℝ → ℝ) (x : PhaseSpace 2) : Fin 2 → ℝ :=
  ![(1 / 2) * ((x.2 0) ^ 2 + (x.2 1) ^ 2 + V₁ (x.1 0) + V₂ (x.1 1)),
    (x.2 0) ^ 2 + V₁ (x.1 0)]

/-- First Smorodinsky–Winternitz 2D Cartesian Hamiltonian `H_1`. -/
@[simp] theorem swCartHamiltonians_zero (V₁ V₂ : ℝ → ℝ) (x : PhaseSpace 2) :
    swCartHamiltonians V₁ V₂ x 0 =
      (1 / 2) * ((x.2 0) ^ 2 + (x.2 1) ^ 2 + V₁ (x.1 0) + V₂ (x.1 1)) := by rfl

/-- Second Smorodinsky–Winternitz 2D Cartesian Hamiltonian `H_2`. -/
@[simp] theorem swCartHamiltonians_one (V₁ V₂ : ℝ → ℝ) (x : PhaseSpace 2) :
    swCartHamiltonians V₁ V₂ x 1 = (x.2 0) ^ 2 + V₁ (x.1 0) := by rfl

/-- Identification of `swCartHamiltonians` with `quadStackelHamiltonians`. -/
theorem swCartHamiltonians_eq_quadStackelHamiltonians (V₁ V₂ : ℝ → ℝ) (x : PhaseSpace 2)
    (j : Fin 2) : swCartHamiltonians V₁ V₂ x j =
      quadStackelHamiltonians swCartBase2D (fun i q ↦ ![V₁ q / 2, V₂ q / 2] i) x j := by
  fin_cases j <;> simp [quadStackelHamiltonians_apply, Fin.sum_univ_two] <;> ring

/-- Mutual involution of `swCartHamiltonians` under `stdOmega 2` and `paperOmega 2`. -/
theorem poissonBracket_swCartHamiltonians_eq_zero {V₁ V₂ : ℝ → ℝ} {x : PhaseSpace 2}
    (hV₁ : DifferentiableAt ℝ V₁ (x.1 0)) (hV₂ : DifferentiableAt ℝ V₂ (x.1 1)) (a b : Fin 2) :
    (stdOmega 2).poissonBracket
        (fun y ↦ swCartHamiltonians V₁ V₂ y a) (fun y ↦ swCartHamiltonians V₁ V₂ y b) x = 0 ∧
      (paperOmega 2).poissonBracket
        (fun y ↦ swCartHamiltonians V₁ V₂ y a) (fun y ↦ swCartHamiltonians V₁ V₂ y b) x = 0 := by
  have heq : ∀ j, (fun y ↦ swCartHamiltonians V₁ V₂ y j) =
      fun y ↦ quadStackelHamiltonians swCartBase2D (fun i q ↦ ![V₁ q / 2, V₂ q / 2] i) y j :=
    fun j ↦ funext fun y ↦ swCartHamiltonians_eq_quadStackelHamiltonians V₁ V₂ y j
  rw [heq a, heq b]
  refine poissonBracket_quadStackelHamiltonians_eq_zero isConfigRowSeparated_swCartBase2D
    (fun _ _ ↦ differentiableAt_const _) (fun i ↦ ?_) (by simp) a b
  fin_cases i
  · simpa [div_eq_mul_inv] using hV₁.mul_const (2 : ℝ)⁻¹
  · simpa [div_eq_mul_inv] using hV₂.mul_const (2 : ℝ)⁻¹

/-- 3D Smorodinsky–Winternitz lifting matrix `ℒ = [[0, 1/2, -V₁], [1, -1/2, -V₂], [0, 0, 1]]`. -/
def swLiftMatrix (V₁ V₂ : ℝ → ℝ) : PhaseSpace 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  riemEisenhartLiftMatrix swCartBase2D (fun i q ↦ ![V₁ q, V₂ q] i)

/-- Unfolding lemma for `swLiftMatrix`. -/
theorem swLiftMatrix_def (V₁ V₂ : ℝ → ℝ) :
    swLiftMatrix V₁ V₂ =
      riemEisenhartLiftMatrix swCartBase2D (fun i q ↦ ![V₁ q, V₂ q] i) := by rfl

/-- Explicit matrix entries of `swLiftMatrix`. -/
theorem swLiftMatrix_eq_explicit (V₁ V₂ : ℝ → ℝ) (x : PhaseSpace 3) :
    swLiftMatrix V₁ V₂ x =
      !![0, 1 / 2, -V₁ (x.1 0); 1, -(1 / 2), -V₂ (x.1 1); 0, 0, 1] := by
  ext i j
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last => exact (stackelLiftMatrix_last_last swCartBase2D _ _ x)
    | cast j' => fin_cases j' <;> exact (stackelLiftMatrix_last_castSucc swCartBase2D _ _ x _)
  | cast i' =>
    cases j using Fin.lastCases with
    | last =>
      fin_cases i' <;>
        exact (stackelLiftMatrix_castSucc_last swCartBase2D _ _ x _).trans (by simp)
    | cast j' =>
      fin_cases i' <;> fin_cases j' <;>
        exact (stackelLiftMatrix_castSucc_castSucc swCartBase2D _ _ x _ _).trans (by
          simp [swCartBase2D_def])

/-- `swLiftMatrix` is configuration row-separated. -/
theorem isConfigRowSeparated_swLiftMatrix (V₁ V₂ : ℝ → ℝ) :
    IsConfigRowSeparated (swLiftMatrix V₁ V₂) :=
  isConfigRowSeparated_riemEisenhartLiftMatrix isConfigRowSeparated_swCartBase2D _

/-- Determinant of `swLiftMatrix`. -/
@[simp] theorem det_swLiftMatrix (V₁ V₂ : ℝ → ℝ) (x : PhaseSpace 3) :
    (swLiftMatrix V₁ V₂ x).det = -(1 / 2) := by
  rw [swLiftMatrix_def, det_riemEisenhartLiftMatrix, det_swCartBase2D]

/-- Explicit inverse `(swLiftMatrix V₁ V₂ x)⁻¹`. -/
@[simp] theorem inv_swLiftMatrix (V₁ V₂ : ℝ → ℝ) (x : PhaseSpace 3) :
    (swLiftMatrix V₁ V₂ x)⁻¹ =
      !![1, 1, V₁ (x.1 0) + V₂ (x.1 1); 2, 0, 2 * V₁ (x.1 0); 0, 0, 1] := by
  rw [swLiftMatrix_eq_explicit]
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- The Stäckel vector `(p₁² / 2, p₂² / 2, p_u² / 2)` for the Smorodinsky–Winternitz lift. -/
def swLiftVec (x : PhaseSpace 3) : Fin 3 → ℝ :=
  ![(x.2 0) ^ 2 / 2, (x.2 1) ^ 2 / 2, (x.2 2) ^ 2 / 2]

/-- Unfolding lemma for `swLiftVec`. -/
theorem swLiftVec_def (x : PhaseSpace 3) :
    swLiftVec x = ![(x.2 0) ^ 2 / 2, (x.2 1) ^ 2 / 2, (x.2 2) ^ 2 / 2] := by rfl

/-- `swLiftVec` is a separated Stäckel vector. -/
theorem isSeparatedVec_swLiftVec : IsSeparatedVec swLiftVec := by
  rw [isSeparatedVec_iff]; intro i x y _ hp; fin_cases i <;> simp_all [swLiftVec_def]

/-- Raw 3-component Hamiltonians `ℒ⁻¹ *ᵥ swLiftVec`. -/
def swLiftRawHamiltonians (V₁ V₂ : ℝ → ℝ) (x : PhaseSpace 3) : Fin 3 → ℝ :=
  stackelHamiltonians (swLiftMatrix V₁ V₂) swLiftVec x

/-- Four integrals `(H₁, H₂, H₃, H₄)` of the lifted Smorodinsky–Winternitz system. -/
def swLiftHamiltonians (V₁ V₂ : ℝ → ℝ) (x : PhaseSpace 3) : Fin 4 → ℝ :=
  let raw := swLiftRawHamiltonians V₁ V₂ x
  ![raw 0, raw 1, 2 * raw 0 - raw 1, raw 2]

/-- Unfolding lemma for `swLiftHamiltonians`. -/
theorem swLiftHamiltonians_def (V₁ V₂ : ℝ → ℝ) (x : PhaseSpace 3) :
    swLiftHamiltonians V₁ V₂ x =
      let raw := swLiftRawHamiltonians V₁ V₂ x
      ![raw 0, raw 1, 2 * raw 0 - raw 1, raw 2] := by rfl

/-- Explicit formula for `H₁` in `swLiftHamiltonians`. -/
@[simp] theorem swLiftHamiltonians_zero (V₁ V₂ : ℝ → ℝ) (x : PhaseSpace 3) :
    swLiftHamiltonians V₁ V₂ x 0 =
      (1 / 2) * ((x.2 0) ^ 2 + (x.2 1) ^ 2 + (V₁ (x.1 0) + V₂ (x.1 1)) * (x.2 2) ^ 2) := by
  rw [swLiftHamiltonians_def, Matrix.cons_val_zero, swLiftRawHamiltonians,
    stackelHamiltonians_apply, inv_swLiftMatrix, swLiftVec_def, Fin.sum_univ_three]
  simp; ring

/-- Explicit formula for `H₂` in `swLiftHamiltonians`. -/
@[simp] theorem swLiftHamiltonians_one (V₁ V₂ : ℝ → ℝ) (x : PhaseSpace 3) :
    swLiftHamiltonians V₁ V₂ x 1 = (x.2 0) ^ 2 + V₁ (x.1 0) * (x.2 2) ^ 2 := by
  rw [swLiftHamiltonians_def, Matrix.cons_val_one, Matrix.cons_val_zero, swLiftRawHamiltonians,
    stackelHamiltonians_apply, inv_swLiftMatrix, swLiftVec_def, Fin.sum_univ_three]
  simp; ring

/-- Explicit formula for `H₃ = 2 H₁ - H₂` in `swLiftHamiltonians`. -/
@[simp] theorem swLiftHamiltonians_two (V₁ V₂ : ℝ → ℝ) (x : PhaseSpace 3) :
    swLiftHamiltonians V₁ V₂ x 2 = (x.2 1) ^ 2 + V₂ (x.1 1) * (x.2 2) ^ 2 := by
  have h0 := swLiftHamiltonians_zero V₁ V₂ x
  have h1 := swLiftHamiltonians_one V₁ V₂ x
  change 2 * swLiftRawHamiltonians V₁ V₂ x 0 - swLiftRawHamiltonians V₁ V₂ x 1 = _
  have hr0 : swLiftRawHamiltonians V₁ V₂ x 0 = swLiftHamiltonians V₁ V₂ x 0 := rfl
  have hr1 : swLiftRawHamiltonians V₁ V₂ x 1 = swLiftHamiltonians V₁ V₂ x 1 := rfl
  rw [hr0, hr1, h0, h1]; ring

/-- Explicit formula for `H₄` in `swLiftHamiltonians`. -/
@[simp] theorem swLiftHamiltonians_three (V₁ V₂ : ℝ → ℝ) (x : PhaseSpace 3) :
    swLiftHamiltonians V₁ V₂ x 3 = (1 / 2) * (x.2 2) ^ 2 := by
  change swLiftRawHamiltonians V₁ V₂ x 2 = _
  rw [swLiftRawHamiltonians, stackelHamiltonians_apply, inv_swLiftMatrix, swLiftVec_def,
    Fin.sum_univ_three]
  simp; ring

/-- At `p_u = 1`, `(H₁, H₂)` reduce to `swCartHamiltonians`. -/
theorem swLiftHamiltonians_extendPhase_one (V₁ V₂ : ℝ → ℝ) (y : PhaseSpace 2) (u : ℝ)
    (j : Fin 2) : swLiftHamiltonians V₁ V₂ (extendPhase y u 1) j.castSucc.castSucc =
      swCartHamiltonians V₁ V₂ y j := by
  have hdrop : dropLastPhase (extendPhase y u 1) = y := dropLastPhase_extendPhase y u 1
  have hx0 : (extendPhase y u 1).1 0 = y.1 0 :=
    (dropLastPhase_fst_apply (extendPhase y u 1) 0).symm.trans
      (congrArg (fun z : PhaseSpace 2 ↦ z.1 0) hdrop)
  have hx1 : (extendPhase y u 1).1 (1 : Fin 2).castSucc = y.1 1 :=
    (dropLastPhase_fst_apply (extendPhase y u 1) 1).symm.trans
      (congrArg (fun z : PhaseSpace 2 ↦ z.1 1) hdrop)
  have hp0 : (extendPhase y u 1).2 0 = y.2 0 :=
    (dropLastPhase_snd_apply (extendPhase y u 1) 0).symm.trans
      (congrArg (fun z : PhaseSpace 2 ↦ z.2 0) hdrop)
  have hp1 : (extendPhase y u 1).2 (1 : Fin 2).castSucc = y.2 1 :=
    (dropLastPhase_snd_apply (extendPhase y u 1) 1).symm.trans
      (congrArg (fun z : PhaseSpace 2 ↦ z.2 1) hdrop)
  have hp2 : (extendPhase y u 1).2 (Fin.last 2) = 1 :=
    (lastP_apply (extendPhase y u 1)).symm.trans (lastP_extendPhase y u 1)
  fin_cases j
  · change swLiftHamiltonians V₁ V₂ (extendPhase y u 1) 0 = swCartHamiltonians V₁ V₂ y 0
    rw [swLiftHamiltonians_zero, swCartHamiltonians_zero]
    change (1 / 2) * ((extendPhase y u 1).2 0 ^ 2 +
        (extendPhase y u 1).2 (1 : Fin 2).castSucc ^ 2 +
        (V₁ ((extendPhase y u 1).1 0) +
          V₂ ((extendPhase y u 1).1 (1 : Fin 2).castSucc)) *
          (extendPhase y u 1).2 (Fin.last 2) ^ 2) = _
    rw [hx0, hp0, hx1, hp1, hp2]; ring
  · change swLiftHamiltonians V₁ V₂ (extendPhase y u 1) 1 = swCartHamiltonians V₁ V₂ y 1
    rw [swLiftHamiltonians_one, swCartHamiltonians_one]
    change (extendPhase y u 1).2 0 ^ 2 +
        V₁ ((extendPhase y u 1).1 0) * (extendPhase y u 1).2 (Fin.last 2) ^ 2 = _
    rw [hx0, hp0, hp2]; ring

private theorem differentiableAt_swLiftMatrix {V₁ V₂ : ℝ → ℝ} {x : PhaseSpace 3}
    (hV₁ : DifferentiableAt ℝ V₁ (x.1 0)) (hV₂ : DifferentiableAt ℝ V₂ (x.1 1))
    (i j : Fin 3) : DifferentiableAt ℝ (fun y ↦ swLiftMatrix V₁ V₂ y i j) x := by
  rw [swLiftMatrix_def]
  refine differentiableAt_riemEisenhartLiftMatrix (S := swCartBase2D)
    (fun _ _ ↦ differentiableAt_const _) (fun k ↦ ?_) i j
  fin_cases k <;> [exact hV₁; exact hV₂]

private theorem differentiableAt_swLiftVec (x : PhaseSpace 3) (i : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ swLiftVec y i) x := by
  fin_cases i
  · change DifferentiableAt ℝ (fun y ↦ swLiftVec y 0) x
    have heq : (fun y ↦ swLiftVec y 0) = fun y ↦ (y.2 0) ^ 2 * (1 / 2 : ℝ) :=
      funext fun y ↦ by simp [swLiftVec_def, div_eq_mul_inv]
    rw [heq]; exact ((differentiableAt_pCoord 0 x).pow 2).mul_const _
  · change DifferentiableAt ℝ (fun y ↦ swLiftVec y 1) x
    have heq : (fun y ↦ swLiftVec y 1) = fun y ↦ (y.2 1) ^ 2 * (1 / 2 : ℝ) :=
      funext fun y ↦ by simp [swLiftVec_def, div_eq_mul_inv]
    rw [heq]; exact ((differentiableAt_pCoord 1 x).pow 2).mul_const _
  · change DifferentiableAt ℝ (fun y ↦ swLiftVec y 2) x
    have heq : (fun y ↦ swLiftVec y 2) = fun y ↦ (y.2 2) ^ 2 * (1 / 2 : ℝ) :=
      funext fun y ↦ by simp [swLiftVec_def, div_eq_mul_inv]
    rw [heq]; exact ((differentiableAt_pCoord 2 x).pow 2).mul_const _

/-- Mutual involution of `(H₁, H₂, H₃, H₄)` in `swLiftHamiltonians` under `stdOmega 3` and
`paperOmega 3`. -/
theorem poissonBracket_swLiftHamiltonians_eq_zero {V₁ V₂ : ℝ → ℝ} {x : PhaseSpace 3}
    (hV₁ : DifferentiableAt ℝ V₁ (x.1 0)) (hV₂ : DifferentiableAt ℝ V₂ (x.1 1)) (a b : Fin 4) :
    (stdOmega 3).poissonBracket
        (fun y ↦ swLiftHamiltonians V₁ V₂ y a) (fun y ↦ swLiftHamiltonians V₁ V₂ y b) x = 0 ∧
      (paperOmega 3).poissonBracket
        (fun y ↦ swLiftHamiltonians V₁ V₂ y a) (fun y ↦ swLiftHamiltonians V₁ V₂ y b) x = 0 := by
  have hS := differentiableAt_swLiftMatrix hV₁ hV₂
  have hf := differentiableAt_swLiftVec x
  have hdet : (swLiftMatrix V₁ V₂ x).det ≠ 0 := by simp
  have hdiff : ∀ k ∈ (Finset.univ : Finset (Fin 3)),
      DifferentiableAt ℝ (fun y ↦ swLiftRawHamiltonians V₁ V₂ y k) x :=
    fun k _ ↦ differentiableAt_stackelHamiltonians hS hf hdet k
  have hpb : ∀ i ∈ (Finset.univ : Finset (Fin 3)), ∀ j ∈ (Finset.univ : Finset (Fin 3)),
      (stdOmega 3).poissonBracket (fun y ↦ swLiftRawHamiltonians V₁ V₂ y i)
        (fun y ↦ swLiftRawHamiltonians V₁ V₂ y j) x = 0 := fun i _ j _ ↦
    poissonBracket_stackelHamiltonians_eq_zero
      (isConfigRowSeparated_swLiftMatrix V₁ V₂).isRowSeparated isSeparatedVec_swLiftVec hS hf
      hdet i j
  let coeff : Fin 4 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![2, -1, 0], ![0, 0, 1]]
  have heq : ∀ k : Fin 4, (fun y ↦ swLiftHamiltonians V₁ V₂ y k) =
      fun y ↦ ∑ i : Fin 3, coeff k i * swLiftRawHamiltonians V₁ V₂ y i := fun k ↦ by
    funext y
    match k with
    | ⟨0, _⟩ => change swLiftRawHamiltonians V₁ V₂ y 0 = _; simp [coeff, Fin.sum_univ_three]
    | ⟨1, _⟩ => change swLiftRawHamiltonians V₁ V₂ y 1 = _; simp [coeff, Fin.sum_univ_three]
    | ⟨2, _⟩ =>
      change 2 * swLiftRawHamiltonians V₁ V₂ y 0 - swLiftRawHamiltonians V₁ V₂ y 1 = _
      simp [coeff, Fin.sum_univ_three]; ring
    | ⟨3, _⟩ => change swLiftRawHamiltonians V₁ V₂ y 2 = _; simp [coeff, Fin.sum_univ_three]
  have hstd : (stdOmega 3).poissonBracket
      (fun y ↦ swLiftHamiltonians V₁ V₂ y a) (fun y ↦ swLiftHamiltonians V₁ V₂ y b) x = 0 := by
    rw [heq a, heq b]
    exact poissonBracket_stdOmega_linComb Finset.univ (coeff a) (coeff b) hdiff hpb
  exact ⟨hstd, (poissonBracket_paperOmega_eq_zero_iff _ _ x).mpr hstd⟩

/-! #### Conformal Eisenhart lifts (`Remark \ref{rmk:conformal}`) -/

/-- Conformal Eisenhart lifting matrix `ℒ^{(n+1)}(q) = [[S(q), -W(q)], [C(q)ᵀ, 1]]`. -/
def conformalLiftMatrix {n : ℕ} (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (W : Fin n → ℝ → ℝ) (C : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) (x : PhaseSpace (n + 1)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases (Fin.lastCases 1 (fun j' ↦ C (dropLastPhase x).1 j') j)
    (fun i' ↦ Fin.lastCases (-W i' (x.1 i'.castSucc)) (fun j' ↦ S (dropLastPhase x) i' j') j) i

/-- Unfolding lemma for `conformalLiftMatrix`. -/
theorem conformalLiftMatrix_def {n : ℕ} (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (W : Fin n → ℝ → ℝ) (C : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) (x : PhaseSpace (n + 1)) :
    conformalLiftMatrix S W C x = Matrix.of fun i j ↦
      Fin.lastCases (Fin.lastCases 1 (fun j' ↦ C (dropLastPhase x).1 j') j)
        (fun i' ↦ Fin.lastCases (-W i' (x.1 i'.castSucc)) (fun j' ↦ S (dropLastPhase x) i' j') j)
        i := by rfl

/-- Top-left block entry of `conformalLiftMatrix`. -/
@[simp] theorem conformalLiftMatrix_castSucc_castSucc {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ) (W : Fin n → ℝ → ℝ)
    (C : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) (x : PhaseSpace (n + 1)) (i j : Fin n) :
    conformalLiftMatrix S W C x i.castSucc j.castSucc = S (dropLastPhase x) i j := by
  simp [conformalLiftMatrix_def]

/-- Top-right column entry of `conformalLiftMatrix`. -/
@[simp] theorem conformalLiftMatrix_castSucc_last {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ) (W : Fin n → ℝ → ℝ)
    (C : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) (x : PhaseSpace (n + 1)) (i : Fin n) :
    conformalLiftMatrix S W C x i.castSucc (Fin.last n) = -W i (x.1 i.castSucc) := by
  simp [conformalLiftMatrix_def]

/-- Bottom-left row entry of `conformalLiftMatrix`. -/
@[simp] theorem conformalLiftMatrix_last_castSucc {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ) (W : Fin n → ℝ → ℝ)
    (C : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) (x : PhaseSpace (n + 1)) (j : Fin n) :
    conformalLiftMatrix S W C x (Fin.last n) j.castSucc = C (dropLastPhase x).1 j := by
  simp [conformalLiftMatrix_def]

/-- Bottom-right entry of `conformalLiftMatrix`. -/
@[simp] theorem conformalLiftMatrix_last_last {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ) (W : Fin n → ℝ → ℝ)
    (C : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) (x : PhaseSpace (n + 1)) :
    conformalLiftMatrix S W C x (Fin.last n) (Fin.last n) = 1 := by
  simp [conformalLiftMatrix_def]

/-- Position-dependent conformal factor `Ω(q) = 1 + C(q)ᵀ S(q)⁻¹ W(q)`. -/
def conformalFactor {n : ℕ} (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (W : Fin n → ℝ → ℝ) (C : EuclideanSpace ℝ (Fin n) → Fin n → ℝ)
    (x : PhaseSpace (n + 1)) : ℝ :=
  1 + ∑ i : Fin n, C (dropLastPhase x).1 i * quadStackelPotential S W (dropLastPhase x) i

/-- Pointwise evaluation of `conformalFactor`. -/
@[simp] theorem conformalFactor_apply {n : ℕ} (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (W : Fin n → ℝ → ℝ) (C : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) (x : PhaseSpace (n + 1)) :
    conformalFactor S W C x = 1 +
      ∑ i : Fin n, C (dropLastPhase x).1 i * quadStackelPotential S W (dropLastPhase x) i := by
  rfl

private def confBlocks {n : ℕ} (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (W : Fin n → ℝ → ℝ) (C : EuclideanSpace ℝ (Fin n) → Fin n → ℝ)
    (x : PhaseSpace (n + 1)) : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks (S (dropLastPhase x)) (Matrix.of fun i (_ : Fin 1) ↦ -W i (x.1 i.castSucc))
    (Matrix.of fun (_ : Fin 1) j ↦ C (dropLastPhase x).1 j) (1 : Matrix (Fin 1) (Fin 1) ℝ)

private theorem conformalLiftMatrix_submatrix_finSumFinEquiv {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ) (W : Fin n → ℝ → ℝ)
    (C : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) (x : PhaseSpace (n + 1)) :
    (conformalLiftMatrix S W C x).submatrix finSumFinEquiv finSumFinEquiv = confBlocks S W C x := by
  ext i j; cases i with
  | inl i' => cases j with
    | inl j' => change conformalLiftMatrix S W C x i'.castSucc j'.castSucc = _; simp [confBlocks]
    | inr j' =>
      fin_cases j'; change conformalLiftMatrix S W C x i'.castSucc (Fin.last n) = _
      simp [confBlocks]
  | inr i' =>
    fin_cases i'; cases j with
    | inl j' => change conformalLiftMatrix S W C x (Fin.last n) j'.castSucc = _; simp [confBlocks]
    | inr j' =>
      fin_cases j'; change conformalLiftMatrix S W C x (Fin.last n) (Fin.last n) = _
      simp [confBlocks]

/-- Determinant of the conformal lifting matrix: `det ℒ^{(n+1)} = det(S) * Ω`. -/
theorem det_conformalLiftMatrix {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ) (W : Fin n → ℝ → ℝ)
    (C : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) (x : PhaseSpace (n + 1))
    (hS : (S (dropLastPhase x)).det ≠ 0) :
    (conformalLiftMatrix S W C x).det = (S (dropLastPhase x)).det * conformalFactor S W C x := by
  let : Invertible (S (dropLastPhase x)) :=
    Matrix.invertibleOfIsUnitDet (S (dropLastPhase x)) (IsUnit.mk0 _ hS)
  have hschur : (1 : Matrix (Fin 1) (Fin 1) ℝ) -
      (Matrix.of fun (_ : Fin 1) j ↦ C (dropLastPhase x).1 j) * ⅟(S (dropLastPhase x)) *
        (Matrix.of fun i (_ : Fin 1) ↦ -W i (x.1 i.castSucc)) =
      Matrix.of fun (_ _ : Fin 1) ↦ conformalFactor S W C x := by
    ext a b; fin_cases a; fin_cases b
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.of_apply,
      Matrix.invOf_eq_nonsing_inv, conformalFactor_apply, quadStackelPotential_apply,
      quadStackelMetric_apply, dropLastPhase_fst_apply]
    have hsum : (∑ i : Fin n, (∑ j : Fin n, C (dropLastPhase x).1 j * (S (dropLastPhase x))⁻¹ j i) *
          (-W i (x.1 i.castSucc))) =
        -(∑ i : Fin n, C (dropLastPhase x).1 i *
          ∑ k : Fin n, (S (dropLastPhase x))⁻¹ i k * W k (x.1 k.castSucc)) := by
      simp only [Finset.sum_mul, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
      rw [neg_inj, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum, sub_neg_eq_add]
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv,
    conformalLiftMatrix_submatrix_finSumFinEquiv, confBlocks, Matrix.det_fromBlocks₁₁, hschur,
    Matrix.det_fin_one]
  rfl

/-- Explicit Schur-complement inverse of `conformalLiftMatrix S W C` when `det S ≠ 0` and
`Ω ≠ 0`. -/
theorem inv_conformalLiftMatrix {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ) (W : Fin n → ℝ → ℝ)
    (C : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) (x : PhaseSpace (n + 1))
    (hS : (S (dropLastPhase x)).det ≠ 0) (hΩ : conformalFactor S W C x ≠ 0) :
    (conformalLiftMatrix S W C x)⁻¹ = Matrix.of fun i j ↦ Fin.lastCases
      (Fin.lastCases (conformalFactor S W C x)⁻¹ (fun j' ↦ -(conformalFactor S W C x)⁻¹ *
        ∑ r : Fin n, C (dropLastPhase x).1 r * quadStackelMetric S (dropLastPhase x) r j') j)
      (fun i' ↦ Fin.lastCases ((conformalFactor S W C x)⁻¹ *
          quadStackelPotential S W (dropLastPhase x) i') (fun j' ↦
          quadStackelMetric S (dropLastPhase x) i' j' - (conformalFactor S W C x)⁻¹ *
            quadStackelPotential S W (dropLastPhase x) i' *
            ∑ r : Fin n, C (dropLastPhase x).1 r * quadStackelMetric S (dropLastPhase x) r j') j)
      i := by
  refine Matrix.inv_eq_right_inv ?_
  set S₀ := S (dropLastPhase x); set Ω := conformalFactor S W C x
  have hS_inv : S₀ * S₀⁻¹ = 1 := Matrix.mul_nonsing_inv S₀ (IsUnit.mk0 _ hS)
  have hSW : ∀ i' : Fin n,
      (∑ k : Fin n, S₀ i' k * quadStackelPotential S W (dropLastPhase x) k) =
        W i' (x.1 i'.castSucc) := fun i' ↦ by
    simp only [quadStackelPotential_apply, quadStackelMetric_apply, Finset.mul_sum,
      dropLastPhase_fst_apply]; rw [Finset.sum_comm]
    have hswap : (∑ x_1 : Fin n, ∑ x_2 : Fin n,
        S₀ i' x_2 * (S₀⁻¹ x_2 x_1 * W x_1 (x.1 x_1.castSucc))) =
        ∑ k : Fin n, (S₀ * S₀⁻¹) i' k * W k (x.1 k.castSucc) :=
      Finset.sum_congr rfl fun k _ ↦ by simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    rw [hswap, hS_inv]; simp [Matrix.one_apply]
  have hΩ_def : Ω = 1 + ∑ k : Fin n, C (dropLastPhase x).1 k *
      quadStackelPotential S W (dropLastPhase x) k := rfl
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.one_apply]
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last =>
      simp only [conformalLiftMatrix_last_castSucc, conformalLiftMatrix_last_last,
        Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, one_mul, ↓reduceIte]
      have hmul : (∑ k : Fin n, C (dropLastPhase x).1 k *
          (Ω⁻¹ * quadStackelPotential S W (dropLastPhase x) k)) + Ω⁻¹ = Ω⁻¹ * Ω := by
        rw [add_comm, hΩ_def, mul_add, mul_one, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hmul, inv_mul_cancel₀ hΩ]
    | cast j' =>
      simp only [conformalLiftMatrix_last_castSucc, conformalLiftMatrix_last_last,
        Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, one_mul,
        (Fin.castSucc_ne_last j').symm, ↓reduceIte]
      set rowSum :=
        ∑ r : Fin n, C (dropLastPhase x).1 r * quadStackelMetric S (dropLastPhase x) r j'
      have hsplit : (∑ k : Fin n, C (dropLastPhase x).1 k *
          (quadStackelMetric S (dropLastPhase x) k j' -
            Ω⁻¹ * quadStackelPotential S W (dropLastPhase x) k * rowSum)) =
          rowSum - (Ω⁻¹ * ∑ k : Fin n, C (dropLastPhase x).1 k *
            quadStackelPotential S W (dropLastPhase x) k) * rowSum := by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsplit]
      have hmul : Ω⁻¹ * Ω = 1 := inv_mul_cancel₀ hΩ
      have hΩ_sub : ∑ k : Fin n, C (dropLastPhase x).1 k *
          quadStackelPotential S W (dropLastPhase x) k = Ω - 1 := by linarith [hΩ_def]
      rw [hΩ_sub]; linear_combination -rowSum * hmul
  | cast i' =>
    cases j using Fin.lastCases with
    | last =>
      simp only [conformalLiftMatrix_castSucc_castSucc, conformalLiftMatrix_castSucc_last,
        Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, Fin.castSucc_ne_last,
        ↓reduceIte]
      have hfac : (∑ k : Fin n, S₀ i' k * (Ω⁻¹ * quadStackelPotential S W (dropLastPhase x) k)) +
          (-W i' (x.1 i'.castSucc)) * Ω⁻¹ =
          Ω⁻¹ * ((∑ k : Fin n, S₀ i' k * quadStackelPotential S W (dropLastPhase x) k) -
            W i' (x.1 i'.castSucc)) := by
        rw [mul_sub, Finset.mul_sum]; congr 1
        · exact Finset.sum_congr rfl fun k _ ↦ by ring
        · ring
      rw [hfac, hSW i', sub_self, mul_zero]
    | cast j' =>
      simp only [conformalLiftMatrix_castSucc_castSucc, conformalLiftMatrix_castSucc_last,
        Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, Fin.castSucc_inj]
      set rowSum :=
        ∑ r : Fin n, C (dropLastPhase x).1 r * quadStackelMetric S (dropLastPhase x) r j'
      have h1 : (∑ k : Fin n, S₀ i' k * quadStackelMetric S (dropLastPhase x) k j') =
          (S₀ * S₀⁻¹) i' j' := rfl
      have hsplit : (∑ k : Fin n, S₀ i' k * (quadStackelMetric S (dropLastPhase x) k j' -
          Ω⁻¹ * quadStackelPotential S W (dropLastPhase x) k * rowSum)) = (S₀ * S₀⁻¹) i' j' -
          Ω⁻¹ * (∑ k : Fin n, S₀ i' k * quadStackelPotential S W (dropLastPhase x) k) * rowSum := by
        simp only [mul_sub, Finset.sum_sub_distrib, h1, Finset.mul_sum, Finset.sum_mul]
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsplit, hS_inv, hSW i', Matrix.one_apply]; ring

/-- Top-left block entry of `(conformalLiftMatrix S W C x)⁻¹`. -/
theorem inv_conformalLiftMatrix_castSucc_castSucc {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ) (W : Fin n → ℝ → ℝ)
    (C : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) (x : PhaseSpace (n + 1))
    (hS : (S (dropLastPhase x)).det ≠ 0) (hΩ : conformalFactor S W C x ≠ 0) (i j : Fin n) :
    (conformalLiftMatrix S W C x)⁻¹ i.castSucc j.castSucc =
      quadStackelMetric S (dropLastPhase x) i j -
        (conformalFactor S W C x)⁻¹ * quadStackelPotential S W (dropLastPhase x) i *
          ∑ r : Fin n, C (dropLastPhase x).1 r * quadStackelMetric S (dropLastPhase x) r j := by
  rw [inv_conformalLiftMatrix S W C x hS hΩ]; simp

/-- Top-right column entry of `(conformalLiftMatrix S W C x)⁻¹`. -/
theorem inv_conformalLiftMatrix_castSucc_last {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ) (W : Fin n → ℝ → ℝ)
    (C : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) (x : PhaseSpace (n + 1))
    (hS : (S (dropLastPhase x)).det ≠ 0) (hΩ : conformalFactor S W C x ≠ 0) (i : Fin n) :
    (conformalLiftMatrix S W C x)⁻¹ i.castSucc (Fin.last n) =
      (conformalFactor S W C x)⁻¹ * quadStackelPotential S W (dropLastPhase x) i := by
  rw [inv_conformalLiftMatrix S W C x hS hΩ]; simp

/-- Conformal Eisenhart lifted Hamiltonians generated by `conformalLiftMatrix S W C`. -/
def conformalLiftHamiltonians {n : ℕ} (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (W : Fin n → ℝ → ℝ) (C : EuclideanSpace ℝ (Fin n) → Fin n → ℝ)
    (x : PhaseSpace (n + 1)) : Fin (n + 1) → ℝ :=
  stackelHamiltonians (conformalLiftMatrix S W C) riemEisenhartVec x

/-- Unfolding lemma for `conformalLiftHamiltonians`. -/
theorem conformalLiftHamiltonians_def {n : ℕ} (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (W : Fin n → ℝ → ℝ) (C : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) :
    conformalLiftHamiltonians S W C =
      stackelHamiltonians (conformalLiftMatrix S W C) riemEisenhartVec := by rfl

/-- Conformal factor for `C(q) = c(q) • e_{j₀}`: `Ω = 1 + c(q) V_{j₀}(q)`. -/
theorem conformalFactor_of_single {n : ℕ} (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (W : Fin n → ℝ → ℝ) (c : EuclideanSpace ℝ (Fin n) → ℝ) (j₀ : Fin n)
    (x : PhaseSpace (n + 1)) : conformalFactor S W (fun q ↦ c q • Pi.single j₀ 1) x =
      1 + c (dropLastPhase x).1 * quadStackelPotential S W (dropLastPhase x) j₀ := by
  simp [conformalFactor_apply, Pi.single_apply]

/-- Row `j₀` of `(conformalLiftMatrix S W (fun q ↦ c q • Pi.single j₀ 1) x)⁻¹` scales row `j₀`
of `S⁻¹` by `Ω⁻¹`. -/
theorem inv_conformalLiftMatrix_row_of_single {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ) (W : Fin n → ℝ → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → ℝ) (j₀ : Fin n) (x : PhaseSpace (n + 1))
    (hS : (S (dropLastPhase x)).det ≠ 0)
    (hΩ : conformalFactor S W (fun q ↦ c q • Pi.single j₀ 1) x ≠ 0) (k : Fin n) :
    (conformalLiftMatrix S W (fun q ↦ c q • Pi.single j₀ 1) x)⁻¹ j₀.castSucc k.castSucc =
      (conformalFactor S W (fun q ↦ c q • Pi.single j₀ 1) x)⁻¹ *
        quadStackelMetric S (dropLastPhase x) j₀ k := by
  rw [inv_conformalLiftMatrix_castSucc_castSucc S W _ x hS hΩ j₀ k]
  have hsum : (∑ r : Fin n, (c (dropLastPhase x).1 • (Pi.single j₀ (1 : ℝ) : Fin n → ℝ)) r *
      quadStackelMetric S (dropLastPhase x) r k) =
      c (dropLastPhase x).1 * quadStackelMetric S (dropLastPhase x) j₀ k := by
    simp [Pi.single_apply]
  rw [hsum]
  set Ω := conformalFactor S W (fun q ↦ c q • Pi.single j₀ 1) x
  have hΩeq : Ω = 1 + c (dropLastPhase x).1 * quadStackelPotential S W (dropLastPhase x) j₀ :=
    conformalFactor_of_single S W c j₀ x
  have hmul : Ω * Ω⁻¹ = 1 := mul_inv_cancel₀ hΩ
  have hfac : 1 - Ω⁻¹ * (quadStackelPotential S W (dropLastPhase x) j₀ * c (dropLastPhase x).1) =
      Ω⁻¹ := by
    have h1 : Ω * (1 - Ω⁻¹ * (quadStackelPotential S W (dropLastPhase x) j₀ *
        c (dropLastPhase x).1)) = 1 := by
      calc Ω * (1 - Ω⁻¹ * (quadStackelPotential S W (dropLastPhase x) j₀ * c (dropLastPhase x).1))
          = Ω - (Ω * Ω⁻¹) *
              (c (dropLastPhase x).1 * quadStackelPotential S W (dropLastPhase x) j₀) := by ring
        _ = 1 := by rw [hmul, hΩeq]; ring
    calc 1 - Ω⁻¹ * (quadStackelPotential S W (dropLastPhase x) j₀ * c (dropLastPhase x).1)
        = (Ω⁻¹ * Ω) * (1 - Ω⁻¹ * (quadStackelPotential S W (dropLastPhase x) j₀ *
            c (dropLastPhase x).1)) := by rw [inv_mul_cancel₀ hΩ, one_mul]
      _ = Ω⁻¹ := by rw [mul_assoc, h1, mul_one]
  calc quadStackelMetric S (dropLastPhase x) j₀ k -
        Ω⁻¹ * quadStackelPotential S W (dropLastPhase x) j₀ *
          (c (dropLastPhase x).1 * quadStackelMetric S (dropLastPhase x) j₀ k)
      = (1 - Ω⁻¹ * (quadStackelPotential S W (dropLastPhase x) j₀ * c (dropLastPhase x).1)) *
          quadStackelMetric S (dropLastPhase x) j₀ k := by ring
    _ = Ω⁻¹ * quadStackelMetric S (dropLastPhase x) j₀ k := by rw [hfac]

/-- Conformal Eisenhart lift formula for `H̃_{j₀}` when `C(q) = c(q) • e_{j₀}`. -/
theorem conformalLiftHamiltonians_of_single {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ) (W : Fin n → ℝ → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → ℝ) (j₀ : Fin n) (x : PhaseSpace (n + 1))
    (hS : (S (dropLastPhase x)).det ≠ 0)
    (hΩ : conformalFactor S W (fun q ↦ c q • Pi.single j₀ 1) x ≠ 0) :
    conformalLiftHamiltonians S W (fun q ↦ c q • Pi.single j₀ 1) x j₀.castSucc =
      (conformalFactor S W (fun q ↦ c q • Pi.single j₀ 1) x)⁻¹ *
        ((1 / 2) * ∑ i : Fin n, quadStackelMetric S (dropLastPhase x) j₀ i *
            (x.2 i.castSucc) ^ 2 +
          quadStackelPotential S W (dropLastPhase x) j₀ * (lastP x) ^ 2) := by
  rw [conformalLiftHamiltonians_def, stackelHamiltonians_apply, Fin.sum_univ_castSucc,
    inv_conformalLiftMatrix_castSucc_last S W _ x hS hΩ j₀, riemEisenhartVec_last]
  have hsum :
      (∑ k : Fin n, (conformalLiftMatrix S W (fun q ↦ c q • Pi.single j₀ 1) x)⁻¹ j₀.castSucc
          k.castSucc * riemEisenhartVec x k.castSucc) =
      (conformalFactor S W (fun q ↦ c q • Pi.single j₀ 1) x)⁻¹ *
        ((1 / 2) * ∑ i : Fin n, quadStackelMetric S (dropLastPhase x) j₀ i *
          (x.2 i.castSucc) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inv_conformalLiftMatrix_row_of_single S W c j₀ x hS hΩ k, riemEisenhartVec_castSucc]; ring
  rw [hsum]; ring

/-- First lifted Hamiltonian `H̃_1` of the conformal Eisenhart lift when `C(q) = c(q) • e_0`. -/
theorem conformalLiftHamiltonians_zero_of_single_zero {m : ℕ}
    (S : PhaseSpace (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (W : Fin (m + 1) → ℝ → ℝ)
    (c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (x : PhaseSpace (m + 2))
    (hS : (S (dropLastPhase x)).det ≠ 0)
    (hΩ : conformalFactor S W (fun q ↦ c q • Pi.single 0 1) x ≠ 0) :
    conformalLiftHamiltonians S W (fun q ↦ c q • Pi.single 0 1) x 0 =
      (conformalFactor S W (fun q ↦ c q • Pi.single 0 1) x)⁻¹ *
        ((1 / 2) * ∑ i : Fin (m + 1), quadStackelMetric S (dropLastPhase x) 0 i *
            (x.2 i.castSucc) ^ 2 +
          quadStackelPotential S W (dropLastPhase x) 0 * (lastP x) ^ 2) :=
  conformalLiftHamiltonians_of_single S W c 0 x hS hΩ

/-- For a constant vector `C₀`, `conformalLiftMatrix S W (fun _ ↦ C₀)` is configuration
row-separated whenever `S` is. -/
theorem isConfigRowSeparated_conformalLiftMatrix_const {n : ℕ}
    {S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ} (hS : IsConfigRowSeparated S)
    (W : Fin n → ℝ → ℝ) (C₀ : Fin n → ℝ) :
    IsConfigRowSeparated (conformalLiftMatrix S W (fun _ ↦ C₀)) := by
  rw [isConfigRowSeparated_iff]; intro i j x y hq
  cases i using Fin.lastCases with
  | last => cases j using Fin.lastCases <;> simp
  | cast i' =>
    cases j using Fin.lastCases with
    | last => simp only [conformalLiftMatrix_castSucc_last]; rw [hq]
    | cast j' =>
      simp only [conformalLiftMatrix_castSucc_castSucc]
      exact isConfigRowSeparated_iff.mp hS i' j' (dropLastPhase x) (dropLastPhase y)
        (by simpa using hq)

/-- Mutual involution of `conformalLiftHamiltonians` with constant bottom row `C₀` under
`stdOmega (n + 1)` and `paperOmega (n + 1)`. -/
theorem poissonBracket_conformalLiftHamiltonians_eq_zero {n : ℕ}
    {S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ} {W : Fin n → ℝ → ℝ} (C₀ : Fin n → ℝ)
    {x : PhaseSpace (n + 1)} (hS_sep : IsConfigRowSeparated S)
    (hS_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ S y i j) (dropLastPhase x))
    (hW_diff : ∀ i, DifferentiableAt ℝ (W i) (x.1 i.castSucc))
    (hS_det : (S (dropLastPhase x)).det ≠ 0)
    (hΩ : conformalFactor S W (fun _ ↦ C₀) x ≠ 0) (a b : Fin (n + 1)) :
    (stdOmega (n + 1)).poissonBracket
        (fun y ↦ conformalLiftHamiltonians S W (fun _ ↦ C₀) y a)
        (fun y ↦ conformalLiftHamiltonians S W (fun _ ↦ C₀) y b) x = 0 ∧
      (paperOmega (n + 1)).poissonBracket
        (fun y ↦ conformalLiftHamiltonians S W (fun _ ↦ C₀) y a)
        (fun y ↦ conformalLiftHamiltonians S W (fun _ ↦ C₀) y b) x = 0 := by
  have hL_diff : ∀ i j, DifferentiableAt ℝ
      (fun y ↦ conformalLiftMatrix S W (fun _ ↦ C₀) y i j) x := fun i j ↦ by
    cases i using Fin.lastCases with
    | last => cases j using Fin.lastCases with
      | last => simp [conformalLiftMatrix_last_last]
      | cast j' => simp [conformalLiftMatrix_last_castSucc]
    | cast i' => cases j using Fin.lastCases with
      | last =>
        simp only [conformalLiftMatrix_castSucc_last]
        exact ((hW_diff i').comp x (differentiableAt_qCoord i'.castSucc x)).neg
      | cast j' =>
        simp only [conformalLiftMatrix_castSucc_castSucc]
        exact (hS_diff i' j').comp x (differentiable_dropLastPhase x)
  have hL_det : (conformalLiftMatrix S W (fun _ ↦ C₀) x).det ≠ 0 := by
    rw [det_conformalLiftMatrix S W _ x hS_det]; exact mul_ne_zero hS_det hΩ
  have hstd : (stdOmega (n + 1)).poissonBracket
      (fun y ↦ conformalLiftHamiltonians S W (fun _ ↦ C₀) y a)
      (fun y ↦ conformalLiftHamiltonians S W (fun _ ↦ C₀) y b) x = 0 :=
    poissonBracket_stackelHamiltonians_eq_zero
      (isConfigRowSeparated_conformalLiftMatrix_const hS_sep W C₀).isRowSeparated
      isSeparatedVec_riemEisenhartVec hL_diff (differentiableAt_riemEisenhartVec x) hL_det a b
  exact ⟨hstd, (poissonBracket_paperOmega_eq_zero_iff _ _ x).mpr hstd⟩

/-- The explicit 2D conformal Eisenhart lifting matrix
`[[0, 1/2, -V₁(x)], [1, -1/2, -V₂(y)], [c, 0, 1]]` for the Darboux III oscillator. -/
def darbouxIIILiftMatrix (V₁ V₂ : ℝ → ℝ) (c : ℝ) : PhaseSpace 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  conformalLiftMatrix swCartBase2D (fun i q ↦ ![V₁ q, V₂ q] i) (fun _ ↦ c • Pi.single 0 1)

/-- Explicit matrix entries of `darbouxIIILiftMatrix`. -/
theorem darbouxIIILiftMatrix_eq_explicit (V₁ V₂ : ℝ → ℝ) (c : ℝ) (x : PhaseSpace 3) :
    darbouxIIILiftMatrix V₁ V₂ c x =
      !![0, 1 / 2, -V₁ (x.1 0); 1, -(1 / 2), -V₂ (x.1 1); c, 0, 1] := by
  ext i j
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last => exact (conformalLiftMatrix_last_last swCartBase2D _ _ x)
    | cast j' =>
      fin_cases j' <;>
        exact (conformalLiftMatrix_last_castSucc swCartBase2D _ _ x _).trans (by simp)
  | cast i' =>
    cases j using Fin.lastCases with
    | last =>
      fin_cases i' <;>
        exact (conformalLiftMatrix_castSucc_last swCartBase2D _ _ x _).trans (by simp)
    | cast j' =>
      fin_cases i' <;> fin_cases j' <;>
        exact (conformalLiftMatrix_castSucc_castSucc swCartBase2D _ _ x _ _).trans (by
          simp [swCartBase2D_def])

/-- The Darboux III conformal factor `Ω = 1 + c * (V₁(x) + V₂(y))`. -/
def darbouxIIIFactor (V₁ V₂ : ℝ → ℝ) (c : ℝ) (x : PhaseSpace 3) : ℝ :=
  1 + c * (V₁ (x.1 0) + V₂ (x.1 1))

/-- Unfolding lemma for `darbouxIIIFactor`. -/
theorem darbouxIIIFactor_def (V₁ V₂ : ℝ → ℝ) (c : ℝ) (x : PhaseSpace 3) :
    darbouxIIIFactor V₁ V₂ c x = 1 + c * (V₁ (x.1 0) + V₂ (x.1 1)) := by rfl

/-- Identification of `conformalFactor` for `darbouxIIILiftMatrix` with `darbouxIIIFactor`. -/
theorem conformalFactor_darbouxIII (V₁ V₂ : ℝ → ℝ) (c : ℝ) (x : PhaseSpace 3) :
    conformalFactor swCartBase2D (fun i q ↦ ![V₁ q, V₂ q] i) (fun _ ↦ c • Pi.single 0 1) x =
      darbouxIIIFactor V₁ V₂ c x := by
  rw [conformalFactor_of_single, darbouxIIIFactor_def]
  simp [quadStackelPotential_apply, Fin.sum_univ_two]

/-- Determinant of `darbouxIIILiftMatrix`. -/
@[simp] theorem det_darbouxIIILiftMatrix (V₁ V₂ : ℝ → ℝ) (c : ℝ) (x : PhaseSpace 3) :
    (darbouxIIILiftMatrix V₁ V₂ c x).det = -(1 / 2) * darbouxIIIFactor V₁ V₂ c x := by
  rw [darbouxIIILiftMatrix, det_conformalLiftMatrix swCartBase2D _ _ x (by simp),
    det_swCartBase2D, conformalFactor_darbouxIII]

/-- Lifted Hamiltonians of the 2D conformal Eisenhart lift. -/
def darbouxIIIHamiltonians (V₁ V₂ : ℝ → ℝ) (c : ℝ) (x : PhaseSpace 3) : Fin 3 → ℝ :=
  conformalLiftHamiltonians swCartBase2D (fun i q ↦ ![V₁ q, V₂ q] i)
    (fun _ ↦ c • Pi.single 0 1) x

/-- First lifted Hamiltonian `H̃₁` of the 2D Darboux III conformal Eisenhart lift:
`H̃₁ = Ω⁻¹ * ((1 / 2) (p₁² + p₂²) + (V₁(x) + V₂(y)) p_u²)`. -/
theorem darbouxIIIHamiltonians_zero (V₁ V₂ : ℝ → ℝ) (c : ℝ) (x : PhaseSpace 3)
    (hΩ : darbouxIIIFactor V₁ V₂ c x ≠ 0) :
    darbouxIIIHamiltonians V₁ V₂ c x 0 = (darbouxIIIFactor V₁ V₂ c x)⁻¹ *
      ((1 / 2) * ((x.2 0) ^ 2 + (x.2 1) ^ 2) + (V₁ (x.1 0) + V₂ (x.1 1)) * (x.2 2) ^ 2) := by
  have hΩ' : conformalFactor swCartBase2D (fun i q ↦ ![V₁ q, V₂ q] i)
      (fun _ ↦ c • Pi.single 0 1) x ≠ 0 := by rwa [conformalFactor_darbouxIII]
  rw [darbouxIIIHamiltonians, conformalLiftHamiltonians_zero_of_single_zero
    swCartBase2D _ (fun _ ↦ c) x (by simp) hΩ']
  rw [conformalFactor_darbouxIII]; simp [quadStackelPotential_apply, Fin.sum_univ_two]

/-- Mutual involution of `darbouxIIIHamiltonians` under `stdOmega 3` and `paperOmega 3`. -/
theorem poissonBracket_darbouxIIIHamiltonians_eq_zero {V₁ V₂ : ℝ → ℝ} (c : ℝ)
    {x : PhaseSpace 3} (hV₁ : DifferentiableAt ℝ V₁ (x.1 0)) (hV₂ : DifferentiableAt ℝ V₂ (x.1 1))
    (hΩ : darbouxIIIFactor V₁ V₂ c x ≠ 0) (a b : Fin 3) :
    (stdOmega 3).poissonBracket
        (fun y ↦ darbouxIIIHamiltonians V₁ V₂ c y a)
        (fun y ↦ darbouxIIIHamiltonians V₁ V₂ c y b) x = 0 ∧
      (paperOmega 3).poissonBracket
        (fun y ↦ darbouxIIIHamiltonians V₁ V₂ c y a)
        (fun y ↦ darbouxIIIHamiltonians V₁ V₂ c y b) x = 0 := by
  have hΩ' : conformalFactor swCartBase2D (fun i q ↦ ![V₁ q, V₂ q] i)
      (fun _ ↦ c • Pi.single 0 1) x ≠ 0 := by rwa [conformalFactor_darbouxIII]
  refine poissonBracket_conformalLiftHamiltonians_eq_zero (c • Pi.single 0 1)
    isConfigRowSeparated_swCartBase2D (fun _ _ ↦ differentiableAt_const _) (fun i ↦ ?_)
    (by simp) hΩ' a b
  fin_cases i <;> [exact hV₁; exact hV₂]

/-- Specialization of `darbouxIIIFactor` to `V_i(q) = (omega² / 2) q²` and `c = -lam`,
recovering `Ω = 1 - lam * (omega² / 2) * (x² + y²)`. -/
theorem darbouxIIIFactor_oscillator (omega lam : ℝ) (x : PhaseSpace 3) :
    darbouxIIIFactor (fun q ↦ (omega ^ 2 / 2) * q ^ 2)
      (fun q ↦ (omega ^ 2 / 2) * q ^ 2) (-lam) x =
      1 - lam * (omega ^ 2 / 2) * ((x.1 0) ^ 2 + (x.1 1) ^ 2) := by
  rw [darbouxIIIFactor_def]; ring

end Papers.arxiv_2509_19950
