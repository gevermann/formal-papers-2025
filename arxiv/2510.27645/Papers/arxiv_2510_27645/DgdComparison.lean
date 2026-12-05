module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aron Karakai, Jaap Eising, Andrea
   Martinelli, Florian Dörfler, "Convergence Analysis of Distributed Optimization: A
   Dissipativity Framework", arXiv:2510.27645, https://arxiv.org/abs/2510.27645. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27645.Interconnection
public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Analysis.Matrix.Spectrum

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm

/-!
# Comparison with Classical DGD Analysis, Fixed-Point Existence, and Paw-Graph Examples

Formalization of Section IV and the 4-agent paw graph (`graph.tex`)
from `main.tex` (`arXiv:2510.27645v2`):

- **Classical Yuan–Ling–Yin step-size region (`eq:eta-bound`)**:
  `laplacianMaxEigenvalue`, `IsClassicalDgdStepPair`, and spectral
  bounds for finite graph Laplacians via `Matrix.IsSymm.maxEigenvalue`.
- **Immediate detectability and explicit scalar DGD LMIs (`eq:dgd-local-LMI`,
  `eq:Laplacian-global-LMI`)**: `dgdPlant_isDetectable`, `dgdScalarLocalMatrix`,
  `finOneSumThreeEquiv`, `localLMI_dgdPlant_posSemidef_iff`, `dgdScalarGlobalMatrix`,
  `sigmaFinOneEquiv`, and `neg_globalInterconnectionLMI_dgdNetwork_posDef_iff`.
- **Fixed-point existence and end-to-end heterogeneous scalar DGD convergence**:
  `dgdNetwork_exists_isFixedPoint`, `dgdNetwork_scalar_converges_of_lmi`, and
  `dgdHomogNetwork_scalar_converges_of_lmi`.
- **4-agent paw graph and concrete homogeneous/heterogeneous convergence certificates
  (`fig:graph`, `fig:grid-search-basic`, `fig:error-curve`)**: `pawGraph`,
  `pawGraph_iso_coTree`, `pawWeight`, `pawCenter`, `pawCost`, `pawGrad`, `pawHomogNetwork`,
  `pawHeterogNetwork`, `pawHomogNetwork_converges`, and `pawHeterogNetwork_converges`.
-/

public section
noncomputable section

open Filter Matrix Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2510_27645

/-! ### Section 1: Spectral Bounds and Classical Yuan–Ling–Yin Step-Size Conditions -/
section ClassicalStepRegion
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Maximum eigenvalue `λ_max(L)` of the combinatorial Laplacian `G.lapMatrix ℝ`. -/
def laplacianMaxEigenvalue (G : SimpleGraph ι) [DecidableRel G.Adj] : ℝ :=
  (G.isSymm_lapMatrix (R := ℝ)).maxEigenvalue
theorem laplacianMaxEigenvalue_def (G : SimpleGraph ι) [DecidableRel G.Adj] :
    laplacianMaxEigenvalue G = (G.isSymm_lapMatrix (R := ℝ)).maxEigenvalue := by rfl
/-- The maximum Laplacian eigenvalue of any finite nonempty graph is nonnegative. -/
theorem laplacianMaxEigenvalue_nonneg [Nonempty ι] (G : SimpleGraph ι) [DecidableRel G.Adj] :
    0 ≤ laplacianMaxEigenvalue G := by
  rw [laplacianMaxEigenvalue_def]
  obtain ⟨v, hv_norm, heig⟩ := (G.isSymm_lapMatrix (R := ℝ)).exists_unit_eigenvector_maxEigenvalue
  have hnn : 0 ≤ v ⬝ᵥ (G.lapMatrix ℝ *ᵥ v) := by
    simpa only [star_trivial] using (G.posSemidef_lapMatrix (R := ℝ)).dotProduct_mulVec_nonneg v
  rwa [heig, dotProduct_smul, hv_norm, smul_eq_mul, mul_one] at hnn
/-- Quadratic form bound `v ⬝ᵥ (G.lapMatrix ℝ *ᵥ v) ≤ laplacianMaxEigenvalue G * (v ⬝ᵥ v)`. -/
theorem dotProduct_lapMatrix_mulVec_le (G : SimpleGraph ι) [DecidableRel G.Adj]
    (v : ι → ℝ) : v ⬝ᵥ (G.lapMatrix ℝ *ᵥ v) ≤ laplacianMaxEigenvalue G * (v ⬝ᵥ v) :=
  (G.isSymm_lapMatrix (R := ℝ)).dotProduct_mulVec_le_maxEigenvalue_mul v
/-- Standard graph-theoretic bound `λ_max(L) ≤ 2 * d_max`. -/
theorem laplacianMaxEigenvalue_le_two_mul_maxDegree [Nonempty ι] (G : SimpleGraph ι)
    [DecidableRel G.Adj] : laplacianMaxEigenvalue G ≤ 2 * (G.maxDegree : ℝ) := by
  rw [laplacianMaxEigenvalue_def]
  refine (G.isSymm_lapMatrix (R := ℝ)).maxEigenvalue_le_of_forall_le_dotProduct fun v ↦ ?_
  have hquad : v ⬝ᵥ (G.lapMatrix ℝ *ᵥ v) =
      (∑ i : ι, ∑ j : ι, if G.Adj i j then (v i - v j) ^ 2 else 0) / 2 := by
    simpa only [Matrix.toLinearMap₂'_apply'] using G.lapMatrix_toLinearMap₂' ℝ v
  have hsum_le : (∑ i : ι, ∑ j : ι, if G.Adj i j then (v i - v j) ^ 2 else 0) / 2 ≤
      (∑ i : ι, ∑ j : ι, if G.Adj i j then 2 * (v i ^ 2 + v j ^ 2) else 0) / 2 := by
    gcongr with i _ j _; split_ifs <;> nlinarith [sq_nonneg (v i + v j)]
  have hdeg_sum : (∑ i : ι, ∑ j : ι, if G.Adj i j then 2 * (v i ^ 2 + v j ^ 2) else 0) / 2 =
      2 * ∑ i : ι, (G.degree i : ℝ) * v i ^ 2 := by
    have hsplit : (∑ i : ι, ∑ j : ι, if G.Adj i j then 2 * (v i ^ 2 + v j ^ 2) else 0) =
        2 * (∑ i : ι, ∑ j : ι, if G.Adj i j then v i ^ 2 else 0) +
        2 * (∑ i : ι, ∑ j : ι, if G.Adj i j then v j ^ 2 else 0) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    have h1 : (∑ i : ι, ∑ j : ι, if G.Adj i j then v i ^ 2 else 0) =
        ∑ i : ι, (G.degree i : ℝ) * v i ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
      rw [G.degree_eq_sum_if_adj (R := ℝ) i, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    have h2 : (∑ i : ι, ∑ j : ι, if G.Adj i j then v j ^ 2 else 0) =
        ∑ j : ι, (G.degree j : ℝ) * v j ^ 2 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [G.degree_eq_sum_if_adj (R := ℝ) j, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs with ha hb hb <;>
        [ring; exact False.elim (hb (G.adj_symm ha)); exact False.elim (ha (G.adj_symm hb)); ring]
    rw [hsplit, h1, h2]; ring
  have hmax_le : 2 * ∑ i : ι, (G.degree i : ℝ) * v i ^ 2 ≤ 2 * (G.maxDegree : ℝ) * (v ⬝ᵥ v) := by
    rw [Finset.mul_sum, show 2 * (G.maxDegree : ℝ) * (v ⬝ᵥ v) =
      ∑ i : ι, 2 * (G.maxDegree : ℝ) * (v i * v i) by simp only [dotProduct, Finset.mul_sum]]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdi : (G.degree i : ℝ) ≤ (G.maxDegree : ℝ) := Nat.cast_le.mpr (G.degree_le_maxDegree i)
    rw [sq]; nlinarith [mul_self_nonneg (v i)]
  linarith
/-- If `0 < G.maxDegree`, then `0 < laplacianMaxEigenvalue G`. -/
theorem laplacianMaxEigenvalue_pos_of_maxDegree_pos [Nonempty ι] (G : SimpleGraph ι)
    [DecidableRel G.Adj] (hdeg : 0 < G.maxDegree) : 0 < laplacianMaxEigenvalue G := by
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  have hvpos : 0 < (G.degree v : ℝ) := Nat.cast_pos.mpr (hv ▸ hdeg)
  have hq : Pi.single v (1 : ℝ) ⬝ᵥ (G.lapMatrix ℝ *ᵥ Pi.single v 1) = (G.degree v : ℝ) := by
    simp [dotProduct, SimpleGraph.lapMatrix_mulVec_apply, Pi.single_apply]
  have hnorm : (Pi.single v (1 : ℝ)) ⬝ᵥ Pi.single v 1 = 1 := by simp [dotProduct, Pi.single_apply]
  have hle := dotProduct_lapMatrix_mulVec_le G (Pi.single v 1)
  rw [hq, hnorm, mul_one] at hle; linarith

/-- Classical Yuan–Ling–Yin step-size sufficiency region: `0 < G.maxDegree`, `0 < K`, `0 < ρ`,
`0 < η`, `ρ < 1 / d_max`, and `η < (2 - ρ * λ_max(L)) / K`. -/
def IsClassicalDgdStepPair (G : SimpleGraph ι) [DecidableRel G.Adj] (K ρ η : ℝ) :
    Prop :=
  0 < G.maxDegree ∧ 0 < K ∧ 0 < ρ ∧ 0 < η ∧ ρ < 1 / (G.maxDegree : ℝ) ∧
    η < (2 - ρ * laplacianMaxEigenvalue G) / K
theorem isClassicalDgdStepPair_def (G : SimpleGraph ι) [DecidableRel G.Adj]
    (K ρ η : ℝ) : IsClassicalDgdStepPair G K ρ η = (0 < G.maxDegree ∧ 0 < K ∧ 0 < ρ ∧ 0 < η ∧
      ρ < 1 / (G.maxDegree : ℝ) ∧ η < (2 - ρ * laplacianMaxEigenvalue G) / K) := by rfl
@[simp, grind =] theorem isClassicalDgdStepPair_iff (G : SimpleGraph ι) [DecidableRel G.Adj]
    (K ρ η : ℝ) : IsClassicalDgdStepPair G K ρ η ↔
      0 < G.maxDegree ∧ 0 < K ∧ 0 < ρ ∧ 0 < η ∧
      ρ < 1 / (G.maxDegree : ℝ) ∧ η < (2 - ρ * laplacianMaxEigenvalue G) / K := by rfl
/-- Under `0 < G.maxDegree` and `ρ < 1 / G.maxDegree`, `2 - ρ * laplacianMaxEigenvalue G > 0`. -/
theorem two_sub_mul_laplacianMaxEigenvalue_pos_of_lt [Nonempty ι] (G : SimpleGraph ι)
    [DecidableRel G.Adj] (hdeg : 0 < G.maxDegree) {ρ : ℝ} (hρ : ρ < 1 / (G.maxDegree : ℝ)) :
    0 < 2 - ρ * laplacianMaxEigenvalue G := by
  have hd_pos : (0 : ℝ) < G.maxDegree := Nat.cast_pos.mpr hdeg
  have hmul := mul_lt_mul_of_pos_right hρ (laplacianMaxEigenvalue_pos_of_maxDegree_pos G hdeg)
  have hbound : (1 / (G.maxDegree : ℝ)) * laplacianMaxEigenvalue G ≤ 2 := by
    rw [one_div_mul_eq_div, div_le_iff₀ hd_pos]
    linarith [laplacianMaxEigenvalue_le_two_mul_maxDegree G]
  linarith
end ClassicalStepRegion

/-! ### Section 2: DGD Detectability and Explicit Scalar Local / Global LMIs -/
section DgdLmiEquivalences
/-- Every `dgdPlant d ρ η` is immediately detectable (`A = 1`, `Copt = 1`, choose `L = 1`). -/
theorem dgdPlant_isDetectable (d : ℕ) (ρ η : ℝ) :
    Matrix.IsDetectable (dgdPlant d ρ η).A (dgdPlant d ρ η).Copt :=
  Matrix.isDetectable_iff.mpr ⟨1, by
    simpa only [dgdPlant_A, dgdPlant_Copt, Matrix.mul_one, sub_self] using
      Matrix.isSchurStable_zero⟩
/-- Every agent of `dgdNetwork` is detectable. -/
theorem dgdNetwork_isDetectable {ι : Type*} (L : Matrix ι ι ℝ) (d : ℕ) (ρ η : ι → ℝ)
    (grad : ι → (Fin d → ℝ) → (Fin d → ℝ)) (i : ι) :
    Matrix.IsDetectable ((dgdNetwork L d ρ η grad).agents i).plant.A
      ((dgdNetwork L d ρ η grad).agents i).plant.Copt := dgdPlant_isDetectable d (ρ i) (η i)
/-- Every agent of `dgdHomogNetwork` is detectable. -/
theorem dgdHomogNetwork_isDetectable {ι : Type*} (L : Matrix ι ι ℝ) (d : ℕ) (ρ η : ℝ)
    (grad : ι → (Fin d → ℝ) → (Fin d → ℝ)) (i : ι) :
    Matrix.IsDetectable ((dgdHomogNetwork L d ρ η grad).agents i).plant.A
      ((dgdHomogNetwork L d ρ η grad).agents i).plant.Copt := dgdPlant_isDetectable d ρ η

private lemma eq_of_isSymm_of_dotProduct_mulVec_eq {α : Type*} [Fintype α]
    {A B : Matrix α α ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hq : ∀ v : α → ℝ, v ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (B *ᵥ v)) : A = B := by
  classical
  have hsingle (M : Matrix α α ℝ) (p q : α) :
      (Pi.single p (1 : ℝ)) ⬝ᵥ (M *ᵥ Pi.single q 1) = M p q := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have hdiag : ∀ i, A i i = B i i := fun i ↦ by simpa only [hsingle] using hq (Pi.single i 1)
  ext i j; have hsum := hq (Pi.single i 1 + Pi.single j 1)
  have hcalc (M : Matrix α α ℝ) (hM : M.IsSymm) :
      (Pi.single i (1 : ℝ) + Pi.single j 1) ⬝ᵥ
        (M *ᵥ (Pi.single i 1 + Pi.single j 1)) = M i i + 2 * M i j + M j j := by
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      hsingle, hsingle, hsingle, hsingle, hM.apply j i]; ring
  rw [hcalc A hA, hcalc B hB, hdiag i, hdiag j] at hsum; linarith

/-- Explicit `3 × 3` scalar DGD local dissipation LMI matrix. -/
def dgdScalarLocalMatrix (ρ η μ K P α Q S R : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2 * α * K * μ + Q, ρ * P + S, η * P - α * (K + μ);
     ρ * P + S, -(ρ ^ 2) * P + R, -(ρ * η * P);
     η * P - α * (K + μ), -(ρ * η * P), -(η ^ 2) * P + 2 * α]
theorem dgdScalarLocalMatrix_def (ρ η μ K P α Q S R : ℝ) :
    dgdScalarLocalMatrix ρ η μ K P α Q S R =
      !![2 * α * K * μ + Q, ρ * P + S, η * P - α * (K + μ);
         ρ * P + S, -(ρ ^ 2) * P + R, -(ρ * η * P);
         η * P - α * (K + μ), -(ρ * η * P), -(η ^ 2) * P + 2 * α] := by rfl
@[simp, grind =] theorem dgdScalarLocalMatrix_apply (ρ η μ K P α Q S R : ℝ) (i j : Fin 3) :
    dgdScalarLocalMatrix ρ η μ K P α Q S R i j =
      (!![2 * α * K * μ + Q, ρ * P + S, η * P - α * (K + μ);
          ρ * P + S, -(ρ ^ 2) * P + R, -(ρ * η * P);
          η * P - α * (K + μ), -(ρ * η * P), -(η ^ 2) * P + 2 * α] :
        Matrix (Fin 3) (Fin 3) ℝ) i j := by rfl
/-- `dgdScalarLocalMatrix` is always symmetric. -/
theorem dgdScalarLocalMatrix_isSymm (ρ η μ K P α Q S R : ℝ) :
    (dgdScalarLocalMatrix ρ η μ K P α Q S R).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Canonical index equivalence `(Fin 1 ⊕ Fin 1 ⊕ Fin 1) ≃ Fin 3`. -/
def finOneSumThreeEquiv : Fin 1 ⊕ Fin 1 ⊕ Fin 1 ≃ Fin 3 where
  toFun s := match s with
    | Sum.inl _ => 0 | Sum.inr (Sum.inl _) => 1 | Sum.inr (Sum.inr _) => 2
  invFun i := match i with
    | 0 => Sum.inl 0 | 1 => Sum.inr (Sum.inl 0) | 2 => Sum.inr (Sum.inr 0)
  left_inv s := by rcases s with a | (a | a) <;> fin_cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl
theorem finOneSumThreeEquiv_def :
    ⇑finOneSumThreeEquiv = fun s : Fin 1 ⊕ Fin 1 ⊕ Fin 1 ↦ match s with
      | Sum.inl _ => (0 : Fin 3) | Sum.inr (Sum.inl _) => 1 | Sum.inr (Sum.inr _) => 2 := by rfl
@[simp, grind =] theorem finOneSumThreeEquiv_apply (s : Fin 1 ⊕ Fin 1 ⊕ Fin 1) :
    finOneSumThreeEquiv s = match s with
      | Sum.inl _ => 0 | Sum.inr (Sum.inl _) => 1 | Sum.inr (Sum.inr _) => 2 := by rfl
@[simp, grind =] theorem finOneSumThreeEquiv_symm_apply (i : Fin 3) :
    finOneSumThreeEquiv.symm i = match i with
      | 0 => Sum.inl 0 | 1 => Sum.inr (Sum.inl 0) | 2 => Sum.inr (Sum.inr 0) := by rfl

private lemma scalar_smul_one_isSymm (c : ℝ) : (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsSymm := by
  ext a b; fin_cases a; fin_cases b; rfl
/-- Exact identification of `(dgdPlant 1 ρ η).localLMI` at `γ = 1` with `dgdScalarLocalMatrix`
under `finOneSumThreeEquiv`. -/
theorem localLMI_dgdPlant_eq_submatrix (ρ η μ K P α Q S R : ℝ) :
    (dgdPlant 1 ρ η).localLMI (P • 1) 1 α (sectorNesterovMatrix 1 μ K) (Q • 1) (S • 1) (R • 1) =
      (dgdScalarLocalMatrix ρ η μ K P α Q S R).submatrix
        finOneSumThreeEquiv finOneSumThreeEquiv := by
  refine eq_of_isSymm_of_dotProduct_mulVec_eq ?_
    ((dgdScalarLocalMatrix_isSymm ρ η μ K P α Q S R).submatrix _) fun v ↦ ?_
  · rw [LtiPlant.localLMI_def]
    exact localDissipationLMI_isSymm _ _ _ _ _ _ _ _ _ 1 α _ (scalar_smul_one_isSymm P)
      (sectorNesterovMatrix_isSymm 1 μ K) (scalar_smul_one_isSymm Q) (scalar_smul_one_isSymm R)
  · have hv : v = Sum.elim (v ∘ Sum.inl)
        (Sum.elim (v ∘ Sum.inr ∘ Sum.inl) (v ∘ Sum.inr ∘ Sum.inr)) := by
      ext s; rcases s with s | (s | s) <;> rfl
    rw [hv, LtiPlant.localLMI_def, dotProduct_localDissipationLMI_mulVec,
      localSupplyRate_eq, sectorSupply_sectorNesterovMatrix]
    simp [Matrix.toQuadraticForm'_apply, ltiStep_apply, ltiOut_apply, dotProduct, mulVec,
      dgdPlant_A, dgdPlant_B, dgdPlant_G, dgdPlant_Ccon, dgdPlant_Dcon, dgdPlant_Hcon,
      dgdPlant_Copt, dgdPlant_Dopt, dgdPlant_Hopt, Fintype.sum_sum_type,
      dgdScalarLocalMatrix_apply]; ring
/-- Equivalence between positive semidefiniteness of `(dgdPlant 1 ρ η).localLMI` at `γ = 1` and
`dgdScalarLocalMatrix`. -/
theorem localLMI_dgdPlant_posSemidef_iff (ρ η μ K P α Q S R : ℝ) :
    ((dgdPlant 1 ρ η).localLMI (P • 1) 1 α (sectorNesterovMatrix 1 μ K)
        (Q • 1) (S • 1) (R • 1)).PosSemidef ↔
      (dgdScalarLocalMatrix ρ η μ K P α Q S R).PosSemidef := by
  rw [localLMI_dgdPlant_eq_submatrix, Matrix.posSemidef_submatrix_equiv]

/-- Explicit `N × N` symmetric Laplacian global LMI matrix `Q + L S + S L + L R L`. -/
def dgdScalarGlobalMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) (Q S R : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal Q + L * Matrix.diagonal S + Matrix.diagonal S * L + L * Matrix.diagonal R * L
theorem dgdScalarGlobalMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) (Q S R : ι → ℝ) :
    dgdScalarGlobalMatrix L Q S R = Matrix.diagonal Q + L * Matrix.diagonal S +
      Matrix.diagonal S * L + L * Matrix.diagonal R * L := by rfl
@[simp, grind =] theorem dgdScalarGlobalMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) (Q S R : ι → ℝ) (i j : ι) :
    dgdScalarGlobalMatrix L Q S R i j =
      (if i = j then Q i else 0) + L i j * S j + S i * L i j + ∑ k : ι, L i k * R k * L k j := by
  simp only [dgdScalarGlobalMatrix_def, Matrix.add_apply, Matrix.diagonal_apply, Matrix.mul_apply,
    mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
/-- Symmetry of `dgdScalarGlobalMatrix L Q S R` when `L.IsSymm`. -/
theorem dgdScalarGlobalMatrix_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Matrix ι ι ℝ} (hL : L.IsSymm) (Q S R : ι → ℝ) :
    (dgdScalarGlobalMatrix L Q S R).IsSymm := by
  ext i j; rw [Matrix.transpose_apply, dgdScalarGlobalMatrix_apply, dgdScalarGlobalMatrix_apply]
  rw [show ∑ k : ι, L j k * R k * L k i = ∑ k : ι, L i k * R k * L k j from
    Finset.sum_congr rfl fun k _ ↦ by rw [hL.apply j k, hL.apply k i]; ring, hL.apply j i]
  by_cases hij : i = j
  · subst hij; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ (hij h.symm).elim,
      ite_eq_right_iff.mpr fun h ↦ (hij h).elim]; ring

/-- Canonical index equivalence `(Σ _ : ι, Fin 1) ≃ ι`. -/
def sigmaFinOneEquiv (ι : Type*) : (Σ _ : ι, Fin 1) ≃ ι where
  toFun s := s.1; invFun i := ⟨i, 0⟩
  left_inv s := by rcases s with ⟨i, a⟩; fin_cases a; rfl
  right_inv _ := rfl
theorem sigmaFinOneEquiv_def (ι : Type*) :
    ⇑(sigmaFinOneEquiv ι) = fun s : Σ _ : ι, Fin 1 ↦ s.1 := by rfl
@[simp, grind =] theorem sigmaFinOneEquiv_apply {ι : Type*} (s : Σ _ : ι, Fin 1) :
    sigmaFinOneEquiv ι s = s.1 := by rfl
@[simp, grind =] theorem sigmaFinOneEquiv_symm_apply {ι : Type*} (i : ι) :
    (sigmaFinOneEquiv ι).symm i = ⟨i, 0⟩ := by rfl
/-- Exact identification of `globalInterconnectionLMI` for `dgdNetwork L 1 ρ η grad` with
`dgdScalarGlobalMatrix` under `sigmaFinOneEquiv ι` when `L.IsSymm`. -/
theorem globalInterconnectionLMI_dgdNetwork_eq_submatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Matrix ι ι ℝ} (hL : L.IsSymm) (ρ η : ι → ℝ)
    (grad : ι → (Fin 1 → ℝ) → (Fin 1 → ℝ)) (Q S R : ι → ℝ) :
    globalInterconnectionLMI (dgdNetwork L 1 ρ η grad) (fun i ↦ Q i • 1)
        (fun i ↦ S i • 1) (fun i ↦ R i • 1) =
      (dgdScalarGlobalMatrix L Q S R).submatrix (sigmaFinOneEquiv ι) (sigmaFinOneEquiv ι) := by
  let net := dgdNetwork L 1 ρ η grad
  refine eq_of_isSymm_of_dotProduct_mulVec_eq
    (globalInterconnectionLMI_isSymm net (fun i ↦ S i • 1)
      (fun i ↦ scalar_smul_one_isSymm (Q i)) (fun i ↦ scalar_smul_one_isSymm (R i)))
    ((dgdScalarGlobalMatrix_isSymm hL Q S R).submatrix _) fun v ↦ ?_
  let u : ι → ℝ := fun i ↦ v ⟨i, 0⟩
  have hL_quad : v ⬝ᵥ (globalInterconnectionLMI net (fun i ↦ Q i • 1)
      (fun i ↦ S i • 1) (fun i ↦ R i • 1) *ᵥ v) =
      ∑ i : ι, (Q i * (u i) ^ 2 + 2 * S i * u i * (L *ᵥ u) i + R i * ((L *ᵥ u) i) ^ 2) := by
    conv_lhs => rw [← flattenVec_unflattenVec v]
    rw [← sum_qsr_coupleMulVec_eq_globalInterconnectionLMI]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcouple : net.coupleMulVec (unflattenVec v) i = fun _ ↦ (L *ᵥ u) i := by
      ext a; fin_cases a; dsimp only [net]; rw [dgdNetwork_coupleMulVec]
      simp [MonotoneOperator.kroneckerAct_apply, Matrix.mulVec, dotProduct, u]
    rw [hcouple, Matrix.fromBlocks_mulVec]
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
    rw [sumElim_dotProduct_sumElim, dotProduct_add, dotProduct_add]
    simp [dotProduct, Matrix.mulVec, u]; ring
  have hR_quad : v ⬝ᵥ ((dgdScalarGlobalMatrix L Q S R).submatrix
      (sigmaFinOneEquiv ι) (sigmaFinOneEquiv ι) *ᵥ v) =
      ∑ i : ι, (Q i * (u i) ^ 2 + 2 * S i * u i * (L *ᵥ u) i + R i * ((L *ᵥ u) i) ^ 2) := by
    have hvec : (dgdScalarGlobalMatrix L Q S R).submatrix
        (sigmaFinOneEquiv ι) (sigmaFinOneEquiv ι) *ᵥ v =
        fun s ↦ (dgdScalarGlobalMatrix L Q S R *ᵥ u) s.1 := by
      ext ⟨i, a⟩; simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
        sigmaFinOneEquiv_apply, Fintype.sum_sigma, Fin.sum_univ_one, u]
    rw [show v ⬝ᵥ _ = u ⬝ᵥ (dgdScalarGlobalMatrix L Q S R *ᵥ u) by
      simp only [dotProduct, hvec, Fintype.sum_sigma, Fin.sum_univ_one, u],
      dgdScalarGlobalMatrix_def]
    simp only [Matrix.add_mulVec, dotProduct_add, Matrix.mul_assoc]
    have hQ : u ⬝ᵥ (Matrix.diagonal Q *ᵥ u) = ∑ i, Q i * (u i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hLS : u ⬝ᵥ ((L * Matrix.diagonal S) *ᵥ u) = ∑ i, S i * u i * (L *ᵥ u) i := by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec]; nth_rw 1 [← hL.eq]; rw [vecMul_transpose]
      simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hSL : u ⬝ᵥ ((Matrix.diagonal S * L) *ᵥ u) = ∑ i, S i * u i * (L *ᵥ u) i := by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.diagonal_transpose S,
        vecMul_transpose]; simp only [dotProduct, Matrix.mulVec_diagonal]
    have hLRL : u ⬝ᵥ ((L * (Matrix.diagonal R * L)) *ᵥ u) = ∑ i, R i * ((L *ᵥ u) i) ^ 2 := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec]
      nth_rw 1 [← hL.eq]; rw [vecMul_transpose]
      simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hQ, hLS, hSL, hLRL, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hL_quad, hR_quad]
/-- Equivalence between positive definiteness of `-globalInterconnectionLMI` and
`-dgdScalarGlobalMatrix` when `L.IsSymm`. -/
theorem neg_globalInterconnectionLMI_dgdNetwork_posDef_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Matrix ι ι ℝ} (hL : L.IsSymm) (ρ η : ι → ℝ)
    (grad : ι → (Fin 1 → ℝ) → (Fin 1 → ℝ)) (Q S R : ι → ℝ) :
    (-globalInterconnectionLMI (dgdNetwork L 1 ρ η grad) (fun i ↦ Q i • 1)
        (fun i ↦ S i • 1) (fun i ↦ R i • 1)).PosDef ↔
      (-dgdScalarGlobalMatrix L Q S R).PosDef := by
  rw [globalInterconnectionLMI_dgdNetwork_eq_submatrix hL ρ η grad Q S R,
    show -((dgdScalarGlobalMatrix L Q S R).submatrix (sigmaFinOneEquiv ι) (sigmaFinOneEquiv ι)) =
      (-dgdScalarGlobalMatrix L Q S R).submatrix (sigmaFinOneEquiv ι) (sigmaFinOneEquiv ι) by
      ext s t; rfl]
  refine ⟨fun h ↦ ?_, fun h ↦ h.submatrix (sigmaFinOneEquiv ι).injective⟩
  have h' := h.submatrix (sigmaFinOneEquiv ι).symm.injective
  rwa [Matrix.submatrix_submatrix, show ⇑(sigmaFinOneEquiv ι) ∘ ⇑(sigmaFinOneEquiv ι).symm = id
    from funext fun _ ↦ rfl, Matrix.submatrix_id_id] at h'
end DgdLmiEquivalences

/-! ### Section 3: Fixed-Point Existence and End-to-End Scalar DGD Convergence -/
section FixedPointAndConvergence

/-- Existence of a fixed point for heterogeneous DGD over a positive semidefinite matrix `L`
with positive step sizes `(ρ i, η i)` and strongly convex smooth costs. -/
theorem dgdNetwork_exists_isFixedPoint {ι : Type*} [Fintype ι]
    {L : Matrix ι ι ℝ} (hL_psd : L.PosSemidef) {d : ℕ}
    {ρ η μ K : ι → ℝ} (hρ : ∀ i, 0 < ρ i) (hη : ∀ i, 0 < η i)
    (hμ : ∀ i, 0 < μ i) (hK : ∀ i, 0 < K i)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i, StrongConvexOn Set.univ (μ i) (f i))
    (hg : ∀ i, TauCeti.HasLipschitzGrad (K i) (f i) (g i)) :
    ∃ xStar : ι → Fin d → ℝ,
      (dgdNetwork L d ρ η (fun i z ↦ WithLp.ofLp (g i (WithLp.toLp 2 z)))).IsFixedPoint
        xStar := by
  classical
  by_cases hne : IsEmpty ι
  · exact ⟨fun i ↦ IsEmpty.elim hne i, funext fun i ↦ IsEmpty.elim hne i⟩
  have : Nonempty ι := not_isEmpty_iff.mp hne
  let E := PiLp 2 (fun _ : ι ↦ EuclideanSpace ℝ (Fin d))
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let T : E → E := fun x ↦
    MonotoneOperator.prodFun (fun i v ↦ (η i / ρ i) • g i v) x +
      MonotoneOperator.kroneckerActLp L x
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ η i * μ i / ρ i)
  have hm_pos : 0 < m := by
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ η i * μ i / ρ i)
    dsimp only [m]; rw [hj]; exact div_pos (mul_pos (hη j) (hμ j)) (hρ j)
  have hm_le : ∀ i, m ≤ η i * μ i / ρ i :=
    fun i ↦ Finset.inf'_le (fun j ↦ η j * μ j / ρ j) (Finset.mem_univ i)
  let Mg : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ η i * K i / ρ i)
  have hMg_pos : 0 < Mg := by
    let i₀ := Classical.arbitrary ι
    exact (div_pos (mul_pos (hη i₀) (hK i₀)) (hρ i₀)).trans_le
      (Finset.le_sup' (fun j ↦ η j * K j / ρ j) (Finset.mem_univ i₀))
  have hMg_ge : ∀ i, η i * K i / ρ i ≤ Mg :=
    fun i ↦ Finset.le_sup' (fun j ↦ η j * K j / ρ j) (Finset.mem_univ i)
  let M : ℝ := Mg + Real.sqrt (∑ i : ι, ∑ j : ι, (L i j) ^ 2) + m + 1
  have hM_gt : m < M := by dsimp only [M]; linarith [Real.sqrt_nonneg (∑ i, ∑ j, (L i j) ^ 2)]
  have hM_pos : 0 < M := hm_pos.trans hM_gt
  have hT_sub : ∀ x y : E, T x - T y =
      (MonotoneOperator.prodFun (fun i v ↦ (η i / ρ i) • g i v) x -
        MonotoneOperator.prodFun (fun i v ↦ (η i / ρ i) • g i v) y) +
      MonotoneOperator.kroneckerActLp L (x - y) := fun x y ↦ by
    dsimp only [T]; rw [MonotoneOperator.kroneckerActLp_sub]; abel
  have hmono : ∀ x y : E, m * ‖x - y‖ ^ 2 ≤ ⟪T x - T y, x - y⟫_ℝ := fun x y ↦ by
    have hL_nn : 0 ≤ ∑ i : ι, ⟪MonotoneOperator.kroneckerAct L (WithLp.ofLp (x - y)) i,
        (WithLp.ofLp (x - y)) i⟫_ℝ := by
      simpa only [MonotoneOperator.kroneckerQuadForm_def] using
        MonotoneOperator.kroneckerQuadForm_nonneg_of_posSemidef hL_psd (WithLp.ofLp (x - y))
    have hg_sum : m * ‖x - y‖ ^ 2 ≤
        ∑ i : ι, (η i / ρ i) * ⟪g i (x i) - g i (y i), x i - y i⟫_ℝ := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsc := mul_le_mul_of_nonneg_left
        (TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn (hf i) (hg i).hasFDerivAt
          (x i) (y i)) (div_pos (hη i) (hρ i)).le
      rw [PiLp.sub_apply]
      exact (mul_le_mul_of_nonneg_right (hm_le i) (sq_nonneg _)).trans
        (by rwa [← mul_assoc, show η i / ρ i * μ i = η i * μ i / ρ i by ring] at hsc)
    rw [hT_sub, PiLp.inner_apply, show ∑ i : ι,
        ⟪((MonotoneOperator.prodFun (fun i v ↦ (η i / ρ i) • g i v) x -
          MonotoneOperator.prodFun (fun i v ↦ (η i / ρ i) • g i v) y) +
          MonotoneOperator.kroneckerActLp L (x - y)) i, (x - y) i⟫_ℝ =
        (∑ i : ι, (η i / ρ i) * ⟪g i (x i) - g i (y i), x i - y i⟫_ℝ) +
        ∑ i : ι, ⟪MonotoneOperator.kroneckerAct L (WithLp.ofLp (x - y)) i,
          (WithLp.ofLp (x - y)) i⟫_ℝ by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [PiLp.add_apply, PiLp.sub_apply, MonotoneOperator.prodFun_apply,
        ← smul_sub, inner_add_left, real_inner_smul_left]; rfl]
    linarith
  have hlip : ∀ x y : E, ‖T x - T y‖ ≤ M * ‖x - y‖ := fun x y ↦ by
    have h1 : ‖MonotoneOperator.prodFun (fun i v ↦ (η i / ρ i) • g i v) x -
        MonotoneOperator.prodFun (fun i v ↦ (η i / ρ i) • g i v) y‖ ≤ Mg * ‖x - y‖ := by
      refine le_of_sq_le_sq ?_ (mul_nonneg hMg_pos.le (norm_nonneg _))
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [PiLp.sub_apply, MonotoneOperator.prodFun_apply, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (div_pos (hη i) (hρ i)).le, ← mul_pow]
      refine (sq_le_sq₀ (mul_nonneg (div_pos (hη i) (hρ i)).le (norm_nonneg _))
        (mul_nonneg hMg_pos.le (norm_nonneg _))).mpr ?_
      exact (mul_le_mul_of_nonneg_left ((hg i).lipschitz (x i) (y i))
        (div_pos (hη i) (hρ i)).le).trans (by
          rw [show (η i / ρ i) * (K i * ‖x i - y i‖) = (η i * K i / ρ i) * ‖x i - y i‖ by ring]
          exact mul_le_mul_of_nonneg_right (hMg_ge i) (norm_nonneg _))
    calc ‖T x - T y‖ ≤ _ := by rw [hT_sub]; exact norm_add_le _ _
      _ ≤ Mg * ‖x - y‖ + Real.sqrt (∑ i, ∑ j, (L i j) ^ 2) * ‖x - y‖ :=
        add_le_add h1 (MonotoneOperator.norm_kroneckerActLp_le L (x - y))
      _ ≤ M * ‖x - y‖ := by
        dsimp only [M]; linarith [mul_nonneg (by linarith : 0 ≤ m + 1) (norm_nonneg (x - y))]
  let τ : ℝ := m / M ^ 2; let c : ℝ := Real.sqrt (1 - m ^ 2 / M ^ 2)
  have hτ_pos : 0 < τ := div_pos hm_pos (sq_pos_of_pos hM_pos)
  have hc_lt_one : c < 1 := by
    rw [Real.sqrt_lt' one_pos]; norm_num
    exact div_pos (sq_pos_of_pos hm_pos) (sq_pos_of_pos hM_pos)
  have hc_sq : c ^ 2 = 1 - m ^ 2 / M ^ 2 := Real.sq_sqrt (sub_nonneg.mpr
    ((div_le_one (sq_pos_of_pos hM_pos)).mpr ((sq_le_sq₀ hm_pos.le hM_pos.le).mpr hM_gt.le)))
  have hF_contr : ContractingWith (Real.toNNReal c) (fun x ↦ x - τ • T x) := by
    refine ⟨(Real.toNNReal_lt_one).mpr hc_lt_one, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [Real.coe_toNNReal c (Real.sqrt_nonneg _), dist_eq_norm, dist_eq_norm]
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [mul_pow, hc_sq, show (x - τ • T x) - (y - τ • T y) = (x - y) - τ • (T x - T y) by
      simp only [smul_sub]; abel, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hτ_pos.le,
      real_inner_smul_right, real_inner_comm (T x - T y) (x - y), mul_pow]
    have h1 := mul_le_mul_of_nonneg_left (hmono x y) (by positivity : 0 ≤ 2 * τ)
    have h2 := mul_le_mul_of_nonneg_left (show ‖T x - T y‖ ^ 2 ≤ M ^ 2 * ‖x - y‖ ^ 2 by
      rw [← mul_pow]; exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hlip x y))
      (sq_nonneg τ)
    have hid : ‖x - y‖ ^ 2 - 2 * τ * (m * ‖x - y‖ ^ 2) + τ ^ 2 * (M ^ 2 * ‖x - y‖ ^ 2) =
        (1 - m ^ 2 / M ^ 2) * ‖x - y‖ ^ 2 := by
      have hM0 : M ≠ 0 := hM_pos.ne'; dsimp only [τ]; field_simp; ring
    linarith
  obtain ⟨xStar, hxStar, -, -⟩ := hF_contr.exists_fixedPoint 0 (edist_ne_top _ _)
  have hT_zero : T xStar = 0 := (smul_eq_zero.mp (by
    calc τ • T xStar = xStar - (xStar - τ • T xStar) := by abel
      _ = 0 := by rw [hxStar.eq, sub_self])).resolve_left hτ_pos.ne'
  refine ⟨fun i ↦ WithLp.ofLp (xStar i), ?_⟩
  rw [CoupledNetwork.isFixedPoint_iff]; ext i a; rw [dgdNetwork_stepMap_apply]
  have ha := congrFun (show WithLp.ofLp ((T xStar) i) = 0 by rw [hT_zero]; rfl) a
  have hkr_eq : WithLp.ofLp (MonotoneOperator.kroneckerActLp L xStar i) a =
      MonotoneOperator.kroneckerAct L (fun j ↦ WithLp.ofLp (xStar j)) i a := by
    simp [MonotoneOperator.kroneckerActLp_apply, MonotoneOperator.kroneckerAct_apply]
  have hcoord : (η i / ρ i) * g i (xStar i) a +
      MonotoneOperator.kroneckerAct L (fun j ↦ WithLp.ofLp (xStar j)) i a = 0 := by
    simpa only [T, PiLp.add_apply, WithLp.ofLp_add, Pi.add_apply, MonotoneOperator.prodFun_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hkr_eq, Pi.zero_apply] using ha
  have hmul := congrArg (fun r : ℝ ↦ ρ i * r) hcoord; dsimp only at hmul
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ (hρ i).ne', mul_zero] at hmul
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, WithLp.toLp_ofLp]; linarith

/-- Homogeneous specialization of `dgdNetwork_exists_isFixedPoint`. -/
theorem dgdHomogNetwork_exists_isFixedPoint {ι : Type*} [Fintype ι]
    {L : Matrix ι ι ℝ} (hL_psd : L.PosSemidef) {d : ℕ}
    {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η) {μ K : ι → ℝ} (hμ : ∀ i, 0 < μ i) (hK : ∀ i, 0 < K i)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i, StrongConvexOn Set.univ (μ i) (f i))
    (hg : ∀ i, TauCeti.HasLipschitzGrad (K i) (f i) (g i)) :
    ∃ xStar : ι → Fin d → ℝ,
      (dgdHomogNetwork L d ρ η (fun i z ↦ WithLp.ofLp (g i (WithLp.toLp 2 z)))).IsFixedPoint
        xStar := by
  rw [dgdHomogNetwork_def]
  exact dgdNetwork_exists_isFixedPoint hL_psd (fun _ ↦ hρ) (fun _ ↦ hη) hμ hK hf hg

/-- End-to-end heterogeneous scalar DGD convergence theorem combining weak interconnection
(`general_interconnection_weak_of_lmi`), detectability, explicit local/global scalar LMIs,
and fixed-point existence. -/
theorem dgdNetwork_scalar_converges_of_lmi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Matrix ι ι ℝ} (hL_symm : L.IsSymm) (hL_psd : L.PosSemidef)
    {ρ η μ μ' K K' P α Q S R : ι → ℝ} (hρ : ∀ i, 0 < ρ i) (hη : ∀ i, 0 < η i)
    (hμ : ∀ i, 0 < μ i) (hK : ∀ i, 0 < K i) (hμ' : ∀ i, μ' i < μ i) (hK' : ∀ i, K i < K' i)
    (hP : ∀ i, 0 < P i) (hα : ∀ i, 0 < α i)
    {f : ι → EuclideanSpace ℝ (Fin 1) → ℝ}
    {g : ι → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hf : ∀ i, StrongConvexOn Set.univ (μ i) (f i))
    (hg : ∀ i, TauCeti.HasLipschitzGrad (K i) (f i) (g i))
    (hlmi : ∀ i, (dgdScalarLocalMatrix (ρ i) (η i) (μ' i) (K' i)
      (P i) (α i) (Q i) (S i) (R i)).PosSemidef)
    (hglob : (-dgdScalarGlobalMatrix L Q S R).PosDef) :
    let net := dgdNetwork L 1 ρ η (fun i z ↦ WithLp.ofLp (g i (WithLp.toLp 2 z)))
    IsNonexpansive net.encodedStepMap ∧
      (∀ x₁₀ x₂₀, Tendsto (fun k : ℕ ↦ net.traj x₁₀ k - net.traj x₂₀ k) atTop (𝓝 0)) ∧
      ∃! xStar, net.IsFixedPoint xStar ∧
        ∀ x₀, Tendsto (fun k ↦ net.traj x₀ k) atTop (𝓝 xStar) := by
  intro net
  refine general_interconnection_weak_of_lmi
    (dgdNetwork_isWellPosed L 1 ρ η (fun i z ↦ WithLp.ofLp (g i (WithLp.toLp 2 z))))
    (dgdNetwork_isDetectable L 1 ρ η (fun i z ↦ WithLp.ofLp (g i (WithLp.toLp 2 z))))
    (fun i ↦ Matrix.PosDef.one.smul (hP i)) hα (fun i ↦ ?_)
    (fun i ↦ (localLMI_dgdPlant_posSemidef_iff ..).mpr (hlmi i))
    ((neg_globalInterconnectionLMI_dgdNetwork_posDef_iff hL_symm ρ η _ Q S R).mpr hglob)
    (dgdNetwork_exists_isFixedPoint hL_psd hρ hη hμ hK hf hg)
  rw [dgdNetwork_agents, dgdAgent_oracle]
  exact hasStrictSectorBound_nesterov_of_lt ((hf i).le_of_hasLipschitzGrad (hg i)) (hμ' i) (hK' i)
    (hasSectorBound_nesterov_of_strongConvexOn_of_hasLipschitzGrad (hμ i) (hK i) (hf i) (hg i))

/-- Homogeneous specialization of `dgdNetwork_scalar_converges_of_lmi`. -/
theorem dgdHomogNetwork_scalar_converges_of_lmi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Matrix ι ι ℝ} (hL_symm : L.IsSymm) (hL_psd : L.PosSemidef)
    {ρ η : ℝ} {μ μ' K K' P α Q S R : ι → ℝ} (hρ : 0 < ρ) (hη : 0 < η)
    (hμ : ∀ i, 0 < μ i) (hK : ∀ i, 0 < K i) (hμ' : ∀ i, μ' i < μ i) (hK' : ∀ i, K i < K' i)
    (hP : ∀ i, 0 < P i) (hα : ∀ i, 0 < α i)
    {f : ι → EuclideanSpace ℝ (Fin 1) → ℝ}
    {g : ι → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hf : ∀ i, StrongConvexOn Set.univ (μ i) (f i))
    (hg : ∀ i, TauCeti.HasLipschitzGrad (K i) (f i) (g i))
    (hlmi : ∀ i, (dgdScalarLocalMatrix ρ η (μ' i) (K' i)
      (P i) (α i) (Q i) (S i) (R i)).PosSemidef)
    (hglob : (-dgdScalarGlobalMatrix L Q S R).PosDef) :
    let net := dgdHomogNetwork L 1 ρ η (fun i z ↦ WithLp.ofLp (g i (WithLp.toLp 2 z)))
    IsNonexpansive net.encodedStepMap ∧
      (∀ x₁₀ x₂₀, Tendsto (fun k : ℕ ↦ net.traj x₁₀ k - net.traj x₂₀ k) atTop (𝓝 0)) ∧
      ∃! xStar, net.IsFixedPoint xStar ∧
        ∀ x₀, Tendsto (fun k ↦ net.traj x₀ k) atTop (𝓝 xStar) := by
  rw [dgdHomogNetwork_def]
  exact dgdNetwork_scalar_converges_of_lmi hL_symm hL_psd (fun _ ↦ hρ) (fun _ ↦ hη) hμ hK hμ' hK'
    hP hα hf hg hlmi hglob
end FixedPointAndConvergence

/-! ### Section 4: 4-Agent Paw Graph (`\label{fig:graph}`) and Concrete Certificates -/
section PawGraphExample
/-- 4-agent paw communication graph: leaf `0` connected to hub `1`, plus triangle `{1, 2, 3}`. -/
def pawGraph : SimpleGraph (Fin 4) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
    (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 1) ∨ (i = 1 ∧ j = 3)
  symm := ⟨fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩
theorem pawGraph_adj_def : pawGraph.Adj = fun i j : Fin 4 ↦
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 1) ∨ (i = 1 ∧ j = 3) := by rfl
@[simp, grind =] theorem pawGraph_adj (i j : Fin 4) :
    pawGraph.Adj i j ↔ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 1) ∨ (i = 1 ∧ j = 3) := by rfl
/-- Computable `DecidableRel` instance for `pawGraph.Adj`. -/
instance instDecidableRelPawGraphAdj : DecidableRel pawGraph.Adj := fun i j ↦
  decidable_of_iff' _ (pawGraph_adj i j)
/-- Vertex degrees of `pawGraph`: leaf `0` has degree `1`, hub `1` has degree `3`, and `2, 3`
have degree `2`. -/
theorem pawGraph_degree (i : Fin 4) : pawGraph.degree i = ![1, 3, 2, 2] i := by
  fin_cases i <;> decide
/-- Maximum degree of `pawGraph` is `3`. -/
theorem pawGraph_maxDegree : pawGraph.maxDegree = 3 := by
  refine le_antisymm (pawGraph.maxDegree_le_of_forall_degree_le 3 fun i ↦ by
    rw [pawGraph_degree]; fin_cases i <;> decide) ?_
  have h1 : pawGraph.degree 1 = 3 := pawGraph_degree 1
  exact h1 ▸ pawGraph.degree_le_maxDegree 1
/-- Explicit combinatorial Laplacian `pawGraph.lapMatrix ℝ`. -/
theorem pawGraph_lapMatrix : pawGraph.lapMatrix ℝ =
    (!![1, -1, 0, 0; -1, 3, -1, -1; 0, -1, 2, -1; 0, -1, -1, 2] : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j; simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply,
    Matrix.sub_apply, Matrix.diagonal_apply, pawGraph_degree]
  fin_cases i <;> fin_cases j <;> norm_num [pawGraph_adj]
/-- Graph isomorphism linking `pawGraph` (leaf `0`, hub `1`, triangle `{1, 2, 3}`) to the
canonical `PaperLib` `SimpleGraph.pawGraph` (triangle `{0, 1, 2}`, pendant bridge `{2, 3}`). -/
theorem pawGraph_iso_coTree : Nonempty (pawGraph ≃g SimpleGraph.pawGraph) := by
  refine ⟨⟨Equiv.swap (0 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2, ?_⟩⟩
  intro a b
  fin_cases a <;> fin_cases b <;> decide

/-- Quadratic local cost weights `![1/8, 2/5, 19/40, 3/50]` (`0.125, 0.4, 0.475, 0.06`). -/
def pawWeight : Fin 4 → ℝ := ![1 / 8, 2 / 5, 19 / 40, 3 / 50]
theorem pawWeight_def : pawWeight = ![1 / 8, 2 / 5, 19 / 40, 3 / 50] := by rfl
@[simp, grind =] theorem pawWeight_apply (i : Fin 4) :
    pawWeight i = (![1 / 8, 2 / 5, 19 / 40, 3 / 50] : Fin 4 → ℝ) i := by rfl
/-- Target centers `![1, 3, -1/2, 4]` in `EuclideanSpace ℝ (Fin 1)`. -/
def pawCenter (i : Fin 4) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ (![1, 3, -1 / 2, 4] : Fin 4 → ℝ) i
theorem pawCenter_def (i : Fin 4) :
    pawCenter i = WithLp.toLp 2 fun _ ↦ (![1, 3, -1 / 2, 4] : Fin 4 → ℝ) i := by rfl
@[simp, grind =] theorem pawCenter_apply (i : Fin 4) (a : Fin 1) :
    pawCenter i a = (![1, 3, -1 / 2, 4] : Fin 4 → ℝ) i := by rfl
/-- Local quadratic cost functions `f₀..f₃` from the simulation example. -/
def pawCost (i : Fin 4) (x : EuclideanSpace ℝ (Fin 1)) : ℝ := pawWeight i * ‖x - pawCenter i‖ ^ 2
theorem pawCost_def (i : Fin 4) (x : EuclideanSpace ℝ (Fin 1)) :
    pawCost i x = pawWeight i * ‖x - pawCenter i‖ ^ 2 := by rfl
@[simp, grind =] theorem pawCost_apply (i : Fin 4) (x : EuclideanSpace ℝ (Fin 1)) :
    pawCost i x = pawWeight i * ‖x - pawCenter i‖ ^ 2 := by rfl
/-- Gradient field of `pawCost`. -/
def pawGrad (i : Fin 4) (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  (2 * pawWeight i) • (x - pawCenter i)
theorem pawGrad_def (i : Fin 4) (x : EuclideanSpace ℝ (Fin 1)) :
    pawGrad i x = (2 * pawWeight i) • (x - pawCenter i) := by rfl
@[simp, grind =] theorem pawGrad_apply (i : Fin 4) (x : EuclideanSpace ℝ (Fin 1)) :
    pawGrad i x = (2 * pawWeight i) • (x - pawCenter i) := by rfl

private lemma strongConvexOn_translate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℝ} {f : E → ℝ} (hf : StrongConvexOn Set.univ m f) (c : E) :
    StrongConvexOn Set.univ m (fun x ↦ f (x - c)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; dsimp only
  rw [show a • x + b • y - c = a • (x - c) + b • (y - c) by
    calc a • x + b • y - c = a • x + b • y - (a + b) • c := by rw [hab, one_smul]
      _ = a • (x - c) + b • (y - c) := by simp only [add_smul, smul_sub]; abel,
    show x - y = (x - c) - (y - c) by abel]
  exact hf.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
private lemma strongConvexOn_mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m₁ m₂ : ℝ} {f : E → ℝ} (hm : m₁ ≤ m₂) (hf : StrongConvexOn Set.univ m₂ f) :
    StrongConvexOn Set.univ m₁ f :=
  ⟨convex_univ, fun _ hx _ hy _ _ ha hb hab ↦ (hf.2 hx hy ha hb hab).trans <| sub_le_sub_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
      (mul_nonneg ha hb)) _⟩
private lemma hasFDerivAt_const_mul_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w : ℝ) (c x : E) :
    HasFDerivAt (fun y ↦ w * ‖y - c‖ ^ 2) (innerSL ℝ ((2 * w) • (x - c))) x := by
  have h1 : HasFDerivAt (fun y : E ↦ y - c) (ContinuousLinearMap.id ℝ E - 0) x :=
    (hasFDerivAt_id x).sub (hasFDerivAt_const c x)
  have h2 : HasFDerivAt (fun y : E ↦ w * ‖y - c‖ ^ 2)
      (w • (2 • innerSL ℝ (x - c) ∘SL (ContinuousLinearMap.id ℝ E - 0))) x :=
    h1.norm_sq.const_mul w
  exact h2.congr_fderiv (by ext v; simp [nsmul_eq_mul, smul_eq_mul]; ring)

/-- Every local cost `pawCost i` is `(3 / 25)`-strongly convex (`0.12`) and `(19 / 20)`-smooth. -/
theorem pawCost_strongConvexOn_and_hasLipschitzGrad (i : Fin 4) :
    StrongConvexOn Set.univ (3 / 25 : ℝ) (pawCost i) ∧
      TauCeti.HasLipschitzGrad (19 / 20 : ℝ) (pawCost i) (pawGrad i) := by
  have hbounds : (3 / 25 : ℝ) ≤ 2 * pawWeight i ∧ 2 * pawWeight i ≤ 19 / 20 := by
    rw [pawWeight_apply]; fin_cases i <;> norm_num
  refine ⟨?_, (TauCeti.hasLipschitzGrad_iff).mpr ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩⟩
  · rw [show pawCost i = fun x ↦ (2 * pawWeight i) / 2 * ‖x - pawCenter i‖ ^ 2 by
      ext x; simp [pawCost_apply]]
    exact strongConvexOn_mono hbounds.1
      (strongConvexOn_translate (TauCeti.strongConvexOn_half_mul_norm_sq (2 * pawWeight i)) _)
  · rw [show pawCost i = fun y ↦ pawWeight i * ‖y - pawCenter i‖ ^ 2 from
      funext fun y ↦ pawCost_apply i y, pawGrad_apply]
    exact hasFDerivAt_const_mul_norm_sub_sq (pawWeight i) (pawCenter i) x
  · rw [show pawGrad i x - pawGrad i y = (2 * pawWeight i) • (x - y) by
      simp only [pawGrad_apply, ← smul_sub, sub_sub_sub_cancel_right],
      norm_smul, Real.norm_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_right hbounds.2 (norm_nonneg _)

private lemma posSemidef_of_ldlt3 {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm)
    (d₀ d₁ d₂ l₁₀ l₂₀ l₂₁ : ℝ) (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hid : ∀ v : Fin 3 → ℝ, v ⬝ᵥ (M *ᵥ v) =
      d₀ * (v 0 + l₁₀ * v 1 + l₂₀ * v 2) ^ 2 + d₁ * (v 1 + l₂₁ * v 2) ^ 2 + d₂ * (v 2) ^ 2) :
    M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr hM, fun v ↦ ?_⟩; rw [star_trivial, hid v]; positivity
private lemma posDef_of_ldlt4 {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M.IsSymm)
    (d₀ d₁ d₂ d₃ l₁₀ l₂₀ l₃₀ l₂₁ l₃₁ l₃₂ : ℝ) (hd₀ : 0 < d₀) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hd₃ : 0 < d₃) (hid : ∀ v : Fin 4 → ℝ, v ⬝ᵥ (M *ᵥ v) =
      d₀ * (v 0 + l₁₀ * v 1 + l₂₀ * v 2 + l₃₀ * v 3) ^ 2 +
        d₁ * (v 1 + l₂₁ * v 2 + l₃₁ * v 3) ^ 2 + d₂ * (v 2 + l₃₂ * v 3) ^ 2 + d₃ * (v 3) ^ 2) :
    M.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr hM, fun v hv ↦ ?_⟩; rw [star_trivial, hid v]
  by_contra! hle
  have hnn0 : 0 ≤ d₀ * (v 0 + l₁₀ * v 1 + l₂₀ * v 2 + l₃₀ * v 3) ^ 2 := by positivity
  have hnn1 : 0 ≤ d₁ * (v 1 + l₂₁ * v 2 + l₃₁ * v 3) ^ 2 := by positivity
  have hnn2 : 0 ≤ d₂ * (v 2 + l₃₂ * v 3) ^ 2 := by positivity
  have hnn3 : 0 ≤ d₃ * (v 3) ^ 2 := by positivity
  have hv3 : v 3 = 0 := sq_eq_zero_iff.mp (by nlinarith)
  have h20 : v 2 + l₃₂ * v 3 = 0 := sq_eq_zero_iff.mp (by nlinarith)
  have h10 : v 1 + l₂₁ * v 2 + l₃₁ * v 3 = 0 := sq_eq_zero_iff.mp (by nlinarith)
  have h00 : v 0 + l₁₀ * v 1 + l₂₀ * v 2 + l₃₀ * v 3 = 0 := sq_eq_zero_iff.mp (by nlinarith)
  have hv2 : v 2 = 0 := by linarith [show l₃₂ * v 3 = 0 by rw [hv3, mul_zero]]
  have hv1 : v 1 = 0 := by
    linarith [show l₂₁ * v 2 = 0 by rw [hv2, mul_zero], show l₃₁ * v 3 = 0 by rw [hv3, mul_zero]]
  have hv0 : v 0 = 0 := by
    linarith [show l₁₀ * v 1 = 0 by rw [hv1, mul_zero], show l₂₀ * v 2 = 0 by rw [hv2, mul_zero],
      show l₃₀ * v 3 = 0 by rw [hv3, mul_zero]]
  exact hv (funext fun i ↦ by fin_cases i <;> assumption)

/-- Homogeneous DGD network over `pawGraph` with `ρ = 7 / 20` (`0.35`), `η = 1 / 40` (`0.025`). -/
def pawHomogNetwork :
    CoupledNetwork (Fin 4) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) :=
  dgdHomogNetwork (pawGraph.lapMatrix ℝ) 1 (7 / 20) (1 / 40)
    (fun i z ↦ WithLp.ofLp (pawGrad i (WithLp.toLp 2 z)))
theorem pawHomogNetwork_def : pawHomogNetwork = dgdHomogNetwork (pawGraph.lapMatrix ℝ) 1 (7 / 20)
    (1 / 40) (fun i z ↦ WithLp.ofLp (pawGrad i (WithLp.toLp 2 z))) := by rfl
@[simp, grind =] theorem pawHomogNetwork_agents (i : Fin 4) : pawHomogNetwork.agents i =
    dgdAgent 1 (7 / 20) (1 / 40) (fun z ↦ WithLp.ofLp (pawGrad i (WithLp.toLp 2 z))) := by rfl
@[simp, grind =] theorem pawHomogNetwork_M :
    pawHomogNetwork.M = dgdCouplingMatrix (pawGraph.lapMatrix ℝ) 1 := by rfl
/-- The homogeneous parameter `ρ = 7 / 20` (`0.35`) violates the classical degree bound
`ρ < 1 / d_max` on `pawGraph`. -/
theorem pawHomog_not_isClassicalDgdStepPair (K η : ℝ) :
    ¬ IsClassicalDgdStepPair pawGraph K (7 / 20) η := by
  rw [isClassicalDgdStepPair_iff, pawGraph_maxDegree]; intro ⟨_, _, _, _, hρ, _⟩; norm_num at hρ
/-- End-to-end convergence of homogeneous DGD on `pawGraph` at `(ρ = 7/20, η = 1/40)` despite
violating the classical Yuan–Ling–Yin step-size bound. -/
theorem pawHomogNetwork_converges :
    (∀ K η, ¬ IsClassicalDgdStepPair pawGraph K (7 / 20) η) ∧
      IsNonexpansive pawHomogNetwork.encodedStepMap ∧
      (∀ x₁₀ x₂₀, Tendsto (fun k : ℕ ↦ pawHomogNetwork.traj x₁₀ k -
        pawHomogNetwork.traj x₂₀ k) atTop (𝓝 0)) ∧
      ∃! xStar, pawHomogNetwork.IsFixedPoint xStar ∧
        ∀ x₀, Tendsto (fun k ↦ pawHomogNetwork.traj x₀ k) atTop (𝓝 xStar) := by
  let P : Fin 4 → ℝ := ![1917 / 100, 1917 / 100, 1917 / 100, 1911 / 100]
  let α : Fin 4 → ℝ := ![513 / 1000, 507 / 1000, 504 / 1000, 507 / 1000]
  let Q : Fin 4 → ℝ := ![-24 / 1000, -24 / 1000, -24 / 1000, -24 / 1000]
  let S : Fin 4 → ℝ := ![-671 / 100, -670 / 100, -669 / 100, -668 / 100]
  let R : Fin 4 → ℝ := ![496 / 100, 288 / 100, 326 / 100, 308 / 100]
  let d₀ : Fin 4 → ℝ := ![273 / 10000, 267 / 10000, 33 / 1250, 267 / 10000]
  let d₁ : Fin 4 → ℝ :=
    ![28519391 / 10920000, 5642189 / 10680000, 789599 / 880000, 7863887 / 10680000]
  let d₂ : Fin 4 → ℝ := ![996879849597 / 1140775640000, 192845351037 / 225687560000,
    6967668321 / 7895990000, 270490642071 / 314555480000]
  have hlmi : ∀ i : Fin 4, (dgdScalarLocalMatrix (7 / 20) (1 / 40) (1 / 20) 1
      (P i) (α i) (Q i) (S i) (R i)).PosSemidef := fun i ↦
    posSemidef_of_ldlt3 (dgdScalarLocalMatrix_isSymm ..) (d₀ i) (d₁ i) (d₂ i)
      (![-5 / 273, 95 / 267, 65 / 88, 85 / 267] i)
      (![-198 / 91, -177 / 89, -333 / 176, -182 / 89] i)
      (![-3687147 / 57038782, -3179313 / 11284378, -230283 / 1579198, -3200379 / 15727774] i)
      (by fin_cases i <;> norm_num [d₀]) (by fin_cases i <;> norm_num [d₁])
      (by fin_cases i <;> norm_num [d₂]) fun v ↦ by
        fin_cases i <;> dsimp only [P, α, Q, S, R, d₀, d₁, d₂] <;>
          simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three,
            dgdScalarLocalMatrix_apply] <;> ring
  have hglob : (-dgdScalarGlobalMatrix (pawGraph.lapMatrix ℝ) Q S R).PosDef :=
    posDef_of_ldlt4 (dgdScalarGlobalMatrix_isSymm (pawGraph.isSymm_lapMatrix ℝ) Q S R).neg
      (1401 / 250) (4199579 / 1401000) (6103647109 / 1049894750)
      (577322527681 / 6103647109000) (95 / 2802) (-240 / 467) (-240 / 467)
      (-1698510 / 4199579) (-2441040 / 4199579) (-12083820915 / 12207294218)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun v ↦ by
        rw [pawGraph_lapMatrix]; dsimp only [Q, S, R]
        simp only [dotProduct, Matrix.mulVec, Matrix.neg_apply, dgdScalarGlobalMatrix_apply,
          Fin.sum_univ_four, Fin.isValue]; norm_num; ring
  exact ⟨pawHomog_not_isClassicalDgdStepPair,
    dgdHomogNetwork_scalar_converges_of_lmi (pawGraph.isSymm_lapMatrix ℝ)
      (pawGraph.posSemidef_lapMatrix ℝ) (by norm_num) (by norm_num)
      (fun _ ↦ by norm_num : ∀ _ : Fin 4, (0 : ℝ) < 3 / 25)
      (fun _ ↦ by norm_num : ∀ _ : Fin 4, (0 : ℝ) < 19 / 20)
      (fun _ ↦ by norm_num : ∀ _ : Fin 4, (1 / 20 : ℝ) < 3 / 25)
      (fun _ ↦ by norm_num : ∀ _ : Fin 4, (19 / 20 : ℝ) < 1)
      (fun i ↦ by fin_cases i <;> norm_num [P]) (fun i ↦ by fin_cases i <;> norm_num [α])
      (fun i ↦ (pawCost_strongConvexOn_and_hasLipschitzGrad i).1)
      (fun i ↦ (pawCost_strongConvexOn_and_hasLipschitzGrad i).2) hlmi hglob⟩

/-- Heterogeneous step sizes on `pawGraph`: leaf `0` uses `ρ₀ = 21/20` (`1.05`), `η₀ = 3/40`
(`0.075`), while agents `1, 2, 3` keep `ρ = 7/20`, `η = 1/40`. -/
def pawHeterogRho : Fin 4 → ℝ := ![21 / 20, 7 / 20, 7 / 20, 7 / 20]
theorem pawHeterogRho_def : pawHeterogRho = ![21 / 20, 7 / 20, 7 / 20, 7 / 20] := by rfl
@[simp, grind =] theorem pawHeterogRho_apply (i : Fin 4) :
    pawHeterogRho i = (![21 / 20, 7 / 20, 7 / 20, 7 / 20] : Fin 4 → ℝ) i := by rfl
/-- Heterogeneous gradient step sizes `![3/40, 1/40, 1/40, 1/40]` on `pawGraph`. -/
def pawHeterogEta : Fin 4 → ℝ := ![3 / 40, 1 / 40, 1 / 40, 1 / 40]
theorem pawHeterogEta_def : pawHeterogEta = ![3 / 40, 1 / 40, 1 / 40, 1 / 40] := by rfl
@[simp, grind =] theorem pawHeterogEta_apply (i : Fin 4) :
    pawHeterogEta i = (![3 / 40, 1 / 40, 1 / 40, 1 / 40] : Fin 4 → ℝ) i := by rfl
/-- Heterogeneous DGD network over `pawGraph` with `(pawHeterogRho, pawHeterogEta)`. -/
def pawHeterogNetwork :
    CoupledNetwork (Fin 4) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) :=
  dgdNetwork (pawGraph.lapMatrix ℝ) 1 pawHeterogRho pawHeterogEta
    (fun i z ↦ WithLp.ofLp (pawGrad i (WithLp.toLp 2 z)))
theorem pawHeterogNetwork_def : pawHeterogNetwork = dgdNetwork (pawGraph.lapMatrix ℝ) 1
    pawHeterogRho pawHeterogEta (fun i z ↦ WithLp.ofLp (pawGrad i (WithLp.toLp 2 z))) := by rfl
@[simp, grind =] theorem pawHeterogNetwork_agents (i : Fin 4) : pawHeterogNetwork.agents i =
    dgdAgent 1 (pawHeterogRho i) (pawHeterogEta i)
      (fun z ↦ WithLp.ofLp (pawGrad i (WithLp.toLp 2 z))) := by rfl
@[simp, grind =] theorem pawHeterogNetwork_M :
    pawHeterogNetwork.M = dgdCouplingMatrix (pawGraph.lapMatrix ℝ) 1 := by rfl
/-- End-to-end convergence of heterogeneous DGD on `pawGraph` where leaf agent `0` triples its
step sizes to `ρ₀ = 21/20` (`1.05`) and `η₀ = 3/40` (`0.075`). -/
theorem pawHeterogNetwork_converges :
    (∀ K i, ¬ IsClassicalDgdStepPair pawGraph K (pawHeterogRho i) (pawHeterogEta i)) ∧
      IsNonexpansive pawHeterogNetwork.encodedStepMap ∧
      (∀ x₁₀ x₂₀, Tendsto (fun k : ℕ ↦ pawHeterogNetwork.traj x₁₀ k -
        pawHeterogNetwork.traj x₂₀ k) atTop (𝓝 0)) ∧
      ∃! xStar, pawHeterogNetwork.IsFixedPoint xStar ∧
        ∀ x₀, Tendsto (fun k ↦ pawHeterogNetwork.traj x₀ k) atTop (𝓝 xStar) := by
  have hnot : ∀ K i, ¬ IsClassicalDgdStepPair pawGraph K (pawHeterogRho i) (pawHeterogEta i) :=
    fun K i ↦ by
      rw [isClassicalDgdStepPair_iff, pawGraph_maxDegree]
      intro ⟨_, _, _, _, hρ, _⟩; fin_cases i <;> norm_num [pawHeterogRho_apply] at hρ
  let P : Fin 4 → ℝ := ![438 / 100, 1285 / 100, 1263 / 100, 1272 / 100]
  let α : Fin 4 → ℝ := ![362 / 1000, 336 / 1000, 309 / 1000, 328 / 1000]
  let Q : Fin 4 → ℝ := ![-16 / 1000, -17 / 1000, -15 / 1000, -16 / 1000]
  let S : Fin 4 → ℝ := ![-456 / 100, -449 / 100, -442 / 100, -445 / 100]
  let R : Fin 4 → ℝ := ![520 / 100, 166 / 100, 163 / 100, 198 / 100]
  let d₀ : Fin 4 → ℝ := ![101 / 5000, 83 / 5000, 159 / 10000, 21 / 1250]
  let d₁ : Fin 4 → ℝ := ![597421 / 2020000, 54771 / 664000, 526667 / 6360000, 5533 / 13125]
  let d₂ : Fin 4 → ℝ := ![4350379859 / 11948420000, 66702629 / 136927500,
    9661001667 / 21066680000, 512413499 / 885280000]
  have hlmi : ∀ i : Fin 4, (dgdScalarLocalMatrix (pawHeterogRho i) (pawHeterogEta i)
      (1 / 20) 1 (P i) (α i) (Q i) (S i) (R i)).PosSemidef := fun i ↦
    posSemidef_of_ldlt3 (dgdScalarLocalMatrix_isSymm ..) (d₀ i) (d₁ i) (d₂ i)
      (![195 / 101, 75 / 166, 5 / 159, 5 / 42] i) (![-258 / 101, -631 / 332, -29 / 53, -11 / 7] i)
      (![-991017 / 1194842, -130387 / 109542, -1402239 / 1053334, -22713 / 88528] i)
      (by fin_cases i <;> norm_num [d₀]) (by fin_cases i <;> norm_num [d₁])
      (by fin_cases i <;> norm_num [d₂]) fun v ↦ by
        fin_cases i <;> dsimp only [P, α, Q, S, R, d₀, d₁, d₂] <;>
          simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, dgdScalarLocalMatrix_apply,
            pawHeterogRho_apply, pawHeterogEta_apply] <;> ring
  have hglob : (-dgdScalarGlobalMatrix (pawGraph.lapMatrix ℝ) Q S R).PosDef :=
    posDef_of_ldlt4 (dgdScalarGlobalMatrix_isSymm (pawGraph.isSymm_lapMatrix ℝ) Q S R).neg
      (569 / 250) (752779 / 284500) (762470973 / 150555800)
      (2568795931 / 42359498500) (565 / 1138) (-415 / 569) (-415 / 569)
      (-519450 / 752779) (-229260 / 752779) (-84926542 / 84718997)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun v ↦ by
        rw [pawGraph_lapMatrix]; dsimp only [Q, S, R]
        simp only [dotProduct, Matrix.mulVec, Matrix.neg_apply, dgdScalarGlobalMatrix_apply,
          Fin.sum_univ_four, Fin.isValue]; norm_num; ring
  exact ⟨hnot, dgdNetwork_scalar_converges_of_lmi (pawGraph.isSymm_lapMatrix ℝ)
    (pawGraph.posSemidef_lapMatrix ℝ)
    (fun i ↦ by fin_cases i <;> norm_num [pawHeterogRho_apply])
    (fun i ↦ by fin_cases i <;> norm_num [pawHeterogEta_apply])
    (fun _ ↦ by norm_num : ∀ _ : Fin 4, (0 : ℝ) < 3 / 25)
    (fun _ ↦ by norm_num : ∀ _ : Fin 4, (0 : ℝ) < 19 / 20)
    (fun _ ↦ by norm_num : ∀ _ : Fin 4, (1 / 20 : ℝ) < 3 / 25)
    (fun _ ↦ by norm_num : ∀ _ : Fin 4, (19 / 20 : ℝ) < 1)
    (fun i ↦ by fin_cases i <;> norm_num [P]) (fun i ↦ by fin_cases i <;> norm_num [α])
    (fun i ↦ (pawCost_strongConvexOn_and_hasLipschitzGrad i).1)
    (fun i ↦ (pawCost_strongConvexOn_and_hasLipschitzGrad i).2) hlmi hglob⟩
end PawGraphExample

end Papers.arxiv_2510_27645
end
end
