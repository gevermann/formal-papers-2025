module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cordiano, Matin Jafarian, Bart De
   Schutter, "Uncertainty Partitioning with Probabilistic Feasibility and Performance Guarantees
   for Chance-Constrained Optimization", arXiv:2505.20927, https://arxiv.org/abs/2505.20927.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronSensitivity
public import PaperLib.Optimization.Conic.SymmetricKronecker
public import PaperLib.Statistics.Clustering.GeneralizedVoronoi
public import Papers.arxiv_2505_20927.PwaControl
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import PaperLib.Topology.PL.Lipschitz
import TauCeti.Analysis.Convex.Polyhedron.Pi.Basic

/-!
# PWA Horizon-Cost Lipschitz Constants and Uncertainty Partitioning Constructions

Formalization of Sections V.B.2 and V.B.3 of Francesco Cordiano, Matin Jafarian, and Bart De
Schutter, *"Uncertainty Partitioning with Probabilistic Feasibility and Performance Guarantees
for Chance-Constrained Optimization"* (`arXiv:2505.20927v1`), under standard Lean axioms:

1. **Lipschitz constants for continuous PWA dynamics and $\ell_1$ stage cost (Section V.B.2)**:
   induced $\ell_1$ matrix norm `Matrix.l1OpNorm` and vector norm `Matrix.l1VecNorm`, polyhedral
   mode-sequence covers, sharp max-slope $\ell_1$-Lipschitz bounds via
   `TauCeti.lipschitzOnWith_univ_sup_of_isConvexPolyhedron_cover`, Euclidean-to-$\ell_1$
   Cauchy–Schwarz scaling, and `IsCostBiLipschitz` certification with exact constants
   $L_\eta = \|Q\|_1 \max_h \|\Gamma_h\|_1$ and
   $L_u = (\|Q\|_1 \max_h \|G_h\|_1 + \|R\|_1)\sqrt{N_{\mathrm{pred}} n_u}$.
2. **Uncertainty partitioning constructions (Section V.B.3)**:
   tie-broken and closed generalized Voronoi partitions (`ProbabilityTheory.genVoronoiAssign`),
   iterative longest-edge coordinate-box bisection on `Set.boxSet`, and adaptive single-step
   horizon splitting, all certified to satisfy `IsUncertaintyPartition`.

## Main declarations

- `Papers.arxiv_2505_20927.pwaStageCost`, `Papers.arxiv_2505_20927.pwaHorizonCost`,
  `Papers.arxiv_2505_20927.pwaModeHorizonCost`, `Papers.arxiv_2505_20927.pwaLipschitzEta`,
  `Papers.arxiv_2505_20927.pwaLipschitzU`,
  `Papers.arxiv_2505_20927.l1_pwaSysRollout_sub_eta_le`,
  `Papers.arxiv_2505_20927.l1_pwaSysRollout_sub_u_le`,
  `Papers.arxiv_2505_20927.isCostBiLipschitz_pwaHorizonCost`,
  `Papers.arxiv_2505_20927.isCostBiLipschitz_pwaModeHorizonCost`.
- `Papers.arxiv_2505_20927.voronoiDomainCell`,
  `Papers.arxiv_2505_20927.isUncertaintyPartition_voronoiDomainCell`,
  `Papers.arxiv_2505_20927.closedVoronoiDomainCell`,
  `Papers.arxiv_2505_20927.isUncertaintyPartition_closedVoronoiDomainCell`,
  `Papers.arxiv_2505_20927.iterativeBoxGrid`,
  `Papers.arxiv_2505_20927.isUncertaintyPartition_iterativeBoxGrid`,
  `Papers.arxiv_2505_20927.adaptiveHorizonBoxGrid`,
  `Papers.arxiv_2505_20927.isUncertaintyPartition_adaptiveHorizonBoxGrid`.

## Source correspondence

- `root.tex`:
  - Section V.B.2 (`\eqref{eq:lip_pwa}`, lines 648–665): `pwaStageCost`, `pwaHorizonCost`,
    `pwaLipschitzEta`, `pwaLipschitzU`, `l1_pwaSysRollout_sub_eta_le`,
    `l1_pwaSysRollout_sub_u_le`, `isCostBiLipschitz_pwaHorizonCost`.
  - Section V.B.3 (`\label{par:clus}`, lines 668–681):
    `voronoiDomainCell`, `closedVoronoiDomainCell`, `iterativeBoxGrid`, `adaptiveHorizonBoxGrid`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Bornology Function MeasureTheory Metric Set
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2505_20927

/-! ### 1. Lipschitz constants for continuous PWA dynamics and $\ell_1$ horizon cost -/

section PwaLipschitz

@[simp]
theorem l1VecNorm_zero {ι : Type*} [Fintype ι] : Matrix.l1VecNorm (0 : ι → ℝ) = 0 := by
  simp [Matrix.l1VecNorm_def]

theorem l1VecNorm_piLp_eq {ι : Type*} [Fintype ι] (x : PiLp 1 (fun _ : ι ↦ ℝ)) :
    ‖x‖ = Matrix.l1VecNorm x.ofLp := by
  rw [PiLp.norm_eq_of_L1, Matrix.l1VecNorm_def]
  exact Finset.sum_congr rfl fun _ _ ↦ Real.norm_eq_abs _

theorem abs_l1VecNorm_sub_le {ι : Type*} [Fintype ι] (v₁ v₂ : ι → ℝ) :
    |Matrix.l1VecNorm v₁ - Matrix.l1VecNorm v₂| ≤ Matrix.l1VecNorm (v₁ - v₂) := by
  let x₁ : PiLp 1 (fun _ : ι ↦ ℝ) := WithLp.toLp 1 v₁
  let x₂ : PiLp 1 (fun _ : ι ↦ ℝ) := WithLp.toLp 1 v₂
  have h := abs_norm_sub_norm_le x₁ x₂
  rw [l1VecNorm_piLp_eq, l1VecNorm_piLp_eq, l1VecNorm_piLp_eq] at h
  exact h

theorem l1VecNorm_stackVec {N d : ℕ} (w : Fin N → Fin d → ℝ) :
    Matrix.l1VecNorm (stackVec w) = ∑ k : Fin N, Matrix.l1VecNorm (w k) := by
  simp only [Matrix.l1VecNorm_def]
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [stackVec_finProdFinEquiv, Fintype.sum_prod_type]

/-- **Cauchy–Schwarz $\ell_1$-to-$\ell_2$ norm inequality**: on `EuclideanSpace ℝ ι`,
`Matrix.l1VecNorm x.ofLp ≤ Real.sqrt (Fintype.card ι) * ‖x‖`. -/
theorem l1VecNorm_le_sqrt_card_mul_norm {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    Matrix.l1VecNorm x.ofLp ≤ Real.sqrt (Fintype.card ι) * ‖x‖ := by
  have hsq_nonneg : 0 ≤ ∑ i : ι, ∑ j : ι, (|x.ofLp i| - |x.ofLp j|) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexpand :
      (∑ i : ι, ∑ j : ι, (|x.ofLp i| - |x.ofLp j|) ^ 2) =
        2 * ((Fintype.card ι : ℝ) * ∑ i : ι, |x.ofLp i| ^ 2 - (∑ i : ι, |x.ofLp i|) ^ 2) := by
    have hinner : ∀ i : ι,
        (∑ j : ι, (|x.ofLp i| - |x.ofLp j|) ^ 2) =
          (Fintype.card ι : ℝ) * |x.ofLp i| ^ 2 -
            2 * |x.ofLp i| * (∑ j : ι, |x.ofLp j|) + ∑ j : ι, |x.ofLp j| ^ 2 := fun i ↦ by
      have hsub : ∀ j : ι, (|x.ofLp i| - |x.ofLp j|) ^ 2 =
          |x.ofLp i| ^ 2 - 2 * |x.ofLp i| * |x.ofLp j| + |x.ofLp j| ^ 2 := fun _ ↦ by ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h2 : (∑ i : ι, 2 * |x.ofLp i| * ∑ j : ι, |x.ofLp j|) =
        2 * (∑ i : ι, |x.ofLp i|) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith [h2]
  have hnorm_sq : ‖x‖ ^ 2 = ∑ i : ι, |x.ofLp i| ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs]
  have hle_sq : Matrix.l1VecNorm x.ofLp ^ 2 ≤ (Real.sqrt (Fintype.card ι) * ‖x‖) ^ 2 := by
    rw [Matrix.l1VecNorm_def, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hnorm_sq]; linarith
  have hrhs_nn : 0 ≤ Real.sqrt (Fintype.card ι) * ‖x‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  nlinarith [Matrix.l1VecNorm_nonneg x.ofLp,
    sq_nonneg (Matrix.l1VecNorm x.ofLp - Real.sqrt (Fintype.card ι) * ‖x‖), hle_sq]

theorem sum_abs_col_le_l1OpNorm {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℝ) (j : J) : (∑ i : I, |M i j|) ≤ Matrix.l1OpNorm M := by
  let _ : Nonempty J := ⟨j⟩
  rw [Matrix.l1OpNorm_eq_sup'_colSum]
  exact Finset.le_sup' (fun c : J ↦ ∑ i : I, |M i c|) (Finset.mem_univ j)

/-- Submultiplicativity `Matrix.l1VecNorm (M *ᵥ v) ≤ Matrix.l1OpNorm M * Matrix.l1VecNorm v`. -/
theorem l1VecNorm_mulVec_le {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℝ) (v : J → ℝ) :
    Matrix.l1VecNorm (M *ᵥ v) ≤ Matrix.l1OpNorm M * Matrix.l1VecNorm v := by
  simp only [Matrix.l1VecNorm_def, Matrix.mulVec, dotProduct]
  calc ∑ i : I, |∑ j : J, M i j * v j|
      ≤ ∑ i : I, ∑ j : J, |M i j * v j| :=
        Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : J, (∑ i : I, |M i j|) * |v j| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ j : J, Matrix.l1OpNorm M * |v j| := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (sum_abs_col_le_l1OpNorm M j) (abs_nonneg _)
    _ = Matrix.l1OpNorm M * ∑ j : J, |v j| := (Finset.mul_sum _ _ _).symm

private def matrixPiLp1CLM {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J ℝ) :
    PiLp 1 (fun _ : J ↦ ℝ) →L[ℝ] PiLp 1 (fun _ : I ↦ ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 1 (M *ᵥ x.ofLp)
      map_add' := fun x y ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c x ↦ by ext i; simp [Matrix.mulVec_smul] }

private lemma opNorm_matrixPiLp1CLM_le {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J ℝ) :
    ‖matrixPiLp1CLM M‖ ≤ Matrix.l1OpNorm M :=
  ContinuousLinearMap.opNorm_le_bound _ (Matrix.l1OpNorm_nonneg M) fun x ↦ by
    rw [l1VecNorm_piLp_eq, l1VecNorm_piLp_eq]
    exact l1VecNorm_mulVec_le M x.ofLp

private lemma isConvexPolyhedron_iInter {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [Finite ι] {P : ι → Set E}
    (hP : ∀ i : ι, TauCeti.IsConvexPolyhedron (P i)) :
    TauCeti.IsConvexPolyhedron (⋂ i : ι, P i) := by
  classical
  let _ := Fintype.ofFinite ι
  have hfin : ∀ s : Finset ι, TauCeti.IsConvexPolyhedron (⋂ i ∈ s, P i) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using TauCeti.isConvexPolyhedron_univ
    | @insert i₀ s hi₀ ih =>
      have heq : (⋂ i ∈ insert i₀ s, P i) = P i₀ ∩ ⋂ i ∈ s, P i := by simp
      exact heq ▸ (hP i₀).inter ih
  simpa using hfin Finset.univ

private lemma isConvexPolyhedron_modeRegion_eta {m n_s n_u n_η N_pred : ℕ}
    {Ω : Fin m → Set ((Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ))}
    (hΩ : ∀ l : Fin m, TauCeti.IsConvexPolyhedron (Ω l))
    (A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ) (B : Fin m → Matrix (Fin n_s) (Fin n_u) ℝ)
    (C : Fin m → Matrix (Fin n_s) (Fin n_η) ℝ) (v : Fin m → Fin n_s → ℝ)
    (s₀ : Fin n_s → ℝ) (u : Fin N_pred → Fin n_u → ℝ) (h : Fin N_pred → Fin m) :
    TauCeti.IsConvexPolyhedron
      {η : PiLp 1 (fun _ : Fin (N_pred * n_η) ↦ ℝ) |
        ∀ k : Fin N_pred,
          (pwaModeRollout A B C v h s₀ u (unstackVec η.ofLp) k.castSucc, u k,
            unstackVec η.ofLp k) ∈ Ω (h k)} := by
  have heq_set :
      {η : PiLp 1 (fun _ : Fin (N_pred * n_η) ↦ ℝ) |
        ∀ k : Fin N_pred,
          (pwaModeRollout A B C v h s₀ u (unstackVec η.ofLp) k.castSucc, u k,
            unstackVec η.ofLp k) ∈ Ω (h k)} =
      ⋂ k : Fin N_pred,
        {η : PiLp 1 (fun _ : Fin (N_pred * n_η) ↦ ℝ) |
          (pwaModeRollout A B C v h s₀ u (unstackVec η.ofLp) k.castSucc, u k,
            unstackVec η.ofLp k) ∈ Ω (h k)} := by ext η; simp
  rw [heq_set]
  refine isConvexPolyhedron_iInter fun k ↦ ?_
  let L_lin : PiLp 1 (fun _ : Fin (N_pred * n_η) ↦ ℝ) →L[ℝ]
      (Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun η ↦
          (fun i ↦ (pwaDisturbanceMat A C h *ᵥ η.ofLp) (finProdFinEquiv (k.castSucc, i)),
            0, unstackVec η.ofLp k)
        map_add' := fun x y ↦ by ext <;> simp [Matrix.mulVec_add, unstackVec_def]
        map_smul' := fun c x ↦ by ext <;> simp [Matrix.mulVec_smul, unstackVec_def] }
  let c₀ : (Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ) :=
    (fun i ↦ (pwaStateMat A h *ᵥ s₀ + pwaInputMat A B h *ᵥ stackVec u + pwaOffsetVec A v h)
        (finProdFinEquiv (k.castSucc, i)),
      u k, 0)
  let Φ : PiLp 1 (fun _ : Fin (N_pred * n_η) ↦ ℝ) →ᴬ[ℝ]
      (Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ) :=
    L_lin.toContinuousAffineMap + ContinuousAffineMap.const ℝ _ c₀
  have hpre :
      {η : PiLp 1 (fun _ : Fin (N_pred * n_η) ↦ ℝ) |
        (pwaModeRollout A B C v h s₀ u (unstackVec η.ofLp) k.castSucc, u k,
          unstackVec η.ofLp k) ∈ Ω (h k)} = Φ ⁻¹' Ω (h k) := by
    ext η
    suffices hpt : (pwaModeRollout A B C v h s₀ u (unstackVec η.ofLp) k.castSucc, u k,
        unstackVec η.ofLp k) = Φ η by simp [hpt]
    have hroll := stackVec_pwaModeRollout_eq A B C v h s₀ u (unstackVec η.ofLp)
    rw [stackVec_unstackVec] at hroll
    ext i
    · have hi := congrFun hroll (finProdFinEquiv (k.castSucc, i))
      rw [stackVec_finProdFinEquiv] at hi
      change pwaModeRollout A B C v h s₀ u (unstackVec η.ofLp) k.castSucc i =
        (pwaDisturbanceMat A C h *ᵥ η.ofLp) (finProdFinEquiv (k.castSucc, i)) +
          (pwaStateMat A h *ᵥ s₀ + pwaInputMat A B h *ᵥ stackVec u + pwaOffsetVec A v h)
            (finProdFinEquiv (k.castSucc, i))
      rw [hi]; simp only [Pi.add_apply]; ring
    · change u k i = (0 : Fin n_u → ℝ) i + u k i; simp
    · change unstackVec η.ofLp k i = unstackVec η.ofLp k i + (0 : Fin n_η → ℝ) i; simp
  rw [hpre]
  exact (hΩ (h k)).preimage Φ

private lemma isConvexPolyhedron_modeRegion_u {m n_s n_u n_η N_pred : ℕ}
    {Ω : Fin m → Set ((Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ))}
    (hΩ : ∀ l : Fin m, TauCeti.IsConvexPolyhedron (Ω l))
    (A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ) (B : Fin m → Matrix (Fin n_s) (Fin n_u) ℝ)
    (C : Fin m → Matrix (Fin n_s) (Fin n_η) ℝ) (v : Fin m → Fin n_s → ℝ)
    (s₀ : Fin n_s → ℝ) (η : Fin N_pred → Fin n_η → ℝ) (h : Fin N_pred → Fin m) :
    TauCeti.IsConvexPolyhedron
      {u : PiLp 1 (fun _ : Fin (N_pred * n_u) ↦ ℝ) |
        ∀ k : Fin N_pred,
          (pwaModeRollout A B C v h s₀ (unstackVec u.ofLp) η k.castSucc,
            unstackVec u.ofLp k, η k) ∈ Ω (h k)} := by
  have heq_set :
      {u : PiLp 1 (fun _ : Fin (N_pred * n_u) ↦ ℝ) |
        ∀ k : Fin N_pred,
          (pwaModeRollout A B C v h s₀ (unstackVec u.ofLp) η k.castSucc,
            unstackVec u.ofLp k, η k) ∈ Ω (h k)} =
      ⋂ k : Fin N_pred,
        {u : PiLp 1 (fun _ : Fin (N_pred * n_u) ↦ ℝ) |
          (pwaModeRollout A B C v h s₀ (unstackVec u.ofLp) η k.castSucc,
            unstackVec u.ofLp k, η k) ∈ Ω (h k)} := by ext u; simp
  rw [heq_set]
  refine isConvexPolyhedron_iInter fun k ↦ ?_
  let L_lin : PiLp 1 (fun _ : Fin (N_pred * n_u) ↦ ℝ) →L[ℝ]
      (Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u ↦
          (fun i ↦ (pwaInputMat A B h *ᵥ u.ofLp) (finProdFinEquiv (k.castSucc, i)),
            unstackVec u.ofLp k, 0)
        map_add' := fun x y ↦ by ext <;> simp [Matrix.mulVec_add, unstackVec_def]
        map_smul' := fun c x ↦ by ext <;> simp [Matrix.mulVec_smul, unstackVec_def] }
  let c₀ : (Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ) :=
    (fun i ↦ (pwaStateMat A h *ᵥ s₀ + pwaOffsetVec A v h + pwaDisturbanceMat A C h *ᵥ stackVec η)
        (finProdFinEquiv (k.castSucc, i)),
      0, η k)
  let Φ : PiLp 1 (fun _ : Fin (N_pred * n_u) ↦ ℝ) →ᴬ[ℝ]
      (Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ) :=
    L_lin.toContinuousAffineMap + ContinuousAffineMap.const ℝ _ c₀
  have hpre :
      {u : PiLp 1 (fun _ : Fin (N_pred * n_u) ↦ ℝ) |
        (pwaModeRollout A B C v h s₀ (unstackVec u.ofLp) η k.castSucc,
          unstackVec u.ofLp k, η k) ∈ Ω (h k)} = Φ ⁻¹' Ω (h k) := by
    ext u
    suffices hpt : (pwaModeRollout A B C v h s₀ (unstackVec u.ofLp) η k.castSucc,
        unstackVec u.ofLp k, η k) = Φ u by simp [hpt]
    have hroll := stackVec_pwaModeRollout_eq A B C v h s₀ (unstackVec u.ofLp) η
    rw [stackVec_unstackVec] at hroll
    ext i
    · have hi := congrFun hroll (finProdFinEquiv (k.castSucc, i))
      rw [stackVec_finProdFinEquiv] at hi
      change pwaModeRollout A B C v h s₀ (unstackVec u.ofLp) η k.castSucc i =
        (pwaInputMat A B h *ᵥ u.ofLp) (finProdFinEquiv (k.castSucc, i)) +
          (pwaStateMat A h *ᵥ s₀ + pwaOffsetVec A v h + pwaDisturbanceMat A C h *ᵥ stackVec η)
            (finProdFinEquiv (k.castSucc, i))
      rw [hi]; simp only [Pi.add_apply]; ring
    · change unstackVec u.ofLp k i = unstackVec u.ofLp k i + (0 : Fin n_u → ℝ) i; simp
    · change η k i = (0 : Fin n_η → ℝ) i + η k i; simp
  rw [hpre]
  exact (hΩ (h k)).preimage Φ

private lemma coe_sup_nnnorm_le_sup' {ι : Type*} [Fintype ι] [Nonempty ι]
    (g : ι → ℝ≥0) (M : ι → ℝ) (hM : ∀ i, (g i : ℝ) ≤ M i) :
    ((Finset.univ.sup g : ℝ≥0) : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty M := by
  rw [← Finset.sup'_eq_sup Finset.univ_nonempty]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
  rw [hi₀]
  exact (hM i₀).trans (Finset.le_sup' M (Finset.mem_univ i₀))

/-- **Sharp $\ell_1$-Lipschitz bound of continuous PWA trajectories in $\eta$**: under
`IsPwaDynamicsOn` on a polyhedral cover `Ω`, the nonlinear stacked state rollout is Lipschitz in
$\eta$ with constant $\max_h \|\boldsymbol{\Gamma}_h\|_1$. -/
theorem l1_pwaSysRollout_sub_eta_le {m n_s n_u n_η N_pred : ℕ} [NeZero m]
    {Ω : Fin m → Set ((Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ))}
    (hΩ : ∀ l : Fin m, TauCeti.IsConvexPolyhedron (Ω l))
    {A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ} {B : Fin m → Matrix (Fin n_s) (Fin n_u) ℝ}
    {C : Fin m → Matrix (Fin n_s) (Fin n_η) ℝ} {v : Fin m → Fin n_s → ℝ}
    {f : (Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ) → Fin n_s → ℝ}
    (hf : IsPwaDynamicsOn Ω A B C v f) (s₀ : Fin n_s → ℝ)
    (u : Fin N_pred → Fin n_u → ℝ) (η₁ η₂ : Fin (N_pred * n_η) → ℝ) :
    (∑ k : Fin N_pred,
      Matrix.l1VecNorm (pwaSysRollout f s₀ u (unstackVec η₁) k.succ -
        pwaSysRollout f s₀ u (unstackVec η₂) k.succ)) ≤
      (Finset.univ.sup' Finset.univ_nonempty fun h : Fin N_pred → Fin m ↦
        Matrix.l1OpNorm (pwaDisturbanceMat A C h)) * Matrix.l1VecNorm (η₁ - η₂) := by
  let E_η := PiLp 1 (fun _ : Fin (N_pred * n_η) ↦ ℝ)
  let F_s := PiLp 1 (fun _ : Fin ((N_pred + 1) * n_s) ↦ ℝ)
  let g_traj : E_η → F_s := fun x ↦
    WithLp.toLp 1 (stackVec (pwaSysRollout f s₀ u (unstackVec x.ofLp)))
  let R_cov : (Fin N_pred → Fin m) → Set E_η := fun h ↦
    {x | ∀ k : Fin N_pred,
      (pwaModeRollout A B C v h s₀ u (unstackVec x.ofLp) k.castSucc, u k,
        unstackVec x.ofLp k) ∈ Ω (h k)}
  let A_aff : (Fin N_pred → Fin m) → (E_η →ᴬ[ℝ] F_s) := fun h ↦
    (matrixPiLp1CLM (pwaDisturbanceMat A C h)).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ E_η
        (WithLp.toLp 1 (pwaStateMat A h *ᵥ s₀ + pwaInputMat A B h *ᵥ stackVec u +
          pwaOffsetVec A v h))
  have hcov : (Set.univ : Set E_η) ⊆ ⋃ h, R_cov h := fun x _ ↦ by
    obtain ⟨h, hmem, heq⟩ := exists_modeSeq_pwaSysRollout hf s₀ u (unstackVec x.ofLp)
    exact Set.mem_iUnion.mpr ⟨h, fun k ↦ heq ▸ hmem k⟩
  have heq_on : ∀ h, Set.EqOn g_traj (A_aff h) (Set.univ ∩ R_cov h) := fun h x ⟨_, hx⟩ ↦ by
    have hsys := pwaSysRollout_eq_pwaModeRollout_of_mem hf hx
    have hst := stackVec_pwaModeRollout_eq A B C v h s₀ u (unstackVec x.ofLp)
    rw [stackVec_unstackVec] at hst
    ext p
    change stackVec (pwaSysRollout f s₀ u (unstackVec x.ofLp)) p =
      (pwaDisturbanceMat A C h *ᵥ x.ofLp) p +
        (pwaStateMat A h *ᵥ s₀ + pwaInputMat A B h *ᵥ stackVec u + pwaOffsetVec A v h) p
    rw [hsys, hst]; simp only [Pi.add_apply]; ring
  have hlip := TauCeti.lipschitzOnWith_univ_sup_of_isConvexPolyhedron_cover convex_univ
    (fun h ↦ isConvexPolyhedron_modeRegion_eta hΩ A B C v s₀ u h) hcov heq_on
  have hdist := hlip.dist_le_mul (WithLp.toLp 1 η₁) (Set.mem_univ _)
    (WithLp.toLp 1 η₂) (Set.mem_univ _)
  rw [dist_eq_norm, dist_eq_norm, l1VecNorm_piLp_eq, l1VecNorm_piLp_eq] at hdist
  have hcont_le :
      ((Finset.univ.sup fun h : Fin N_pred → Fin m ↦ ‖(A_aff h).contLinear‖₊ : ℝ≥0) : ℝ) ≤
        Finset.univ.sup' Finset.univ_nonempty fun h : Fin N_pred → Fin m ↦
          Matrix.l1OpNorm (pwaDisturbanceMat A C h) :=
    coe_sup_nnnorm_le_sup' _ _ fun h ↦ by
      have hcl : (A_aff h).contLinear = matrixPiLp1CLM (pwaDisturbanceMat A C h) := by simp [A_aff]
      rw [hcl]; exact opNorm_matrixPiLp1CLM_le _
  have hdiff : (g_traj (WithLp.toLp 1 η₁) - g_traj (WithLp.toLp 1 η₂)).ofLp =
      stackVec (fun k ↦ pwaSysRollout f s₀ u (unstackVec η₁) k -
        pwaSysRollout f s₀ u (unstackVec η₂) k) := by
    ext p; rfl
  rw [hdiff, l1VecNorm_stackVec, Fin.sum_univ_succ, pwaSysRollout_zero, pwaSysRollout_zero,
    sub_self, l1VecNorm_zero, zero_add] at hdist
  exact hdist.trans (mul_le_mul_of_nonneg_right hcont_le (Matrix.l1VecNorm_nonneg (η₁ - η₂)))

/-- **Sharp $\ell_1$-Lipschitz bound of continuous PWA trajectories in $u$**: under
`IsPwaDynamicsOn` on a polyhedral cover `Ω`, the nonlinear stacked state rollout is Lipschitz in
$u$ with constant $\max_h \|\boldsymbol{G}_h\|_1$. -/
theorem l1_pwaSysRollout_sub_u_le {m n_s n_u n_η N_pred : ℕ} [NeZero m]
    {Ω : Fin m → Set ((Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ))}
    (hΩ : ∀ l : Fin m, TauCeti.IsConvexPolyhedron (Ω l))
    {A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ} {B : Fin m → Matrix (Fin n_s) (Fin n_u) ℝ}
    {C : Fin m → Matrix (Fin n_s) (Fin n_η) ℝ} {v : Fin m → Fin n_s → ℝ}
    {f : (Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ) → Fin n_s → ℝ}
    (hf : IsPwaDynamicsOn Ω A B C v f) (s₀ : Fin n_s → ℝ)
    (η : Fin N_pred → Fin n_η → ℝ) (u₁ u₂ : Fin (N_pred * n_u) → ℝ) :
    (∑ k : Fin N_pred,
      Matrix.l1VecNorm (pwaSysRollout f s₀ (unstackVec u₁) η k.succ -
        pwaSysRollout f s₀ (unstackVec u₂) η k.succ)) ≤
      (Finset.univ.sup' Finset.univ_nonempty fun h : Fin N_pred → Fin m ↦
        Matrix.l1OpNorm (pwaInputMat A B h)) * Matrix.l1VecNorm (u₁ - u₂) := by
  let E_u := PiLp 1 (fun _ : Fin (N_pred * n_u) ↦ ℝ)
  let F_s := PiLp 1 (fun _ : Fin ((N_pred + 1) * n_s) ↦ ℝ)
  let g_traj : E_u → F_s := fun x ↦
    WithLp.toLp 1 (stackVec (pwaSysRollout f s₀ (unstackVec x.ofLp) η))
  let R_cov : (Fin N_pred → Fin m) → Set E_u := fun h ↦
    {x | ∀ k : Fin N_pred,
      (pwaModeRollout A B C v h s₀ (unstackVec x.ofLp) η k.castSucc,
        unstackVec x.ofLp k, η k) ∈ Ω (h k)}
  let A_aff : (Fin N_pred → Fin m) → (E_u →ᴬ[ℝ] F_s) := fun h ↦
    (matrixPiLp1CLM (pwaInputMat A B h)).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ E_u
        (WithLp.toLp 1 (pwaStateMat A h *ᵥ s₀ + pwaOffsetVec A v h +
          pwaDisturbanceMat A C h *ᵥ stackVec η))
  have hcov : (Set.univ : Set E_u) ⊆ ⋃ h, R_cov h := fun x _ ↦ by
    obtain ⟨h, hmem, heq⟩ := exists_modeSeq_pwaSysRollout hf s₀ (unstackVec x.ofLp) η
    exact Set.mem_iUnion.mpr ⟨h, fun k ↦ heq ▸ hmem k⟩
  have heq_on : ∀ h, Set.EqOn g_traj (A_aff h) (Set.univ ∩ R_cov h) := fun h x ⟨_, hx⟩ ↦ by
    have hsys := pwaSysRollout_eq_pwaModeRollout_of_mem hf hx
    have hst := stackVec_pwaModeRollout_eq A B C v h s₀ (unstackVec x.ofLp) η
    rw [stackVec_unstackVec] at hst
    ext p
    change stackVec (pwaSysRollout f s₀ (unstackVec x.ofLp) η) p =
      (pwaInputMat A B h *ᵥ x.ofLp) p +
        (pwaStateMat A h *ᵥ s₀ + pwaOffsetVec A v h + pwaDisturbanceMat A C h *ᵥ stackVec η) p
    rw [hsys, hst]; simp only [Pi.add_apply]; ring
  have hlip := TauCeti.lipschitzOnWith_univ_sup_of_isConvexPolyhedron_cover convex_univ
    (fun h ↦ isConvexPolyhedron_modeRegion_u hΩ A B C v s₀ η h) hcov heq_on
  have hdist := hlip.dist_le_mul (WithLp.toLp 1 u₁) (Set.mem_univ _)
    (WithLp.toLp 1 u₂) (Set.mem_univ _)
  rw [dist_eq_norm, dist_eq_norm, l1VecNorm_piLp_eq, l1VecNorm_piLp_eq] at hdist
  have hcont_le :
      ((Finset.univ.sup fun h : Fin N_pred → Fin m ↦ ‖(A_aff h).contLinear‖₊ : ℝ≥0) : ℝ) ≤
        Finset.univ.sup' Finset.univ_nonempty fun h : Fin N_pred → Fin m ↦
          Matrix.l1OpNorm (pwaInputMat A B h) :=
    coe_sup_nnnorm_le_sup' _ _ fun h ↦ by
      have hcl : (A_aff h).contLinear = matrixPiLp1CLM (pwaInputMat A B h) := by simp [A_aff]
      rw [hcl]; exact opNorm_matrixPiLp1CLM_le _
  have hdiff : (g_traj (WithLp.toLp 1 u₁) - g_traj (WithLp.toLp 1 u₂)).ofLp =
      stackVec (fun k ↦ pwaSysRollout f s₀ (unstackVec u₁) η k -
        pwaSysRollout f s₀ (unstackVec u₂) η k) := by
    ext p; rfl
  rw [hdiff, l1VecNorm_stackVec, Fin.sum_univ_succ, pwaSysRollout_zero, pwaSysRollout_zero,
    sub_self, l1VecNorm_zero, zero_add] at hdist
  exact hdist.trans (mul_le_mul_of_nonneg_right hcont_le (Matrix.l1VecNorm_nonneg (u₁ - u₂)))

/-- Weighted $\ell_1$ stage cost $\ell(s, u) = \|Q s\|_1 + \|R u\|_1$. -/
def pwaStageCost {n_s n_u : ℕ} (Q : Matrix (Fin n_s) (Fin n_s) ℝ)
    (R : Matrix (Fin n_u) (Fin n_u) ℝ) (s : Fin n_s → ℝ) (u : Fin n_u → ℝ) : ℝ :=
  Matrix.l1VecNorm (Q *ᵥ s) + Matrix.l1VecNorm (R *ᵥ u)

theorem pwaStageCost_def {n_s n_u : ℕ} (Q : Matrix (Fin n_s) (Fin n_s) ℝ)
    (R : Matrix (Fin n_u) (Fin n_u) ℝ) (s : Fin n_s → ℝ) (u : Fin n_u → ℝ) :
    pwaStageCost Q R s u = Matrix.l1VecNorm (Q *ᵥ s) + Matrix.l1VecNorm (R *ᵥ u) := rfl

/-- Horizon $\ell_1$ cost $\mathscr{L}(s_0, \boldsymbol{u}, \boldsymbol{\eta}) =
\sum_{k=1}^{N_{\mathrm{pred}}} \ell(s_k, u_{k-1})$ along a nonlinear rollout `f`. -/
def pwaHorizonCost {n_s n_u n_η N_pred : ℕ}
    (Q : Matrix (Fin n_s) (Fin n_s) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (f : (Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ) → Fin n_s → ℝ)
    (s₀ : Fin n_s → ℝ) (u : EuclideanSpace ℝ (Fin (N_pred * n_u)))
    (η : PiLp 1 (fun _ : Fin (N_pred * n_η) ↦ ℝ)) : ℝ :=
  ∑ k : Fin N_pred,
    pwaStageCost Q R (pwaSysRollout f s₀ (unstackVec u.ofLp) (unstackVec η.ofLp) k.succ)
      (unstackVec u.ofLp k)

theorem pwaHorizonCost_def {n_s n_u n_η N_pred : ℕ}
    (Q : Matrix (Fin n_s) (Fin n_s) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (f : (Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ) → Fin n_s → ℝ)
    (s₀ : Fin n_s → ℝ) (u : EuclideanSpace ℝ (Fin (N_pred * n_u)))
    (η : PiLp 1 (fun _ : Fin (N_pred * n_η) ↦ ℝ)) :
    pwaHorizonCost Q R f s₀ u η =
      ∑ k : Fin N_pred,
        pwaStageCost Q R (pwaSysRollout f s₀ (unstackVec u.ofLp) (unstackVec η.ofLp) k.succ)
          (unstackVec u.ofLp k) := rfl

/-- Horizon $\ell_1$ cost along a prescribed mode sequence `h : Fin N_pred → Fin m`. -/
def pwaModeHorizonCost {m n_s n_u n_η N_pred : ℕ}
    (Q : Matrix (Fin n_s) (Fin n_s) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ) (B : Fin m → Matrix (Fin n_s) (Fin n_u) ℝ)
    (C : Fin m → Matrix (Fin n_s) (Fin n_η) ℝ) (v : Fin m → Fin n_s → ℝ)
    (h : Fin N_pred → Fin m) (s₀ : Fin n_s → ℝ)
    (u : EuclideanSpace ℝ (Fin (N_pred * n_u)))
    (η : PiLp 1 (fun _ : Fin (N_pred * n_η) ↦ ℝ)) : ℝ :=
  ∑ k : Fin N_pred,
    pwaStageCost Q R (pwaModeRollout A B C v h s₀ (unstackVec u.ofLp) (unstackVec η.ofLp) k.succ)
      (unstackVec u.ofLp k)

theorem pwaModeHorizonCost_def {m n_s n_u n_η N_pred : ℕ}
    (Q : Matrix (Fin n_s) (Fin n_s) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ) (B : Fin m → Matrix (Fin n_s) (Fin n_u) ℝ)
    (C : Fin m → Matrix (Fin n_s) (Fin n_η) ℝ) (v : Fin m → Fin n_s → ℝ)
    (h : Fin N_pred → Fin m) (s₀ : Fin n_s → ℝ)
    (u : EuclideanSpace ℝ (Fin (N_pred * n_u)))
    (η : PiLp 1 (fun _ : Fin (N_pred * n_η) ↦ ℝ)) :
    pwaModeHorizonCost Q R A B C v h s₀ u η =
      ∑ k : Fin N_pred,
        pwaStageCost Q R
          (pwaModeRollout A B C v h s₀ (unstackVec u.ofLp) (unstackVec η.ofLp) k.succ)
          (unstackVec u.ofLp k) := rfl

/-- Disturbance Lipschitz constant $L_\eta = \|Q\|_1 \max_h \|\boldsymbol{\Gamma}_h\|_1$. -/
def pwaLipschitzEta {m n_s n_η N_pred : ℕ} [NeZero m]
    (Q : Matrix (Fin n_s) (Fin n_s) ℝ) (A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ)
    (C : Fin m → Matrix (Fin n_s) (Fin n_η) ℝ) : ℝ :=
  Matrix.l1OpNorm Q * Finset.univ.sup' Finset.univ_nonempty
    (fun h : Fin N_pred → Fin m ↦ Matrix.l1OpNorm (pwaDisturbanceMat A C h))

theorem pwaLipschitzEta_def {m n_s n_η N_pred : ℕ} [NeZero m]
    (Q : Matrix (Fin n_s) (Fin n_s) ℝ) (A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ)
    (C : Fin m → Matrix (Fin n_s) (Fin n_η) ℝ) :
    pwaLipschitzEta (N_pred := N_pred) Q A C =
      Matrix.l1OpNorm Q * Finset.univ.sup' Finset.univ_nonempty
        (fun h : Fin N_pred → Fin m ↦ Matrix.l1OpNorm (pwaDisturbanceMat A C h)) := rfl

/-- Control input Lipschitz constant
$L_u = (\|Q\|_1 \max_h \|\boldsymbol{G}_h\|_1 + \|R\|_1)\sqrt{N_{\mathrm{pred}} n_u}$. -/
def pwaLipschitzU {m n_s n_u N_pred : ℕ} [NeZero m]
    (Q : Matrix (Fin n_s) (Fin n_s) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ) (B : Fin m → Matrix (Fin n_s) (Fin n_u) ℝ) : ℝ :=
  (Matrix.l1OpNorm Q * Finset.univ.sup' Finset.univ_nonempty
    (fun h : Fin N_pred → Fin m ↦ Matrix.l1OpNorm (pwaInputMat A B h)) + Matrix.l1OpNorm R) *
    Real.sqrt (N_pred * n_u : ℕ)

theorem pwaLipschitzU_def {m n_s n_u N_pred : ℕ} [NeZero m]
    (Q : Matrix (Fin n_s) (Fin n_s) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ) (B : Fin m → Matrix (Fin n_s) (Fin n_u) ℝ) :
    pwaLipschitzU (N_pred := N_pred) Q R A B =
      (Matrix.l1OpNorm Q * Finset.univ.sup' Finset.univ_nonempty
        (fun h : Fin N_pred → Fin m ↦ Matrix.l1OpNorm (pwaInputMat A B h)) + Matrix.l1OpNorm R) *
        Real.sqrt (N_pred * n_u : ℕ) := rfl

private lemma abs_sum_pwaStageCost_sub_le {n_s n_u N_pred : ℕ}
    (Q : Matrix (Fin n_s) (Fin n_s) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (s₁ s₂ : Fin N_pred → Fin n_s → ℝ) (u₁ u₂ : Fin N_pred → Fin n_u → ℝ) :
    |(∑ k : Fin N_pred, pwaStageCost Q R (s₁ k) (u₁ k)) -
      ∑ k : Fin N_pred, pwaStageCost Q R (s₂ k) (u₂ k)| ≤
      Matrix.l1OpNorm Q * (∑ k : Fin N_pred, Matrix.l1VecNorm (s₁ k - s₂ k)) +
        Matrix.l1OpNorm R * (∑ k : Fin N_pred, Matrix.l1VecNorm (u₁ k - u₂ k)) := by
  rw [← Finset.sum_sub_distrib]
  calc |∑ k : Fin N_pred, (pwaStageCost Q R (s₁ k) (u₁ k) - pwaStageCost Q R (s₂ k) (u₂ k))|
      ≤ ∑ k : Fin N_pred, (Matrix.l1OpNorm Q * Matrix.l1VecNorm (s₁ k - s₂ k) +
          Matrix.l1OpNorm R * Matrix.l1VecNorm (u₁ k - u₂ k)) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
          simp only [pwaStageCost_def]
          have htri : |Matrix.l1VecNorm (Q *ᵥ s₁ k) + Matrix.l1VecNorm (R *ᵥ u₁ k) -
              (Matrix.l1VecNorm (Q *ᵥ s₂ k) + Matrix.l1VecNorm (R *ᵥ u₂ k))| ≤
              |Matrix.l1VecNorm (Q *ᵥ s₁ k) - Matrix.l1VecNorm (Q *ᵥ s₂ k)| +
              |Matrix.l1VecNorm (R *ᵥ u₁ k) - Matrix.l1VecNorm (R *ᵥ u₂ k)| := by
            simpa [add_sub_add_comm] using abs_add_le
              (Matrix.l1VecNorm (Q *ᵥ s₁ k) - Matrix.l1VecNorm (Q *ᵥ s₂ k))
              (Matrix.l1VecNorm (R *ᵥ u₁ k) - Matrix.l1VecNorm (R *ᵥ u₂ k))
          refine htri.trans (add_le_add ?_ ?_)
          · exact (abs_l1VecNorm_sub_le _ _).trans
              (Matrix.mulVec_sub Q (s₁ k) (s₂ k) ▸ l1VecNorm_mulVec_le Q _)
          · exact (abs_l1VecNorm_sub_le _ _).trans
              (Matrix.mulVec_sub R (u₁ k) (u₂ k) ▸ l1VecNorm_mulVec_le R _))
    _ = Matrix.l1OpNorm Q * (∑ k : Fin N_pred, Matrix.l1VecNorm (s₁ k - s₂ k)) +
        Matrix.l1OpNorm R * (∑ k : Fin N_pred, Matrix.l1VecNorm (u₁ k - u₂ k)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Global $\ell_1$-Lipschitz bound of `pwaHorizonCost` in $\eta$ with constant `pwaLipschitzEta`.
-/
theorem abs_pwaHorizonCost_sub_eta_le {m n_s n_u n_η N_pred : ℕ} [NeZero m]
    {Ω : Fin m → Set ((Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ))}
    (hΩ : ∀ l : Fin m, TauCeti.IsConvexPolyhedron (Ω l))
    (Q : Matrix (Fin n_s) (Fin n_s) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    {A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ} {B : Fin m → Matrix (Fin n_s) (Fin n_u) ℝ}
    {C : Fin m → Matrix (Fin n_s) (Fin n_η) ℝ} {v : Fin m → Fin n_s → ℝ}
    {f : (Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ) → Fin n_s → ℝ}
    (hf : IsPwaDynamicsOn Ω A B C v f) (s₀ : Fin n_s → ℝ)
    (u : EuclideanSpace ℝ (Fin (N_pred * n_u)))
    (η₁ η₂ : PiLp 1 (fun _ : Fin (N_pred * n_η) ↦ ℝ)) :
    |pwaHorizonCost Q R f s₀ u η₁ - pwaHorizonCost Q R f s₀ u η₂| ≤
      pwaLipschitzEta (N_pred := N_pred) Q A C * dist η₁ η₂ := by
  have hbase := abs_sum_pwaStageCost_sub_le Q R
    (fun k ↦ pwaSysRollout f s₀ (unstackVec u.ofLp) (unstackVec η₁.ofLp) k.succ)
    (fun k ↦ pwaSysRollout f s₀ (unstackVec u.ofLp) (unstackVec η₂.ofLp) k.succ)
    (unstackVec u.ofLp) (unstackVec u.ofLp)
  simp only [sub_self, l1VecNorm_zero, Finset.sum_const_zero, mul_zero, add_zero] at hbase
  rw [pwaHorizonCost_def, pwaHorizonCost_def, dist_eq_norm, l1VecNorm_piLp_eq, pwaLipschitzEta_def,
    mul_assoc]
  exact hbase.trans (mul_le_mul_of_nonneg_left
    (l1_pwaSysRollout_sub_eta_le hΩ hf s₀ (unstackVec u.ofLp) η₁.ofLp η₂.ofLp)
    (Matrix.l1OpNorm_nonneg Q))

/-- Global Euclidean-Lipschitz bound of `pwaHorizonCost` in $u$ with constant `pwaLipschitzU`. -/
theorem abs_pwaHorizonCost_sub_u_le {m n_s n_u n_η N_pred : ℕ} [NeZero m]
    {Ω : Fin m → Set ((Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ))}
    (hΩ : ∀ l : Fin m, TauCeti.IsConvexPolyhedron (Ω l))
    (Q : Matrix (Fin n_s) (Fin n_s) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    {A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ} {B : Fin m → Matrix (Fin n_s) (Fin n_u) ℝ}
    {C : Fin m → Matrix (Fin n_s) (Fin n_η) ℝ} {v : Fin m → Fin n_s → ℝ}
    {f : (Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ) → Fin n_s → ℝ}
    (hf : IsPwaDynamicsOn Ω A B C v f) (s₀ : Fin n_s → ℝ)
    (η : PiLp 1 (fun _ : Fin (N_pred * n_η) ↦ ℝ))
    (u₁ u₂ : EuclideanSpace ℝ (Fin (N_pred * n_u))) :
    |pwaHorizonCost Q R f s₀ u₁ η - pwaHorizonCost Q R f s₀ u₂ η| ≤
      pwaLipschitzU (N_pred := N_pred) Q R A B * ‖u₁ - u₂‖ := by
  have hbase := abs_sum_pwaStageCost_sub_le Q R
    (fun k ↦ pwaSysRollout f s₀ (unstackVec u₁.ofLp) (unstackVec η.ofLp) k.succ)
    (fun k ↦ pwaSysRollout f s₀ (unstackVec u₂.ofLp) (unstackVec η.ofLp) k.succ)
    (unstackVec u₁.ofLp) (unstackVec u₂.ofLp)
  have hu_sum :
      (∑ k : Fin N_pred, Matrix.l1VecNorm (unstackVec u₁.ofLp k - unstackVec u₂.ofLp k)) =
        Matrix.l1VecNorm (u₁ - u₂).ofLp := by
    have h1 := l1VecNorm_stackVec (fun k ↦ unstackVec (u₁ - u₂).ofLp k)
    rw [stackVec_unstackVec] at h1; exact h1.symm
  have htraj := mul_le_mul_of_nonneg_left
    (l1_pwaSysRollout_sub_u_le hΩ hf s₀ (unstackVec η.ofLp) u₁.ofLp u₂.ofLp)
    (Matrix.l1OpNorm_nonneg Q)
  have hdiff_eq : Matrix.l1VecNorm (u₁.ofLp - u₂.ofLp) = Matrix.l1VecNorm (u₁ - u₂).ofLp := rfl
  rw [hdiff_eq] at htraj
  have hcs := l1VecNorm_le_sqrt_card_mul_norm (u₁ - u₂)
  rw [Fintype.card_fin] at hcs
  have hcoef_nn : 0 ≤ Matrix.l1OpNorm Q * Finset.univ.sup' Finset.univ_nonempty
      (fun h : Fin N_pred → Fin m ↦ Matrix.l1OpNorm (pwaInputMat A B h)) + Matrix.l1OpNorm R :=
    add_nonneg (mul_nonneg (Matrix.l1OpNorm_nonneg Q)
      ((Matrix.l1OpNorm_nonneg _).trans
        (Finset.le_sup' (fun h : Fin N_pred → Fin m ↦ Matrix.l1OpNorm (pwaInputMat A B h))
          (Finset.mem_univ (fun _ ↦ ⟨0, NeZero.pos m⟩))))) (Matrix.l1OpNorm_nonneg R)
  have hl1 : |pwaHorizonCost Q R f s₀ u₁ η - pwaHorizonCost Q R f s₀ u₂ η| ≤
      (Matrix.l1OpNorm Q * Finset.univ.sup' Finset.univ_nonempty
        (fun h : Fin N_pred → Fin m ↦ Matrix.l1OpNorm (pwaInputMat A B h)) + Matrix.l1OpNorm R) *
        Matrix.l1VecNorm (u₁ - u₂).ofLp := by
    rw [pwaHorizonCost_def, pwaHorizonCost_def]; rw [hu_sum] at hbase; linarith
  rw [pwaLipschitzU_def, mul_assoc]
  exact hl1.trans (mul_le_mul_of_nonneg_left hcs hcoef_nn)

/-- **`IsCostBiLipschitz` certification for continuous PWA $\ell_1$ horizon cost**: when
`0 < pwaLipschitzU` and `0 < pwaLipschitzEta`, `pwaHorizonCost` satisfies `IsCostBiLipschitz` on
any subsets `𝒳` and `D` with constants `pwaLipschitzU` and `pwaLipschitzEta`. -/
theorem isCostBiLipschitz_pwaHorizonCost {m n_s n_u n_η N_pred : ℕ} [NeZero m]
    {Ω : Fin m → Set ((Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ))}
    (hΩ : ∀ l : Fin m, TauCeti.IsConvexPolyhedron (Ω l))
    {Q : Matrix (Fin n_s) (Fin n_s) ℝ} {R : Matrix (Fin n_u) (Fin n_u) ℝ}
    {A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ} {B : Fin m → Matrix (Fin n_s) (Fin n_u) ℝ}
    {C : Fin m → Matrix (Fin n_s) (Fin n_η) ℝ} {v : Fin m → Fin n_s → ℝ}
    {f : (Fin n_s → ℝ) × (Fin n_u → ℝ) × (Fin n_η → ℝ) → Fin n_s → ℝ}
    (hf : IsPwaDynamicsOn Ω A B C v f) (s₀ : Fin n_s → ℝ)
    (𝒳 : Set (EuclideanSpace ℝ (Fin (N_pred * n_u))))
    (D : Set (PiLp 1 (fun _ : Fin (N_pred * n_η) ↦ ℝ)))
    (hLu : 0 < pwaLipschitzU (N_pred := N_pred) Q R A B)
    (hLη : 0 < pwaLipschitzEta (N_pred := N_pred) Q A C) :
    IsCostBiLipschitz 𝒳 D (pwaHorizonCost Q R f s₀)
      (pwaLipschitzU (N_pred := N_pred) Q R A B)
      (pwaLipschitzEta (N_pred := N_pred) Q A C) :=
  ⟨hLu, hLη,
    fun u _ η₁ _ η₂ _ ↦ abs_pwaHorizonCost_sub_eta_le hΩ Q R hf s₀ u η₁ η₂,
    fun η _ u₁ _ u₂ _ ↦ abs_pwaHorizonCost_sub_u_le hΩ Q R hf s₀ η u₁ u₂⟩

/-- **`IsCostBiLipschitz` for any fixed mode sequence `h`** (without requiring continuity across
mode boundaries, since `pwaModeRollout` is globally affine). -/
theorem isCostBiLipschitz_pwaModeHorizonCost {m n_s n_u n_η N_pred : ℕ} [NeZero m]
    {Q : Matrix (Fin n_s) (Fin n_s) ℝ} {R : Matrix (Fin n_u) (Fin n_u) ℝ}
    {A : Fin m → Matrix (Fin n_s) (Fin n_s) ℝ} {B : Fin m → Matrix (Fin n_s) (Fin n_u) ℝ}
    {C : Fin m → Matrix (Fin n_s) (Fin n_η) ℝ} (v : Fin m → Fin n_s → ℝ)
    (h : Fin N_pred → Fin m) (s₀ : Fin n_s → ℝ)
    (𝒳 : Set (EuclideanSpace ℝ (Fin (N_pred * n_u))))
    (D : Set (PiLp 1 (fun _ : Fin (N_pred * n_η) ↦ ℝ)))
    (hLu : 0 < pwaLipschitzU (N_pred := N_pred) Q R A B)
    (hLη : 0 < pwaLipschitzEta (N_pred := N_pred) Q A C) :
    IsCostBiLipschitz 𝒳 D (pwaModeHorizonCost Q R A B C v h s₀)
      (pwaLipschitzU (N_pred := N_pred) Q R A B)
      (pwaLipschitzEta (N_pred := N_pred) Q A C) := by
  refine ⟨hLu, hLη, fun u _ η₁ _ η₂ _ ↦ ?_, fun η _ u₁ _ u₂ _ ↦ ?_⟩
  · have hst₁ := stackVec_pwaModeRollout_eq A B C v h s₀ (unstackVec u.ofLp) (unstackVec η₁.ofLp)
    have hst₂ := stackVec_pwaModeRollout_eq A B C v h s₀ (unstackVec u.ofLp) (unstackVec η₂.ofLp)
    rw [stackVec_unstackVec, stackVec_unstackVec] at hst₁ hst₂
    have hdiff_s : stackVec (fun k ↦
        pwaModeRollout A B C v h s₀ (unstackVec u.ofLp) (unstackVec η₁.ofLp) k -
        pwaModeRollout A B C v h s₀ (unstackVec u.ofLp) (unstackVec η₂.ofLp) k) =
        pwaDisturbanceMat A C h *ᵥ (η₁ - η₂).ofLp := by
      ext p
      have h1 := congrFun hst₁ p
      have h2 := congrFun hst₂ p
      simp only [stackVec_def, Pi.add_apply, Pi.sub_apply] at h1 h2 ⊢
      have hm : (pwaDisturbanceMat A C h *ᵥ (η₁ - η₂).ofLp) p =
          (pwaDisturbanceMat A C h *ᵥ η₁.ofLp) p - (pwaDisturbanceMat A C h *ᵥ η₂.ofLp) p := by
        rw [show (η₁ - η₂).ofLp = η₁.ofLp - η₂.ofLp from rfl, Matrix.mulVec_sub, Pi.sub_apply]
      linarith
    have htraj_le :
        (∑ k : Fin N_pred, Matrix.l1VecNorm
          (pwaModeRollout A B C v h s₀ (unstackVec u.ofLp) (unstackVec η₁.ofLp) k.succ -
            pwaModeRollout A B C v h s₀ (unstackVec u.ofLp) (unstackVec η₂.ofLp) k.succ)) ≤
        (Finset.univ.sup' Finset.univ_nonempty fun h' : Fin N_pred → Fin m ↦
          Matrix.l1OpNorm (pwaDisturbanceMat A C h')) * dist η₁ η₂ := by
      have hl1 := l1VecNorm_stackVec (fun k ↦
        pwaModeRollout A B C v h s₀ (unstackVec u.ofLp) (unstackVec η₁.ofLp) k -
        pwaModeRollout A B C v h s₀ (unstackVec u.ofLp) (unstackVec η₂.ofLp) k)
      rw [hdiff_s, Fin.sum_univ_succ, pwaModeRollout_zero, pwaModeRollout_zero, sub_self,
        l1VecNorm_zero, zero_add] at hl1
      rw [← hl1, dist_eq_norm, l1VecNorm_piLp_eq]
      exact (l1VecNorm_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right
        (Finset.le_sup' (fun h' : Fin N_pred → Fin m ↦ Matrix.l1OpNorm (pwaDisturbanceMat A C h'))
          (Finset.mem_univ h)) (Matrix.l1VecNorm_nonneg _))
    have hbase := abs_sum_pwaStageCost_sub_le Q R
      (fun k ↦ pwaModeRollout A B C v h s₀ (unstackVec u.ofLp) (unstackVec η₁.ofLp) k.succ)
      (fun k ↦ pwaModeRollout A B C v h s₀ (unstackVec u.ofLp) (unstackVec η₂.ofLp) k.succ)
      (unstackVec u.ofLp) (unstackVec u.ofLp)
    simp only [sub_self, l1VecNorm_zero, Finset.sum_const_zero, mul_zero, add_zero] at hbase
    rw [pwaModeHorizonCost_def, pwaModeHorizonCost_def, pwaLipschitzEta_def, mul_assoc]
    exact hbase.trans (mul_le_mul_of_nonneg_left htraj_le (Matrix.l1OpNorm_nonneg Q))
  · have hst₁ := stackVec_pwaModeRollout_eq A B C v h s₀ (unstackVec u₁.ofLp) (unstackVec η.ofLp)
    have hst₂ := stackVec_pwaModeRollout_eq A B C v h s₀ (unstackVec u₂.ofLp) (unstackVec η.ofLp)
    rw [stackVec_unstackVec, stackVec_unstackVec] at hst₁ hst₂
    have hdiff_s : stackVec (fun k ↦
        pwaModeRollout A B C v h s₀ (unstackVec u₁.ofLp) (unstackVec η.ofLp) k -
        pwaModeRollout A B C v h s₀ (unstackVec u₂.ofLp) (unstackVec η.ofLp) k) =
        pwaInputMat A B h *ᵥ (u₁ - u₂).ofLp := by
      ext p
      have h1 := congrFun hst₁ p
      have h2 := congrFun hst₂ p
      simp only [stackVec_def, Pi.add_apply, Pi.sub_apply] at h1 h2 ⊢
      have hm : (pwaInputMat A B h *ᵥ (u₁ - u₂).ofLp) p =
          (pwaInputMat A B h *ᵥ u₁.ofLp) p - (pwaInputMat A B h *ᵥ u₂.ofLp) p := by
        rw [show (u₁ - u₂).ofLp = u₁.ofLp - u₂.ofLp from rfl, Matrix.mulVec_sub, Pi.sub_apply]
      linarith
    have htraj_le :
        (∑ k : Fin N_pred, Matrix.l1VecNorm
          (pwaModeRollout A B C v h s₀ (unstackVec u₁.ofLp) (unstackVec η.ofLp) k.succ -
            pwaModeRollout A B C v h s₀ (unstackVec u₂.ofLp) (unstackVec η.ofLp) k.succ)) ≤
        (Finset.univ.sup' Finset.univ_nonempty fun h' : Fin N_pred → Fin m ↦
          Matrix.l1OpNorm (pwaInputMat A B h')) * Matrix.l1VecNorm (u₁ - u₂).ofLp := by
      have hl1 := l1VecNorm_stackVec (fun k ↦
        pwaModeRollout A B C v h s₀ (unstackVec u₁.ofLp) (unstackVec η.ofLp) k -
        pwaModeRollout A B C v h s₀ (unstackVec u₂.ofLp) (unstackVec η.ofLp) k)
      rw [hdiff_s, Fin.sum_univ_succ, pwaModeRollout_zero, pwaModeRollout_zero, sub_self,
        l1VecNorm_zero, zero_add] at hl1
      rw [← hl1]
      exact (l1VecNorm_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right
        (Finset.le_sup' (fun h' : Fin N_pred → Fin m ↦ Matrix.l1OpNorm (pwaInputMat A B h'))
          (Finset.mem_univ h)) (Matrix.l1VecNorm_nonneg _))
    have hu_sum :
        (∑ k : Fin N_pred, Matrix.l1VecNorm (unstackVec u₁.ofLp k - unstackVec u₂.ofLp k)) =
          Matrix.l1VecNorm (u₁ - u₂).ofLp := by
      have h1 := l1VecNorm_stackVec (fun k ↦ unstackVec (u₁ - u₂).ofLp k)
      rw [stackVec_unstackVec] at h1; exact h1.symm
    have hbase := abs_sum_pwaStageCost_sub_le Q R
      (fun k ↦ pwaModeRollout A B C v h s₀ (unstackVec u₁.ofLp) (unstackVec η.ofLp) k.succ)
      (fun k ↦ pwaModeRollout A B C v h s₀ (unstackVec u₂.ofLp) (unstackVec η.ofLp) k.succ)
      (unstackVec u₁.ofLp) (unstackVec u₂.ofLp)
    rw [hu_sum] at hbase
    have hq := mul_le_mul_of_nonneg_left htraj_le (Matrix.l1OpNorm_nonneg Q)
    have hl1 : |pwaModeHorizonCost Q R A B C v h s₀ u₁ η -
        pwaModeHorizonCost Q R A B C v h s₀ u₂ η| ≤
        (Matrix.l1OpNorm Q * Finset.univ.sup' Finset.univ_nonempty
          (fun h' : Fin N_pred → Fin m ↦ Matrix.l1OpNorm (pwaInputMat A B h')) +
          Matrix.l1OpNorm R) * Matrix.l1VecNorm (u₁ - u₂).ofLp := by
      rw [pwaModeHorizonCost_def, pwaModeHorizonCost_def]; linarith
    have hcs := l1VecNorm_le_sqrt_card_mul_norm (u₁ - u₂)
    rw [Fintype.card_fin] at hcs
    have hcoef_nn : 0 ≤ Matrix.l1OpNorm Q * Finset.univ.sup' Finset.univ_nonempty
        (fun h' : Fin N_pred → Fin m ↦ Matrix.l1OpNorm (pwaInputMat A B h')) + Matrix.l1OpNorm R :=
      add_nonneg (mul_nonneg (Matrix.l1OpNorm_nonneg Q)
        ((Matrix.l1OpNorm_nonneg _).trans (Finset.le_sup' (fun h' : Fin N_pred → Fin m ↦
          Matrix.l1OpNorm (pwaInputMat A B h')) (Finset.mem_univ h)))) (Matrix.l1OpNorm_nonneg R)
    rw [pwaLipschitzU_def, mul_assoc]
    exact hl1.trans (mul_le_mul_of_nonneg_left hcs hcoef_nn)

end PwaLipschitz

/-! ### 2. Uncertainty partitioning constructions (Section V.B.3) -/

section UncertaintyPartitionConstructions

/-- Disjoint tie-broken generalized Voronoi cell intersected with an over-approximating domain `D`.
-/
def voronoiDomainCell {K : ℕ} [NeZero K] {Y G : Type*} (loss : Y → G → ℝ) (g : Fin K → G)
    (D : Set Y) (j : Fin K) : Set Y :=
  D ∩ (ProbabilityTheory.genVoronoiAssign loss g ⁻¹' {j})

theorem voronoiDomainCell_def {K : ℕ} [NeZero K] {Y G : Type*} (loss : Y → G → ℝ) (g : Fin K → G)
    (D : Set Y) (j : Fin K) :
    voronoiDomainCell loss g D j = D ∩ (ProbabilityTheory.genVoronoiAssign loss g ⁻¹' {j}) := rfl

@[simp, grind =]
theorem mem_voronoiDomainCell_iff {K : ℕ} [NeZero K] {Y G : Type*} (loss : Y → G → ℝ)
    (g : Fin K → G) (D : Set Y) (j : Fin K) (y : Y) :
    y ∈ voronoiDomainCell loss g D j ↔ y ∈ D ∧ ProbabilityTheory.genVoronoiAssign loss g y = j :=
  Iff.rfl

/-- Measurability of `voronoiDomainCell loss g D j` when `D` is measurable and each `loss · (g k)`
is measurable. -/
theorem measurableSet_voronoiDomainCell {K : ℕ} [NeZero K] {Y G : Type*} [MeasurableSpace Y]
    {loss : Y → G → ℝ} {g : Fin K → G} {D : Set Y} (hD : MeasurableSet D)
    (hloss : ∀ k : Fin K, Measurable fun y ↦ loss y (g k)) (j : Fin K) :
    MeasurableSet (voronoiDomainCell loss g D j) := by
  have hpre : ProbabilityTheory.genVoronoiAssign loss g ⁻¹' {j} =
      (⋂ k : Fin K, {y | loss y (g j) ≤ loss y (g k)}) ∩
        ⋂ k : {k : Fin K // k < j}, {y | loss y (g j) < loss y (g k.val)} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, ProbabilityTheory.genVoronoiAssign_eq_iff,
      ProbabilityTheory.isInGenVoronoiCell_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, Subtype.forall]
  rw [voronoiDomainCell_def, hpre]
  exact hD.inter ((MeasurableSet.iInter fun k ↦ measurableSet_le (hloss j) (hloss k)).inter
    (MeasurableSet.iInter fun k ↦ measurableSet_lt (hloss j) (hloss k.val)))

/-- **Tie-broken Voronoi clustering partition**: whenever each tie-broken Voronoi cell in `D` is
nonempty, `voronoiDomainCell` satisfies `IsUncertaintyPartition P Θ D`. -/
theorem isUncertaintyPartition_voronoiDomainCell {K : ℕ} [NeZero K] {Y G : Type*}
    [MeasurableSpace Y] (P : Measure Y) {Θ D : Set Y} (hsub : Θ ⊆ D) (hnull : P Θᶜ = 0)
    (hD : MeasurableSet D) {loss : Y → G → ℝ} {g : Fin K → G}
    (hloss : ∀ k : Fin K, Measurable fun y ↦ loss y (g k))
    (hne : ∀ j : Fin K, (voronoiDomainCell loss g D j).Nonempty) :
    IsUncertaintyPartition P Θ D (voronoiDomainCell loss g D) := by
  refine ⟨hsub, hnull, hne, measurableSet_voronoiDomainCell hD hloss, fun i j hij ↦ ?_, ?_⟩
  · have hdisj : voronoiDomainCell loss g D i ∩ voronoiDomainCell loss g D j = ∅ := by
      ext y; simp only [Set.mem_inter_iff, mem_voronoiDomainCell_iff, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨⟨_, hi⟩, ⟨_, hj⟩⟩; exact hij (hi.symm.trans hj)
    rw [hdisj, measure_empty]
  · ext y; simp only [Set.mem_iUnion, mem_voronoiDomainCell_iff]
    exact ⟨fun ⟨_, hy, _⟩ ↦ hy, fun hy ↦ ⟨ProbabilityTheory.genVoronoiAssign loss g y, hy, rfl⟩⟩

/-- Closed generalized Voronoi cell `D ∩ genVoronoiCellSet loss g j`. -/
def closedVoronoiDomainCell {K : ℕ} {Y G : Type*} (loss : Y → G → ℝ) (g : Fin K → G)
    (D : Set Y) (j : Fin K) : Set Y :=
  D ∩ ProbabilityTheory.genVoronoiCellSet loss g j

theorem closedVoronoiDomainCell_def {K : ℕ} {Y G : Type*} (loss : Y → G → ℝ) (g : Fin K → G)
    (D : Set Y) (j : Fin K) :
    closedVoronoiDomainCell loss g D j = D ∩ ProbabilityTheory.genVoronoiCellSet loss g j := rfl

/-- **Closed Voronoi clustering partition**: when the pairwise bisectors `{y | loss y (g i) =
loss y (g j)}` (`i ≠ j`) are `P`-null, the closed Voronoi cells form an `IsUncertaintyPartition`.
-/
theorem isUncertaintyPartition_closedVoronoiDomainCell {K : ℕ} [NeZero K] {Y G : Type*}
    [MeasurableSpace Y] (P : Measure Y) {Θ D : Set Y} (hsub : Θ ⊆ D) (hnull : P Θᶜ = 0)
    (hD : MeasurableSet D) {loss : Y → G → ℝ} {g : Fin K → G}
    (hloss : ∀ k : Fin K, Measurable fun y ↦ loss y (g k))
    (hne : ∀ j : Fin K, (closedVoronoiDomainCell loss g D j).Nonempty)
    (hties : ∀ i j : Fin K, i ≠ j → P {y | loss y (g i) = loss y (g j)} = 0) :
    IsUncertaintyPartition P Θ D (closedVoronoiDomainCell loss g D) := by
  refine ⟨hsub, hnull, hne, fun j ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · have hcell : ProbabilityTheory.genVoronoiCellSet loss g j =
        ⋂ k : Fin K, {y | loss y (g j) ≤ loss y (g k)} := by
      ext y
      simp only [ProbabilityTheory.mem_genVoronoiCellSet_iff,
        ProbabilityTheory.isInGenVoronoiCell_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [closedVoronoiDomainCell_def, hcell]
    exact hD.inter (MeasurableSet.iInter fun k ↦ measurableSet_le (hloss j) (hloss k))
  · refine measure_mono_null (fun y hy ↦ ?_) (hties i j hij)
    exact le_antisymm (hy.1.2 j) (hy.2.2 i)
  · simp_rw [closedVoronoiDomainCell_def, ← Set.inter_iUnion]
    rw [ProbabilityTheory.iUnion_genVoronoiCellSet, Set.inter_univ]

theorem isConvexPolyhedron_boxSet {d : ℕ} (lo hi : Fin d → ℝ) :
    TauCeti.IsConvexPolyhedron (Set.boxSet lo hi) := by
  have heq : Set.boxSet lo hi = Set.pi Set.univ (fun i ↦ Set.Icc (lo i) (hi i)) := by
    ext θ; simp [Set.mem_boxSet_iff, Pi.le_def, forall_and]
  rw [heq]; exact TauCeti.isConvexPolyhedron_pi_Icc lo hi

theorem measurableSet_boxSet {d : ℕ} (lo hi : Fin d → ℝ) : MeasurableSet (Set.boxSet lo hi) :=
  (isConvexPolyhedron_boxSet lo hi).isClosed.measurableSet

theorem boxSet_nonempty_of_le {d : ℕ} {lo hi : Fin d → ℝ} (hle : lo ≤ hi) :
    (Set.boxSet lo hi).Nonempty := ⟨lo, Set.mem_boxSet_iff.mpr fun i ↦ ⟨le_rfl, hle i⟩⟩

/-- Coordinate-axis bisection of a box `(lo, hi)` at the midpoint of axis `i₀`: left (`false`) and
right (`true`) sub-boxes. -/
def bisectBoxBounds {d : ℕ} (lo hi : Fin d → ℝ) (i₀ : Fin d) (side : Bool) :
    (Fin d → ℝ) × (Fin d → ℝ) :=
  let mid := (lo i₀ + hi i₀) / 2
  if side then (Function.update lo i₀ mid, hi) else (lo, Function.update hi i₀ mid)

private lemma bisectBoxBounds_le {d : ℕ} {lo hi : Fin d → ℝ} (hle : lo ≤ hi) (i₀ : Fin d)
    (side : Bool) : (bisectBoxBounds lo hi i₀ side).1 ≤ (bisectBoxBounds lo hi i₀ side).2 := by
  intro i
  cases side <;> simp only [bisectBoxBounds, Bool.false_eq_true, ↓reduceIte]
  · by_cases hi_eq : i = i₀
    · subst hi_eq; simp only [Function.update_self]; linarith [hle i]
    · simp only [Function.update_of_ne hi_eq]; exact hle i
  · by_cases hi_eq : i = i₀
    · subst hi_eq; simp only [Function.update_self]; linarith [hle i]
    · simp only [Function.update_of_ne hi_eq]; exact hle i

private lemma boxSet_bisect_union {d : ℕ} (lo hi : Fin d → ℝ) (i₀ : Fin d) :
    Set.boxSet (bisectBoxBounds lo hi i₀ false).1 (bisectBoxBounds lo hi i₀ false).2 ∪
      Set.boxSet (bisectBoxBounds lo hi i₀ true).1 (bisectBoxBounds lo hi i₀ true).2 =
      Set.boxSet lo hi := by
  ext θ
  simp only [Set.mem_union, Set.mem_boxSet_iff, bisectBoxBounds, Bool.false_eq_true, ↓reduceIte]
  constructor
  · rintro (hL | hR) i
    · have hi' := hL i
      by_cases h : i = i₀
      · subst h; simp only [Function.update_self] at hi'; exact ⟨hi'.1, by linarith⟩
      · simpa [Function.update_of_ne h] using hi'
    · have hi' := hR i
      by_cases h : i = i₀
      · subst h; simp only [Function.update_self] at hi'; exact ⟨by linarith, hi'.2⟩
      · simpa [Function.update_of_ne h] using hi'
  · intro h
    rcases le_total (θ i₀) ((lo i₀ + hi i₀) / 2) with hle | hge
    · left; intro i
      by_cases hi_eq : i = i₀
      · subst hi_eq; simp only [Function.update_self]; exact ⟨(h i).1, hle⟩
      · simp only [Function.update_of_ne hi_eq]; exact h i
    · right; intro i
      by_cases hi_eq : i = i₀
      · subst hi_eq; simp only [Function.update_self]; exact ⟨hge, (h i).2⟩
      · simp only [Function.update_of_ne hi_eq]; exact h i

private lemma boxSet_bisect_inter_subset {d : ℕ} (lo hi : Fin d → ℝ) (i₀ : Fin d) :
    Set.boxSet (bisectBoxBounds lo hi i₀ false).1 (bisectBoxBounds lo hi i₀ false).2 ∩
      Set.boxSet (bisectBoxBounds lo hi i₀ true).1 (bisectBoxBounds lo hi i₀ true).2 ⊆
      {θ : Fin d → ℝ | θ i₀ = (lo i₀ + hi i₀) / 2} := fun θ ⟨hL, hR⟩ ↦ by
  have h1 := (Set.mem_boxSet_iff.mp hL i₀).2
  have h2 := (Set.mem_boxSet_iff.mp hR i₀).1
  simp only [bisectBoxBounds, Bool.false_eq_true, ↓reduceIte, Function.update_self] at h1 h2
  exact le_antisymm h1 h2

/-- Longest-edge axis of a box `(lo, hi)` (for `[NeZero d]`), breaking ties by smallest index. -/
def longestBoxAxis {d : ℕ} [NeZero d] (lo hi : Fin d → ℝ) : Fin d := by
  classical
  let w : Fin d → ℝ := fun i ↦ hi i - lo i
  let m : ℝ := Finset.univ.sup' Finset.univ_nonempty w
  have hne : (Finset.univ.filter fun i : Fin d ↦ w i = m).Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty w
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm⟩⟩
  exact (Finset.univ.filter fun i : Fin d ↦ w i = m).min' hne

/-- Cell index in `Fin K` with the largest maximum edge length among a box family. -/
def largestBoxCell {K d : ℕ} [NeZero K] [NeZero d] (cells : Fin K → (Fin d → ℝ) × (Fin d → ℝ)) :
    Fin K := by
  classical
  let s : Fin K → ℝ := fun j ↦
    (cells j).2 (longestBoxAxis (cells j).1 (cells j).2) -
      (cells j).1 (longestBoxAxis (cells j).1 (cells j).2)
  let m : ℝ := Finset.univ.sup' Finset.univ_nonempty s
  have hne : (Finset.univ.filter fun j : Fin K ↦ s j = m).Nonempty := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty s
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm⟩⟩
  exact (Finset.univ.filter fun j : Fin K ↦ s j = m).min' hne

/-- Single refinement step replacing cell `j₀` of a `K`-box list by its two bisected halves along
axis `i₀`, producing `K + 1` boxes. -/
def refineBoxFamily {K d : ℕ} (cells : Fin K → (Fin d → ℝ) × (Fin d → ℝ))
    (j₀ : Fin K) (i₀ : Fin d) : Fin (K + 1) → (Fin d → ℝ) × (Fin d → ℝ) :=
  Fin.lastCases (bisectBoxBounds (cells j₀).1 (cells j₀).2 i₀ true)
    (fun j ↦ if j = j₀ then bisectBoxBounds (cells j₀).1 (cells j₀).2 i₀ false else cells j)

private lemma isUncertaintyPartition_refineBoxFamily {K d : ℕ}
    (P : Measure (Fin d → ℝ)) {Θ D : Set (Fin d → ℝ)}
    {cells : Fin K → (Fin d → ℝ) × (Fin d → ℝ)}
    (hle : ∀ j, (cells j).1 ≤ (cells j).2)
    (hpart : IsUncertaintyPartition P Θ D fun j ↦ Set.boxSet (cells j).1 (cells j).2)
    (hhyper : ∀ (i : Fin d) (c : ℝ), P {θ : Fin d → ℝ | θ i = c} = 0)
    (j₀ : Fin K) (i₀ : Fin d) :
    (∀ j, (refineBoxFamily cells j₀ i₀ j).1 ≤ (refineBoxFamily cells j₀ i₀ j).2) ∧
    IsUncertaintyPartition P Θ D fun j ↦
      Set.boxSet (refineBoxFamily cells j₀ i₀ j).1 (refineBoxFamily cells j₀ i₀ j).2 := by
  have hle' : ∀ j, (refineBoxFamily cells j₀ i₀ j).1 ≤ (refineBoxFamily cells j₀ i₀ j).2 := by
    intro j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simpa [refineBoxFamily] using bisectBoxBounds_le (hle j₀) i₀ true
    · simp only [refineBoxFamily, Fin.lastCases_castSucc]
      split_ifs with h
      · exact bisectBoxBounds_le (hle j₀) i₀ false
      · exact hle k
  have hsub_L : Set.boxSet (bisectBoxBounds (cells j₀).1 (cells j₀).2 i₀ false).1
      (bisectBoxBounds (cells j₀).1 (cells j₀).2 i₀ false).2 ⊆
      Set.boxSet (cells j₀).1 (cells j₀).2 := by
    rw [← boxSet_bisect_union (cells j₀).1 (cells j₀).2 i₀]; exact Set.subset_union_left
  have hsub_R : Set.boxSet (bisectBoxBounds (cells j₀).1 (cells j₀).2 i₀ true).1
      (bisectBoxBounds (cells j₀).1 (cells j₀).2 i₀ true).2 ⊆
      Set.boxSet (cells j₀).1 (cells j₀).2 := by
    rw [← boxSet_bisect_union (cells j₀).1 (cells j₀).2 i₀]; exact Set.subset_union_right
  refine ⟨hle', ⟨hpart.subset_overapprox, hpart.measure_compl_support,
    fun j ↦ boxSet_nonempty_of_le (hle' j), fun j ↦ measurableSet_boxSet _ _, ?_, ?_⟩⟩
  · intro a b
    refine Fin.lastCases (fun b' ↦ ?_) (fun ka b' ↦ ?_) a b
    · refine Fin.lastCases (fun h ↦ absurd rfl h) (fun kb _ ↦ ?_) b'
      simp only [refineBoxFamily, Fin.lastCases_last, Fin.lastCases_castSucc]
      split_ifs with hk
      · rw [Set.inter_comm]
        exact measure_mono_null (boxSet_bisect_inter_subset _ _ i₀) (hhyper i₀ _)
      · exact measure_mono_null (Set.inter_subset_inter_left _ hsub_R)
          (hpart.ae_disjoint j₀ kb (Ne.symm hk))
    · refine Fin.lastCases (fun _ ↦ ?_) (fun kb hab ↦ ?_) b'
      · simp only [refineBoxFamily, Fin.lastCases_last, Fin.lastCases_castSucc]
        split_ifs with hk
        · exact measure_mono_null (boxSet_bisect_inter_subset _ _ i₀) (hhyper i₀ _)
        · exact measure_mono_null (Set.inter_subset_inter_right _ hsub_R)
            (hpart.ae_disjoint ka j₀ hk)
      · have hne : ka ≠ kb := fun e ↦ hab (congrArg Fin.castSucc e)
        simp only [refineBoxFamily, Fin.lastCases_castSucc]
        split_ifs with ha hb
        · exact absurd (ha.trans hb.symm) hne
        · exact measure_mono_null (Set.inter_subset_inter_left _ hsub_L)
            (hpart.ae_disjoint j₀ kb (Ne.symm hb))
        · exact measure_mono_null (Set.inter_subset_inter_right _ hsub_L)
            (hpart.ae_disjoint ka j₀ ha)
        · exact hpart.ae_disjoint ka kb hne
  · rw [← hpart.iUnion_cells]
    ext θ
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      refine Fin.lastCases (fun h ↦ ?_) (fun k h ↦ ?_) j hj
      · simp only [refineBoxFamily, Fin.lastCases_last] at h; exact ⟨j₀, hsub_R h⟩
      · simp only [refineBoxFamily, Fin.lastCases_castSucc] at h
        split_ifs at h with hk
        · exact ⟨j₀, hsub_L h⟩
        · exact ⟨k, h⟩
    · rintro ⟨k, hk⟩
      by_cases hkj : k = j₀
      · subst hkj
        rw [← boxSet_bisect_union (cells k).1 (cells k).2 i₀] at hk
        rcases hk with hL | hR
        · exact ⟨k.castSucc, by simp [refineBoxFamily, hL]⟩
        · exact ⟨Fin.last K, by simp [refineBoxFamily, hR]⟩
      · exact ⟨k.castSucc, by simp [refineBoxFamily, hkj, hk]⟩

/-- Iterative longest-edge coordinate-box gridding producing `n + 1` coordinate boxes starting from
`(lo, hi)`. -/
def iterativeBoxGridBounds {d : ℕ} [NeZero d] (lo hi : Fin d → ℝ) :
    ∀ n : ℕ, Fin (n + 1) → (Fin d → ℝ) × (Fin d → ℝ)
  | 0 => fun _ ↦ (lo, hi)
  | n + 1 =>
    let prev := iterativeBoxGridBounds lo hi n
    let j₀ := largestBoxCell prev
    refineBoxFamily prev j₀ (longestBoxAxis (prev j₀).1 (prev j₀).2)

/-- Box-set family produced by `iterativeBoxGridBounds`. -/
def iterativeBoxGrid {d : ℕ} [NeZero d] (lo hi : Fin d → ℝ) (n : ℕ) (j : Fin (n + 1)) :
    Set (Fin d → ℝ) :=
  Set.boxSet (iterativeBoxGridBounds lo hi n j).1 (iterativeBoxGridBounds lo hi n j).2

theorem iterativeBoxGrid_def {d : ℕ} [NeZero d] (lo hi : Fin d → ℝ) (n : ℕ) (j : Fin (n + 1)) :
    iterativeBoxGrid lo hi n j =
      Set.boxSet (iterativeBoxGridBounds lo hi n j).1 (iterativeBoxGridBounds lo hi n j).2 := rfl

/-- **Iterative box gridding yields a valid uncertainty partition**: whenever coordinate
hyperplanes have `P`-measure zero, `iterativeBoxGrid lo hi n` satisfies
`IsUncertaintyPartition P Θ (Set.boxSet lo hi)`. -/
theorem isUncertaintyPartition_iterativeBoxGrid {d : ℕ} [NeZero d]
    (P : Measure (Fin d → ℝ)) {Θ : Set (Fin d → ℝ)} {lo hi : Fin d → ℝ}
    (hle : lo ≤ hi) (hsub : Θ ⊆ Set.boxSet lo hi) (hnull : P Θᶜ = 0)
    (hhyper : ∀ (i : Fin d) (c : ℝ), P {θ : Fin d → ℝ | θ i = c} = 0) (n : ℕ) :
    IsUncertaintyPartition P Θ (Set.boxSet lo hi) (iterativeBoxGrid lo hi n) := by
  suffices hboth :
      (∀ j, (iterativeBoxGridBounds lo hi n j).1 ≤ (iterativeBoxGridBounds lo hi n j).2) ∧
        IsUncertaintyPartition P Θ (Set.boxSet lo hi) (iterativeBoxGrid lo hi n) from hboth.2
  induction n with
  | zero =>
    refine ⟨fun _ ↦ hle, ⟨hsub, hnull, fun _ ↦ boxSet_nonempty_of_le hle,
      fun _ ↦ measurableSet_boxSet lo hi,
      fun i j hij ↦ absurd (Fin.ext (by omega)) hij, ?_⟩⟩
    ext θ; simp [iterativeBoxGrid, iterativeBoxGridBounds]
  | succ n ih =>
    exact isUncertaintyPartition_refineBoxFamily P ih.1 ih.2 hhyper _ _

/-- **Adaptive single-step horizon splitting**: lifts a `K`-box grid on disturbance step
`k_bar : Fin N_pred` to a box partition of the full stacked disturbance box `Set.boxSet lo hi` in
`ℝ^{N_pred * n_η}`. -/
def adaptiveHorizonBoxGrid {N_pred n_η : ℕ} [NeZero n_η]
    (lo hi : Fin (N_pred * n_η) → ℝ) (k_bar : Fin N_pred) (n : ℕ) (j : Fin (n + 1)) :
    Set (Fin (N_pred * n_η) → ℝ) :=
  let sub := iterativeBoxGridBounds (unstackVec lo k_bar) (unstackVec hi k_bar) n j
  Set.boxSet
    (fun p ↦ let ki := finProdFinEquiv.symm p; if ki.1 = k_bar then sub.1 ki.2 else lo p)
    (fun p ↦ let ki := finProdFinEquiv.symm p; if ki.1 = k_bar then sub.2 ki.2 else hi p)

/-- Adaptive single-step horizon splitting yields a valid `IsUncertaintyPartition` of the full
stacked horizon disturbance box `Set.boxSet lo hi` whenever coordinate hyperplanes are `P`-null. -/
theorem isUncertaintyPartition_adaptiveHorizonBoxGrid {N_pred n_η : ℕ} [NeZero n_η]
    (P : Measure (Fin (N_pred * n_η) → ℝ)) {Θ : Set (Fin (N_pred * n_η) → ℝ)}
    {lo hi : Fin (N_pred * n_η) → ℝ} (hle : lo ≤ hi) (hsub : Θ ⊆ Set.boxSet lo hi)
    (hnull : P Θᶜ = 0)
    (hhyper : ∀ (p : Fin (N_pred * n_η)) (c : ℝ), P {θ | θ p = c} = 0)
    (k_bar : Fin N_pred) (n : ℕ) :
    IsUncertaintyPartition P Θ (Set.boxSet lo hi) (adaptiveHorizonBoxGrid lo hi k_bar n) := by
  let lo_bar : Fin n_η → ℝ := unstackVec lo k_bar
  let hi_bar : Fin n_η → ℝ := unstackVec hi k_bar
  let slice : (Fin (N_pred * n_η) → ℝ) → (Fin n_η → ℝ) :=
    fun θ i ↦ θ (finProdFinEquiv (k_bar, i))
  have hslice_meas : Measurable slice :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (finProdFinEquiv (k_bar, i))
  let P_bar : Measure (Fin n_η → ℝ) := P.map slice
  have hhyper_bar : ∀ (i : Fin n_η) (c : ℝ), P_bar {η | η i = c} = 0 := fun i c ↦ by
    have hmeas : MeasurableSet {η : Fin n_η → ℝ | η i = c} :=
      (isClosed_eq (continuous_apply i) continuous_const).measurableSet
    rw [Measure.map_apply hslice_meas hmeas]
    exact hhyper (finProdFinEquiv (k_bar, i)) c
  have hnull_bar : P_bar (Set.boxSet lo_bar hi_bar)ᶜ = 0 := by
    rw [Measure.map_apply hslice_meas (measurableSet_boxSet _ _).compl]
    refine measure_mono_null (fun θ hθ ↦ ?_) hnull
    intro hθΘ
    apply hθ
    exact Set.mem_boxSet_iff.mpr fun i ↦
      Set.mem_boxSet_iff.mp (hsub hθΘ) (finProdFinEquiv (k_bar, i))
  have hle_bar : lo_bar ≤ hi_bar := fun i ↦ hle (finProdFinEquiv (k_bar, i))
  have hpart_bar : IsUncertaintyPartition P_bar (Set.boxSet lo_bar hi_bar)
      (Set.boxSet lo_bar hi_bar) (iterativeBoxGrid lo_bar hi_bar n) :=
    isUncertaintyPartition_iterativeBoxGrid P_bar hle_bar Subset.rfl hnull_bar hhyper_bar n
  have hcell_eq : ∀ j : Fin (n + 1), adaptiveHorizonBoxGrid lo hi k_bar n j =
      Set.boxSet lo hi ∩ slice ⁻¹' iterativeBoxGrid lo_bar hi_bar n j := by
    intro j; ext θ
    simp only [adaptiveHorizonBoxGrid, Set.mem_boxSet_iff, Set.mem_inter_iff, Set.mem_preimage,
      iterativeBoxGrid_def]
    constructor
    · intro h
      refine ⟨fun p ↦ ?_, fun i ↦ ?_⟩
      · have hp := h p
        by_cases hk : (finProdFinEquiv.symm p).1 = k_bar
        · have hp_eq : finProdFinEquiv (k_bar, (finProdFinEquiv.symm p).2) = p := by
            rw [← hk]; exact finProdFinEquiv.apply_symm_apply p
          have hsub_cell := hpart_bar.cell_subset j
          obtain ⟨η₀, hη₀⟩ := hpart_bar.cell_nonempty j
          have hle_j : (iterativeBoxGridBounds lo_bar hi_bar n j).1 ≤
              (iterativeBoxGridBounds lo_bar hi_bar n j).2 := fun r ↦ by
            have hr := Set.mem_boxSet_iff.mp hη₀ r; exact hr.1.trans hr.2
          have hlo_mem :
              (iterativeBoxGridBounds lo_bar hi_bar n j).1 ∈ Set.boxSet lo_bar hi_bar :=
            hsub_cell (Set.mem_boxSet_iff.mpr fun r ↦ ⟨le_rfl, hle_j r⟩)
          have hhi_mem :
              (iterativeBoxGridBounds lo_bar hi_bar n j).2 ∈ Set.boxSet lo_bar hi_bar :=
            hsub_cell (Set.mem_boxSet_iff.mpr fun r ↦ ⟨hle_j r, le_rfl⟩)
          have hlo_le : lo p ≤ (iterativeBoxGridBounds lo_bar hi_bar n j).1
              (finProdFinEquiv.symm p).2 := by
            have := (Set.mem_boxSet_iff.mp hlo_mem (finProdFinEquiv.symm p).2).1
            simpa only [lo_bar, unstackVec_def, hp_eq] using this
          have hhi_le : (iterativeBoxGridBounds lo_bar hi_bar n j).2
              (finProdFinEquiv.symm p).2 ≤ hi p := by
            have := (Set.mem_boxSet_iff.mp hhi_mem (finProdFinEquiv.symm p).2).2
            simpa only [hi_bar, unstackVec_def, hp_eq] using this
          simp only [ite_eq_left hk] at hp
          exact ⟨hlo_le.trans hp.1, hp.2.trans hhi_le⟩
        · simpa only [ite_eq_right hk] using hp
      · have hp := h (finProdFinEquiv (k_bar, i))
        rw [Equiv.symm_apply_apply] at hp; simpa [slice] using hp
    · rintro ⟨hD, hS⟩ p
      by_cases hk : (finProdFinEquiv.symm p).1 = k_bar
      · simp only [ite_eq_left hk]
        have hp_eq : finProdFinEquiv (k_bar, (finProdFinEquiv.symm p).2) = p := by
          rw [← hk]; exact finProdFinEquiv.apply_symm_apply p
        have hs := hS (finProdFinEquiv.symm p).2
        simpa only [slice, hp_eq] using hs
      · simpa only [ite_eq_right hk] using hD p
  refine ⟨hsub, hnull, fun j ↦ ?_, fun j ↦ measurableSet_boxSet _ _, fun i j hij ↦ ?_, ?_⟩
  · obtain ⟨η₀, hη₀⟩ := hpart_bar.cell_nonempty j
    let θ₀ : Fin (N_pred * n_η) → ℝ := fun p ↦
      let ki := finProdFinEquiv.symm p
      if ki.1 = k_bar then η₀ ki.2 else lo p
    refine ⟨θ₀, ?_⟩
    rw [hcell_eq j]
    refine ⟨Set.mem_boxSet_iff.mpr fun p ↦ ?_, ?_⟩
    · dsimp only [θ₀]
      split_ifs with hk
      · have hp_eq : finProdFinEquiv (k_bar, (finProdFinEquiv.symm p).2) = p := by
          rw [← hk]; exact finProdFinEquiv.apply_symm_apply p
        have h1 := Set.mem_boxSet_iff.mp (hpart_bar.cell_subset j hη₀)
          (finProdFinEquiv.symm p).2
        simpa only [lo_bar, hi_bar, unstackVec_def, hp_eq] using h1
      · exact ⟨le_rfl, hle p⟩
    · have hs : slice θ₀ = η₀ := by
        ext i; dsimp only [slice, θ₀]; rw [Equiv.symm_apply_apply]; simp
      simpa only [Set.mem_preimage, hs] using hη₀
  · rw [hcell_eq i, hcell_eq j]
    have hsub_inter :
        (Set.boxSet lo hi ∩ slice ⁻¹' iterativeBoxGrid lo_bar hi_bar n i) ∩
        (Set.boxSet lo hi ∩ slice ⁻¹' iterativeBoxGrid lo_bar hi_bar n j) ⊆
        slice ⁻¹' (iterativeBoxGrid lo_bar hi_bar n i ∩ iterativeBoxGrid lo_bar hi_bar n j) :=
      fun _ ⟨⟨_, hi'⟩, ⟨_, hj'⟩⟩ ↦ ⟨hi', hj'⟩
    refine measure_mono_null hsub_inter ?_
    have hmeas_ij := (hpart_bar.cell_measurable i).inter (hpart_bar.cell_measurable j)
    rw [← Measure.map_apply hslice_meas hmeas_ij]
    exact hpart_bar.ae_disjoint i j hij
  · simp_rw [hcell_eq, ← Set.inter_iUnion, ← Set.preimage_iUnion, hpart_bar.iUnion_cells]
    ext θ; simp only [Set.mem_inter_iff, Set.mem_preimage, and_iff_left_iff_imp]
    intro hθ; exact Set.mem_boxSet_iff.mpr fun i ↦
      Set.mem_boxSet_iff.mp hθ (finProdFinEquiv (k_bar, i))

end UncertaintyPartitionConstructions

end Papers.arxiv_2505_20927
