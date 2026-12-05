module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Emilio Allem, Konstantin Avrachenkov,
   Carlos Hoppen, Hariprasad Manjunath, Lucas Siviero Sibemberg, "Multi-Community Spectral
   Clustering for Geometric Graphs", arXiv:2508.00893 (v1), https://arxiv.org/abs/2508.00893.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00893.Defs
public import Papers.arxiv_2508_00893.SpectralStructure

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import Mathlib.Probability.Independence.Integration

/-!
# Spectral Complement, Row Concentration, and Finite-`n` Davis–Kahan Bounds

Finite-`n` concentration and spectral perturbation estimates from Section 4
(`\label{sec:daviskahan}`, `main.tex:868-905, 1002-1099`) of *Multi-Community Spectral
Clustering for Geometric Graphs* (`arXiv:2508.00893v1`), proved under standard Lean axioms:

1. **Spectral complement (`eigenspace_complement_of_invariant_gap`)**: completing any orthonormal
   invariant subspace `V` of a real symmetric matrix `A` with eigenvalues in `[a, b]` to a full
   orthogonal eigenbasis `[V, F₁]` when exterior eigenvalues lie outside `(a - δ, b + δ)`.
2. **Expected adjacency matrix (`expectedAdjMatrix`)**: diagonal correction
   `E[A] = B_σ - μ_in • I`, exact edge expectation `integral_edgeBit_sgbmJointMeasure`, and
   Frobenius triangle bound `frobenius_adj_sub_expectedBlockMatrix_mul_le`.
3. **Chernoff concentration (`sgbmJointMeasure_adj_sub_expectedAdj_mul_U_chernoff_tail`)**:
   high-probability bound `‖(A - E[A]) * U‖_F ≤ √(6 * k^3 * n * log n)` with tail `≤ 2 * k / n`
   using balanced row structure (`orthonormal_eigenbasis_structure`) and `twoSided_chernoff_Icc`.
4. **Second-moment and Markov tail bounds**: `integral_frobenius_adj_sub_expectedAdj_mul_U_sq_le`
   (`E[‖(A - E[A]) * U‖_F^2] ≤ n * (k - 1)`) via star-edge independence, and
   `sgbmJointMeasure_adj_sub_expectedAdj_mul_U_markov_tail`.
5. **Combined finite-`n` Davis–Kahan + Procrustes bound
   (`exists_orthogonal_mul_sub_le_of_spectral_gap`)**: achieving the full spectral gap `ε` in the
   denominator via `davisKahan_frobenius_repaired` and `orthogonalProcrustes_davisKahan_bound`.
-/

public section

namespace Papers.arxiv_2508_00893

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.Frobenius

/-! ### 1. Spectral Complement Lemma -/

section SpectralComplement

/-- Completing an orthonormal `A`-invariant matrix `V` whose eigenvalues lie in `[a, b]` to a full
orthogonal eigenbasis `[V, F₁]` when all remaining eigenvalues of `A` avoid `(a - δ, b + δ)`. -/
theorem eigenspace_complement_of_invariant_gap {n r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {V : Matrix (Fin n) (Fin r) ℝ} (hVtV : Vᵀ * V = 1) (idx : Fin r ↪ Fin n)
    (hAV : A * V = V * Matrix.diagonal (fun j ↦ hA.eigenvalues (idx j)))
    {a b δ : ℝ} (hδ : 0 < δ)
    (h_in : ∀ j : Fin r, hA.eigenvalues (idx j) ∈ Set.Icc a b)
    (h_out : ∀ i : Fin n, i ∉ Set.range idx → hA.eigenvalues i ∉ Set.Ioo (a - δ) (b + δ)) :
    ∃ F₁ : Matrix (Fin n) {i : Fin n // i ∉ Set.range idx} ℝ,
      F₁ᵀ * F₁ = 1 ∧
      A * F₁ = F₁ * Matrix.diagonal (fun c ↦ hA.eigenvalues c.1) ∧
      F₁ᵀ * V = 0 ∧
      V * Vᵀ + F₁ * F₁ᵀ = 1 := by
  classical
  let U₀ : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU₀tU₀ : U₀ᵀ * U₀ = 1 := by
    simpa only [U₀, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hU₀U₀t : U₀ * U₀ᵀ = 1 := by
    simpa only [U₀, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hU₀_diag : U₀ᵀ * A * U₀ = Matrix.diagonal hA.eigenvalues := by
    have h := hA.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    simpa only [U₀, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using h
  have hAU₀ : A * U₀ = U₀ * Matrix.diagonal hA.eigenvalues := by
    calc A * U₀ = (U₀ * U₀ᵀ) * A * U₀ := by rw [hU₀U₀t, Matrix.one_mul]
      _ = U₀ * (U₀ᵀ * A * U₀) := by simp only [Matrix.mul_assoc]
      _ = U₀ * Matrix.diagonal hA.eigenvalues := by rw [hU₀_diag]
  let E₀ : Matrix (Fin n) (Fin r) ℝ := U₀.submatrix id idx
  let F₁ : Matrix (Fin n) {i : Fin n // i ∉ Set.range idx} ℝ := U₀.submatrix id Subtype.val
  have hEtE : E₀ᵀ * E₀ = 1 := by
    ext j₁ j₂
    have h := congrFun (congrFun hU₀tU₀ (idx j₁)) (idx j₂)
    simpa [E₀, Matrix.mul_apply, Matrix.one_apply, idx.injective.eq_iff] using h
  have hFtF : F₁ᵀ * F₁ = 1 := by
    ext c₁ c₂
    have h := congrFun (congrFun hU₀tU₀ c₁.1) c₂.1
    simpa [F₁, Matrix.mul_apply, Matrix.one_apply, Subtype.ext_iff] using h
  have hAF₁ : A * F₁ = F₁ * Matrix.diagonal (fun c ↦ hA.eigenvalues c.1) := by
    ext i c
    have h := congrFun (congrFun hAU₀ i) c.1
    simpa [F₁, Matrix.mul_apply, Matrix.diagonal] using h
  have hFtV : F₁ᵀ * V = 0 := by
    have hAt : Aᵀ = A := by simpa only [conjTranspose_eq_transpose_of_trivial] using hA.eq
    have hFtA : F₁ᵀ * A = Matrix.diagonal (fun c ↦ hA.eigenvalues c.1) * F₁ᵀ := by
      calc F₁ᵀ * A = F₁ᵀ * Aᵀ := by rw [hAt]
        _ = (A * F₁)ᵀ := (Matrix.transpose_mul A F₁).symm
        _ = (F₁ * Matrix.diagonal (fun c ↦ hA.eigenvalues c.1))ᵀ := by rw [hAF₁]
        _ = Matrix.diagonal (fun c ↦ hA.eigenvalues c.1) * F₁ᵀ := by
          rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
    ext c j
    have h1 : ((F₁ᵀ * A) * V) c j = hA.eigenvalues c.1 * (F₁ᵀ * V) c j := by
      rw [hFtA, Matrix.mul_assoc, Matrix.diagonal_mul]
    have h2 : (F₁ᵀ * (A * V)) c j = (F₁ᵀ * V) c j * hA.eigenvalues (idx j) := by
      rw [hAV, ← Matrix.mul_assoc, Matrix.mul_diagonal]
    have h3 := congrFun (congrFun (Matrix.mul_assoc F₁ᵀ A V) c) j
    rw [h1, h2] at h3
    have hmul : (hA.eigenvalues c.1 - hA.eigenvalues (idx j)) * (F₁ᵀ * V) c j = 0 := by
      linarith
    have hne : hA.eigenvalues c.1 - hA.eigenvalues (idx j) ≠ 0 := by
      intro hsub
      have heig : hA.eigenvalues c.1 = hA.eigenvalues (idx j) := sub_eq_zero.mp hsub
      exact h_out c.1 c.2 (heig ▸ ⟨by linarith [(h_in j).1], by linarith [(h_in j).2]⟩)
    exact (mul_eq_zero.mp hmul).resolve_left hne
  have hEF : E₀ * E₀ᵀ + F₁ * F₁ᵀ = 1 := by
    ext i₁ i₂
    have himg : Finset.univ.filter (fun m : Fin n ↦ m ∈ Finset.univ.image idx) =
        Finset.univ.image idx := by ext m; simp
    have hE_sum : (E₀ * E₀ᵀ) i₁ i₂ =
        ∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ m ∈ Finset.univ.image idx),
          U₀ i₁ m * U₀ i₂ m := by
      rw [himg]
      simp only [E₀, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
      exact (Finset.sum_image (f := fun m ↦ U₀ i₁ m * U₀ i₂ m)
        fun _ _ _ _ h ↦ idx.injective h).symm
    have hF_sum : (F₁ * F₁ᵀ) i₁ i₂ =
        ∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ m ∉ Finset.univ.image idx),
          U₀ i₁ m * U₀ i₂ m := by
      simp only [F₁, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
      refine (Finset.sum_subtype
        (Finset.univ.filter fun m : Fin n ↦ m ∉ Finset.univ.image idx)
        (p := fun m : Fin n ↦ m ∉ Set.range idx)
        (fun m ↦ by simp) (fun m ↦ U₀ i₁ m * U₀ i₂ m)).symm
    rw [Matrix.add_apply, hE_sum, hF_sum,
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun m ↦ m ∈ Finset.univ.image idx)]
    simpa [Matrix.mul_apply] using congrFun (congrFun hU₀U₀t i₁) i₂
  let R : Matrix (Fin r) (Fin r) ℝ := E₀ᵀ * V
  have hV_eq : V = E₀ * R := by
    calc V = (E₀ * E₀ᵀ + F₁ * F₁ᵀ) * V := by rw [hEF, Matrix.one_mul]
      _ = E₀ * (E₀ᵀ * V) + F₁ * (F₁ᵀ * V) := by
        rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = E₀ * R := by rw [hFtV, Matrix.mul_zero, add_zero]
  have hRtR : Rᵀ * R = 1 := by
    calc Rᵀ * R = Rᵀ * (E₀ᵀ * E₀) * R := by rw [hEtE, Matrix.mul_one]
      _ = (Rᵀ * E₀ᵀ) * (E₀ * R) := by simp only [Matrix.mul_assoc]
      _ = (E₀ * R)ᵀ * (E₀ * R) := by rw [Matrix.transpose_mul E₀ R]
      _ = Vᵀ * V := by rw [← hV_eq]
      _ = 1 := hVtV
  have hRRt : R * Rᵀ = 1 := _root_.mul_eq_one_comm.mp hRtR
  have hVVt : V * Vᵀ = E₀ * E₀ᵀ := by
    calc V * Vᵀ = (E₀ * R) * (E₀ * R)ᵀ := by rw [hV_eq]
      _ = (E₀ * R) * (Rᵀ * E₀ᵀ) := by rw [Matrix.transpose_mul E₀ R]
      _ = E₀ * (R * Rᵀ) * E₀ᵀ := by simp only [Matrix.mul_assoc]
      _ = E₀ * E₀ᵀ := by rw [hRRt, Matrix.mul_one]
  exact ⟨F₁, hFtF, hAF₁, hFtV, by rw [hVVt, hEF]⟩

end SpectralComplement

/-! ### 2. Expected Adjacency Matrix and Diagonal Correction -/

section ExpectedAdj

/-- Expected adjacency matrix `E[A]` of an SGBM graph (`(E[A])_{ij} = 0` on the diagonal, `μ_in`
if `σ i = σ j`, and `μ_out` otherwise). -/
def expectedAdjMatrix {n k : ℕ} (μ_in μ_out : ℝ) (σ : Fin n → Fin k) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else if σ i = σ j then μ_in else μ_out

/-- Definitional expansion of `expectedAdjMatrix`. -/
theorem expectedAdjMatrix_def {n k : ℕ} (μ_in μ_out : ℝ) (σ : Fin n → Fin k) :
    expectedAdjMatrix μ_in μ_out σ =
      Matrix.of fun i j ↦ if i = j then 0 else if σ i = σ j then μ_in else μ_out := by rfl

/-- Entry formula for `expectedAdjMatrix`. -/
@[simp]
theorem expectedAdjMatrix_apply {n k : ℕ} (μ_in μ_out : ℝ) (σ : Fin n → Fin k) (i j : Fin n) :
    expectedAdjMatrix μ_in μ_out σ i j =
      if i = j then 0 else if σ i = σ j then μ_in else μ_out := by rfl

/-- Diagonal correction relation `E[A] = B_σ - μ_in • I`. -/
theorem expectedAdjMatrix_eq_expectedBlockMatrix_sub {n k : ℕ} (μ_in μ_out : ℝ)
    (σ : Fin n → Fin k) :
    expectedAdjMatrix μ_in μ_out σ =
      expectedBlockMatrix μ_in μ_out σ - μ_in • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  simp only [expectedAdjMatrix_apply, Matrix.sub_apply, expectedBlockMatrix_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Exact marginal edge expectation under the joint SGBM measure `sgbmJointMeasure`. -/
theorem integral_edgeBit_sgbmJointMeasure {d n k : ℕ} (σ : Fin n → Fin k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin n) (m : { j : Fin n // j ≠ i }) :
    ∫ p, (if edgeBit p.2 i m.1 then (1 : ℝ) else 0)
        ∂sgbmJointMeasure σ hm_in hm_out h_in h_out =
      if σ i = σ m.1 then expectedDensity F_in else expectedDensity F_out := by
  let P := sgbmJointMeasure σ hm_in hm_out h_in h_out
  let fMap : (Fin n → UnitAddTorus (Fin d)) × EdgeConfig n → ({ j : Fin n // j ≠ i } → Bool) :=
    fun p m' ↦ edgeBit p.2 i m'.1
  have hmMap : Measurable fMap :=
    Measurable.of_eval fun m' ↦ (measurable_edgeBit i m'.1).comp measurable_snd
  have hmEval : Measurable (Function.eval m : ({ j : Fin n // j ≠ i } → Bool) → Bool) :=
    measurable_pi_apply m
  have hLaw := hasLaw_starEdge σ hm_in hm_out h_in h_out i
  let q := starExpectedProb σ hm_in hm_out h_in h_out i m
  have hmp : MeasurePreserving (Function.eval m)
      (Measure.pi fun m' ↦ ProbabilityTheory.bernoulliMeasure true false
        (starExpectedProb σ hm_in hm_out h_in h_out i m'))
      (ProbabilityTheory.bernoulliMeasure true false q) := measurePreserving_eval _ m
  have hmap : P.map (fun p ↦ edgeBit p.2 i m.1) =
      ProbabilityTheory.bernoulliMeasure true false q := by
    rw [show (fun p ↦ edgeBit p.2 i m.1) = Function.eval m ∘ fMap from rfl,
      ← Measure.map_map hmEval hmMap, hLaw.map_eq, hmp.map_eq]
  have hmEdge : AEMeasurable (fun p : (Fin n → UnitAddTorus (Fin d)) × EdgeConfig n ↦
      edgeBit p.2 i m.1) P := ((measurable_edgeBit i m.1).comp measurable_snd).aemeasurable
  have hg : AEStronglyMeasurable (fun b : Bool ↦ if b then (1 : ℝ) else 0)
      (P.map (fun p ↦ edgeBit p.2 i m.1)) := (measurable_of_countable _).aestronglyMeasurable
  calc ∫ p, (if edgeBit p.2 i m.1 then (1 : ℝ) else 0) ∂P
      = ∫ b : Bool, (if b then (1 : ℝ) else 0) ∂(P.map (fun p ↦ edgeBit p.2 i m.1)) :=
        (MeasureTheory.integral_map hmEdge hg).symm
    _ = ∫ b : Bool, (if b then (1 : ℝ) else 0)
          ∂ProbabilityTheory.bernoulliMeasure true false q := by rw [hmap]
    _ = ∑ b : Bool, (ProbabilityTheory.bernoulliMeasure true false q).real {b} •
          (if b then (1 : ℝ) else 0) :=
        MeasureTheory.integral_fintype Integrable.of_finite
    _ = (ProbabilityTheory.bernoulliMeasure true false q).real {true} := by
        simp
    _ = (q : ℝ) :=
        ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem q
          (measurableSet_singleton true) rfl (by simp)
    _ = if σ i = σ m.1 then expectedDensity F_in else expectedDensity F_out :=
        starExpectedProb_coe σ hm_in hm_out h_in h_out i m

/-- Diagonal correction bound: `‖(A - B_σ) U‖_F ≤ ‖(A - E[A]) U‖_F + |μ_in| √(k - 1)` for
`Uᵀ * U = 1`. -/
theorem frobenius_adj_sub_expectedBlockMatrix_mul_le {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (μ_in μ_out : ℝ) (σ : Fin n → Fin k)
    {U : Matrix (Fin n) (Fin (k - 1)) ℝ} (hUtU : Uᵀ * U = 1) :
    ‖(A - expectedBlockMatrix μ_in μ_out σ) * U‖ ≤
      ‖(A - expectedAdjMatrix μ_in μ_out σ) * U‖ + |μ_in| * Real.sqrt ((k - 1 : ℕ) : ℝ) := by
  have hsub : (A - expectedBlockMatrix μ_in μ_out σ) * U =
      (A - expectedAdjMatrix μ_in μ_out σ) * U - μ_in • U := by
    rw [expectedAdjMatrix_eq_expectedBlockMatrix_sub]
    simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
    abel
  rw [hsub]
  calc ‖(A - expectedAdjMatrix μ_in μ_out σ) * U - μ_in • U‖
      ≤ ‖(A - expectedAdjMatrix μ_in μ_out σ) * U‖ + ‖μ_in • U‖ := norm_sub_le _ _
    _ = ‖(A - expectedAdjMatrix μ_in μ_out σ) * U‖ + |μ_in| * ‖U‖ := by
        rw [norm_smul, Real.norm_eq_abs]
    _ = ‖(A - expectedAdjMatrix μ_in μ_out σ) * U‖ + |μ_in| * Real.sqrt ((k - 1 : ℕ) : ℝ) := by
        rw [errata_frobenius_norm_orth_cols hUtU, Fintype.card_fin]

end ExpectedAdj

/-! ### 3. Chernoff Concentration of `‖(A - E[A]) * U‖_F` -/

section ChernoffConcentration

private lemma frobenius_norm_sq_eq_sum_sq {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℝ) :
    ‖M‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin r, M i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm

private lemma measurable_edgeBit_real {d n : ℕ} (i j : Fin n) :
    Measurable (fun p : (Fin n → UnitAddTorus (Fin d)) × EdgeConfig n ↦
      if edgeBit p.2 i j then (1 : ℝ) else 0) :=
  Measurable.ite (measurableSet_eq_fun ((measurable_edgeBit i j).comp measurable_snd)
    measurable_const) measurable_const measurable_const

private lemma mul_row_entry_eq_sum_community {n k : ℕ} (ω : EdgeConfig n)
    (μ_in μ_out : ℝ) (σ : Fin n → Fin k) {U : Matrix (Fin n) (Fin (k - 1)) ℝ}
    {rep : Fin (k - 1) → Fin k → ℝ} (hrep : ∀ j r, U j r = rep r (σ j))
    (i : Fin n) (r : Fin (k - 1)) :
    ((adjMatrixOfEdges ω - expectedAdjMatrix μ_in μ_out σ) * U) i r =
      ∑ c : Fin k, rep r c *
        ∑ m ∈ Finset.univ.filter (fun m : { j : Fin n // j ≠ i } ↦ σ m.1 = c),
          ((if edgeBit ω i m.1 then (1 : ℝ) else 0) -
            (if σ i = σ m.1 then μ_in else μ_out)) := by
  classical
  rw [Matrix.mul_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hdiag : (adjMatrixOfEdges ω - expectedAdjMatrix μ_in μ_out σ) i i * U i r = 0 := by
    simp
  rw [hdiag, zero_add]
  have hsub : ∑ j ∈ Finset.univ.erase i,
        (adjMatrixOfEdges ω - expectedAdjMatrix μ_in μ_out σ) i j * U j r =
      ∑ m : { j : Fin n // j ≠ i },
        ((if edgeBit ω i m.1 then (1 : ℝ) else 0) -
          (if σ i = σ m.1 then μ_in else μ_out)) * rep r (σ m.1) := by
    refine (Finset.sum_subtype (F := inferInstance) (Finset.univ.erase i) (p := fun j ↦ j ≠ i)
      (fun j ↦ by simp)
      (fun j ↦ (adjMatrixOfEdges ω - expectedAdjMatrix μ_in μ_out σ) i j * U j r)).trans ?_
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [Matrix.sub_apply, m.2.symm, hrep m.1 r]
  rw [hsub, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
    (g := fun m : { j : Fin n // j ≠ i } ↦ σ m.1) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [(Finset.mem_filter.mp hm).2, mul_comm]

private lemma card_star_community_filter {n k : ℕ} {σ : Fin n → Fin k}
    (hσ : IsBalancedAssignment σ) (i : Fin n) (c : Fin k) :
    (Finset.univ.filter fun m : { j : Fin n // j ≠ i } ↦ σ m.1 = c).card =
      if σ i = c then n / k - 1 else n / k := by
  classical
  let A_c := Finset.univ.filter fun j : Fin n ↦ σ j = c
  let B_c := Finset.univ.filter fun m : { j : Fin n // j ≠ i } ↦ σ m.1 = c
  have hcardA : A_c.card = n / k := isBalancedAssignment_card_eq hσ c
  have himg : B_c.image Subtype.val = A_c.erase i := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists,
      exists_and_right, exists_eq_right, Finset.mem_erase, A_c, B_c]
    tauto
  have hcardB : B_c.card = (A_c.erase i).card := by
    rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
  rw [hcardB]
  by_cases hi : σ i = c
  · have hmem : i ∈ A_c := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [Finset.card_erase_of_mem hmem, hcardA]
    simp [hi]
  · have hnmem : i ∉ A_c := fun h ↦ hi (Finset.mem_filter.mp h).2
    rw [Finset.erase_eq_of_notMem hnmem, hcardA]
    simp [hi]

/-- High-probability Chernoff tail bound for `‖(A - E[A]) * U‖_F` (Eqs. (38)–(42)) when `U` is
any orthonormal `λ_*`-eigenbasis of `B_σ` and `6 log n ≤ N * μ_out`. -/
theorem sgbmJointMeasure_adj_sub_expectedAdj_mul_U_chernoff_tail {d k N : ℕ}
    (hk : 2 ≤ k) {σ : Fin (k * (N + 1)) → Fin k} (hσ : IsBalancedAssignment σ)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (hμ_out : 0 < expectedDensity F_out) (hμ : expectedDensity F_out < expectedDensity F_in)
    {U : Matrix (Fin (k * (N + 1))) (Fin (k - 1)) ℝ} (hUtU : Uᵀ * U = 1)
    (hBU : expectedBlockMatrix (expectedDensity F_in) (expectedDensity F_out) σ * U =
      ((expectedDensity F_in - expectedDensity F_out) / (k : ℝ) *
        ((k * (N + 1) : ℕ) : ℝ)) • U)
    (hlog : 6 * Real.log ((k * (N + 1) : ℕ) : ℝ) ≤ (N : ℝ) * expectedDensity F_out) :
    (sgbmJointMeasure σ hm_in hm_out h_in h_out).real
        {p | Real.sqrt (6 * (k : ℝ) ^ 3 * ((k * (N + 1) : ℕ) : ℝ) *
            Real.log ((k * (N + 1) : ℕ) : ℝ)) <
          ‖(adjMatrixOfEdges p.2 -
            expectedAdjMatrix (expectedDensity F_in) (expectedDensity F_out) σ) * U‖} ≤
      2 * (k : ℝ) / ((k * (N + 1) : ℕ) : ℝ) := by
  classical
  let n : ℕ := k * (N + 1)
  let P := sgbmJointMeasure σ hm_in hm_out h_in h_out
  let μ_in := expectedDensity F_in
  let μ_out := expectedDensity F_out
  have hn_pos : 0 < n := Nat.mul_pos (by omega) (Nat.succ_pos N)
  have hk_pos : (0 : ℝ) < k := by positivity
  have hn_real_pos : (0 : ℝ) < n := by positivity
  have hN_pos : 0 < N := by
    by_contra hN0
    have hNzero : N = 0 := Nat.eq_zero_of_not_pos hN0
    have hn2 : 2 ≤ n := by dsimp [n]; nlinarith [hk]
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have hn_eq : n = k * (0 + 1) := by simp [n, hNzero]
    rw [hNzero, Nat.cast_zero, zero_mul, ← hn_eq] at hlog
    linarith
  have hN_real_pos : (0 : ℝ) < N := by positivity
  have hn2 : 2 ≤ n := by dsimp [n]; nlinarith [hk]
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hμ_in_Icc : μ_in ∈ Set.Icc (0 : ℝ) 1 := expectedDensity_mem_Icc hm_in h_in
  have hμ_out_Icc : μ_out ∈ Set.Icc (0 : ℝ) 1 := expectedDensity_mem_Icc hm_out h_out
  obtain ⟨_, _, ⟨rep, hrep_eq, _, hrep_bd⟩, _⟩ :=
    orthonormal_eigenbasis_structure hσ hn_pos hk hμ hμ_out hUtU hBU
  let X_fn (i : Fin n) (m : { j : Fin n // j ≠ i })
      (p : (Fin n → UnitAddTorus (Fin d)) × EdgeConfig n) : ℝ :=
    if edgeBit p.2 i m.1 then 1 else 0
  let S (i : Fin n) (c : Fin k) : Finset { j : Fin n // j ≠ i } :=
    Finset.univ.filter fun m : { j : Fin n // j ≠ i } ↦ σ m.1 = c
  let M (i : Fin n) (c : Fin k) : ℝ := ∑ m ∈ S i c, P[X_fn i m]
  have hM_eq (i : Fin n) (c : Fin k) :
      M i c = if σ i = c then (N : ℝ) * μ_in else ((N + 1 : ℕ) : ℝ) * μ_out := by
    dsimp [M]
    have hterm : ∀ m ∈ S i c, P[X_fn i m] = if σ i = c then μ_in else μ_out := fun m hm ↦ by
      rw [integral_edgeBit_sgbmJointMeasure σ hm_in hm_out h_in h_out i m,
        (Finset.mem_filter.mp hm).2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      card_star_community_filter hσ i c]
    have hdiv : n / k = N + 1 := Nat.mul_div_cancel_left (N + 1) (by omega)
    rw [hdiv, Nat.add_sub_cancel]
    split_ifs <;> rfl
  have hM_lo (i : Fin n) (c : Fin k) : (N : ℝ) * μ_out ≤ M i c := by
    rw [hM_eq i c]
    split_ifs
    · exact mul_le_mul_of_nonneg_left hμ.le hN_real_pos.le
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ N) hμ_out.le
  have hM_pos (i : Fin n) (c : Fin k) : 0 < M i c :=
    lt_of_lt_of_le (mul_pos hN_real_pos hμ_out) (hM_lo i c)
  have hM_hi (i : Fin n) (c : Fin k) : M i c ≤ (n : ℝ) / (k : ℝ) := by
    have hnk : ((N + 1 : ℕ) : ℝ) = (n : ℝ) / (k : ℝ) := by
      dsimp [n]; rw [Nat.cast_mul]; field_simp [hk_pos.ne']
    rw [hM_eq i c, ← hnk]
    split_ifs
    · calc (N : ℝ) * μ_in ≤ ((N + 1 : ℕ) : ℝ) * 1 :=
            mul_le_mul (by exact_mod_cast Nat.le_succ N) hμ_in_Icc.2 hμ_in_Icc.1 (by positivity)
        _ = ((N + 1 : ℕ) : ℝ) := mul_one _
    · calc ((N + 1 : ℕ) : ℝ) * μ_out ≤ ((N + 1 : ℕ) : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hμ_out_Icc.2 (by positivity)
        _ = ((N + 1 : ℕ) : ℝ) := mul_one _
  let bad (ic : Fin n × Fin k) : Set ((Fin n → UnitAddTorus (Fin d)) × EdgeConfig n) :=
    {p | Real.sqrt (6 * Real.log (n : ℝ) * M ic.1 ic.2) ≤
      |∑ m ∈ S ic.1 ic.2, X_fn ic.1 m p - M ic.1 ic.2|}
  have hbad_le (ic : Fin n × Fin k) : P.real (bad ic) ≤ 2 / (n : ℝ) ^ 2 := by
    let γ := Real.sqrt (6 * Real.log (n : ℝ) / M ic.1 ic.2)
    have hγ0 : 0 ≤ γ := Real.sqrt_nonneg _
    have hγ1 : γ ≤ 1 := Real.sqrt_le_one.mpr <|
      (div_le_one (hM_pos ic.1 ic.2)).mpr (hlog.trans (hM_lo ic.1 ic.2))
    have hch := twoSided_chernoff_Icc (s := S ic.1 ic.2)
      (iIndepFun_starEdge σ hm_in hm_out h_in h_out ic.1)
      (fun m _ ↦ (measurable_edgeBit_real ic.1 m.1).aemeasurable)
      (fun m _ ↦ ae_of_all _ fun p ↦ by
        change (if edgeBit p.2 ic.1 m.1 then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1
        split_ifs <;> norm_num)
      hγ0 hγ1
    have hthresh : γ * M ic.1 ic.2 = Real.sqrt (6 * Real.log (n : ℝ) * M ic.1 ic.2) := by
      have hMnn := (hM_pos ic.1 ic.2).le
      calc γ * M ic.1 ic.2
          = Real.sqrt (6 * Real.log (n : ℝ) / M ic.1 ic.2) * Real.sqrt (M ic.1 ic.2 ^ 2) := by
            rw [Real.sqrt_sq hMnn]
        _ = Real.sqrt (6 * Real.log (n : ℝ) / M ic.1 ic.2 * M ic.1 ic.2 ^ 2) :=
            (Real.sqrt_mul (by positivity) _).symm
        _ = Real.sqrt (6 * Real.log (n : ℝ) * M ic.1 ic.2) := by
            congr 1; field_simp [(hM_pos ic.1 ic.2).ne']
    have hexp : -γ ^ 2 * M ic.1 ic.2 / 3 = -2 * Real.log (n : ℝ) := by
      rw [Real.sq_sqrt (div_nonneg (by positivity) (hM_pos ic.1 ic.2).le)]
      field_simp [(hM_pos ic.1 ic.2).ne']; ring
    have hexp_val : 2 * Real.exp (-γ ^ 2 * M ic.1 ic.2 / 3) = 2 / (n : ℝ) ^ 2 := by
      rw [hexp, show -2 * Real.log (n : ℝ) = -(2 * Real.log (n : ℝ)) by ring, Real.exp_neg,
        show 2 * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
        ← Real.log_pow, Real.exp_log (by positivity)]
      ring
    change P.real {p | γ * M ic.1 ic.2 ≤
        |∑ m ∈ S ic.1 ic.2, X_fn ic.1 m p - M ic.1 ic.2|} ≤
      2 * Real.exp (-γ ^ 2 * M ic.1 ic.2 / 3) at hch
    rw [hthresh, hexp_val] at hch
    exact hch
  let E : Set ((Fin n → UnitAddTorus (Fin d)) × EdgeConfig n) :=
    {p | Real.sqrt (6 * (k : ℝ) ^ 3 * (n : ℝ) * Real.log (n : ℝ)) <
      ‖(adjMatrixOfEdges p.2 - expectedAdjMatrix μ_in μ_out σ) * U‖}
  have hsub : E ⊆ ⋃ ic ∈ (Finset.univ : Finset (Fin n × Fin k)), bad ic := by
    intro p hp
    by_contra hnot
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, not_exists] at hnot
    have hgood : ∀ i c, |∑ m ∈ S i c, X_fn i m p - M i c| <
        Real.sqrt (6 * Real.log (n : ℝ) * M i c) := fun i c ↦ by
      have h := hnot (i, c)
      simpa only [bad, Set.mem_ofPred_eq, not_le] using h
    have hentry (i : Fin n) (r : Fin (k - 1)) :
        |((adjMatrixOfEdges p.2 - expectedAdjMatrix μ_in μ_out σ) * U) i r| <
          (k : ℝ) * Real.sqrt (6 * Real.log (n : ℝ)) := by
      rw [mul_row_entry_eq_sum_community p.2 μ_in μ_out σ hrep_eq i r]
      have htri : |∑ c : Fin k, rep r c * (∑ m ∈ S i c, X_fn i m p - M i c)| ≤
          ∑ c : Fin k, |rep r c * (∑ m ∈ S i c, X_fn i m p - M i c)| :=
        Finset.abs_sum_le_sum_abs _ _
      have hsum_eq : ∀ c : Fin k,
          ∑ m ∈ Finset.univ.filter (fun m : { j : Fin n // j ≠ i } ↦ σ m.1 = c),
            ((if edgeBit p.2 i m.1 then (1 : ℝ) else 0) -
              (if σ i = σ m.1 then μ_in else μ_out)) =
          ∑ m ∈ S i c, X_fn i m p - M i c := fun c ↦ by
        change ∑ m ∈ S i c, ((if edgeBit p.2 i m.1 then (1 : ℝ) else 0) -
            (if σ i = σ m.1 then μ_in else μ_out)) = _
        rw [Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        exact (integral_edgeBit_sgbmJointMeasure σ hm_in hm_out h_in h_out i m).symm
      have hgoal_eq : (∑ c : Fin k, rep r c *
            ∑ m ∈ Finset.univ.filter (fun m : { j : Fin n // j ≠ i } ↦ σ m.1 = c),
              ((if edgeBit p.2 i m.1 then (1 : ℝ) else 0) -
                (if σ i = σ m.1 then μ_in else μ_out))) =
          ∑ c : Fin k, rep r c * (∑ m ∈ S i c, X_fn i m p - M i c) :=
        Finset.sum_congr rfl fun c _ ↦ congrArg (rep r c * ·) (hsum_eq c)
      rw [hgoal_eq]
      have hterm : ∀ c : Fin k,
          |rep r c * (∑ m ∈ S i c, X_fn i m p - M i c)| <
            Real.sqrt (6 * Real.log (n : ℝ)) := fun c ↦ by
        have hrep_abs : |rep r c| ≤ Real.sqrt ((k : ℝ) / (n : ℝ)) :=
          Real.abs_le_sqrt (hrep_bd r c)
        have hD_lt : |∑ m ∈ S i c, X_fn i m p - M i c| <
            Real.sqrt (6 * Real.log (n : ℝ) * ((n : ℝ) / (k : ℝ))) :=
          (hgood i c).trans_le (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hM_hi i c)
            (by positivity)))
        have hprod_lt : |rep r c| * |∑ m ∈ S i c, X_fn i m p - M i c| <
            Real.sqrt ((k : ℝ) / (n : ℝ)) *
              Real.sqrt (6 * Real.log (n : ℝ) * ((n : ℝ) / (k : ℝ))) := by
          rcases eq_or_lt_of_le (abs_nonneg (rep r c)) with hr0 | hrpos
          · rw [← hr0, zero_mul]
            exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))
          · exact mul_lt_mul' hrep_abs hD_lt (abs_nonneg _) (Real.sqrt_pos.mpr (by positivity))
        rw [abs_mul]
        refine hprod_lt.trans_eq ?_
        rw [← Real.sqrt_mul (by positivity)]
        congr 1
        field_simp [hk_pos.ne', hn_real_pos.ne']
      calc |∑ c : Fin k, rep r c * (∑ m ∈ S i c, X_fn i m p - M i c)|
          ≤ ∑ c : Fin k, |rep r c * (∑ m ∈ S i c, X_fn i m p - M i c)| := htri
        _ < ∑ _c : Fin k, Real.sqrt (6 * Real.log (n : ℝ)) :=
            Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
              fun c _ ↦ hterm c
        _ = (k : ℝ) * Real.sqrt (6 * Real.log (n : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hfrob_sq : ‖(adjMatrixOfEdges p.2 - expectedAdjMatrix μ_in μ_out σ) * U‖ ^ 2 <
        6 * (k : ℝ) ^ 3 * (n : ℝ) * Real.log (n : ℝ) := by
      rw [frobenius_norm_sq_eq_sum_sq]
      have hsq_term : ∀ (i : Fin n) (r : Fin (k - 1)),
          ((adjMatrixOfEdges p.2 - expectedAdjMatrix μ_in μ_out σ) * U) i r ^ 2 <
            6 * (k : ℝ) ^ 2 * Real.log (n : ℝ) := fun i r ↦ by
        rw [← sq_abs]
        refine (pow_lt_pow_left₀ (hentry i r) (abs_nonneg _) (by norm_num)).trans_eq ?_
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hne_kr : (⟨0, by omega⟩ : Fin (k - 1)) ∈ Finset.univ := Finset.mem_univ _
      have hne_n : (⟨0, hn_pos⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
      have hinner (i : Fin n) :
          ∑ r : Fin (k - 1),
              ((adjMatrixOfEdges p.2 - expectedAdjMatrix μ_in μ_out σ) * U) i r ^ 2 <
            ((k - 1 : ℕ) : ℝ) * (6 * (k : ℝ) ^ 2 * Real.log (n : ℝ)) := by
        calc ∑ r : Fin (k - 1),
              ((adjMatrixOfEdges p.2 - expectedAdjMatrix μ_in μ_out σ) * U) i r ^ 2
            < ∑ _r : Fin (k - 1), (6 * (k : ℝ) ^ 2 * Real.log (n : ℝ)) :=
              Finset.sum_lt_sum_of_nonempty ⟨_, hne_kr⟩ fun r _ ↦ hsq_term i r
          _ = ((k - 1 : ℕ) : ℝ) * (6 * (k : ℝ) ^ 2 * Real.log (n : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc ∑ i : Fin n, ∑ r : Fin (k - 1),
              ((adjMatrixOfEdges p.2 - expectedAdjMatrix μ_in μ_out σ) * U) i r ^ 2
          < ∑ _i : Fin n, (((k - 1 : ℕ) : ℝ) * (6 * (k : ℝ) ^ 2 * Real.log (n : ℝ))) :=
            Finset.sum_lt_sum_of_nonempty ⟨_, hne_n⟩ fun i _ ↦ hinner i
        _ = (n : ℝ) * ((k - 1 : ℕ) : ℝ) * (6 * (k : ℝ) ^ 2 * Real.log (n : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ (n : ℝ) * (k : ℝ) * (6 * (k : ℝ) ^ 2 * Real.log (n : ℝ)) := by
            have hk1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
            gcongr
        _ = 6 * (k : ℝ) ^ 3 * (n : ℝ) * Real.log (n : ℝ) := by ring
    have hfrob_lt : ‖(adjMatrixOfEdges p.2 - expectedAdjMatrix μ_in μ_out σ) * U‖ <
        Real.sqrt (6 * (k : ℝ) ^ 3 * (n : ℝ) * Real.log (n : ℝ)) :=
      Real.lt_sqrt_of_sq_lt hfrob_sq
    exact not_lt_of_gt hp hfrob_lt
  calc P.real E
      ≤ P.real (⋃ ic ∈ (Finset.univ : Finset (Fin n × Fin k)), bad ic) :=
        measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ ic ∈ (Finset.univ : Finset (Fin n × Fin k)), P.real (bad ic) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _ic : Fin n × Fin k, (2 / (n : ℝ) ^ 2) :=
        Finset.sum_le_sum fun ic _ ↦ hbad_le ic
    _ = ((n * k : ℕ) : ℝ) * (2 / (n : ℝ) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
    _ = 2 * (k : ℝ) / (n : ℝ) := by
        rw [Nat.cast_mul]; field_simp [hn_real_pos.ne']

end ChernoffConcentration

/-! ### 4. Second-Moment and Markov Tail Bounds -/

section SecondMomentMarkov

private lemma measurable_frobenius_adj_sub_mul_sq {d n k : ℕ} (σ : Fin n → Fin k)
    (μ_in μ_out : ℝ) (U : Matrix (Fin n) (Fin (k - 1)) ℝ) :
    Measurable (fun p : (Fin n → UnitAddTorus (Fin d)) × EdgeConfig n ↦
      ‖(adjMatrixOfEdges p.2 - expectedAdjMatrix μ_in μ_out σ) * U‖ ^ 2) := by
  simp_rw [frobenius_norm_sq_eq_sum_sq, Matrix.mul_apply, Matrix.sub_apply,
    adjMatrixOfEdges_apply]
  refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun r _ ↦ ?_
  refine (Finset.measurable_sum _ fun j _ ↦ ?_).pow_const 2
  exact ((measurable_edgeBit_real i j).sub measurable_const).mul measurable_const

private lemma integrable_frobenius_adj_sub_mul_sq {d n k : ℕ} (σ : Fin n → Fin k)
    {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    (U : Matrix (Fin n) (Fin (k - 1)) ℝ) :
    Integrable (fun p : (Fin n → UnitAddTorus (Fin d)) × EdgeConfig n ↦
        ‖(adjMatrixOfEdges p.2 -
          expectedAdjMatrix (expectedDensity F_in) (expectedDensity F_out) σ) * U‖ ^ 2)
      (sgbmJointMeasure σ hm_in hm_out h_in h_out) := by
  let P := sgbmJointMeasure σ hm_in hm_out h_in h_out
  let μ_in := expectedDensity F_in
  let μ_out := expectedDensity F_out
  have hμ_in := expectedDensity_mem_Icc hm_in h_in
  have hμ_out := expectedDensity_mem_Icc hm_out h_out
  let C : ℝ := ∑ i : Fin n, ∑ r : Fin (k - 1), (∑ j : Fin n, |U j r|) ^ 2
  refine Integrable.of_bound
    (measurable_frobenius_adj_sub_mul_sq σ μ_in μ_out U).aestronglyMeasurable C
    (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), frobenius_norm_sq_eq_sum_sq]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun r _ ↦ ?_
  rw [Matrix.mul_apply, ← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  calc |∑ j : Fin n, (adjMatrixOfEdges p.2 - expectedAdjMatrix μ_in μ_out σ) i j * U j r|
      ≤ ∑ j : Fin n, |(adjMatrixOfEdges p.2 - expectedAdjMatrix μ_in μ_out σ) i j * U j r| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin n, |U j r| := Finset.sum_le_sum fun j _ ↦ ?_
  rw [abs_mul]
  have hdiff : |(adjMatrixOfEdges p.2 - expectedAdjMatrix μ_in μ_out σ) i j| ≤ 1 := by
    rw [Matrix.sub_apply]
    have ha := adjMatrixOfEdges_mem_Icc p.2 i j
    have he : expectedAdjMatrix μ_in μ_out σ i j ∈ Set.Icc (0 : ℝ) 1 := by
      simp only [expectedAdjMatrix_apply]
      split_ifs <;> first | exact ⟨le_rfl, zero_le_one⟩ | exact hμ_in | exact hμ_out
    rw [abs_sub_le_iff]
    constructor <;> linarith [ha.1, ha.2, he.1, he.2]
  exact (mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)).trans_eq (one_mul _)

/-- Second moment of `‖(A - E[A]) * U‖_F^2` under `sgbmJointMeasure`:
`E[‖(A - E[A]) * U‖_F^2] ≤ n * (k - 1)`. -/
theorem integral_frobenius_adj_sub_expectedAdj_mul_U_sq_le {d n k : ℕ}
    (_hk : 2 ≤ k) (σ : Fin n → Fin k) {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    {U : Matrix (Fin n) (Fin (k - 1)) ℝ} (hUtU : Uᵀ * U = 1) :
    ∫ p, ‖(adjMatrixOfEdges p.2 -
        expectedAdjMatrix (expectedDensity F_in) (expectedDensity F_out) σ) * U‖ ^ 2
        ∂sgbmJointMeasure σ hm_in hm_out h_in h_out ≤
      (n : ℝ) * ((k - 1 : ℕ) : ℝ) := by
  classical
  let P := sgbmJointMeasure σ hm_in hm_out h_in h_out
  let μ_in := expectedDensity F_in
  let μ_out := expectedDensity F_out
  have hμ_in := expectedDensity_mem_Icc hm_in h_in
  have hμ_out := expectedDensity_mem_Icc hm_out h_out
  let Z (i : Fin n) (m : { j : Fin n // j ≠ i })
      (p : (Fin n → UnitAddTorus (Fin d)) × EdgeConfig n) : ℝ :=
    (if edgeBit p.2 i m.1 then 1 else 0) - (if σ i = σ m.1 then μ_in else μ_out)
  have hZ_meas (i : Fin n) (m : { j : Fin n // j ≠ i }) : Measurable (Z i m) :=
    (measurable_edgeBit_real i m.1).sub measurable_const
  have hZ_abs (i : Fin n) (m : { j : Fin n // j ≠ i }) (p) : |Z i m p| ≤ 1 := by
    dsimp [Z]
    have h1 : (if edgeBit p.2 i m.1 then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by
      split_ifs <;> norm_num
    have h2 : (if σ i = σ m.1 then μ_in else μ_out) ∈ Set.Icc (0 : ℝ) 1 := by
      split_ifs <;> assumption
    rw [abs_sub_le_iff]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hZ_int (i : Fin n) (m : { j : Fin n // j ≠ i }) : Integrable (Z i m) P :=
    Integrable.of_bound (hZ_meas i m).aemeasurable.aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ by simpa only [Real.norm_eq_abs] using hZ_abs i m p)
  have hZ_mean (i : Fin n) (m : { j : Fin n // j ≠ i }) : ∫ p, Z i m p ∂P = 0 := by
    have h1 : Integrable (fun p : (Fin n → UnitAddTorus (Fin d)) × EdgeConfig n ↦
        if edgeBit p.2 i m.1 then (1 : ℝ) else 0) P :=
      Integrable.of_bound (measurable_edgeBit_real i m.1).aestronglyMeasurable 1
        (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
    rw [show Z i m = (fun p ↦ (if edgeBit p.2 i m.1 then (1 : ℝ) else 0) -
        (if σ i = σ m.1 then μ_in else μ_out)) from rfl,
      integral_sub h1 (integrable_const _),
      integral_edgeBit_sgbmJointMeasure σ hm_in hm_out h_in h_out i m,
      integral_const, smul_eq_mul, MeasureTheory.probReal_univ, one_mul, sub_self]
  have hZ_prod_int (i : Fin n) (m₁ m₂ : { j : Fin n // j ≠ i }) :
      Integrable (fun p ↦ Z i m₁ p * Z i m₂ p) P :=
    Integrable.of_bound ((hZ_meas i m₁).mul (hZ_meas i m₂)).aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hZ_abs i m₁ p) (hZ_abs i m₂ p) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul 1))
  have hZ_cross (i : Fin n) {m₁ m₂ : { j : Fin n // j ≠ i }} (hne : m₁ ≠ m₂) :
      ∫ p, Z i m₁ p * Z i m₂ p ∂P = 0 := by
    let g₁ : ℝ → ℝ := fun t ↦ t - (if σ i = σ m₁.1 then μ_in else μ_out)
    let g₂ : ℝ → ℝ := fun t ↦ t - (if σ i = σ m₂.1 then μ_in else μ_out)
    have hindep : IndepFun (Z i m₁) (Z i m₂) P :=
      ((iIndepFun_starEdge σ hm_in hm_out h_in h_out i).indepFun hne).comp
        (measurable_id.sub measurable_const : Measurable g₁)
        (measurable_id.sub measurable_const : Measurable g₂)
    rw [hindep.integral_fun_mul_eq_mul_integral (hZ_meas i m₁).aestronglyMeasurable
      (hZ_meas i m₂).aestronglyMeasurable, hZ_mean i m₁, zero_mul]
  have hZ_sq (i : Fin n) (m : { j : Fin n // j ≠ i }) : ∫ p, Z i m p ^ 2 ∂P ≤ 1 := by
    calc ∫ p, Z i m p ^ 2 ∂P
        ≤ ∫ _ : (Fin n → UnitAddTorus (Fin d)) × EdgeConfig n, (1 : ℝ) ∂P := by
          refine integral_mono (by simpa only [sq] using hZ_prod_int i m m) (integrable_const 1)
            fun p ↦ ?_
          rw [← sq_abs]
          exact (pow_le_one₀ (abs_nonneg _) (hZ_abs i m p))
      _ = 1 := by simp
  have hpt (p : (Fin n → UnitAddTorus (Fin d)) × EdgeConfig n) :
      ‖(adjMatrixOfEdges p.2 - expectedAdjMatrix μ_in μ_out σ) * U‖ ^ 2 =
        ∑ i : Fin n, ∑ r : Fin (k - 1),
          ∑ m₁ : { j : Fin n // j ≠ i }, ∑ m₂ : { j : Fin n // j ≠ i },
            (U m₁.1 r * U m₂.1 r) * (Z i m₁ p * Z i m₂ p) := by
    rw [frobenius_norm_sq_eq_sum_sq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    have hmul : ((adjMatrixOfEdges p.2 - expectedAdjMatrix μ_in μ_out σ) * U) i r =
        ∑ m : { j : Fin n // j ≠ i }, U m.1 r * Z i m p := by
      rw [Matrix.mul_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hdiag : (adjMatrixOfEdges p.2 - expectedAdjMatrix μ_in μ_out σ) i i * U i r = 0 := by
        simp
      rw [hdiag, zero_add]
      refine (Finset.sum_subtype (F := inferInstance) (Finset.univ.erase i) (p := fun j ↦ j ≠ i)
        (fun j ↦ by simp)
        (fun j ↦ (adjMatrixOfEdges p.2 - expectedAdjMatrix μ_in μ_out σ) i j * U j r)).trans ?_
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [Matrix.sub_apply, m.2.symm, Z, mul_comm]
    rw [hmul, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m₂ _ ↦ by ring
  change ∫ p, ‖(adjMatrixOfEdges p.2 - expectedAdjMatrix μ_in μ_out σ) * U‖ ^ 2 ∂P ≤ _
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun r _ ↦
    integrable_finsetSum _ fun m₁ _ ↦ integrable_finsetSum _ fun m₂ _ ↦
      (hZ_prod_int i m₁ m₂).const_mul _]
  calc ∑ i : Fin n, ∫ p, ∑ r : Fin (k - 1), ∑ m₁ : { j : Fin n // j ≠ i },
          ∑ m₂ : { j : Fin n // j ≠ i }, (U m₁.1 r * U m₂.1 r) * (Z i m₁ p * Z i m₂ p) ∂P
      = ∑ i : Fin n, ∑ r : Fin (k - 1), ∑ m : { j : Fin n // j ≠ i },
          (U m.1 r) ^ 2 * ∫ p, Z i m p ^ 2 ∂P := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun m₁ _ ↦
          integrable_finsetSum _ fun m₂ _ ↦ (hZ_prod_int i m₁ m₂).const_mul _]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [integral_finsetSum _ fun m₁ _ ↦ integrable_finsetSum _ fun m₂ _ ↦
          (hZ_prod_int i m₁ m₂).const_mul _]
        refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
        rw [integral_finsetSum _ fun m₂ _ ↦ (hZ_prod_int i m₁ m₂).const_mul _]
        rw [Finset.sum_eq_single m₁]
        · rw [integral_const_mul]; simp only [← sq]
        · intro m₂ _ hm2
          rw [integral_const_mul, hZ_cross i hm2.symm, mul_zero]
        · intro h; exact absurd (Finset.mem_univ m₁) h
    _ ≤ ∑ i : Fin n, ∑ r : Fin (k - 1), ∑ m : { j : Fin n // j ≠ i }, (U m.1 r) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun r _ ↦
          Finset.sum_le_sum fun m _ ↦ ?_
        exact (mul_le_mul_of_nonneg_left (hZ_sq i m) (sq_nonneg _)).trans_eq (mul_one _)
    _ ≤ ∑ i : Fin n, ∑ r : Fin (k - 1), (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun r _ ↦ ?_
        calc ∑ m : { j : Fin n // j ≠ i }, (U m.1 r) ^ 2
            = ∑ j ∈ Finset.univ.erase i, (U j r) ^ 2 :=
              (Finset.sum_subtype (F := inferInstance) (Finset.univ.erase i)
                (p := fun j ↦ j ≠ i) (fun j ↦ by simp) (fun j ↦ (U j r) ^ 2)).symm
          _ ≤ ∑ j : Fin n, (U j r) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦
                sq_nonneg _
          _ = (Uᵀ * U) r r := by
              rw [Matrix.mul_apply]
              exact Finset.sum_congr rfl fun j _ ↦ by simp [sq]
          _ = 1 := by rw [hUtU, Matrix.one_apply_eq]
    _ = (n : ℝ) * ((k - 1 : ℕ) : ℝ) := by simp

/-- Markov tail bound for `‖(A - E[A]) * U‖_F^2`:
`P(‖(A - E[A]) * U‖_F^2 ≥ C_scale * n * (k - 1)) ≤ C_scale⁻¹`. -/
theorem sgbmJointMeasure_adj_sub_expectedAdj_mul_U_markov_tail {d n k : ℕ}
    (hn : 0 < n) (hk : 2 ≤ k) (σ : Fin n → Fin k) {F_in F_out : UnitAddTorus (Fin d) → ℝ}
    (hm_in : Measurable F_in) (hm_out : Measurable F_out)
    (h_in : ∀ x, F_in x ∈ Set.Icc (0 : ℝ) 1) (h_out : ∀ x, F_out x ∈ Set.Icc (0 : ℝ) 1)
    {U : Matrix (Fin n) (Fin (k - 1)) ℝ} (hUtU : Uᵀ * U = 1)
    {C_scale : ℝ} (hC : 0 < C_scale) :
    (sgbmJointMeasure σ hm_in hm_out h_in h_out).real
        {p | C_scale * (n : ℝ) * ((k - 1 : ℕ) : ℝ) ≤
          ‖(adjMatrixOfEdges p.2 -
            expectedAdjMatrix (expectedDensity F_in) (expectedDensity F_out) σ) * U‖ ^ 2} ≤
      C_scale⁻¹ := by
  let P := sgbmJointMeasure σ hm_in hm_out h_in h_out
  let μ_in := expectedDensity F_in
  let μ_out := expectedDensity F_out
  let f := fun p : (Fin n → UnitAddTorus (Fin d)) × EdgeConfig n ↦
    ‖(adjMatrixOfEdges p.2 - expectedAdjMatrix μ_in μ_out σ) * U‖ ^ 2
  have hf_nn : 0 ≤ᵐ[P] f := ae_of_all _ fun _ ↦ sq_nonneg _
  have hf_int : Integrable f P := integrable_frobenius_adj_sub_mul_sq σ hm_in hm_out h_in h_out U
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg hf_nn hf_int
    (C_scale * (n : ℝ) * ((k - 1 : ℕ) : ℝ))
  have hint_le : ∫ p, f p ∂P ≤ (n : ℝ) * ((k - 1 : ℕ) : ℝ) :=
    integral_frobenius_adj_sub_expectedAdj_mul_U_sq_le hk σ hm_in hm_out h_in h_out hUtU
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have hnk_pos : (0 : ℝ) < (n : ℝ) * ((k - 1 : ℕ) : ℝ) := mul_pos hn_real_pos hk1_pos
  have hden_pos : 0 < C_scale * (n : ℝ) * ((k - 1 : ℕ) : ℝ) := by
    rw [mul_assoc]; exact mul_pos hC hnk_pos
  have hle : (C_scale * (n : ℝ) * ((k - 1 : ℕ) : ℝ)) *
      P.real {p | C_scale * (n : ℝ) * ((k - 1 : ℕ) : ℝ) ≤ f p} ≤
      (n : ℝ) * ((k - 1 : ℕ) : ℝ) := hmarkov.trans hint_le
  refine ((le_div_iff₀' hden_pos).mpr hle).trans_eq ?_
  field_simp [hC.ne', hn_real_pos.ne', hk1_pos.ne']

end SecondMomentMarkov

/-! ### 5. Combined Finite-`n` Davis–Kahan and Procrustes Bound -/

section DavisKahanCombined

/-- Combined finite-`n` Davis–Kahan + Orthogonal Procrustes bound: if `V` spans an invariant
subspace of `A` with eigenvalues in `[lamStar - τ, lamStar + τ]` and all other eigenvalues of `A`
avoid `(lamStar - ε, lamStar + ε)` (with `0 < τ < ε`), while `B * U = lamStar • U` with
`Uᵀ * U = 1`, then there exists an orthogonal matrix `Q` such that
`‖V * Q - U‖_F ≤ √2 * ‖(A - B) * U‖_F / ε`. -/
theorem exists_orthogonal_mul_sub_le_of_spectral_gap {n k : ℕ} (_hk : 2 ≤ k)
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {U V : Matrix (Fin n) (Fin (k - 1)) ℝ} {lamStar : ℝ}
    (hUtU : Uᵀ * U = 1) (hBU : B * U = lamStar • U)
    (hVtV : Vᵀ * V = 1) (idx : Fin (k - 1) ↪ Fin n)
    (hAV : A * V = V * Matrix.diagonal (fun j ↦ hA.eigenvalues (idx j)))
    {τ ε : ℝ} (hτ : 0 < τ) (hτε : τ < ε)
    (h_in : ∀ j : Fin (k - 1), hA.eigenvalues (idx j) ∈ Set.Icc (lamStar - τ) (lamStar + τ))
    (h_out : ∀ i : Fin n, i ∉ Set.range idx →
      hA.eigenvalues i ∉ Set.Ioo (lamStar - ε) (lamStar + ε)) :
    ∃ Q : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ,
      Qᵀ * Q = 1 ∧ ‖V * Q - U‖ ≤ Real.sqrt 2 * ‖(A - B) * U‖ / ε := by
  have hε : 0 < ε := hτ.trans hτε
  have hδ : 0 < ε - τ := sub_pos.mpr hτε
  have h_out' : ∀ i : Fin n, i ∉ Set.range idx →
      hA.eigenvalues i ∉ Set.Ioo ((lamStar - τ) - (ε - τ)) ((lamStar + τ) + (ε - τ)) := by
    intro i hi
    simpa [sub_sub_sub_cancel_right, add_sub_cancel] using h_out i hi
  obtain ⟨F₁, hF₁, hAF₁, _, hVF₁⟩ :=
    eigenspace_complement_of_invariant_gap hA hVtV idx hAV hδ h_in h_out'
  obtain ⟨Q, hQtQ, _, hVQ⟩ := orthogonalProcrustes_davisKahan_bound hUtU hVtV hVF₁
  let Λ₀ : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ := Matrix.diagonal (fun _ ↦ lamStar)
  have hΛ₀ : Λ₀.IsHermitian := by
    ext i j
    simp only [Λ₀, conjTranspose_apply, star_trivial, diagonal_apply]
    split_ifs with h₁ h₂ <;> simp_all
  have hΛ₀_eig (c : Fin (k - 1)) : hΛ₀.eigenvalues c = lamStar := by
    have hdiag := hΛ₀.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at hdiag
    let W : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ := hΛ₀.eigenvectorUnitary
    have hW : star W * W = 1 := Unitary.coe_star_mul_self hΛ₀.eigenvectorUnitary
    have hΛ_smul : Λ₀ = lamStar • (1 : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ) := by
      ext i j; simp [Λ₀, diagonal_apply, Matrix.one_apply]
    have hLHS : star W * Λ₀ * W = lamStar • (1 : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ) := by
      rw [hΛ_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hW]
    change star W * Λ₀ * W = _ at hdiag
    rw [hLHS] at hdiag
    have hcc := congrFun (congrFun hdiag c) c
    simpa [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] using hcc.symm
  have hBU_diag : B * U = U * Λ₀ := by
    rw [hBU]
    ext i j
    simp [Λ₀, Matrix.mul_diagonal, mul_comm]
  have hDK := davisKahan_frobenius_repaired hA (fun c ↦ hA.eigenvalues c.1) hΛ₀ hF₁ hBU_diag
    hAF₁ hε (fun c ↦ by simp [hΛ₀_eig c]) (fun c ↦ h_out c.1 c.2)
  refine ⟨Q, hQtQ, hVQ.trans ?_⟩
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hDK (Real.sqrt_nonneg 2)

end DavisKahanCombined

end Papers.arxiv_2508_00893
