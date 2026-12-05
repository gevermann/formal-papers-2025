module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miha Rot, Žiga Vaupotič, Andrej
   Kolar-Požun, Gregor Kosec, "Adaptive hyperviscosity stabilisation for the RBF-FD method in
   solving advection-dominated transport equations", arXiv:2510.18772,
   https://arxiv.org/abs/2510.18772, DOI: https://doi.org/10.1016/j.jcp.2026.114828. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.ErrorBounds
public import Papers.arxiv_2510_18772.SpatialDiscretization

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Discrete RBF-FD $h^{-2\alpha}$ Scaling, Inverse Inequality, and Spectral Conditioning

Formalization under standard Lean axioms of the homothetic $h^{-2\alpha}$ entry and operator-norm
scaling of polyharmonic spline RBF-FD iterated-Laplacian differentiation matrices
$D_h^{\mathrm{hip}}$, the scattered-stencil Schur discrete inverse inequality, structural constant
singularity of un-anchored $D_h^{\mathrm{hip}}$, Dirichlet-anchored $O(h^{-2\alpha})$ /
$\Omega(h^{-2\alpha})$ condition-number bounds and effective non-kernel ratio, and the 1D cubic-PHS
non-vacuity witness for Miha Rot, Žiga Vaupotič, Andrej Kolar-Požun, and Gregor Kosec,
*Adaptive hyperviscosity stabilisation for the RBF-FD method in solving advection-dominated
transport equations* (`arXiv:2510.18772`, Subsection 3.2, lines 422–438).

## Main declarations

- `rbffdMatrix_iteratedLaplacian_homothety_apply`, `rbffdMatrix_iteratedLaplacian_global_homothety`,
  `opNorm_rbffdMatrix_iteratedLaplacian_global_homothety`,
  `opNorm_rbffdMatrix_iteratedLaplacian_le`,
  `discreteL2Norm_rbffdMatrix_iteratedLaplacian_sub_le`.
- `rbffdMatrix_iteratedLaplacian_mulVec_const_eq_zero`, `not_isUnit_rbffdMatrix_iteratedLaplacian`.
- `dirichletInteriorMatrix`, `isUnit_dirichletModifiedMatrix_iff_dirichletInteriorMatrix`,
  `opNorm_dirichletInteriorMatrix_le`,
  `l2CondNumber_dirichletInteriorMatrix_global_homothety`,
  `opNorm_dirichletInteriorMatrix_iteratedLaplacian_le`,
  `l2CondNumber_dirichletInteriorMatrix_iteratedLaplacian_le`,
  `l2CondNumber_dirichletModifiedMatrix_iteratedLaplacian_le`,
  `l2CondNumber_dirichletInteriorMatrix_ge_inv_pow_of_low_high_modes`,
  `l2CondNumber_dirichletModifiedMatrix_iteratedLaplacian_ge`,
  `effectiveCondRatio_rbffdMatrix_iteratedLaplacian_ge`.
- `rbffdMatrix_iteratedLaplacian_cubic_witness`.

## Source correspondence

- `adaptiveHyperviscosity.tex` (`arXiv:2510.18772`):
  Subsection 3.2 discrete RBF-FD inverse inequality (lines 422–426) and $h^{-2\alpha}$
  conditioning of $D_h^{\mathrm{hip}}$ (line 437).
-/

public section

namespace Papers.arxiv_2510_18772

open Filter Function InnerProductSpace Laplacian RadialBasis Set
open scoped InnerProductSpace Matrix Pointwise Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma even_pow_nonneg (a : ℝ) (α : ℕ) : 0 ≤ a ^ (2 * α) := by
  rw [pow_mul]; exact pow_nonneg (sq_nonneg a) α

private lemma iterLap_homothety_eq {d α : ℕ} {h : ℝ} (hh : h ≠ 0)
    (x_c : Euc d) (f : Euc d → ℝ) (y : Euc d) :
    iteratedLaplacian α f (x_c + h • y) =
      (h⁻¹) ^ (2 * α) * iteratedLaplacian α (fun z ↦ f (x_c + h • z)) y := by
  have h1 := congrFun (iteratedLaplacian_comp_smul_right α h (fun z ↦ f (z + x_c))) y
  have h2 := congrFun (iteratedLaplacian_comp_add_right α f x_c) (h • y)
  have hscale : iteratedLaplacian α (fun z ↦ f (x_c + h • z)) y =
      h ^ (2 * α) * iteratedLaplacian α f (x_c + h • y) := by
    simpa [add_comm x_c, smul_eq_mul] using h1.trans (congrArg (h ^ (2 * α) • ·) h2)
  rw [hscale, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hh, one_pow, one_mul]

private lemma opNorm_toEuclideanCLM_le_sqrt_row_col_sum {ν : Type*} [Fintype ν] [DecidableEq ν]
    {A : Matrix ν ν ℝ} {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hrow : ∀ j : ν, ∑ i : ν, |A j i| ≤ R) (hcol : ∀ i : ν, ∑ j : ν, |A j i| ≤ C) :
    ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) A‖ ≤ Real.sqrt (R * C) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  have hrow_sq : ∀ j : ν, ((Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) A v) j) ^ 2 ≤
      R * ∑ i : ν, |A j i| * (v i) ^ 2 := fun j ↦ by
    rw [Matrix.toEuclideanCLM_apply_apply, ← sq_abs]
    have habs : |∑ i : ν, A j i * v i| ≤
        ∑ i : ν, Real.sqrt |A j i| * (Real.sqrt |A j i| * |v i|) :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq <| Finset.sum_congr rfl fun i _ ↦ by
        rw [abs_mul, ← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i ↦ Real.sqrt |A j i|) (fun i ↦ Real.sqrt |A j i| * |v i|)
    simp_rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs] at hcs
    exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans (hcs.trans (mul_le_mul_of_nonneg_right
      (hrow j) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))))
  have hsum_sq : ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) A v‖ ^ 2 ≤
      (Real.sqrt (R * C) * ‖v‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (mul_nonneg hR hC), PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
    calc (∑ j : ν, (Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) A v j) ^ 2)
        ≤ ∑ j : ν, R * ∑ i : ν, |A j i| * (v i) ^ 2 := Finset.sum_le_sum fun j _ ↦ hrow_sq j
      _ = R * ∑ i : ν, (∑ j : ν, |A j i|) * (v i) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
      _ ≤ R * ∑ i : ν, C * (v i) ^ 2 := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hcol i) (sq_nonneg _)) hR
      _ = R * C * ∑ i : ν, (v i) ^ 2 := by rw [← Finset.mul_sum, mul_assoc]
  exact le_of_sq_le_sq hsum_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v))

private lemma sum_univ_dite_mem_eq {ν : Type*} [Fintype ν] [DecidableEq ν]
    (s : Finset ν) (g : s → ℝ) :
    (∑ i : ν, if hi : i ∈ s then g ⟨i, hi⟩ else 0) = ∑ r : s, g r := by
  rw [← Finset.sum_subset (Finset.subset_univ s) fun i _ his ↦ by simp [his], ← Finset.sum_attach s]
  exact Finset.sum_congr rfl fun r _ ↦ by simp [r.2]

private lemma sum_univ_notMem_eq {ν : Type*} [Fintype ν] [DecidableEq ν] (B : Finset ν)
    (f : ν → ℝ) : (∑ i : {x // x ∉ B}, f i.1) = ∑ i ∈ Bᶜ, f i :=
  (Finset.sum_subtype Bᶜ (p := (· ∉ B)) (fun _ ↦ by simp) f).symm

private lemma sum_univ_split_finset {ν : Type*} [Fintype ν] [DecidableEq ν] (B : Finset ν)
    (f : ν → ℝ) : (∑ i ∈ B, f i) + (∑ i : {x // x ∉ B}, f i.1) = ∑ i : ν, f i := by
  rw [sum_univ_notMem_eq, Finset.sum_add_sum_compl]

private lemma isUnit_smul_of_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {a : ℝ} (ha : a ≠ 0) {M : Matrix n n ℝ} (hM : IsUnit M) : IsUnit (a • M) := by
  obtain ⟨u, rfl⟩ := hM
  exact ⟨⟨a • u.val, a⁻¹ • u.inv,
    by rw [smul_mul_smul_comm, mul_inv_cancel₀ ha, one_smul, u.val_inv],
    by rw [smul_mul_smul_comm, inv_mul_cancel₀ ha, one_smul, u.inv_val]⟩, rfl⟩

section HomothetySchurAndConditioning

variable {d k deg α : ℕ} {ν : Type*} [Fintype ν] [Nonempty ν] [DecidableEq ν]

private lemma rbffd_iterLap_apply {X : ν → Euc d} (hX : Injective X) (S : ν → Finset ν) (j i : ν) :
    rbffdMatrix d k deg X S (nearestNode X) (iteratedLaplacian α) j i =
      if hi : i ∈ S j then
        iteratedLaplacian α (phsCardinalBasis d k deg (fun r : S j ↦ X r.1) ⟨i, hi⟩) (X j)
      else 0 :=
  rbffdMatrix_apply_nearestNode_of_local hX S
    (fun _ _ hfg ↦ (iteratedLaplacian_congr_nhds α hfg).eq_of_nhds)
    (by rw [iteratedLaplacian_zero_fun]; rfl) i

/-- **Local homothetic entry scaling of the RBF-FD $\Delta^\alpha$ matrix** by $h^{-2\alpha}$. -/
theorem rbffdMatrix_iteratedLaplacian_homothety_apply (hk : Odd k)
    {X : ν → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X) (S : ν → Finset ν) {h : ℝ}
    (hh : h ≠ 0) {j : ν} {xHat : S j → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (phsSaddleMatrix d k deg xHat)) (hhom : ∀ r : S j, X r.1 = X j + h • xHat r)
    (i : ν) : rbffdMatrix d k deg X S (nearestNode X) (iteratedLaplacian α) j i =
      if hi : i ∈ S j then
        (h⁻¹) ^ (2 * α) * iteratedLaplacian α (phsCardinalBasis d k deg xHat ⟨i, hi⟩) 0
      else 0 := by
  rw [rbffd_iterLap_apply hX S j i]; split_ifs with hi
  · have hcard :
        (fun z ↦ phsCardinalBasis d k deg (fun r : S j ↦ X r.1) ⟨i, hi⟩ (X j + h • z)) =
          phsCardinalBasis d k deg xHat ⟨i, hi⟩ := by
      ext z; rw [funext hhom, phsCardinalBasis_homothety hk hh (X j) hunit ⟨i, hi⟩ z]
    simpa [hcard] using iterLap_homothety_eq (α := α) hh (X j)
      (phsCardinalBasis d k deg (fun r : S j ↦ X r.1) ⟨i, hi⟩) 0
  · rfl

/-- **Global homothetic scaling of the RBF-FD $\Delta^\alpha$ matrix** by $h^{-2\alpha}$. -/
theorem rbffdMatrix_iteratedLaplacian_global_homothety (hk : Odd k)
    (x₀ : EuclideanSpace ℝ (Fin d)) {XHat : ν → EuclideanSpace ℝ (Fin d)}
    (hXHat : Function.Injective XHat) (S : ν → Finset ν)
    (hunit : ∀ j : ν, IsUnit (phsSaddleMatrix d k deg (fun r : S j ↦ XHat r.1)))
    {h : ℝ} (hh : h ≠ 0) :
    rbffdMatrix d k deg (fun i ↦ x₀ + h • XHat i) S (nearestNode (fun i ↦ x₀ + h • XHat i))
        (iteratedLaplacian α) =
      ((h⁻¹) ^ (2 * α)) • rbffdMatrix d k deg XHat S (nearestNode XHat) (iteratedLaplacian α) := by
  let X_h : ν → Euc d := fun i ↦ x₀ + h • XHat i
  have hXh : Injective X_h := fun a b hab ↦ hXHat (smul_right_injective _ hh (add_left_cancel hab))
  ext j i; rw [Matrix.smul_apply, smul_eq_mul, rbffd_iterLap_apply hXh S j i,
    rbffd_iterLap_apply hXHat S j i]; split_ifs with hi
  · have hcard :
        (fun z ↦ phsCardinalBasis d k deg (fun r : S j ↦ X_h r.1) ⟨i, hi⟩ (x₀ + h • z)) =
          phsCardinalBasis d k deg (fun r : S j ↦ XHat r.1) ⟨i, hi⟩ :=
      funext fun z ↦ phsCardinalBasis_homothety hk hh x₀ (hunit j) ⟨i, hi⟩ z
    simpa [X_h, hcard] using iterLap_homothety_eq (α := α) hh x₀
      (phsCardinalBasis d k deg (fun r : S j ↦ X_h r.1) ⟨i, hi⟩) (XHat j)
  · simp

/-- **Euclidean operator-norm $h^{-2\alpha}$ scaling of $D_h^{\mathrm{hip}}$**. -/
theorem opNorm_rbffdMatrix_iteratedLaplacian_global_homothety (hk : Odd k)
    (x₀ : EuclideanSpace ℝ (Fin d)) {XHat : ν → EuclideanSpace ℝ (Fin d)}
    (hXHat : Function.Injective XHat) (S : ν → Finset ν)
    (hunit : ∀ j : ν, IsUnit (phsSaddleMatrix d k deg (fun r : S j ↦ XHat r.1)))
    {h : ℝ} (hh : h ≠ 0) :
    ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ)
        (rbffdMatrix d k deg (fun i ↦ x₀ + h • XHat i) S (nearestNode (fun i ↦ x₀ + h • XHat i))
          (iteratedLaplacian α))‖ =
      (h⁻¹) ^ (2 * α) * ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ)
        (rbffdMatrix d k deg XHat S (nearestNode XHat) (iteratedLaplacian α))‖ := by
  rw [rbffdMatrix_iteratedLaplacian_global_homothety hk x₀ hXHat S hunit hh, map_smul, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (even_pow_nonneg h⁻¹ α)]

private lemma opNorm_of_sparse_stencil_le {D : Matrix ν ν ℝ} {S : ν → Finset ν}
    {a : ∀ j : ν, S j → ℝ} {s_h M_row M_col : ℝ} (hsh : 0 ≤ s_h)
    (hD : ∀ j i : ν, D j i = if hi : i ∈ S j then s_h * a j ⟨i, hi⟩ else 0)
    (hrow_a : ∀ j : ν, ∑ r : S j, |a j r| ≤ M_row)
    (hcol_mult : ∀ i : ν, ((Finset.univ.filter fun j : ν ↦ i ∈ S j).card : ℝ) ≤ M_col) :
    ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) D‖ ≤ Real.sqrt M_col * M_row * s_h := by
  obtain ⟨j₀⟩ := (inferInstance : Nonempty ν)
  have hM_row : 0 ≤ M_row := (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (hrow_a j₀)
  have hM_col : 0 ≤ M_col := (Nat.cast_nonneg _).trans (hcol_mult j₀)
  have hentry : ∀ j i : ν, |D j i| = if hi : i ∈ S j then s_h * |a j ⟨i, hi⟩| else 0 :=
    fun j i ↦ by
      rw [hD j i]; split_ifs with hi
      · rw [abs_mul, abs_of_nonneg hsh]
      · exact abs_zero
  have hrow : ∀ j : ν, ∑ i : ν, |D j i| ≤ M_row * s_h := fun j ↦ by
    simp_rw [hentry j]; rw [sum_univ_dite_mem_eq (S j) (fun r ↦ s_h * |a j r|), ← Finset.mul_sum,
      mul_comm s_h]; exact mul_le_mul_of_nonneg_right (hrow_a j) hsh
  have hcol : ∀ i : ν, ∑ j : ν, |D j i| ≤ M_col * (M_row * s_h) := fun i ↦ by
    have hpt : ∀ j : ν, |D j i| ≤ if i ∈ S j then M_row * s_h else 0 := fun j ↦ by
      rw [hentry j]; split_ifs with hi
      · exact (mul_le_mul_of_nonneg_left ((Finset.single_le_sum (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ (⟨i, hi⟩ : S j))).trans (hrow_a j)) hsh).trans_eq (mul_comm _ _)
      · exact le_rfl
    refine (Finset.sum_le_sum fun j _ ↦ hpt j).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hcol_mult i) (mul_nonneg hM_row hsh)
  refine (opNorm_toEuclideanCLM_le_sqrt_row_col_sum (mul_nonneg hM_row hsh)
    (mul_nonneg hM_col (mul_nonneg hM_row hsh)) hrow hcol).trans_eq ?_
  rw [show (M_row * s_h) * (M_col * (M_row * s_h)) = M_col * (M_row * s_h) ^ 2 by ring,
    Real.sqrt_mul hM_col, Real.sqrt_sq (mul_nonneg hM_row hsh), ← mul_assoc]

/-- **Scattered-stencil Schur operator-norm bound** for the RBF-FD $\Delta^\alpha$ matrix. -/
theorem opNorm_rbffdMatrix_iteratedLaplacian_le (hk : Odd k) {X : ν → EuclideanSpace ℝ (Fin d)}
    (hX : Function.Injective X) (S : ν → Finset ν) {h : ℝ} (hh : h ≠ 0)
    {xHat : ∀ j : ν, S j → EuclideanSpace ℝ (Fin d)}
    (hunit : ∀ j : ν, IsUnit (phsSaddleMatrix d k deg (xHat j)))
    (hhom : ∀ (j : ν) (r : S j), X r.1 = X j + h • xHat j r) {M_row M_col : ℝ}
    (hrow_card :
      ∀ j : ν, ∑ r : S j, |iteratedLaplacian α (phsCardinalBasis d k deg (xHat j) r) 0| ≤ M_row)
    (hcol_mult : ∀ i : ν, ((Finset.univ.filter fun j : ν ↦ i ∈ S j).card : ℝ) ≤ M_col) :
    ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ)
        (rbffdMatrix d k deg X S (nearestNode X) (iteratedLaplacian α))‖ ≤
      Real.sqrt M_col * M_row * (h⁻¹) ^ (2 * α) :=
  opNorm_of_sparse_stencil_le (even_pow_nonneg h⁻¹ α)
    (fun j i ↦ rbffdMatrix_iteratedLaplacian_homothety_apply hk hX S hh (hunit j) (hhom j) i)
    hrow_card hcol_mult

/-- **Discrete RBF-FD inverse inequality** on homothetic scattered stencils. -/
theorem discreteL2Norm_rbffdMatrix_iteratedLaplacian_sub_le {volΩ : ℝ} (hvol : 0 ≤ volΩ)
    (hk : Odd k) {X : ν → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (S : ν → Finset ν) {h : ℝ} (hh : h ≠ 0) {xHat : ∀ j : ν, S j → EuclideanSpace ℝ (Fin d)}
    (hunit : ∀ j : ν, IsUnit (phsSaddleMatrix d k deg (xHat j)))
    (hhom : ∀ (j : ν) (r : S j), X r.1 = X j + h • xHat j r) {M_row M_col : ℝ}
    (hrow_card :
      ∀ j : ν, ∑ r : S j, |iteratedLaplacian α (phsCardinalBasis d k deg (xHat j) r) 0| ≤ M_row)
    (hcol_mult : ∀ i : ν, ((Finset.univ.filter fun j : ν ↦ i ∈ S j).card : ℝ) ≤ M_col)
    (u_h v_interp : ν → ℝ) :
    let D_hip := rbffdMatrix d k deg X S (nearestNode X) (iteratedLaplacian α)
    discreteL2Norm volΩ (D_hip *ᵥ u_h - D_hip *ᵥ v_interp) ≤
      (Real.sqrt M_col * M_row) * (h⁻¹) ^ (2 * α) * discreteL2Norm volΩ (u_h - v_interp) := by
  intro D_hip; rw [← Matrix.mulVec_sub]
  exact (discreteL2Norm_mulVec_le_opNorm_mul hvol D_hip (u_h - v_interp)).trans
    (mul_le_mul_of_nonneg_right
      (opNorm_rbffdMatrix_iteratedLaplacian_le hk hX S hh hunit hhom hrow_card hcol_mult)
      (discreteL2Norm_nonneg volΩ _))

/-! ### 2. Structural Kernel Singularity and Dirichlet-Anchored $h^{-2\alpha}$ Conditioning -/

private lemma iteratedLaplacian_finset_sum_nhds {d α : ℕ} {ι : Type*}
    (s : Finset ι) {f : ι → Euc d → ℝ} {x : Euc d}
    (hf : ∀ r ∈ s, ContDiffAt ℝ (2 * α : ℕ) (f r) x) :
    iteratedLaplacian α (∑ r ∈ s, f r) x = ∑ r ∈ s, iteratedLaplacian α (f r) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iteratedLaplacian_zero_fun]
  | insert a t ha ih =>
    have ha_cd := hf a (Finset.mem_insert_self a t)
    have ht_cd : ContDiffAt ℝ (2 * α : ℕ) (∑ r ∈ t, f r) x := by
      rw [show (∑ r ∈ t, f r) = fun y ↦ ∑ r ∈ t, f r y by ext y; simp]
      exact ContDiffAt.sum fun r hr ↦ hf r (Finset.mem_insert_of_mem hr)
    rw [Finset.sum_insert ha, (iteratedLaplacian_add_nhds (m := α) ha_cd ht_cd).eq_of_nhds,
      Pi.add_apply, ih fun r hr ↦ hf r (Finset.mem_insert_of_mem hr), Finset.sum_insert ha]

/-- **Constant-mode annihilation of un-anchored $D_h^{\mathrm{hip}}$** ($1 \le \alpha$,
$2\alpha < k$ odd): because constants lie in $\Pi_{\mathrm{deg}}(\mathbb{R}^d)$, local PHS
cardinal functions form a partition of unity around each node $X_j$ and
$(D_h^{\mathrm{hip}} \mathbf{c})_j = \Delta^\alpha(c)(X_j) = 0$. -/
theorem rbffdMatrix_iteratedLaplacian_mulVec_const_eq_zero (hk : Odd k) (hα : 1 ≤ α)
    (hαk : 2 * α < k) {X : ν → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (S : ν → Finset ν)
    (hunit : ∀ j : ν, IsUnit (phsSaddleMatrix d k deg (fun r : S j ↦ X r.1))) (c : ℝ) :
    rbffdMatrix d k deg X S (nearestNode X) (iteratedLaplacian α) *ᵥ (fun _ ↦ c) = 0 := by
  ext j
  rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
  have hrow : ∀ i : ν,
      rbffdMatrix d k deg X S (nearestNode X) (iteratedLaplacian α) j i * c =
        if hi : i ∈ S j then
          c * iteratedLaplacian α (phsCardinalBasis d k deg (fun r : S j ↦ X r.1) ⟨i, hi⟩) (X j)
        else 0 := fun i ↦ by
    rw [rbffd_iterLap_apply hX S j i]; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun i _ ↦ hrow i, sum_univ_dite_mem_eq (S j)
    (fun r ↦ c * iteratedLaplacian α (phsCardinalBasis d k deg (fun s : S j ↦ X s.1) r) (X j))]
  let fsum : S j → Euc d → ℝ := fun r z ↦ c * phsCardinalBasis d k deg (fun s : S j ↦ X s.1) r z
  have hcd : ∀ r : S j, ContDiffAt ℝ (2 * α : ℕ) (fsum r) (X j) := fun r ↦
    ((contDiff_phsCardinalBasis_of_odd hk (fun s : S j ↦ X s.1) r).of_le
      (by exact_mod_cast (by omega : 2 * α ≤ k - 1))).contDiffAt.const_smul c
  have heq : (∑ r : S j, fsum r) = fun _ ↦ c := by
    ext z; simp only [fsum, Finset.sum_apply, ← Finset.mul_sum]
    rw [sum_phsCardinalBasis_eq_one (hunit j) z, mul_one]
  have hlin := iteratedLaplacian_finset_sum_nhds (Finset.univ : Finset (S j))
    (fun r _ ↦ hcd r)
  have h0 : iteratedLaplacian α (fun _ : Euc d ↦ c) (X j) = 0 := by
    rw [iteratedLaplacian_const hα c]; rfl
  calc ∑ r : S j, c * iteratedLaplacian α
        (phsCardinalBasis d k deg (fun s : S j ↦ X s.1) r) (X j)
      = ∑ r : S j, iteratedLaplacian α (fsum r) (X j) := Finset.sum_congr rfl fun r _ ↦
          ((iteratedLaplacian_smul_nhds (m := α) c
            ((contDiff_phsCardinalBasis_of_odd hk (fun s : S j ↦ X s.1) r).of_le
              (by exact_mod_cast (by omega : 2 * α ≤ k - 1))).contDiffAt).eq_of_nhds).symm
    _ = iteratedLaplacian α (∑ r : S j, fsum r) (X j) := hlin.symm
    _ = iteratedLaplacian α (fun _ : Euc d ↦ c) (X j) := by rw [heq]
    _ = 0 := h0

/-- **Unconditional singularity of un-anchored $D_h^{\mathrm{hip}}$** ($1 \le \alpha$,
$2\alpha < k$ odd) on every nonempty node set `ν`: $D_h^{\mathrm{hip}}$ is never invertible because
it annihilates constant vectors (`dirichletModifiedMatrix` or `ker`-orthogonal restriction is
required for `Matrix.l2CondNumber`). -/
theorem not_isUnit_rbffdMatrix_iteratedLaplacian (hk : Odd k) (hα : 1 ≤ α) (hαk : 2 * α < k)
    {X : ν → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X) (S : ν → Finset ν)
    (hunit : ∀ j : ν, IsUnit (phsSaddleMatrix d k deg (fun r : S j ↦ X r.1))) :
    ¬ IsUnit (rbffdMatrix d k deg X S (nearestNode X) (iteratedLaplacian α)) := fun hD ↦ by
  let D := rbffdMatrix d k deg X S (nearestNode X) (iteratedLaplacian α)
  have h1 : D *ᵥ (fun _ : ν ↦ (1 : ℝ)) = 0 :=
    rbffdMatrix_iteratedLaplacian_mulVec_const_eq_zero hk hα hαk hX S hunit 1
  have hinv := congrArg (D⁻¹ *ᵥ ·) h1
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul D (D.isUnit_iff_isUnit_det.mp hD),
    Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
  obtain ⟨j₀⟩ := (inferInstance : Nonempty ν)
  exact one_ne_zero (congrFun hinv j₀)

end HomothetySchurAndConditioning

section DirichletInteriorAndBlockNorms
variable {ν : Type*}

/-- Interior principal submatrix $A_{\mathrm{int}}$ of `A : Matrix ν ν ℝ` on non-Dirichlet nodes
`{x // x ∉ B}` (`SpatialDiscretization.lean`). -/
def dirichletInteriorMatrix (B : Finset ν) (A : Matrix ν ν ℝ) :
    Matrix {x // x ∉ B} {x // x ∉ B} ℝ :=
  A.submatrix Subtype.val Subtype.val

theorem dirichletInteriorMatrix_def (B : Finset ν) (A : Matrix ν ν ℝ) :
    dirichletInteriorMatrix B A = A.submatrix Subtype.val Subtype.val := by rfl

@[simp, grind =] theorem dirichletInteriorMatrix_apply (B : Finset ν) (A : Matrix ν ν ℝ)
    (i j : {x // x ∉ B}) : dirichletInteriorMatrix B A i j = A i.1 j.1 := by rfl

@[simp, grind =] theorem dirichletInteriorMatrix_smul (B : Finset ν) (s : ℝ)
    (A : Matrix ν ν ℝ) :
    dirichletInteriorMatrix B (s • A) = s • dirichletInteriorMatrix B A := by ext i j; rfl

variable [Fintype ν] [DecidableEq ν]

/-- Nonsingularity of `dirichletModifiedMatrix B A` reduces to nonsingularity of
`dirichletInteriorMatrix B A`. -/
theorem isUnit_dirichletModifiedMatrix_iff_dirichletInteriorMatrix (B : Finset ν)
    (A : Matrix ν ν ℝ) :
    IsUnit (dirichletModifiedMatrix B A) ↔ IsUnit (dirichletInteriorMatrix B A) :=
  isUnit_dirichletModifiedMatrix_iff B A

private lemma dirichletModifiedMatrix_mulVec_of_mem_val (B : Finset ν) (A : Matrix ν ν ℝ)
    (w : ν → ℝ) {i : ν} (hi : i ∈ B) :
    (dirichletModifiedMatrix B A *ᵥ w) i = w i := by
  simp only [Matrix.mulVec, dotProduct, dirichletModifiedMatrix_apply, hi, true_or, ↓reduceIte,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]

private lemma dirichletModifiedMatrix_mulVec_of_notMem_val (B : Finset ν) (A : Matrix ν ν ℝ)
    (w : ν → ℝ) (i : {x // x ∉ B}) :
    (dirichletModifiedMatrix B A *ᵥ w) i.1 =
      (dirichletInteriorMatrix B A *ᵥ fun j : {x // x ∉ B} ↦ w j.1) i := by
  simp only [Matrix.mulVec, dotProduct, dirichletInteriorMatrix_apply]
  rw [← sum_univ_split_finset B fun j ↦ dirichletModifiedMatrix B A i.1 j * w j]
  have hB : ∑ j ∈ B, dirichletModifiedMatrix B A i.1 j * w j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hne : i.1 ≠ j := fun h ↦ i.2 (h ▸ hj)
      simp [dirichletModifiedMatrix_apply, hj, hne]
  rw [hB, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hnot : ¬ (i.1 ∈ B ∨ j.1 ∈ B) := by simp [i.2, j.2]
  simp [dirichletModifiedMatrix_apply, hnot]

private lemma dirichletModifiedMatrix_inv_mulVec_eq (B : Finset ν) (A : Matrix ν ν ℝ)
    (hInt : IsUnit (dirichletInteriorMatrix B A)) (w : ν → ℝ) :
    let u : ν → ℝ := fun i ↦ if hi : i ∈ B then w i else
      ((dirichletInteriorMatrix B A)⁻¹ *ᵥ fun j : {x // x ∉ B} ↦ w j.1) ⟨i, hi⟩
    (dirichletModifiedMatrix B A)⁻¹ *ᵥ w = u := by
  intro u
  have hM : IsUnit (dirichletModifiedMatrix B A) :=
    (isUnit_dirichletModifiedMatrix_iff_dirichletInteriorMatrix B A).mpr hInt
  have hMu : dirichletModifiedMatrix B A *ᵥ u = w := by
    ext i; by_cases hi : i ∈ B
    · rw [dirichletModifiedMatrix_mulVec_of_mem_val B A u hi]; simp [u, hi]
    · rw [dirichletModifiedMatrix_mulVec_of_notMem_val B A u ⟨i, hi⟩]
      have hu_I : (fun j : {x // x ∉ B} ↦ u j.1) =
          (dirichletInteriorMatrix B A)⁻¹ *ᵥ fun j : {x // x ∉ B} ↦ w j.1 := by
        ext j; simp [u, j.2]
      rw [hu_I, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((dirichletInteriorMatrix B A).isUnit_iff_isUnit_det.mp hInt),
        Matrix.one_mulVec]
  calc (dirichletModifiedMatrix B A)⁻¹ *ᵥ w
      = (dirichletModifiedMatrix B A)⁻¹ *ᵥ (dirichletModifiedMatrix B A *ᵥ u) := by rw [hMu]
    _ = u := by
        rw [Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ ((dirichletModifiedMatrix B A).isUnit_iff_isUnit_det.mp hM),
          Matrix.one_mulVec]

private lemma norm_sq_dirichletModifiedMatrix_mulVec (B : Finset ν) (A : Matrix ν ν ℝ)
    (w : EuclideanSpace ℝ ν) :
    ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) (dirichletModifiedMatrix B A) w‖ ^ 2 =
      (∑ i ∈ B, w i ^ 2) +
        ‖Matrix.toEuclideanCLM (n := {x // x ∉ B}) (𝕜 := ℝ) (dirichletInteriorMatrix B A)
          ((WithLp.equiv 2 ({x // x ∉ B} → ℝ)).symm fun i ↦ w i.1)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]
  have hL : (∑ i : ν, (Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ)
      (dirichletModifiedMatrix B A) w i) ^ 2) =
      ∑ i : ν, (dirichletModifiedMatrix B A *ᵥ w.ofLp) i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.toEuclideanCLM_apply_apply]; rfl
  have hR : (∑ i : {x // x ∉ B}, (Matrix.toEuclideanCLM (n := {x // x ∉ B}) (𝕜 := ℝ)
      (dirichletInteriorMatrix B A)
      ((WithLp.equiv 2 ({x // x ∉ B} → ℝ)).symm fun j ↦ w j.1) i) ^ 2) =
      ∑ i : {x // x ∉ B},
        (dirichletInteriorMatrix B A *ᵥ fun j : {x // x ∉ B} ↦ w.ofLp j.1) i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.toEuclideanCLM_apply_apply]; rfl
  rw [hL, hR, ← sum_univ_split_finset B fun i ↦ (dirichletModifiedMatrix B A *ᵥ w.ofLp) i ^ 2]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [dirichletModifiedMatrix_mulVec_of_mem_val B A w.ofLp hi]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dirichletModifiedMatrix_mulVec_of_notMem_val B A w.ofLp i]

private lemma norm_sq_dirichletModifiedMatrix_inv_mulVec (B : Finset ν) (A : Matrix ν ν ℝ)
    (hInt : IsUnit (dirichletInteriorMatrix B A)) (w : EuclideanSpace ℝ ν) :
    ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) (dirichletModifiedMatrix B A)⁻¹ w‖ ^ 2 =
      (∑ i ∈ B, w i ^ 2) +
        ‖Matrix.toEuclideanCLM (n := {x // x ∉ B}) (𝕜 := ℝ) (dirichletInteriorMatrix B A)⁻¹
          ((WithLp.equiv 2 ({x // x ∉ B} → ℝ)).symm fun i ↦ w i.1)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]
  have hL : (∑ i : ν, (Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ)
      (dirichletModifiedMatrix B A)⁻¹ w i) ^ 2) =
      ∑ i : ν, ((dirichletModifiedMatrix B A)⁻¹ *ᵥ w.ofLp) i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.toEuclideanCLM_apply_apply]; rfl
  have hR : (∑ i : {x // x ∉ B}, (Matrix.toEuclideanCLM (n := {x // x ∉ B}) (𝕜 := ℝ)
      (dirichletInteriorMatrix B A)⁻¹
      ((WithLp.equiv 2 ({x // x ∉ B} → ℝ)).symm fun j ↦ w j.1) i) ^ 2) =
      ∑ i : {x // x ∉ B},
        ((dirichletInteriorMatrix B A)⁻¹ *ᵥ fun j : {x // x ∉ B} ↦ w.ofLp j.1) i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.toEuclideanCLM_apply_apply]; rfl
  rw [hL, hR, ← sum_univ_split_finset B fun i ↦ ((dirichletModifiedMatrix B A)⁻¹ *ᵥ w.ofLp) i ^ 2]
  have hinv := dirichletModifiedMatrix_inv_mulVec_eq B A hInt w.ofLp
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hpt : ((dirichletModifiedMatrix B A)⁻¹ *ᵥ w.ofLp) i = w.ofLp i := by
      simpa [hi] using congrFun hinv i
    rw [hpt]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpt : ((dirichletModifiedMatrix B A)⁻¹ *ᵥ w.ofLp) i.1 =
        ((dirichletInteriorMatrix B A)⁻¹ *ᵥ fun j : {x // x ∉ B} ↦ w.ofLp j.1) i := by
      simpa [i.2] using congrFun hinv i.1
    rw [hpt]

private lemma norm_sq_euclideanSpace_split (B : Finset ν) (w : EuclideanSpace ℝ ν) :
    ‖w‖ ^ 2 = (∑ i ∈ B, w i ^ 2) +
      ‖(WithLp.equiv 2 ({x // x ∉ B} → ℝ)).symm fun i : {x // x ∉ B} ↦ w i.1‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs, WithLp.equiv_symm_apply]
  rw [← sum_univ_split_finset B fun i ↦ w i ^ 2]

/-- Interior Euclidean operator norm is bounded by full matrix operator norm:
`‖toEuclideanCLM (dirichletInteriorMatrix B A)‖ ≤ ‖toEuclideanCLM A‖`. -/
theorem opNorm_dirichletInteriorMatrix_le (B : Finset ν) (A : Matrix ν ν ℝ) :
    ‖Matrix.toEuclideanCLM (n := {x // x ∉ B}) (𝕜 := ℝ) (dirichletInteriorMatrix B A)‖ ≤
      ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  let w : EuclideanSpace ℝ ν :=
    (WithLp.equiv 2 (ν → ℝ)).symm fun i ↦ if hi : i ∈ B then 0 else v ⟨i, hi⟩
  have hnw : ‖w‖ = ‖v‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_euclideanSpace_split B w]
    have hB0 : ∑ i ∈ B, w i ^ 2 = 0 := Finset.sum_eq_zero fun i hi ↦ by simp [w, hi]
    have hwI : ((WithLp.equiv 2 ({x // x ∉ B} → ℝ)).symm fun i ↦ w i.1) = v := by
      ext i; simp [w, i.2]
    rw [hB0, zero_add, hwI]
  have hnorm_le : ‖Matrix.toEuclideanCLM (n := {x // x ∉ B}) (𝕜 := ℝ)
        (dirichletInteriorMatrix B A) v‖ ≤
      ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) A w‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.toEuclideanCLM_apply_apply]
    have hcomp : ∀ i : {x // x ∉ B},
        (dirichletInteriorMatrix B A *ᵥ v) i = (A *ᵥ w) i.1 := fun i ↦ by
      simp only [Matrix.mulVec, dotProduct, dirichletInteriorMatrix_apply]
      rw [← sum_univ_split_finset B fun j ↦ A i.1 j * w j]
      have hB0 : ∑ j ∈ B, A i.1 j * w j = 0 := Finset.sum_eq_zero fun j hj ↦ by simp [w, hj]
      rw [hB0, zero_add]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [w, j.2]
    calc ∑ i : {x // x ∉ B}, ((dirichletInteriorMatrix B A *ᵥ v) i) ^ 2
        = ∑ i : {x // x ∉ B}, ((A *ᵥ w) i.1) ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hcomp i]
      _ ≤ (∑ i ∈ B, ((A *ᵥ w) i) ^ 2) + ∑ i : {x // x ∉ B}, ((A *ᵥ w) i.1) ^ 2 :=
            le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = ∑ i : ν, ((A *ᵥ w) i) ^ 2 := sum_univ_split_finset B fun i ↦ ((A *ᵥ w) i) ^ 2
  exact hnorm_le.trans
    (((Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) A).le_opNorm w).trans_eq (by rw [hnw]))

/-- Interior operator norm is bounded by Dirichlet-modified operator norm:
`‖toEuclideanCLM (dirichletInteriorMatrix B A)‖ ≤ ‖toEuclideanCLM (dirichletModifiedMatrix B A)‖`.
-/
theorem opNorm_dirichletInteriorMatrix_le_dirichletModifiedMatrix (B : Finset ν)
    (A : Matrix ν ν ℝ) :
    ‖Matrix.toEuclideanCLM (n := {x // x ∉ B}) (𝕜 := ℝ) (dirichletInteriorMatrix B A)‖ ≤
      ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) (dirichletModifiedMatrix B A)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  let w : EuclideanSpace ℝ ν :=
    (WithLp.equiv 2 (ν → ℝ)).symm fun i ↦ if hi : i ∈ B then 0 else v ⟨i, hi⟩
  have hB0 : ∑ i ∈ B, w i ^ 2 = 0 := Finset.sum_eq_zero fun i hi ↦ by simp [w, hi]
  have hw_I : ((WithLp.equiv 2 ({x // x ∉ B} → ℝ)).symm fun i ↦ w i.1) = v := by
    ext i; simp [w, i.2]
  have hmw : ‖Matrix.toEuclideanCLM (n := {x // x ∉ B}) (𝕜 := ℝ)
      (dirichletInteriorMatrix B A) v‖ =
      ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) (dirichletModifiedMatrix B A) w‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_dirichletModifiedMatrix_mulVec, hB0, zero_add, hw_I]
  have hnw : ‖w‖ = ‖v‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_euclideanSpace_split B w, hB0, zero_add, hw_I]
  rw [hmw, ← hnw]
  exact (Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) (dirichletModifiedMatrix B A)).le_opNorm w

/-- Block upper bound for `dirichletModifiedMatrix`:
`‖toEuclideanCLM (dirichletModifiedMatrix B A)‖ ≤
max 1 ‖toEuclideanCLM (dirichletInteriorMatrix B A)‖`. -/
theorem opNorm_dirichletModifiedMatrix_le (B : Finset ν) (A : Matrix ν ν ℝ) :
    ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) (dirichletModifiedMatrix B A)‖ ≤
      max 1 ‖Matrix.toEuclideanCLM (n := {x // x ∉ B}) (𝕜 := ℝ)
        (dirichletInteriorMatrix B A)‖ := by
  let M : ℝ := max 1 ‖Matrix.toEuclideanCLM (n := {x // x ∉ B}) (𝕜 := ℝ)
    (dirichletInteriorMatrix B A)‖
  have hM : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun w ↦ le_of_sq_le_sq ?_ (mul_nonneg hM
    (norm_nonneg w))
  let w_I : EuclideanSpace ℝ {x // x ∉ B} :=
    (WithLp.equiv 2 ({x // x ∉ B} → ℝ)).symm fun i ↦ w i.1
  have h1 : (∑ i ∈ B, w i ^ 2) ≤ M ^ 2 * (∑ i ∈ B, w i ^ 2) :=
    le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (by simpa using pow_le_pow_left₀ zero_le_one (le_max_left 1 _ : 1 ≤ M) 2)
  have h2 : ‖Matrix.toEuclideanCLM (n := {x // x ∉ B}) (𝕜 := ℝ)
      (dirichletInteriorMatrix B A) w_I‖ ^ 2 ≤ M ^ 2 * ‖w_I‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (((Matrix.toEuclideanCLM (n := {x // x ∉ B}) (𝕜 := ℝ)
        (dirichletInteriorMatrix B A)).le_opNorm w_I).trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 _) (norm_nonneg w_I))) 2
  calc ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) (dirichletModifiedMatrix B A) w‖ ^ 2
      = (∑ i ∈ B, w i ^ 2) +
          ‖Matrix.toEuclideanCLM (n := {x // x ∉ B}) (𝕜 := ℝ)
            (dirichletInteriorMatrix B A) w_I‖ ^ 2 := norm_sq_dirichletModifiedMatrix_mulVec B A w
    _ ≤ M ^ 2 * (∑ i ∈ B, w i ^ 2) + M ^ 2 * ‖w_I‖ ^ 2 := add_le_add h1 h2
    _ = (M * ‖w‖) ^ 2 := by rw [mul_pow, norm_sq_euclideanSpace_split B w, mul_add]

/-- When `B.Nonempty`, boundary unit vectors satisfy
`1 ≤ ‖toEuclideanCLM (dirichletModifiedMatrix B A)‖`. -/
theorem one_le_opNorm_dirichletModifiedMatrix {B : Finset ν} (hB : B.Nonempty)
    (A : Matrix ν ν ℝ) :
    1 ≤ ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) (dirichletModifiedMatrix B A)‖ := by
  obtain ⟨b, hb⟩ := hB
  let w : EuclideanSpace ℝ ν := EuclideanSpace.single b 1
  have hw_norm : ‖w‖ = 1 := by simp [w]
  have hw_I : ((WithLp.equiv 2 ({x // x ∉ B} → ℝ)).symm fun i ↦ w i.1) = 0 := by
    ext i; have hne : i.1 ≠ b := fun h ↦ i.2 (h ▸ hb); simp [w, hne]
  have hB1 : ∑ i ∈ B, w i ^ 2 = 1 := by
    rw [Finset.sum_eq_single b]
    · simp [w]
    · intro i _ hne; simp [w, hne]
    · intro hm; exact absurd hb hm
  have hmw_norm :
      ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) (dirichletModifiedMatrix B A) w‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [norm_sq_dirichletModifiedMatrix_mulVec, hB1, hw_I, map_zero, norm_zero, sq, mul_zero,
      add_zero, one_pow]
  have hle := (Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) (dirichletModifiedMatrix B A)).le_opNorm w
  rwa [hw_norm, hmw_norm, mul_one] at hle

/-- Block lower bound on `(dirichletModifiedMatrix B A)⁻¹` from `B.Nonempty`. -/
theorem one_le_opNorm_inv_dirichletModifiedMatrix {B : Finset ν} (hB : B.Nonempty)
    {A : Matrix ν ν ℝ} (hInt : IsUnit (dirichletInteriorMatrix B A)) :
    1 ≤ ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) (dirichletModifiedMatrix B A)⁻¹‖ := by
  obtain ⟨b, hb⟩ := hB
  let w : EuclideanSpace ℝ ν := EuclideanSpace.single b 1
  have hw_norm : ‖w‖ = 1 := by simp [w]
  have hw_I : ((WithLp.equiv 2 ({x // x ∉ B} → ℝ)).symm fun i ↦ w i.1) = 0 := by
    ext i; have hne : i.1 ≠ b := fun h ↦ i.2 (h ▸ hb); simp [w, hne]
  have hB1 : ∑ i ∈ B, w i ^ 2 = 1 := by
    rw [Finset.sum_eq_single b]
    · simp [w]
    · intro i _ hne; simp [w, hne]
    · intro hm; exact absurd hb hm
  have hmw_norm :
      ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) (dirichletModifiedMatrix B A)⁻¹ w‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [norm_sq_dirichletModifiedMatrix_inv_mulVec B A hInt, hB1, hw_I, map_zero, norm_zero, sq,
      mul_zero, add_zero, one_pow]
  have hle := (Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) (dirichletModifiedMatrix B A)⁻¹).le_opNorm w
  rwa [hw_norm, hmw_norm, mul_one] at hle

/-- Inverse interior operator norm is bounded by Dirichlet-modified inverse norm:
`‖toEuclideanCLM (dirichletInteriorMatrix B A)⁻¹‖ ≤
‖toEuclideanCLM (dirichletModifiedMatrix B A)⁻¹‖`. -/
theorem opNorm_inv_dirichletInteriorMatrix_le_inv_dirichletModifiedMatrix (B : Finset ν)
    {A : Matrix ν ν ℝ} (hInt : IsUnit (dirichletInteriorMatrix B A)) :
    ‖Matrix.toEuclideanCLM (n := {x // x ∉ B}) (𝕜 := ℝ) (dirichletInteriorMatrix B A)⁻¹‖ ≤
      ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) (dirichletModifiedMatrix B A)⁻¹‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  let w : EuclideanSpace ℝ ν :=
    (WithLp.equiv 2 (ν → ℝ)).symm fun i ↦ if hi : i ∈ B then 0 else v ⟨i, hi⟩
  have hB0 : ∑ i ∈ B, w i ^ 2 = 0 := Finset.sum_eq_zero fun i hi ↦ by simp [w, hi]
  have hw_I : ((WithLp.equiv 2 ({x // x ∉ B} → ℝ)).symm fun i ↦ w i.1) = v := by
    ext i; simp [w, i.2]
  have hmw : ‖Matrix.toEuclideanCLM (n := {x // x ∉ B}) (𝕜 := ℝ)
      (dirichletInteriorMatrix B A)⁻¹ v‖ =
      ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) (dirichletModifiedMatrix B A)⁻¹ w‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_dirichletModifiedMatrix_inv_mulVec B A hInt, hB0, zero_add, hw_I]
  have hnw : ‖w‖ = ‖v‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_euclideanSpace_split B w, hB0, zero_add, hw_I]
  rw [hmw, ← hnw]
  exact (Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) (dirichletModifiedMatrix B A)⁻¹).le_opNorm w

/-- Inverse block upper bound for `dirichletModifiedMatrix`:
`‖toEuclideanCLM (dirichletModifiedMatrix B A)⁻¹‖ ≤
max 1 ‖toEuclideanCLM (dirichletInteriorMatrix B A)⁻¹‖`. -/
theorem opNorm_inv_dirichletModifiedMatrix_le (B : Finset ν) {A : Matrix ν ν ℝ}
    (hInt : IsUnit (dirichletInteriorMatrix B A)) :
    ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) (dirichletModifiedMatrix B A)⁻¹‖ ≤
      max 1 ‖Matrix.toEuclideanCLM (n := {x // x ∉ B}) (𝕜 := ℝ)
        (dirichletInteriorMatrix B A)⁻¹‖ := by
  let M : ℝ := max 1 ‖Matrix.toEuclideanCLM (n := {x // x ∉ B}) (𝕜 := ℝ)
    (dirichletInteriorMatrix B A)⁻¹‖
  have hM : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun w ↦ le_of_sq_le_sq ?_ (mul_nonneg hM
    (norm_nonneg w))
  let w_I : EuclideanSpace ℝ {x // x ∉ B} :=
    (WithLp.equiv 2 ({x // x ∉ B} → ℝ)).symm fun i ↦ w i.1
  have h1 : (∑ i ∈ B, w i ^ 2) ≤ M ^ 2 * (∑ i ∈ B, w i ^ 2) :=
    le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (by simpa using pow_le_pow_left₀ zero_le_one (le_max_left 1 _ : 1 ≤ M) 2)
  have h2 : ‖Matrix.toEuclideanCLM (n := {x // x ∉ B}) (𝕜 := ℝ)
      (dirichletInteriorMatrix B A)⁻¹ w_I‖ ^ 2 ≤ M ^ 2 * ‖w_I‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (((Matrix.toEuclideanCLM (n := {x // x ∉ B}) (𝕜 := ℝ)
        (dirichletInteriorMatrix B A)⁻¹).le_opNorm w_I).trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 _) (norm_nonneg w_I))) 2
  calc ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) (dirichletModifiedMatrix B A)⁻¹ w‖ ^ 2
      = (∑ i ∈ B, w i ^ 2) +
          ‖Matrix.toEuclideanCLM (n := {x // x ∉ B}) (𝕜 := ℝ)
            (dirichletInteriorMatrix B A)⁻¹ w_I‖ ^ 2 :=
          norm_sq_dirichletModifiedMatrix_inv_mulVec B A hInt w
    _ ≤ M ^ 2 * (∑ i ∈ B, w i ^ 2) + M ^ 2 * ‖w_I‖ ^ 2 := add_le_add h1 h2
    _ = (M * ‖w‖) ^ 2 := by rw [mul_pow, norm_sq_euclideanSpace_split B w, mul_add]

/-- Interior condition number is bounded above by Dirichlet-modified condition number when `IsUnit`.
-/
theorem l2CondNumber_dirichletInteriorMatrix_le_dirichletModifiedMatrix (B : Finset ν)
    {A : Matrix ν ν ℝ} (hInt : IsUnit (dirichletInteriorMatrix B A)) :
    (dirichletInteriorMatrix B A).l2CondNumber ≤ (dirichletModifiedMatrix B A).l2CondNumber := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.l2CondNumber_def, Matrix.l2CondNumber_def, ← Matrix.l2_opNorm_toEuclideanCLM,
    ← Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.l2_opNorm_toEuclideanCLM,
    ← Matrix.l2_opNorm_toEuclideanCLM]
  exact mul_le_mul (opNorm_dirichletInteriorMatrix_le_dirichletModifiedMatrix B A)
    (opNorm_inv_dirichletInteriorMatrix_le_inv_dirichletModifiedMatrix B hInt)
    (norm_nonneg _) (norm_nonneg _)

/-- With nonempty Dirichlet boundary `B`, `‖toEuclideanCLM (dirichletInteriorMatrix B A)‖ ≤
(dirichletModifiedMatrix B A).l2CondNumber`. -/
theorem opNorm_dirichletInteriorMatrix_le_l2CondNumber_dirichletModifiedMatrix {B : Finset ν}
    (hB : B.Nonempty) {A : Matrix ν ν ℝ} (hInt : IsUnit (dirichletInteriorMatrix B A)) :
    ‖Matrix.toEuclideanCLM (n := {x // x ∉ B}) (𝕜 := ℝ) (dirichletInteriorMatrix B A)‖ ≤
      (dirichletModifiedMatrix B A).l2CondNumber := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.l2CondNumber_def, ← Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.l2_opNorm_toEuclideanCLM]
  calc ‖Matrix.toEuclideanCLM (n := {x // x ∉ B}) (𝕜 := ℝ) (dirichletInteriorMatrix B A)‖
      = ‖Matrix.toEuclideanCLM (n := {x // x ∉ B}) (𝕜 := ℝ) (dirichletInteriorMatrix B A)‖ *
          1 := (mul_one _).symm
    _ ≤ ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) (dirichletModifiedMatrix B A)‖ *
          ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) (dirichletModifiedMatrix B A)⁻¹‖ :=
          mul_le_mul (opNorm_dirichletInteriorMatrix_le_dirichletModifiedMatrix B A)
            (one_le_opNorm_inv_dirichletModifiedMatrix hB hInt) zero_le_one (norm_nonneg _)

/-- Upper bound on `(dirichletModifiedMatrix B A).l2CondNumber` via `dirichletInteriorMatrix`. -/
theorem l2CondNumber_dirichletModifiedMatrix_le (B : Finset ν) {A : Matrix ν ν ℝ}
    (hInt : IsUnit (dirichletInteriorMatrix B A)) :
    (dirichletModifiedMatrix B A).l2CondNumber ≤
      max 1 ‖Matrix.toEuclideanCLM (n := {x // x ∉ B}) (𝕜 := ℝ) (dirichletInteriorMatrix B A)‖ *
        max 1 ‖Matrix.toEuclideanCLM (n := {x // x ∉ B}) (𝕜 := ℝ)
          (dirichletInteriorMatrix B A)⁻¹‖ := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.l2CondNumber_def, ← Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.l2_opNorm_toEuclideanCLM]
  exact mul_le_mul (opNorm_dirichletModifiedMatrix_le B A)
    (opNorm_inv_dirichletModifiedMatrix_le B hInt) (norm_nonneg _) (le_trans zero_le_one
      (le_max_left _ _))

end DirichletInteriorAndBlockNorms

section HomothetyConditioning
variable {d k deg α : ℕ} {ν : Type*} [Fintype ν] [Nonempty ν] [DecidableEq ν]

/-- **Homothetic $h^{-2\alpha}$ scaling of `dirichletInteriorMatrix`**: at fixed node count, uniform
rescaling scales `dirichletInteriorMatrix B D_hip` by `(h⁻¹) ^ (2 * α)`. -/
theorem dirichletInteriorMatrix_iteratedLaplacian_global_homothety (hk : Odd k) (B : Finset ν)
    (x₀ : EuclideanSpace ℝ (Fin d)) {XHat : ν → EuclideanSpace ℝ (Fin d)}
    (hXHat : Function.Injective XHat) (S : ν → Finset ν)
    (hunit : ∀ j : ν, IsUnit (phsSaddleMatrix d k deg (fun r : S j ↦ XHat r.1)))
    {h : ℝ} (hh : h ≠ 0) :
    dirichletInteriorMatrix B (rbffdMatrix d k deg (fun i ↦ x₀ + h • XHat i) S
        (nearestNode (fun i ↦ x₀ + h • XHat i)) (iteratedLaplacian α)) =
      ((h⁻¹) ^ (2 * α)) • dirichletInteriorMatrix B
        (rbffdMatrix d k deg XHat S (nearestNode XHat) (iteratedLaplacian α)) := by
  rw [rbffdMatrix_iteratedLaplacian_global_homothety hk x₀ hXHat S hunit hh,
    dirichletInteriorMatrix_smul]

/-- Homothety invariance of nonsingularity for `dirichletInteriorMatrix` and
`dirichletModifiedMatrix`. -/
theorem isUnit_dirichletModifiedMatrix_iteratedLaplacian_global_homothety_iff (hk : Odd k)
    (B : Finset ν) (x₀ : EuclideanSpace ℝ (Fin d)) {XHat : ν → EuclideanSpace ℝ (Fin d)}
    (hXHat : Function.Injective XHat) (S : ν → Finset ν)
    (hunit : ∀ j : ν, IsUnit (phsSaddleMatrix d k deg (fun r : S j ↦ XHat r.1)))
    {h : ℝ} (hh : h ≠ 0) :
    IsUnit (dirichletModifiedMatrix B (rbffdMatrix d k deg (fun i ↦ x₀ + h • XHat i) S
        (nearestNode (fun i ↦ x₀ + h • XHat i)) (iteratedLaplacian α))) ↔
      IsUnit (dirichletModifiedMatrix B
        (rbffdMatrix d k deg XHat S (nearestNode XHat) (iteratedLaplacian α))) := by
  rw [isUnit_dirichletModifiedMatrix_iff_dirichletInteriorMatrix,
    isUnit_dirichletModifiedMatrix_iff_dirichletInteriorMatrix,
    dirichletInteriorMatrix_iteratedLaplacian_global_homothety hk B x₀ hXHat S hunit hh]
  have ha : (h⁻¹) ^ (2 * α) ≠ 0 := pow_ne_zero (2 * α) (inv_ne_zero hh)
  refine ⟨fun hs ↦ ?_, isUnit_smul_of_ne_zero ha⟩
  have h1 := isUnit_smul_of_ne_zero (inv_ne_zero ha) hs
  rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at h1

/-- Under pure uniform global homothety at fixed node count with nonsingular Dirichlet interior
submatrix, `IsUnit` is preserved and `Matrix.l2CondNumber` of `dirichletInteriorMatrix B D_hip` is
scale-invariant. -/
theorem l2CondNumber_dirichletInteriorMatrix_global_homothety (hk : Odd k) (B : Finset ν)
    (x₀ : EuclideanSpace ℝ (Fin d)) {XHat : ν → EuclideanSpace ℝ (Fin d)}
    (hXHat : Function.Injective XHat) (S : ν → Finset ν)
    (hunit : ∀ j : ν, IsUnit (phsSaddleMatrix d k deg (fun r : S j ↦ XHat r.1)))
    {h : ℝ} (hh : h ≠ 0)
    (hD : IsUnit (dirichletInteriorMatrix B
      (rbffdMatrix d k deg XHat S (nearestNode XHat) (iteratedLaplacian α)))) :
    IsUnit (dirichletInteriorMatrix B (rbffdMatrix d k deg (fun i ↦ x₀ + h • XHat i) S
        (nearestNode (fun i ↦ x₀ + h • XHat i)) (iteratedLaplacian α))) ∧
      (dirichletInteriorMatrix B (rbffdMatrix d k deg (fun i ↦ x₀ + h • XHat i) S
          (nearestNode (fun i ↦ x₀ + h • XHat i)) (iteratedLaplacian α))).l2CondNumber =
        (dirichletInteriorMatrix B
          (rbffdMatrix d k deg XHat S (nearestNode XHat) (iteratedLaplacian α))).l2CondNumber := by
  rw [dirichletInteriorMatrix_iteratedLaplacian_global_homothety hk B x₀ hXHat S hunit hh]
  have ha : (h⁻¹) ^ (2 * α) ≠ 0 := pow_ne_zero (2 * α) (inv_ne_zero hh)
  exact ⟨isUnit_smul_of_ne_zero ha hD, Matrix.l2CondNumber_smul_of_ne_zero _ ha⟩

/-- **Scattered-stencil Schur operator-norm bound** for `dirichletInteriorMatrix B D_hip`. -/
theorem opNorm_dirichletInteriorMatrix_iteratedLaplacian_le (hk : Odd k) (B : Finset ν)
    {X : ν → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X) (S : ν → Finset ν) {h : ℝ}
    (hh : h ≠ 0) {xHat : ∀ j : ν, S j → EuclideanSpace ℝ (Fin d)}
    (hunit : ∀ j : ν, IsUnit (phsSaddleMatrix d k deg (xHat j)))
    (hhom : ∀ (j : ν) (r : S j), X r.1 = X j + h • xHat j r) {M_row M_col : ℝ}
    (hrow_card :
      ∀ j : ν, ∑ r : S j, |iteratedLaplacian α (phsCardinalBasis d k deg (xHat j) r) 0| ≤ M_row)
    (hcol_mult : ∀ i : ν, ((Finset.univ.filter fun j : ν ↦ i ∈ S j).card : ℝ) ≤ M_col) :
    ‖Matrix.toEuclideanCLM (n := {x // x ∉ B}) (𝕜 := ℝ) (dirichletInteriorMatrix B
        (rbffdMatrix d k deg X S (nearestNode X) (iteratedLaplacian α)))‖ ≤
      Real.sqrt M_col * M_row * (h⁻¹) ^ (2 * α) :=
  (opNorm_dirichletInteriorMatrix_le B _).trans
    (opNorm_rbffdMatrix_iteratedLaplacian_le hk hX S hh hunit hhom hrow_card hcol_mult)

/-- **$O(h^{-2\alpha})$ condition-number upper bound** for a nonsingular Dirichlet interior
RBF-FD $\Delta^\alpha$ matrix $D_{\mathrm{int}}$ in terms of $\|D_{\mathrm{int}}^{-1}\|_2$. -/
theorem l2CondNumber_dirichletInteriorMatrix_iteratedLaplacian_le (hk : Odd k) (B : Finset ν)
    (hInt_ne : ∃ j, j ∉ B) {X : ν → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (S : ν → Finset ν) {h : ℝ} (hh : h ≠ 0) {xHat : ∀ j : ν, S j → EuclideanSpace ℝ (Fin d)}
    (hunit : ∀ j : ν, IsUnit (phsSaddleMatrix d k deg (xHat j)))
    (hhom : ∀ (j : ν) (r : S j), X r.1 = X j + h • xHat j r) {M_row M_col : ℝ}
    (hrow_card :
      ∀ j : ν, ∑ r : S j, |iteratedLaplacian α (phsCardinalBasis d k deg (xHat j) r) 0| ≤ M_row)
    (hcol_mult : ∀ i : ν, ((Finset.univ.filter fun j : ν ↦ i ∈ S j).card : ℝ) ≤ M_col)
    (hD : IsUnit (dirichletInteriorMatrix B
      (rbffdMatrix d k deg X S (nearestNode X) (iteratedLaplacian α)))) :
    let D_int := dirichletInteriorMatrix B
      (rbffdMatrix d k deg X S (nearestNode X) (iteratedLaplacian α))
    1 ≤ D_int.l2CondNumber ∧ D_int.l2CondNumber ≤ (Real.sqrt M_col * M_row *
      ‖Matrix.toEuclideanCLM (n := {x // x ∉ B}) (𝕜 := ℝ) D_int⁻¹‖) * (h⁻¹) ^ (2 * α) := by
  open scoped Matrix.Norms.L2Operator in
  intro D_int
  obtain ⟨j₀, hj₀⟩ := hInt_ne
  have : Nonempty {x // x ∉ B} := ⟨⟨j₀, hj₀⟩⟩
  have hnorm_D : ‖D_int‖ ≤ Real.sqrt M_col * M_row * (h⁻¹) ^ (2 * α) := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    exact opNorm_dirichletInteriorMatrix_iteratedLaplacian_le hk B hX S hh hunit hhom hrow_card
      hcol_mult
  refine ⟨Matrix.one_le_l2CondNumber hD, ?_⟩
  rw [Matrix.l2CondNumber_def, ← Matrix.l2_opNorm_toEuclideanCLM]
  exact (mul_le_mul_of_nonneg_right hnorm_D (norm_nonneg _)).trans_eq (by
    rw [Matrix.l2_opNorm_toEuclideanCLM]; ring)

/-- **$O(h^{-2\alpha})$ condition-number upper bound** for a nonsingular Dirichlet-modified
RBF-FD $\Delta^\alpha$ matrix `dirichletModifiedMatrix B D_hip`. -/
theorem l2CondNumber_dirichletModifiedMatrix_iteratedLaplacian_le (hk : Odd k) (B : Finset ν)
    {X : ν → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X) (S : ν → Finset ν) {h : ℝ}
    (hh : h ≠ 0) {xHat : ∀ j : ν, S j → EuclideanSpace ℝ (Fin d)}
    (hunit : ∀ j : ν, IsUnit (phsSaddleMatrix d k deg (xHat j)))
    (hhom : ∀ (j : ν) (r : S j), X r.1 = X j + h • xHat j r) {M_row M_col : ℝ}
    (hrow_card :
      ∀ j : ν, ∑ r : S j, |iteratedLaplacian α (phsCardinalBasis d k deg (xHat j) r) 0| ≤ M_row)
    (hcol_mult : ∀ i : ν, ((Finset.univ.filter fun j : ν ↦ i ∈ S j).card : ℝ) ≤ M_col)
    (hD : IsUnit (dirichletInteriorMatrix B
      (rbffdMatrix d k deg X S (nearestNode X) (iteratedLaplacian α)))) :
    let D_hip := rbffdMatrix d k deg X S (nearestNode X) (iteratedLaplacian α)
    let D_int := dirichletInteriorMatrix B D_hip
    (dirichletModifiedMatrix B D_hip).l2CondNumber ≤
      max 1 (Real.sqrt M_col * M_row * (h⁻¹) ^ (2 * α)) *
        max 1 ‖Matrix.toEuclideanCLM (n := {x // x ∉ B}) (𝕜 := ℝ) D_int⁻¹‖ := by
  intro D_hip D_int
  refine (l2CondNumber_dirichletModifiedMatrix_le B hD).trans (mul_le_mul_of_nonneg_right ?_
    (le_trans zero_le_one (le_max_left _ _)))
  exact max_le_max le_rfl (opNorm_dirichletInteriorMatrix_iteratedLaplacian_le hk B hX S hh hunit
    hhom hrow_card hcol_mult)

private lemma interior_stencil_norm_lower_bound (hk : Odd k) (B : Finset ν)
    {X : ν → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X) (S : ν → Finset ν)
    {h : ℝ} (hh : h ≠ 0) (j₀ : ν) (hj₀ : j₀ ∉ B) {xHat : S j₀ → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (phsSaddleMatrix d k deg xHat))
    (hhom : ∀ r : S j₀, X r.1 = X j₀ + h • xHat r) {v_hat : S j₀ → ℝ}
    (hv_supp : ∀ r : S j₀, r.1 ∈ B → v_hat r = 0) (hv_hat : 0 < ∑ r : S j₀, (v_hat r) ^ 2) :
    let D_int := dirichletInteriorMatrix B
      (rbffdMatrix d k deg X S (nearestNode X) (iteratedLaplacian α))
    let c_hat := |∑ r : S j₀, iteratedLaplacian α (phsCardinalBasis d k deg xHat r) 0 * v_hat r| /
      Real.sqrt (∑ r : S j₀, (v_hat r) ^ 2)
    c_hat * (h⁻¹) ^ (2 * α) ≤ ‖Matrix.toEuclideanCLM (n := {x // x ∉ B}) (𝕜 := ℝ) D_int‖ := by
  intro D_int c_hat
  let u_high : EuclideanSpace ℝ {x // x ∉ B} :=
    (WithLp.equiv 2 ({x // x ∉ B} → ℝ)).symm fun i ↦ if hi : i.1 ∈ S j₀ then v_hat ⟨i.1, hi⟩ else 0
  have hnorm_uhigh : ‖u_high‖ = Real.sqrt (∑ r : S j₀, (v_hat r) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg u_high), PiLp.norm_sq_eq_of_L2]; congr 1
    simp only [u_high, WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs]
    have hsplit := sum_univ_split_finset B
      fun x : ν ↦ if hx : x ∈ S j₀ then (v_hat ⟨x, hx⟩) ^ 2 else 0
    have hB0 : ∑ x ∈ B, (if hx : x ∈ S j₀ then (v_hat ⟨x, hx⟩) ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        split_ifs with hs
        · rw [hv_supp ⟨x, hs⟩ hx, sq, mul_zero]
        · rfl
    rw [hB0, zero_add] at hsplit
    have hfull : ∑ x : ν, (if hx : x ∈ S j₀ then (v_hat ⟨x, hx⟩) ^ 2 else 0) =
        ∑ r : S j₀, (v_hat r) ^ 2 := by
      have hsq : ∀ x : ν, (if hx : x ∈ S j₀ then (v_hat ⟨x, hx⟩) ^ 2 else 0) =
          if hx : x ∈ S j₀ then (fun r ↦ (v_hat r) ^ 2) ⟨x, hx⟩ else 0 := fun x ↦ by
        split_ifs <;> rfl
      simp_rw [hsq]; exact sum_univ_dite_mem_eq (S j₀) fun r ↦ (v_hat r) ^ 2
    exact (Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp).trans (hsplit.trans hfull)
  have huhigh_pos : 0 < ‖u_high‖ := hnorm_uhigh ▸ Real.sqrt_pos.mpr hv_hat
  have hj₀_apply : Matrix.toEuclideanCLM (n := {x // x ∉ B}) (𝕜 := ℝ) D_int u_high ⟨j₀, hj₀⟩ =
      (h⁻¹) ^ (2 * α) *
        ∑ r : S j₀, iteratedLaplacian α (phsCardinalBasis d k deg xHat r) 0 * v_hat r := by
    rw [Matrix.toEuclideanCLM_apply_apply]
    have hsum_full : ∑ i : {x // x ∉ B}, D_int ⟨j₀, hj₀⟩ i * u_high i =
        ∑ i : ν, if hi : i ∈ S j₀ then
          (h⁻¹) ^ (2 * α) * (iteratedLaplacian α (phsCardinalBasis d k deg xHat ⟨i, hi⟩) 0 *
            v_hat ⟨i, hi⟩) else 0 := by
      have hsplit := sum_univ_split_finset B
        fun i : ν ↦ if hi : i ∈ S j₀ then
          (h⁻¹) ^ (2 * α) * (iteratedLaplacian α (phsCardinalBasis d k deg xHat ⟨i, hi⟩) 0 *
            v_hat ⟨i, hi⟩) else 0
      have hB0 : ∑ x ∈ B, (if hi : x ∈ S j₀ then
          (h⁻¹) ^ (2 * α) * (iteratedLaplacian α (phsCardinalBasis d k deg xHat ⟨x, hi⟩) 0 *
            v_hat ⟨x, hi⟩) else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          split_ifs with hs
          · rw [hv_supp ⟨x, hs⟩ hx, mul_zero, mul_zero]
          · rfl
      rw [hB0, zero_add] at hsplit; rw [← hsplit]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have happly :=
        rbffdMatrix_iteratedLaplacian_homothety_apply (α := α) hk hX S hh hunit hhom i.1
      change D_int ⟨j₀, hj₀⟩ i * u_high i = _
      dsimp only [D_int]; rw [dirichletInteriorMatrix_apply]
      change rbffdMatrix d k deg X S (nearestNode X) (iteratedLaplacian α) j₀ i.1 = _ at happly
      rw [happly]; dsimp [u_high]; split_ifs <;> ring
    rw [hsum_full, sum_univ_dite_mem_eq (S j₀)
      (fun r ↦ (h⁻¹) ^ (2 * α) *
        (iteratedLaplacian α (phsCardinalBasis d k deg xHat r) 0 * v_hat r)),
      ← Finset.mul_sum]
  have hj₀_le : |Matrix.toEuclideanCLM (n := {x // x ∉ B}) (𝕜 := ℝ) D_int u_high ⟨j₀, hj₀⟩| ≤
      ‖Matrix.toEuclideanCLM (n := {x // x ∉ B}) (𝕜 := ℝ) D_int u_high‖ := by
    simpa [Real.norm_eq_abs] using
      PiLp.norm_apply_le (Matrix.toEuclideanCLM (n := {x // x ∉ B}) (𝕜 := ℝ) D_int u_high)
        ⟨j₀, hj₀⟩
  dsimp [c_hat]
  change |∑ r : S j₀, iteratedLaplacian α (phsCardinalBasis d k deg xHat r) 0 * v_hat r| /
      Real.sqrt (∑ r : S j₀, (v_hat r) ^ 2) * (h⁻¹) ^ (2 * α) ≤ _
  rw [div_mul_eq_mul_div, ← hnorm_uhigh, div_le_iff₀ huhigh_pos]
  have habs : |∑ r : S j₀, iteratedLaplacian α (phsCardinalBasis d k deg xHat r) 0 * v_hat r| *
      (h⁻¹) ^ (2 * α) =
      |Matrix.toEuclideanCLM (n := {x // x ∉ B}) (𝕜 := ℝ) D_int u_high ⟨j₀, hj₀⟩| := by
    rw [hj₀_apply, abs_mul, abs_of_nonneg (even_pow_nonneg h⁻¹ α), mul_comm]
  exact (habs.le.trans hj₀_le).trans
    ((Matrix.toEuclideanCLM (n := {x // x ∉ B}) (𝕜 := ℝ) D_int).le_opNorm u_high)

/-- **$\Omega(h^{-2\alpha})$ condition-number lower bound for nonsingular**
`dirichletInteriorMatrix` (`arXiv:2510.18772`, line 437): testing an interior stencil-supported
Nyquist mode `v_hat` with non-vanishing weighted stencil derivative (`hc_hat ≠ 0`) and an interior
physical mode `u_low` yields an explicit positive $\Omega(h^{-2\alpha})$ lower bound on
$\kappa_2(D_{\mathrm{int}})$ (and hence $\kappa_2(D_{\mathrm{dir}})$). -/
theorem l2CondNumber_dirichletInteriorMatrix_ge_inv_pow_of_low_high_modes {volΩ : ℝ}
    (hvol : 0 ≤ volΩ) (hk : Odd k) (B : Finset ν) {X : ν → EuclideanSpace ℝ (Fin d)}
    (hX : Function.Injective X) (S : ν → Finset ν) {h : ℝ} (hh : h ≠ 0) (j₀ : ν) (hj₀ : j₀ ∉ B)
    {xHat : S j₀ → EuclideanSpace ℝ (Fin d)} (hunit : IsUnit (phsSaddleMatrix d k deg xHat))
    (hhom : ∀ r : S j₀, X r.1 = X j₀ + h • xHat r) {v_hat : S j₀ → ℝ}
    (hv_supp : ∀ r : S j₀, r.1 ∈ B → v_hat r = 0) (hv_hat : 0 < ∑ r : S j₀, (v_hat r) ^ 2)
    (hc_hat : ∑ r : S j₀, iteratedLaplacian α (phsCardinalBasis d k deg xHat r) 0 * v_hat r ≠ 0)
    (hD : IsUnit (dirichletInteriorMatrix B
      (rbffdMatrix d k deg X S (nearestNode X) (iteratedLaplacian α))))
    {u_low : {x // x ∉ B} → ℝ}
    (hulow : 0 < discreteL2Norm volΩ (dirichletInteriorMatrix B
      (rbffdMatrix d k deg X S (nearestNode X) (iteratedLaplacian α)) *ᵥ u_low)) :
    let D_int := dirichletInteriorMatrix B
      (rbffdMatrix d k deg X S (nearestNode X) (iteratedLaplacian α))
    let c_hat := |∑ r : S j₀, iteratedLaplacian α (phsCardinalBasis d k deg xHat r) 0 * v_hat r| /
      Real.sqrt (∑ r : S j₀, (v_hat r) ^ 2)
    0 < c_hat ∧
      (c_hat * (discreteL2Norm volΩ u_low / discreteL2Norm volΩ (D_int *ᵥ u_low))) *
        (h⁻¹) ^ (2 * α) ≤ D_int.l2CondNumber := by
  open scoped Matrix.Norms.L2Operator in
  intro D_int c_hat
  have hc_pos : 0 < c_hat := div_pos (abs_pos.mpr hc_hat) (Real.sqrt_pos.mpr hv_hat)
  have hnorm_D : c_hat * (h⁻¹) ^ (2 * α) ≤ ‖D_int‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    exact interior_stencil_norm_lower_bound hk B hX S hh j₀ hj₀ hunit hhom hv_supp hv_hat
  have hinv_mul : D_int⁻¹ *ᵥ (D_int *ᵥ u_low) = u_low := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul D_int (D_int.isUnit_iff_isUnit_det.mp hD),
      Matrix.one_mulVec]
  have hnorm_inv : discreteL2Norm volΩ u_low / discreteL2Norm volΩ (D_int *ᵥ u_low) ≤
      ‖D_int⁻¹‖ := by
    rw [div_le_iff₀ hulow, ← Matrix.l2_opNorm_toEuclideanCLM]
    calc discreteL2Norm volΩ u_low
        = discreteL2Norm volΩ (D_int⁻¹ *ᵥ (D_int *ᵥ u_low)) := by rw [hinv_mul]
      _ ≤ ‖Matrix.toEuclideanCLM (n := {x // x ∉ B}) (𝕜 := ℝ) D_int⁻¹‖ *
          discreteL2Norm volΩ (D_int *ᵥ u_low) :=
          discreteL2Norm_mulVec_le_opNorm_mul hvol D_int⁻¹ (D_int *ᵥ u_low)
  refine ⟨hc_pos, ?_⟩
  rw [Matrix.l2CondNumber_def]
  exact (mul_le_mul hnorm_D hnorm_inv
    (div_nonneg (discreteL2Norm_nonneg volΩ u_low) hulow.le) (norm_nonneg D_int)).trans_eq'
    (by ring)

/-- **$\Omega(h^{-2\alpha})$ condition-number growth for nonsingular `dirichletModifiedMatrix`**
even on fixed stencil counts when `B.Nonempty`: the boundary identity block anchors
$\|D_{\mathrm{dir}}^{-1}\|_2 \ge 1$ while
$\|D_{\mathrm{dir}}\|_2 \ge c_{\mathrm{hat}} h^{-2\alpha}$. -/
theorem l2CondNumber_dirichletModifiedMatrix_iteratedLaplacian_ge (hk : Odd k) {B : Finset ν}
    (hB : B.Nonempty) {X : ν → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (S : ν → Finset ν) {h : ℝ} (hh : h ≠ 0) (j₀ : ν) (hj₀ : j₀ ∉ B)
    {xHat : S j₀ → EuclideanSpace ℝ (Fin d)} (hunit : IsUnit (phsSaddleMatrix d k deg xHat))
    (hhom : ∀ r : S j₀, X r.1 = X j₀ + h • xHat r) {v_hat : S j₀ → ℝ}
    (hv_supp : ∀ r : S j₀, r.1 ∈ B → v_hat r = 0) (hv_hat : 0 < ∑ r : S j₀, (v_hat r) ^ 2)
    (hc_hat : ∑ r : S j₀, iteratedLaplacian α (phsCardinalBasis d k deg xHat r) 0 * v_hat r ≠ 0)
    (hD : IsUnit (dirichletInteriorMatrix B
      (rbffdMatrix d k deg X S (nearestNode X) (iteratedLaplacian α)))) :
    let D_hip := rbffdMatrix d k deg X S (nearestNode X) (iteratedLaplacian α)
    let c_hat := |∑ r : S j₀, iteratedLaplacian α (phsCardinalBasis d k deg xHat r) 0 * v_hat r| /
      Real.sqrt (∑ r : S j₀, (v_hat r) ^ 2)
    0 < c_hat ∧ c_hat * (h⁻¹) ^ (2 * α) ≤ (dirichletModifiedMatrix B D_hip).l2CondNumber := by
  intro D_hip c_hat
  refine ⟨div_pos (abs_pos.mpr hc_hat) (Real.sqrt_pos.mpr hv_hat), ?_⟩
  exact (interior_stencil_norm_lower_bound hk B hX S hh j₀ hj₀ hunit hhom hv_supp hv_hat).trans
    (opNorm_dirichletInteriorMatrix_le_l2CondNumber_dirichletModifiedMatrix hB hD)

/-- **Effective non-kernel condition ratio** on un-anchored (singular) $D_h^{\mathrm{hip}}$:
testing any non-constant physical mode $u_{\mathrm{low}} \notin \ker(D_h^{\mathrm{hip}})$ and
Nyquist stencil mode `v_hat` gives $\Omega(h^{-2\alpha})$ scaling of
$\|D_h^{\mathrm{hip}}\|_2 \cdot \|u_{\mathrm{low}}\|_h / \|D_h^{\mathrm{hip}} u_{\mathrm{low}}\|_h$
without requiring invertibility of $D_h^{\mathrm{hip}}$. -/
theorem effectiveCondRatio_rbffdMatrix_iteratedLaplacian_ge {volΩ : ℝ}
    (hk : Odd k) {X : ν → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (S : ν → Finset ν) {h : ℝ} (hh : h ≠ 0) (j₀ : ν) {xHat : S j₀ → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (phsSaddleMatrix d k deg xHat))
    (hhom : ∀ r : S j₀, X r.1 = X j₀ + h • xHat r) {v_hat : S j₀ → ℝ}
    (hv_hat : 0 < ∑ r : S j₀, (v_hat r) ^ 2)
    (hc_hat : ∑ r : S j₀, iteratedLaplacian α (phsCardinalBasis d k deg xHat r) 0 * v_hat r ≠ 0)
    {u_low : ν → ℝ}
    (hulow : 0 < discreteL2Norm volΩ
      (rbffdMatrix d k deg X S (nearestNode X) (iteratedLaplacian α) *ᵥ u_low)) :
    let D_hip := rbffdMatrix d k deg X S (nearestNode X) (iteratedLaplacian α)
    let c_hat := |∑ r : S j₀, iteratedLaplacian α (phsCardinalBasis d k deg xHat r) 0 * v_hat r| /
      Real.sqrt (∑ r : S j₀, (v_hat r) ^ 2)
    0 < c_hat ∧
      (c_hat * (discreteL2Norm volΩ u_low / discreteL2Norm volΩ (D_hip *ᵥ u_low))) *
        (h⁻¹) ^ (2 * α) ≤
        ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) D_hip‖ *
          (discreteL2Norm volΩ u_low / discreteL2Norm volΩ (D_hip *ᵥ u_low)) := by
  intro D_hip c_hat
  have hc_pos : 0 < c_hat := div_pos (abs_pos.mpr hc_hat) (Real.sqrt_pos.mpr hv_hat)
  have hnorm_D : c_hat * (h⁻¹) ^ (2 * α) ≤ ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) D_hip‖ := by
    let B0 : Finset ν := ∅
    have hj0 : j₀ ∉ B0 := Finset.notMem_empty j₀
    have hv0 : ∀ r : S j₀, r.1 ∈ B0 → v_hat r = 0 := fun _ hr ↦ absurd hr (Finset.notMem_empty _)
    have hsub := interior_stencil_norm_lower_bound (α := α) hk B0 hX S hh j₀ hj0 hunit hhom hv0
      hv_hat
    have hD_le : ‖Matrix.toEuclideanCLM (n := {x // x ∉ B0}) (𝕜 := ℝ)
        (dirichletInteriorMatrix B0 D_hip)‖ ≤ ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) D_hip‖ := by
      have h := opNorm_dirichletInteriorMatrix_le_dirichletModifiedMatrix B0 D_hip
      simpa [B0, dirichletModifiedMatrix_empty] using h
    exact hsub.trans hD_le
  refine ⟨hc_pos, ?_⟩
  rw [show (c_hat * (discreteL2Norm volΩ u_low / discreteL2Norm volΩ (D_hip *ᵥ u_low))) *
      (h⁻¹) ^ (2 * α) = (c_hat * (h⁻¹) ^ (2 * α)) *
      (discreteL2Norm volΩ u_low / discreteL2Norm volΩ (D_hip *ᵥ u_low)) by ring]
  exact mul_le_mul_of_nonneg_right hnorm_D
    (div_nonneg (discreteL2Norm_nonneg volΩ u_low) hulow.le)

end HomothetyConditioning

section CubicWitness

private lemma norm_euc1 (w : Euc 1) : ‖w‖ = |w 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide

private lemma iterLap_one_cubicKernel_zero :
    iteratedLaplacian 1 (fun z : Euc 1 ↦ polyharmonicKernel 3 z 0) 0 = 0 := by
  let g : Euc 1 → ℝ := fun z ↦ polyharmonicKernel 3 z 0
  have hg_cd : ContDiff ℝ (2 : ℕ) g := contDiff_polyharmonicKernel_of_odd (by decide : Odd 3) 0
  have hscale : (fun z : Euc 1 ↦ g ((2 : ℝ) • z)) = (8 : ℝ) • g := by
    ext z; simp only [g, polyharmonicKernel_def, polyharmonicProfile_of_odd (by decide : Odd 3),
      sub_zero, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Pi.smul_apply,
      smul_eq_mul]; ring
  have h₁ := congrFun (iteratedLaplacian_comp_smul_right 1 (2 : ℝ) g) 0
  simp only [smul_zero, smul_eq_mul] at h₁
  rw [hscale, (iteratedLaplacian_smul_nhds (m := 1) (x := (0 : Euc 1)) (8 : ℝ)
    hg_cd.contDiffAt).eq_of_nhds] at h₁
  dsimp only [Pi.smul_apply, smul_eq_mul] at h₁; norm_num at h₁
  rw [iteratedLaplacian_one]; exact h₁

private lemma subsingleton_compl_zero_two (a b : {x : Fin 3 // x ∉ ({0, 2} : Finset (Fin 3))}) :
    a = b := by
  have h1 : ∀ x : {x : Fin 3 // x ∉ ({0, 2} : Finset (Fin 3))}, x.1 = 1 := fun ⟨x, hx⟩ ↦ by
    rcases fin3_cases x with rfl | rfl | rfl <;> simp at hx ⊢
  exact Subtype.ext ((h1 a).trans (h1 b).symm)

/-- **Nonzero invertible cubic-PHS RBF-FD $\Delta^1$ scaling and conditioning witness**:
on the symmetric 3-node 1D stencil `XHat = ![-e₀, 0, e₀]` ($d = 1, k = 3, \mathrm{deg} = 1,
\alpha = 1$, $2\alpha < k$) with Dirichlet boundary `B = {0, 2}`:
1. $D_{\mathrm{hat}}$ has interior entry $(D_{\mathrm{hat}})_{1,1} = -3 \ne 0$, is singular on
   constant vectors ($\neg \mathrm{IsUnit}\, D_{\mathrm{hat}}$), yet its Dirichlet interior matrix
   and `dirichletModifiedMatrix B D_hat` are invertible (`IsUnit`).
2. Under $h$-scaling ($0 < h \le 1$), $D_h = h^{-2} D_{\mathrm{hat}} \ne 0$, the discrete inverse
   inequality holds with explicit constant $C_{\mathrm{inv}} = \|D_{\mathrm{hat}}\|_2 > 0$,
   `dirichletModifiedMatrix B D_h` stays invertible, and its $\ell_2$ condition number satisfies
   $3 h^{-2} \le \kappa_2(D_{\mathrm{dir}}(h)) \le \max(1, C_{\mathrm{inv}} h^{-2})$. -/
theorem rbffdMatrix_iteratedLaplacian_cubic_witness :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let XHat : Fin 3 → EuclideanSpace ℝ (Fin 1) := ![-e₀, 0, e₀]
    let S : Fin 3 → Finset (Fin 3) := fun _ ↦ Finset.univ
    let B : Finset (Fin 3) := {0, 2}
    let D_hat := rbffdMatrix 1 3 1 XHat S (nearestNode XHat) (iteratedLaplacian 1)
    Function.Injective XHat ∧
      (∀ j : Fin 3, IsUnit (phsSaddleMatrix 1 3 1 (fun r : S j ↦ XHat r.1))) ∧
      D_hat 1 1 = -3 ∧ D_hat ≠ 0 ∧ ¬ IsUnit D_hat ∧
      IsUnit (dirichletInteriorMatrix B D_hat) ∧ IsUnit (dirichletModifiedMatrix B D_hat) ∧
      ∃ C_inv : ℝ, 0 < C_inv ∧ ∀ {h : ℝ}, 0 < h → h ≤ 1 →
        let X_h : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
          fun i ↦ (0 : EuclideanSpace ℝ (Fin 1)) + h • XHat i
        let D_h := rbffdMatrix 1 3 1 X_h S (nearestNode X_h) (iteratedLaplacian 1)
        D_h = ((h⁻¹) ^ 2) • D_hat ∧ D_h ≠ 0 ∧
          IsUnit (dirichletInteriorMatrix B D_h) ∧ IsUnit (dirichletModifiedMatrix B D_h) ∧
          (∀ u_h v_interp : Fin 3 → ℝ,
            discreteL2Norm 1 (D_h *ᵥ u_h - D_h *ᵥ v_interp) ≤
              C_inv * (h⁻¹) ^ 2 * discreteL2Norm 1 (u_h - v_interp)) ∧
          3 * (h⁻¹) ^ 2 ≤ (dirichletModifiedMatrix B D_h).l2CondNumber ∧
          (dirichletModifiedMatrix B D_h).l2CondNumber ≤ max 1 (C_inv * (h⁻¹) ^ 2) := by
  intro e₀ XHat S B D_hat
  have he₀ : e₀ 0 = 1 := by simp [e₀]
  have hinj : Function.Injective XHat := fun i j hij ↦ by
    have h0 := congrArg (· 0) hij
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      simp [XHat, he₀] at h0 ⊢
    all_goals norm_num at h0
  have huni_full : IsPolyUnisolventOn 1 1 XHat := isPolyUnisolventOn_iff.mpr fun p hp hvan ↦ by
    rw [euclideanPolySubspace_def] at hp
    have hlin : ∃ a b : ℝ, ∀ z : Euc 1, p z = a + b * z 0 := by
      clear hvan
      induction hp using Submodule.span_induction with
      | mem _ hu =>
        obtain ⟨β, rfl⟩ := hu; have hβ : β.1 0 ≤ 1 := by simpa using β.2
        rcases (show β.1 0 = 0 ∨ β.1 0 = 1 by omega) with h0 | h1
        · exact ⟨1, 0, fun z ↦ by simp [euclideanMonomial_def, h0]⟩
        · exact ⟨0, 1, fun z ↦ by simp [euclideanMonomial_def, h1]⟩
      | zero => exact ⟨0, 0, fun _ ↦ by simp⟩
      | add _ _ _ _ h1 h2 =>
        rcases h1 with ⟨a₁, b₁, h1⟩; rcases h2 with ⟨a₂, b₂, h2⟩
        exact ⟨a₁ + a₂, b₁ + b₂, fun z ↦ by simp [h1 z, h2 z]; ring⟩
      | smul r _ _ h1 =>
        rcases h1 with ⟨a₁, b₁, h1⟩
        exact ⟨r * a₁, r * b₁, fun z ↦ by simp [h1 z]; ring⟩
    obtain ⟨a, b, hp_eq⟩ := hlin
    have h0 : a - b = 0 := by
      have := hvan 0; rw [hp_eq] at this; simp [XHat, he₀] at this; linarith
    have h1 : a = 0 := by simpa [hp_eq, XHat] using hvan 1
    ext z; rw [hp_eq z]; simp [h1, show b = 0 by linarith]
  have hunit0 : IsUnit (phsSaddleMatrix 1 3 1 XHat) :=
    (isUnit_phsSaddleMatrix_iff_of_phsMinMonomialOrder_le (by decide : Odd 3)
      (phsMinMonomialOrder_two_mul_add_one 1).le hinj).mpr huni_full
  have hunit : ∀ j : Fin 3, IsUnit (phsSaddleMatrix 1 3 1 (fun r : S j ↦ XHat r.1)) := fun _ ↦
    (isUnit_phsSaddleMatrix_iff_isPolyUnisolventOn (by decide) (by decide)
      (hinj.comp Subtype.val_injective)).mpr fun p hp hvan ↦
        (isPolyUnisolventOn_iff.mp huni_full) p hp fun i ↦ hvan ⟨i, Finset.mem_univ i⟩
  let e_univ : S 1 ≃ Fin 3 := ⟨Subtype.val, fun i ↦ ⟨i, Finset.mem_univ i⟩,
    fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩
  have hcard1_eq : phsCardinalBasis 1 3 1 (fun r : S 1 ↦ XHat r.1) ⟨1, Finset.mem_univ 1⟩ =
      phsCardinalBasis 1 3 1 XHat 1 := by
    let u := phsNodalCoeffs 1 3 1 XHat (Pi.single 1 1)
    have hu : phsSaddleMatrix 1 3 1 XHat *ᵥ Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) =
        Sum.elim (Pi.single 1 1) 0 := by
      convert phsSaddleMatrix_mulVec_phsNodalCoeffs hunit0 (Pi.single 1 1) using 2
      ext x; cases x <;> rfl
    rw [phsSaddleMatrix_mulVec_iff] at hu
    let u' : S 1 ⊕ MvPolynomial.PrincipalLattice 1 1 → ℝ :=
      Sum.elim (fun r : S 1 ↦ u (Sum.inl r.1)) (fun β ↦ u (Sum.inr β))
    have hu' : phsSaddleMatrix 1 3 1 (fun r : S 1 ↦ XHat r.1) *ᵥ u' =
        Sum.elim (Pi.single ⟨1, Finset.mem_univ 1⟩ 1) 0 := by
      rw [phsSaddleMatrix_mulVec_iff]; refine ⟨fun r ↦ ?_, fun β ↦ ?_⟩
      · change (∑ s : S 1, u (Sum.inl s.1) * polyharmonicKernel 3 (XHat r.1) (XHat s.1)) +
            ∑ γ, u (Sum.inr γ) * euclideanMonomial 1 γ.1 (XHat r.1) = _
        rw [Fintype.sum_equiv e_univ
            (fun s : S 1 ↦ u (Sum.inl s.1) * polyharmonicKernel 3 (XHat r.1) (XHat s.1))
            (fun j : Fin 3 ↦ u (Sum.inl j) * polyharmonicKernel 3 (XHat r.1) (XHat j))
            (fun _ ↦ rfl),
          show (∑ j : Fin 3, u (Sum.inl j) * polyharmonicKernel 3 (XHat r.1) (XHat j)) +
              ∑ γ, u (Sum.inr γ) * euclideanMonomial 1 γ.1 (XHat r.1) =
              (Pi.single 1 1 : Fin 3 → ℝ) r.1 from
            hu.1 r.1]
        by_cases hr : r.1 = 1
        · have hre : r = ⟨1, Finset.mem_univ 1⟩ := Subtype.ext hr
          subst hre; simp
        · have hne' : r ≠ ⟨1, Finset.mem_univ 1⟩ := fun h ↦ hr (congrArg Subtype.val h)
          simp [hr, hne']
      · change ∑ s : S 1, u (Sum.inl s.1) * euclideanMonomial 1 β.1 (XHat s.1) = 0
        rw [Fintype.sum_equiv e_univ
          (fun s : S 1 ↦ u (Sum.inl s.1) * euclideanMonomial 1 β.1 (XHat s.1))
          (fun j : Fin 3 ↦ u (Sum.inl j) * euclideanMonomial 1 β.1 (XHat j)) (fun _ ↦ rfl)]
        exact hu.2 β
    have hcoeff' := phsNodalCoeffs_eq_of_mulVec_eq (hunit 1) hu'
    ext z; simp only [phsCardinalBasis_eq_phsNodalInterpolant, phsNodalInterpolant_def, ← hcoeff']
    dsimp only [u', Sum.elim_inl, Sum.elim_inr]
    rw [Fintype.sum_equiv e_univ
      (fun s : S 1 ↦ u (Sum.inl s.1) * polyharmonicKernel 3 z (XHat s.1))
      (fun j : Fin 3 ↦ u (Sum.inl j) * polyharmonicKernel 3 z (XHat j)) (fun _ ↦ rfl)]
  have hD11_eq : D_hat 1 1 = iteratedLaplacian 1
      (phsCardinalBasis 1 3 1 (fun r : S 1 ↦ XHat r.1) ⟨1, Finset.mem_univ 1⟩) (XHat 1) := by
    have happ := rbffd_iterLap_apply (k := 3) (deg := 1) (α := 1) hinj S 1 1
    change D_hat 1 1 = _ at happ
    simp only [S, Finset.mem_univ, ↓reduceDIte] at happ
    exact happ
  have hD11 : D_hat 1 1 = -3 := by
    rw [hD11_eq, hcard1_eq]; change iteratedLaplacian 1 (phsCardinalBasis 1 3 1 XHat 1) 0 = -3
    let α₀ : MvPolynomial.PrincipalLattice 1 1 := ⟨0, by simp⟩
    let α₁ : MvPolynomial.PrincipalLattice 1 1 := ⟨fun _ ↦ 1, by simp⟩
    have hlat : ∀ α : MvPolynomial.PrincipalLattice 1 1, α = α₀ ∨ α = α₁ := fun α ↦ by
      have hle : α.1 0 ≤ 1 := by simpa using α.2
      rcases (show α.1 0 = 0 ∨ α.1 0 = 1 by omega) with h0 | h1
      · left; ext j; fin_cases j; exact h0
      · right; ext j; fin_cases j; exact h1
    have hne : α₀ ≠ α₁ := fun h ↦ by simpa [α₀, α₁] using congrArg (fun β ↦ β.1 0) h
    have huniv : (Finset.univ : Finset (MvPolynomial.PrincipalLattice 1 1)) = {α₀, α₁} := by
      ext α; simp [hlat α]
    let c : Fin 3 → ℝ := ![-1 / 4, 1 / 2, -1 / 4]
    let a : MvPolynomial.PrincipalLattice 1 1 → ℝ := fun β ↦ if β = α₀ then 3 / 2 else 0
    have hk_eval : ∀ z w : Euc 1, polyharmonicKernel 3 z w = |z 0 - w 0| ^ 3 := fun z w ↦ by
      rw [polyharmonicKernel_def, polyharmonicProfile_of_odd (by decide : Odd 3), norm_euc1]; rfl
    have hsol : phsSaddleMatrix 1 3 1 XHat *ᵥ Sum.elim c a = Sum.elim (Pi.single 1 1) 0 := by
      rw [phsSaddleMatrix_mulVec_iff]; refine ⟨fun i ↦ ?_, fun β ↦ ?_⟩
      · rw [Fin.sum_univ_three, huniv, Finset.sum_pair hne]
        fin_cases i <;>
          simp [c, a, hne.symm, hk_eval, euclideanMonomial_def, α₀, α₁, XHat, he₀] <;> norm_num
      · rw [Fin.sum_univ_three]; rcases hlat β with rfl | rfl <;>
          simp [c, euclideanMonomial_def, α₀, α₁, XHat, he₀]; norm_num
    have hcoeffs := phsNodalCoeffs_eq_of_mulVec_eq hunit0 hsol
    let g₁ : Euc 1 → ℝ := fun z ↦ (-3 / 2 : ℝ) • ‖z‖ ^ 2
    let g₃ : Euc 1 → ℝ := fun z ↦ (1 / 2 : ℝ) • polyharmonicKernel 3 z 0
    let g₀ : Euc 1 → ℝ := fun _ ↦ 1
    have hev : phsCardinalBasis 1 3 1 XHat 1 =ᶠ[𝓝 0] (g₀ + g₁) + g₃ := by
      filter_upwards [Metric.ball_mem_nhds (0 : Euc 1) zero_lt_one] with z hz
      obtain ⟨hz_neg, hz_pos⟩ := abs_lt.mp (by rw [← norm_euc1]; simpa [Metric.mem_ball] using hz)
      rw [phsCardinalBasis_eq_phsNodalInterpolant, phsNodalInterpolant_def, ← hcoeffs,
        Fin.sum_univ_three, huniv, Finset.sum_pair hne]
      have hk0 : polyharmonicKernel 3 z (-e₀) = (z 0 + 1) ^ 3 := by
        rw [hk_eval]; simp only [PiLp.neg_apply, he₀, sub_neg_eq_add]
        rw [abs_of_pos (by linarith)]
      have hk2 : polyharmonicKernel 3 z (![-e₀, 0, e₀] 2) = (1 - z 0) ^ 3 := by
        change polyharmonicKernel 3 z e₀ = (1 - z 0) ^ 3
        rw [hk_eval, abs_sub_comm]; simp only [he₀]
        rw [abs_of_pos (by linarith)]
      have hc2 : c 2 = -1 / 4 := rfl
      have ha0 : a α₀ = 3 / 2 := by simp [a]
      have ha1 : a α₁ = 0 := by simp [a, hne.symm]
      have hsq : ‖z‖ ^ 2 = (z 0) ^ 2 := by rw [norm_euc1, sq_abs]
      simp only [Sum.elim_inl, Sum.elim_inr, ha0, ha1, XHat, Matrix.cons_val_zero,
        Matrix.cons_val_one, euclideanMonomial_def, α₀, α₁, Fin.prod_univ_one, Pi.zero_apply,
        pow_zero, pow_one, smul_eq_mul, Pi.add_apply, g₀, g₁, g₃, hsq, hc2]
      simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hk0, hk2]; ring
    have hcd_nsq : ContDiffAt ℝ (2 : ℕ) (fun z : Euc 1 ↦ ‖z‖ ^ 2) 0 :=
      (contDiff_norm_sq ℝ).contDiffAt
    have hcd₀ : ContDiffAt ℝ (2 : ℕ) g₀ 0 := contDiffAt_const
    have hcd₁ : ContDiffAt ℝ (2 : ℕ) g₁ 0 := hcd_nsq.const_smul (-3 / 2)
    have hcd₀₁ : ContDiffAt ℝ (2 : ℕ) (g₀ + g₁) 0 := hcd₀.add hcd₁
    have hcd_ker : ContDiffAt ℝ (2 : ℕ) (fun z : Euc 1 ↦ polyharmonicKernel 3 z 0) 0 :=
      (contDiff_polyharmonicKernel_of_odd (by decide : Odd 3) 0).contDiffAt
    have hcd₃ : ContDiffAt ℝ (2 : ℕ) g₃ 0 := hcd_ker.const_smul (1 / 2)
    have hsmul1 : iteratedLaplacian 1 g₁ 0 =
        (-3 / 2 : ℝ) * iteratedLaplacian 1 (fun z : Euc 1 ↦ ‖z‖ ^ 2) 0 :=
      (iteratedLaplacian_smul_nhds (m := 1) (-3 / 2) hcd_nsq).eq_of_nhds
    have hsmul3 : iteratedLaplacian 1 g₃ 0 =
        (1 / 2 : ℝ) * iteratedLaplacian 1 (fun z : Euc 1 ↦ polyharmonicKernel 3 z 0) 0 :=
      (iteratedLaplacian_smul_nhds (m := 1) (1 / 2) hcd_ker).eq_of_nhds
    rw [(iteratedLaplacian_congr_nhds 1 hev).eq_of_nhds,
      (iteratedLaplacian_add_nhds (m := 1) hcd₀₁ hcd₃).eq_of_nhds, Pi.add_apply,
      (iteratedLaplacian_add_nhds (m := 1) hcd₀ hcd₁).eq_of_nhds, Pi.add_apply, hsmul1, hsmul3]
    have hconst0 : iteratedLaplacian 1 g₀ 0 = 0 := by
      rw [show g₀ = fun _ : Euc 1 ↦ (1 : ℝ) from rfl, iteratedLaplacian_const le_rfl]; rfl
    have hnorm2 : iteratedLaplacian 1 (fun z : Euc 1 ↦ ‖z‖ ^ 2) 0 = 2 := by
      rw [iteratedLaplacian_one, TauCeti.laplacian_norm_sq]; simp
    rw [hconst0, hnorm2, iterLap_one_cubicKernel_zero]; norm_num
  have hDhat_ne : D_hat ≠ 0 := fun h0 ↦ by have := congrFun (congrFun h0 1) 1; simp [hD11] at this
  have hDhat_sing : ¬ IsUnit D_hat :=
    not_isUnit_rbffdMatrix_iteratedLaplacian (by decide) le_rfl (by decide) hinj S hunit
  have hInt_hat_eq : dirichletInteriorMatrix B D_hat = (-3 : ℝ) • 1 := by
    ext a b; have ha := subsingleton_compl_zero_two a b; subst ha
    have ha1 : a.1 = 1 := by
      rcases fin3_cases a.1 with h0 | h1 | h2
      · exact absurd (by simp [B, h0] : a.1 ∈ B) a.2
      · exact h1
      · exact absurd (by simp [B, h2] : a.1 ∈ B) a.2
    simp [ha1, hD11]
  have hInt_hat_unit : IsUnit (dirichletInteriorMatrix B D_hat) := by
    rw [hInt_hat_eq]; exact isUnit_smul_of_ne_zero (by norm_num) isUnit_one
  have hDir_hat_unit : IsUnit (dirichletModifiedMatrix B D_hat) :=
    (isUnit_dirichletModifiedMatrix_iff_dirichletInteriorMatrix B D_hat).mpr hInt_hat_unit
  let C_inv := ‖Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) D_hat‖
  have hC_pos : 0 < C_inv := norm_pos_iff.mpr fun h0 ↦
    hDhat_ne ((Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)).injective (by simpa using h0))
  refine ⟨hinj, hunit, hD11, hDhat_ne, hDhat_sing, hInt_hat_unit, hDir_hat_unit, C_inv, hC_pos,
    fun {h} hh hh1 ↦ ?_⟩
  intro X_h D_h
  have hD_scale : D_h = ((h⁻¹) ^ 2) • D_hat :=
    rbffdMatrix_iteratedLaplacian_global_homothety (k := 3) (α := 1) (by decide : Odd 3) 0 hinj S
      hunit hh.ne'
  have hD_ne : D_h ≠ 0 := by
    rw [hD_scale]; exact smul_ne_zero (pow_ne_zero 2 (inv_ne_zero hh.ne')) hDhat_ne
  have hInt_eq : dirichletInteriorMatrix B D_h = (-3 * (h⁻¹) ^ 2 : ℝ) • 1 := by
    rw [hD_scale, dirichletInteriorMatrix_smul, hInt_hat_eq, smul_smul]; ring_nf
  have hInt_unit : IsUnit (dirichletInteriorMatrix B D_h) := by
    rw [hInt_eq]
    exact isUnit_smul_of_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (inv_ne_zero hh.ne')))
      isUnit_one
  have hDir_unit : IsUnit (dirichletModifiedMatrix B D_h) :=
    (isUnit_dirichletModifiedMatrix_iff_dirichletInteriorMatrix B D_h).mpr hInt_unit
  have hinv_norm : ‖Matrix.toEuclideanCLM (n := {x // x ∉ B}) (𝕜 := ℝ)
      (dirichletInteriorMatrix B D_h)⁻¹‖ ≤ 1 := by
    have hinv_eq : (dirichletInteriorMatrix B D_h)⁻¹ = (-(1 / 3 : ℝ) * h ^ 2) • 1 := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hInt_eq, smul_mul_smul_comm, mul_one,
        show (-3 * (h⁻¹) ^ 2) * (-(1 / 3 : ℝ) * h ^ 2) = 1 by field_simp [hh.ne'], one_smul]
    have : Nonempty {x // x ∉ B} := ⟨⟨1, by decide⟩⟩
    rw [hinv_eq, map_smul, map_one, norm_smul, Real.norm_eq_abs, norm_one, mul_one,
      abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3),
      abs_of_pos (sq_pos_of_pos hh)]
    nlinarith [pow_le_one₀ hh.le hh1 (n := 2)]
  let v_hat : S 1 → ℝ := fun r ↦ if r.1 = 1 then 1 else 0
  have hv_supp : ∀ r : S 1, r.1 ∈ B → v_hat r = 0 := fun r hr ↦ by
    have hr1 : r.1 ≠ 1 := fun h1 ↦ by simp [B, h1] at hr
    simp [v_hat, hr1]
  have hv_sum : ∑ r : S 1, (v_hat r) ^ 2 = 1 := by
    rw [Finset.sum_eq_single ⟨1, Finset.mem_univ 1⟩]
    · simp [v_hat]
    · intro r _ hr; simp [v_hat, show r.1 ≠ 1 from fun h1 ↦ hr (Subtype.ext h1)]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hc_sum : ∑ r : S 1, iteratedLaplacian 1
      (phsCardinalBasis 1 3 1 (fun s : S 1 ↦ XHat s.1) r) 0 * v_hat r = -3 := by
    rw [Finset.sum_eq_single ⟨1, Finset.mem_univ 1⟩]
    · simp only [↓reduceIte, mul_one, v_hat]
      rw [hcard1_eq]
      have htmp := hD11; rw [hD11_eq, hcard1_eq] at htmp; exact htmp
    · intro r _ hr; simp [v_hat, show r.1 ≠ 1 from fun h1 ↦ hr (Subtype.ext h1)]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hXh_inj : Function.Injective X_h := fun a b hab ↦
    hinj (smul_right_injective _ hh.ne' (add_left_cancel hab))
  have hcond_lb : 3 * (h⁻¹) ^ 2 ≤ (dirichletModifiedMatrix B D_h).l2CondNumber := by
    have hlb := (l2CondNumber_dirichletModifiedMatrix_iteratedLaplacian_ge (k := 3) (α := 1)
      (by decide : Odd 3) (⟨0, by simp [B]⟩ : B.Nonempty) hXh_inj S hh.ne' 1 (by simp [B])
      (hunit 1) (fun r ↦ by simp [X_h, show XHat 1 = 0 from rfl]) hv_supp
      (by rw [hv_sum]; exact zero_lt_one) (by rw [hc_sum]; norm_num) hInt_unit).2
    rw [hc_sum, hv_sum, Real.sqrt_one, div_one, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 3), mul_one] at hlb
    exact hlb
  have hop := opNorm_rbffdMatrix_iteratedLaplacian_global_homothety (k := 3) (α := 1)
    (by decide : Odd 3) 0 hinj S hunit hh.ne'
  have hcond_ub : (dirichletModifiedMatrix B D_h).l2CondNumber ≤ max 1 (C_inv * (h⁻¹) ^ 2) := by
    have hD_op : ‖Matrix.toEuclideanCLM (n := {x // x ∉ B}) (𝕜 := ℝ)
        (dirichletInteriorMatrix B D_h)‖ ≤ C_inv * (h⁻¹) ^ 2 := by
      refine (opNorm_dirichletInteriorMatrix_le B D_h).trans_eq ?_
      simpa [D_h, D_hat, X_h, C_inv, mul_comm] using hop
    exact (l2CondNumber_dirichletModifiedMatrix_le B hInt_unit).trans
      ((mul_le_mul (max_le_max le_rfl hD_op) (max_le le_rfl hinv_norm)
        (le_trans zero_le_one (le_max_left _ _))
        (le_trans zero_le_one (le_max_left _ _))).trans_eq (by simp))
  refine ⟨hD_scale, hD_ne, hInt_unit, hDir_unit, fun u_h v_interp ↦ ?_, hcond_lb, hcond_ub⟩
  rw [← Matrix.mulVec_sub]
  refine (discreteL2Norm_mulVec_le_opNorm_mul zero_le_one D_h (u_h - v_interp)).trans_eq ?_
  simpa [D_h, D_hat, X_h, C_inv, mul_comm, mul_left_comm, mul_assoc] using
    congrArg (· * discreteL2Norm 1 (u_h - v_interp)) hop

end CubicWitness

end Papers.arxiv_2510_18772
