module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hari Krishan Malhotra, Manisha Chhillar,
   Lalit Kumar Vashisht, "Discrete frames of non-uniform shifts in frequency domain",
   arXiv:2508.00389, https://arxiv.org/abs/2508.00389. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00389.Defs

/-!
# Matrix-Valued Fourier Transform (`arXiv:2508.00389v1`)

Constructs the matrix-valued Fourier isomorphism $\mathcal{F} : \ell^2(\Lambda, \mathcal{M}_n)
\to L^2(\Omega, \mathcal{M}_n)$, its inverse integral formula, and the shift-modulation, Parseval,
and Plancherel identities (Section 1.2, `lalitkv-2.tex` L142–176).

## Main declarations

- `Papers.arxiv_2508_00389.l2MatrixCoordEquiv`, `Papers.arxiv_2508_00389.L2MatrixCoordEquiv`
- `Papers.arxiv_2508_00389.fourierEquiv`, `Papers.arxiv_2508_00389.inner_fourierEquiv`,
  `Papers.arxiv_2508_00389.norm_fourierEquiv`,
  `Papers.arxiv_2508_00389.hasSum_fourierEquiv_entry`,
  `Papers.arxiv_2508_00389.fourierEquiv_symm_apply_eq_integral`,
  `Papers.arxiv_2508_00389.fourierEquiv_l2MatrixSingle_ae`
- `Papers.arxiv_2508_00389.modulateL2`, `Papers.arxiv_2508_00389.fourierEquiv_shiftOp`,
  `Papers.arxiv_2508_00389.fourierEquiv_shiftOp_ae`,
  `Papers.arxiv_2508_00389.inner_shiftOp_eq_integral`

## Source correspondence

- `lalitkv-2.tex` L142–164 (Fourier transform $\mathcal{F}$ and inverse $\mathcal{F}^{-1}$):
  `fourierEquiv`, `hasSum_fourierEquiv_entry`, `fourierEquiv_symm_apply_eq_integral`
- `lalitkv-2.tex` L169–176 (Shift-modulation, Parseval, Plancherel): `fourierEquiv_shiftOp`,
  `fourierEquiv_shiftOp_ae`, `inner_fourierEquiv`, `norm_fourierEquiv`, `inner_shiftOp_eq_integral`

## Formalization Notes

None in this module.
-/

public noncomputable section

namespace Papers.arxiv_2508_00389

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Matrix Matrix.Norms.Frobenius lp

/-! ### 1. Coordinate Isometries and Matrix-Valued Fourier Transform $\mathcal{F}$ -/

private def matProjCLM {n : ℕ} (m k : Fin n) :=
  LinearMap.mkContinuous (𝕜 := ℂ) (𝕜₂ := ℂ) (σ := RingHom.id ℂ)
    { toFun := fun A : Mat n ↦ (A m k : ℂ)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun A ↦ by
      change ‖A m k‖ ≤ 1 * ‖A‖
      simpa only [one_mul] using Matrix.norm_apply_le_frobenius_norm A m k)

@[simp]
private lemma matProjCLM_apply {n : ℕ} (m k : Fin n) (A : Mat n) :
    matProjCLM m k A = A m k := rfl

private def matEmbedCLM {n : ℕ} (m k : Fin n) :=
  LinearMap.mkContinuous (𝕜 := ℂ) (𝕜₂ := ℂ) (σ := RingHom.id ℂ)
    { toFun := fun z : ℂ ↦ (Matrix.of fun m' k' ↦ if m' = m ∧ k' = k then z else 0 : Mat n)
      map_add' := fun z w ↦ by
        ext m' k'
        change (if m' = m ∧ k' = k then z + w else 0) =
          (if m' = m ∧ k' = k then z else 0) + (if m' = m ∧ k' = k then w else 0)
        split_ifs <;> simp
      map_smul' := fun c z ↦ by
        ext m' k'
        change (if m' = m ∧ k' = k then c * z else 0) =
          c * (if m' = m ∧ k' = k then z else 0)
        split_ifs <;> simp }
    1 (fun z ↦ by
      change ‖(Matrix.of fun m' k' : Fin n ↦ if m' = m ∧ k' = k then z else 0 : Mat n)‖ ≤ 1 * ‖z‖
      have hsq :
          ‖(Matrix.of fun m' k' : Fin n ↦ if m' = m ∧ k' = k then z else 0 : Mat n)‖ ^ 2 =
            ‖z‖ ^ 2 := by
        rw [norm_mat_sq]
        simp [apply_ite (fun w : ℂ ↦ ‖w‖ ^ 2), ite_and]
      have h := congrArg Real.sqrt hsq
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h
      rw [one_mul, h])

@[simp]
private lemma matEmbedCLM_apply {n : ℕ} (m k m' k' : Fin n) (z : ℂ) :
    matEmbedCLM m k z m' k' = if m' = m ∧ k' = k then z else 0 := rfl

private lemma norm_lp_complex_sq {ι : Type*} (g : lp (fun _ : ι ↦ ℂ) 2) :
    ‖g‖ ^ 2 = ∑' i : ι, ‖g i‖ ^ 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have h := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) g
  rw [h2] at h
  simpa [Real.rpow_two] using h

private lemma coeFn_lp_finset_sum {ι α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ℝ≥0∞} (s : Finset ι) (φ : ι → Lp E p μ) :
    (((∑ i ∈ s, φ i) : Lp E p μ) : α → E) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (φ i : α → E) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero E p μ] with x hx
    simpa using hx
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (φ a) (∑ i ∈ s, φ i), ih] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2, Finset.sum_insert ha]

private lemma integrable_sum_finset {ι α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (s : Finset ι) {φ : ι → α → E}
    (hφ : ∀ i ∈ s, Integrable (φ i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, φ i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha' : Integrable (φ a) μ := hφ a (Finset.mem_insert_self a s)
    have hs' : Integrable (fun x ↦ ∑ i ∈ s, φ i x) μ :=
      ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact ha'.add hs'

private lemma integral_sum_finset {ι α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} (s : Finset ι) {φ : ι → α → E}
    (hφ : ∀ i ∈ s, Integrable (φ i) μ) :
    (∫ x, (∑ i ∈ s, φ i x) ∂μ) = ∑ i ∈ s, ∫ x, φ i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha' : Integrable (φ a) μ := hφ a (Finset.mem_insert_self a s)
    have hs' : Integrable (fun x ↦ ∑ i ∈ s, φ i x) μ :=
      integrable_sum_finset s fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add ha' hs', ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)]

/-- Coordinate isometric isomorphism identifying $\ell^2(\Lambda, \mathcal{M}_n)$ with
$M_n(\ell^2(\Lambda, \mathbb{C}))$. -/
def l2MatrixCoordEquiv (N : ℕ) (r : ℤ) (n : ℕ) :
    l2Matrix N r n ≃ₗᵢ[ℂ] Matrix (Fin n) (Fin n) (lp (fun _ : Lambda N r ↦ ℂ) 2) where
  toFun f := Matrix.of fun m k ↦
    ⟨fun μ ↦ f μ m k, by
      have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
      refine memℓp_gen ?_
      rw [h2]
      have hf : Summable (fun μ : Lambda N r ↦ ‖f μ‖ ^ 2) := by
        simpa [h2, Real.rpow_two] using f.2.summable (by norm_num)
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun μ ↦ ?_) hf
      rw [Real.rpow_two]
      exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_apply_le_frobenius_norm (f μ) m k) 2⟩
  map_add' _ _ := by ext _ _ _; rfl
  map_smul' _ _ := by ext _ _ _; rfl
  invFun M :=
    ⟨fun μ ↦ Matrix.of fun m k ↦ M m k μ, by
      have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
      refine memℓp_gen ?_
      rw [h2]
      have hsum : ∀ m k : Fin n, Summable (fun μ : Lambda N r ↦ ‖M m k μ‖ ^ 2) := fun m k ↦ by
        simpa [h2, Real.rpow_two] using (M m k).2.summable (by norm_num)
      have htot : Summable (fun μ : Lambda N r ↦ ∑ m : Fin n, ∑ k : Fin n, ‖M m k μ‖ ^ 2) :=
        summable_sum fun m _ ↦ summable_sum fun k _ ↦ hsum m k
      refine htot.congr fun μ ↦ ?_
      rw [Real.rpow_two, norm_mat_sq]
      rfl⟩
  left_inv _ := by ext _ _ _; rfl
  right_inv _ := by ext _ _ _; rfl
  norm_map' f := by
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hsum : ∀ m k : Fin n, Summable (fun μ : Lambda N r ↦ ‖f μ m k‖ ^ 2) := fun m k ↦ by
      have hf : Summable (fun μ : Lambda N r ↦ ‖f μ‖ ^ 2) := by
        simpa [h2, Real.rpow_two] using f.2.summable (by norm_num)
      exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun μ ↦ pow_le_pow_left₀ (norm_nonneg _)
          (Matrix.norm_apply_le_frobenius_norm (f μ) m k) 2) hf
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
      norm_l2Matrix_sq]
    simp_rw [Real.rpow_two, norm_mat_sq]
    rw [Summable.tsum_finsetSum (fun m _ ↦ summable_sum fun k _ ↦ hsum m k)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Summable.tsum_finsetSum (fun k _ ↦ hsum m k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp
    exact norm_lp_complex_sq _

@[simp]
theorem l2MatrixCoordEquiv_apply {N : ℕ} {r : ℤ} {n : ℕ} (f : l2Matrix N r n)
    (m k : Fin n) (μ : Lambda N r) :
    l2MatrixCoordEquiv N r n f m k μ = f μ m k := by rfl

@[simp]
theorem l2MatrixCoordEquiv_symm_apply {N : ℕ} {r : ℤ} {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (lp (fun _ : Lambda N r ↦ ℂ) 2))
    (μ : Lambda N r) (m k : Fin n) :
    (l2MatrixCoordEquiv N r n).symm M μ m k = M m k μ := by rfl

/-- Coordinate isometric isomorphism identifying $L^2(\Omega, \mathcal{M}_n)$ with
$M_n(L^2(\Omega, \mathbb{C}))$. -/
def L2MatrixCoordEquiv (N n : ℕ) :
    L2Matrix N n ≃ₗᵢ[ℂ] Matrix (Fin n) (Fin n) (Lp ℂ 2 (volume.restrict (omegaSet N))) where
  toFun F := Matrix.of fun m k ↦ (matProjCLM m k).compLp F
  map_add' F G := Matrix.ext fun m k ↦ Lp.ext <| by
    simp only [Matrix.add_apply, Matrix.of_apply]
    filter_upwards [(matProjCLM m k).coeFn_compLp (F + G), Lp.coeFn_add F G,
      Lp.coeFn_add ((matProjCLM m k).compLp F) ((matProjCLM m k).compLp G),
      (matProjCLM m k).coeFn_compLp F, (matProjCLM m k).coeFn_compLp G]
      with x hxFG hAdd hxAddLp hxF hxG
    rw [hxFG, hxAddLp, Pi.add_apply, hxF, hxG, hAdd, Pi.add_apply, map_add]
  map_smul' c F := Matrix.ext fun m k ↦ Lp.ext <| by
    simp only [Matrix.smul_apply, Matrix.of_apply, RingHom.id_apply]
    filter_upwards [(matProjCLM m k).coeFn_compLp (c • F), Lp.coeFn_smul c F,
      Lp.coeFn_smul c ((matProjCLM m k).compLp F),
      (matProjCLM m k).coeFn_compLp F] with x hxcF hSmul hxcFLp hxF
    rw [hxcF, hxcFLp, Pi.smul_apply, hxF, hSmul, Pi.smul_apply, map_smul]
  invFun M := ∑ m : Fin n, ∑ k : Fin n, (matEmbedCLM m k).compLp (M m k)
  left_inv F := by
    refine Lp.ext ?_
    have hae : ∀ m k : Fin n,
        (((matEmbedCLM m k).compLp ((matProjCLM m k).compLp F)) : ℝ → Mat n)
          =ᵐ[volume.restrict (omegaSet N)]
          fun x ↦ matEmbedCLM m k ((F : ℝ → Mat n) x m k) := fun m k ↦ by
      have h1 := (matEmbedCLM m k).coeFn_compLp ((matProjCLM m k).compLp F)
      have h2 := (matProjCLM m k).coeFn_compLp F
      filter_upwards [h1, h2] with x hx1 hx2
      rw [hx1, hx2, matProjCLM_apply]
    have hsum1 :
        (((∑ m : Fin n, ∑ k : Fin n,
            (matEmbedCLM m k).compLp ((matProjCLM m k).compLp F)) : L2Matrix N n) : ℝ → Mat n)
          =ᵐ[volume.restrict (omegaSet N)]
        fun x ↦ ∑ m : Fin n, ∑ k : Fin n,
          matEmbedCLM m k ((F : ℝ → Mat n) x m k) := by
      refine (coeFn_lp_finset_sum Finset.univ _).trans ?_
      have hinner : ∀ m : Fin n,
          (((∑ k : Fin n, (matEmbedCLM m k).compLp ((matProjCLM m k).compLp F)) :
              L2Matrix N n) : ℝ → Mat n)
            =ᵐ[volume.restrict (omegaSet N)]
          fun x ↦ ∑ k : Fin n, matEmbedCLM m k ((F : ℝ → Mat n) x m k) := fun m ↦ by
        refine (coeFn_lp_finset_sum Finset.univ _).trans ?_
        have hall := (ae_ball_iff (Finset.countable_toSet Finset.univ)).mpr fun k _ ↦ hae m k
        filter_upwards [hall] with x hx
        exact Finset.sum_congr rfl fun k hk ↦ hx k hk
      have hall := (ae_ball_iff (Finset.countable_toSet Finset.univ)).mpr fun m _ ↦ hinner m
      filter_upwards [hall] with x hx
      exact Finset.sum_congr rfl fun m hm ↦ hx m hm
    filter_upwards [hsum1] with x hx
    change (((∑ m : Fin n, ∑ k : Fin n,
        (matEmbedCLM m k).compLp ((matProjCLM m k).compLp F)) : L2Matrix N n) : ℝ → Mat n) x =
      (F : ℝ → Mat n) x
    rw [hx]
    ext m' k'
    simp [Matrix.sum_apply, ite_and]
  right_inv M := Matrix.ext fun m₀ k₀ ↦ by
    refine Lp.ext ?_
    have hcomp := (matProjCLM m₀ k₀).coeFn_compLp
      (∑ m : Fin n, ∑ k : Fin n, (matEmbedCLM m k).compLp (M m k))
    have hae : ∀ m k : Fin n,
        (((matEmbedCLM m k).compLp (M m k)) : ℝ → Mat n) =ᵐ[volume.restrict (omegaSet N)]
          fun x ↦ matEmbedCLM m k ((M m k : ℝ → ℂ) x) := fun m k ↦
      (matEmbedCLM m k).coeFn_compLp (M m k)
    have hsum1 :
        (((∑ m : Fin n, ∑ k : Fin n, (matEmbedCLM m k).compLp (M m k)) : L2Matrix N n) : ℝ → Mat n)
          =ᵐ[volume.restrict (omegaSet N)]
        fun x ↦ ∑ m : Fin n, ∑ k : Fin n, matEmbedCLM m k ((M m k : ℝ → ℂ) x) := by
      refine (coeFn_lp_finset_sum Finset.univ _).trans ?_
      have hinner : ∀ m : Fin n,
          (((∑ k : Fin n, (matEmbedCLM m k).compLp (M m k)) : L2Matrix N n) : ℝ → Mat n)
            =ᵐ[volume.restrict (omegaSet N)]
          fun x ↦ ∑ k : Fin n, matEmbedCLM m k ((M m k : ℝ → ℂ) x) := fun m ↦ by
        refine (coeFn_lp_finset_sum Finset.univ _).trans ?_
        have hall := (ae_ball_iff (Finset.countable_toSet Finset.univ)).mpr fun k _ ↦ hae m k
        filter_upwards [hall] with x hx
        exact Finset.sum_congr rfl fun k hk ↦ hx k hk
      have hall := (ae_ball_iff (Finset.countable_toSet Finset.univ)).mpr fun m _ ↦ hinner m
      filter_upwards [hall] with x hx
      exact Finset.sum_congr rfl fun m hm ↦ hx m hm
    filter_upwards [hcomp, hsum1] with x hx1 hx2
    change (((matProjCLM m₀ k₀).compLp _) : ℝ → ℂ) x = _
    rw [hx1, hx2]
    simp [ite_and]
  norm_map' F := by
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    change ‖Matrix.of fun m k ↦ (matProjCLM m k).compLp F‖ ^ 2 = ‖F‖ ^ 2
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
      norm_L2Matrix_sq]
    dsimp only [Matrix.of_apply]
    simp_rw [Real.rpow_two]
    have hcoord : ∀ m k : Fin n,
        ‖(matProjCLM m k).compLp F‖ ^ 2 = ∫ x in omegaSet N, ‖(F : ℝ → Mat n) x m k‖ ^ 2 := by
      intro m k
      rw [MeasureTheory.norm_Lp_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [(matProjCLM m k).coeFn_compLp F] with x hx
      change ‖(((matProjCLM m k).compLp F) : ℝ → ℂ) x‖ ^ 2 = _
      rw [hx]; rfl
    simp_rw [hcoord]
    have hint : ∀ m k : Fin n,
        Integrable (fun x : ℝ ↦ ‖(F : ℝ → Mat n) x m k‖ ^ 2) (volume.restrict (omegaSet N)) := by
      intro m k
      have hmem := Lp.memLp ((matProjCLM m k).compLp F)
      refine hmem.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top |>.congr ?_
      filter_upwards [(matProjCLM m k).coeFn_compLp F] with x hx
      change ‖(((matProjCLM m k).compLp F) : ℝ → ℂ) x‖ ^ (2 : ℝ≥0∞).toReal = _
      rw [hx, show ((2 : ℝ≥0∞).toReal : ℝ) = 2 by norm_num, Real.rpow_two]; rfl
    have hsum_m : ∀ m : Fin n,
        ∑ k : Fin n, ∫ x in omegaSet N, ‖(F : ℝ → Mat n) x m k‖ ^ 2 =
           ∫ x in omegaSet N, ∑ k : Fin n, ‖(F : ℝ → Mat n) x m k‖ ^ 2 :=
      fun m ↦ (integral_sum_finset Finset.univ fun k _ ↦ hint m k).symm
    simp_rw [hsum_m]
    rw [← integral_sum_finset Finset.univ
      fun m _ ↦ integrable_sum_finset Finset.univ fun k _ ↦ hint m k]
    exact integral_congr_ae (ae_of_all _ fun x ↦ (norm_mat_sq ((F : ℝ → Mat n) x)).symm)

/-- Almost-everywhere evaluation of the `(m, k)` entry of `L2MatrixCoordEquiv`. -/
theorem coeFn_L2MatrixCoordEquiv {N n : ℕ} (F : L2Matrix N n) (m k : Fin n) :
    (L2MatrixCoordEquiv N n F m k : ℝ → ℂ) =ᵐ[volume.restrict (omegaSet N)]
      fun x ↦ (F : ℝ → Mat n) x m k :=
  (matProjCLM m k).coeFn_compLp F

/-- Almost-everywhere evaluation of `(L2MatrixCoordEquiv N n).symm`. -/
theorem coeFn_L2MatrixCoordEquiv_symm {N n : ℕ}
    (M : Matrix (Fin n) (Fin n) (Lp ℂ 2 (volume.restrict (omegaSet N)))) :
    ((L2MatrixCoordEquiv N n).symm M : ℝ → Mat n) =ᵐ[volume.restrict (omegaSet N)]
      fun x ↦ Matrix.of fun m k ↦ (M m k : ℝ → ℂ) x := by
  have hae : ∀ m k : Fin n,
      (L2MatrixCoordEquiv N n ((L2MatrixCoordEquiv N n).symm M) m k : ℝ → ℂ)
        =ᵐ[volume.restrict (omegaSet N)]
      fun x ↦ ((L2MatrixCoordEquiv N n).symm M : ℝ → Mat n) x m k :=
    fun m k ↦ coeFn_L2MatrixCoordEquiv ((L2MatrixCoordEquiv N n).symm M) m k
  have hall := (ae_ball_iff (Finset.countable_toSet (Finset.univ : Finset (Fin n × Fin n)))).mpr
    fun p _ ↦ hae p.1 p.2
  filter_upwards [hall] with x hx
  ext m k
  have hmk := hx (m, k) (Finset.mem_univ _)
  rw [LinearIsometryEquiv.apply_symm_apply] at hmk
  exact hmk.symm

private def matrixMapLinearIsometryEquiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (n : ℕ) (e : E₁ ≃ₗᵢ[ℂ] E₂) :
    Matrix (Fin n) (Fin n) E₁ ≃ₗᵢ[ℂ] Matrix (Fin n) (Fin n) E₂ where
  toFun M := Matrix.of fun m k ↦ e (M m k)
  map_add' _ _ := Matrix.ext fun _ _ ↦ map_add e _ _
  map_smul' _ _ := Matrix.ext fun _ _ ↦ map_smul e _ _
  invFun M := Matrix.of fun m k ↦ e.symm (M m k)
  left_inv _ := Matrix.ext fun _ _ ↦ e.symm_apply_apply _
  right_inv _ := Matrix.ext fun _ _ ↦ e.apply_symm_apply _
  norm_map' _ := by simp [Matrix.frobenius_norm_def, e.norm_map]

private lemma summable_inner_lp_complex {ι : Type*}
    (u v : lp (fun _ : ι ↦ ℂ) 2) :
    Summable (fun i : ι ↦ ⟪(u i : ℂ), (v i : ℂ)⟫_ℂ) := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hu : Summable (fun i : ι ↦ ‖u i‖ ^ 2) := by
    simpa [h2, Real.rpow_two] using u.2.summable (by norm_num)
  have hv : Summable (fun i : ι ↦ ‖v i‖ ^ 2) := by
    simpa [h2, Real.rpow_two] using v.2.summable (by norm_num)
  refine Summable.of_norm_bounded ((hu.add hv).div_const 2) fun i ↦ ?_
  have hcs : ‖⟪(u i : ℂ), (v i : ℂ)⟫_ℂ‖ ≤ ‖u i‖ * ‖v i‖ := norm_inner_le_norm _ _
  have hamgm : 2 * ‖u i‖ * ‖v i‖ ≤ ‖u i‖ ^ 2 + ‖v i‖ ^ 2 := two_mul_le_add_sq ‖u i‖ ‖v i‖
  linarith

private lemma inner_l2MatrixCoordEquiv {N : ℕ} {r : ℤ} {n : ℕ} (f g : l2Matrix N r n) :
    ⟪l2MatrixCoordEquiv N r n f, l2MatrixCoordEquiv N r n g⟫_ℂ = ⟪f, g⟫_ℂ := by
  rw [Matrix.frobenius_inner_def, lp.inner_eq_tsum]
  have hsum : ∀ m k : Fin n,
      Summable (fun μ : Lambda N r ↦ ⟪(f μ m k : ℂ), (g μ m k : ℂ)⟫_ℂ) := fun m k ↦
    summable_inner_lp_complex (l2MatrixCoordEquiv N r n f m k) (l2MatrixCoordEquiv N r n g m k)
  have hcoord : ∀ m k : Fin n,
      ⟪l2MatrixCoordEquiv N r n f m k, l2MatrixCoordEquiv N r n g m k⟫_ℂ =
        ∑' μ : Lambda N r, ⟪(f μ m k : ℂ), (g μ m k : ℂ)⟫_ℂ :=
    fun m k ↦ lp.inner_eq_tsum (l2MatrixCoordEquiv N r n f m k) (l2MatrixCoordEquiv N r n g m k)
  simp_rw [hcoord]
  have hrow : ∀ m : Fin n,
      ∑ k : Fin n, (∑' μ : Lambda N r, ⟪(f μ m k : ℂ), (g μ m k : ℂ)⟫_ℂ) =
        ∑' μ : Lambda N r, ∑ k : Fin n, ⟪(f μ m k : ℂ), (g μ m k : ℂ)⟫_ℂ :=
    fun m ↦ (Summable.tsum_finsetSum (fun k _ ↦ hsum m k)).symm
  simp_rw [hrow]
  rw [← Summable.tsum_finsetSum (fun m _ ↦ summable_sum fun k _ ↦ hsum m k)]
  exact tsum_congr fun μ ↦ (Matrix.frobenius_inner_def (f μ) (g μ)).symm

private lemma inner_L2MatrixCoordEquiv {N n : ℕ} (F G : L2Matrix N n) :
    ⟪L2MatrixCoordEquiv N n F, L2MatrixCoordEquiv N n G⟫_ℂ = ⟪F, G⟫_ℂ := by
  rw [Matrix.frobenius_inner_def, L2.inner_def]
  have hcoord : ∀ m k : Fin n,
      ⟪L2MatrixCoordEquiv N n F m k, L2MatrixCoordEquiv N n G m k⟫_ℂ =
        ∫ x in omegaSet N, ⟪((F : ℝ → Mat n) x m k : ℂ), ((G : ℝ → Mat n) x m k : ℂ)⟫_ℂ := by
    intro m k
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_L2MatrixCoordEquiv F m k, coeFn_L2MatrixCoordEquiv G m k] with x hx1 hx2
    rw [hx1, hx2]
  simp_rw [hcoord]
  have hint : ∀ m k : Fin n,
      Integrable (fun x : ℝ ↦ ⟪((F : ℝ → Mat n) x m k : ℂ), ((G : ℝ → Mat n) x m k : ℂ)⟫_ℂ)
        (volume.restrict (omegaSet N)) := by
    intro m k
    refine (L2.integrable_inner (L2MatrixCoordEquiv N n F m k)
      (L2MatrixCoordEquiv N n G m k)).congr ?_
    filter_upwards [coeFn_L2MatrixCoordEquiv F m k, coeFn_L2MatrixCoordEquiv G m k] with x hx1 hx2
    rw [hx1, hx2]
  have hrow : ∀ m : Fin n,
      ∑ k : Fin n,
        (∫ x in omegaSet N, ⟪((F : ℝ → Mat n) x m k : ℂ), ((G : ℝ → Mat n) x m k : ℂ)⟫_ℂ) =
      ∫ x in omegaSet N,
        ∑ k : Fin n, ⟪((F : ℝ → Mat n) x m k : ℂ), ((G : ℝ → Mat n) x m k : ℂ)⟫_ℂ :=
    fun m ↦ (integral_sum_finset Finset.univ fun k _ ↦ hint m k).symm
  simp_rw [hrow]
  rw [← integral_sum_finset Finset.univ
    fun m _ ↦ integrable_sum_finset Finset.univ fun k _ ↦ hint m k]
  exact integral_congr_ae (ae_of_all _ fun x ↦
    (Matrix.frobenius_inner_def ((F : ℝ → Mat n) x) ((G : ℝ → Mat n) x)).symm)

/-- Matrix-valued Fourier transform $\mathcal{F} : \ell^2(\Lambda, \mathcal{M}_n) \to
L^2(\Omega, \mathcal{M}_n)$, realized as a `LinearIsometryEquiv` whose inverse $\mathcal{F}^{-1}$
is `(fourierEquiv hN hr).symm`. -/
def fourierEquiv {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) {n : ℕ} :
    l2Matrix N r n ≃ₗᵢ[ℂ] L2Matrix N n :=
  (l2MatrixCoordEquiv N r n).trans <|
    (matrixMapLinearIsometryEquiv n (omegaLambdaHilbertBasis hN hr).repr.symm).trans
      (L2MatrixCoordEquiv N n).symm

/-- Parseval identity for the matrix-valued Fourier transform:
$\langle \mathbf{f}, \mathbf{g} \rangle_{\ell^2} =
\langle \mathcal{F}(\mathbf{f}), \mathcal{F}(\mathbf{g}) \rangle_{L^2}$. -/
@[simp]
theorem inner_fourierEquiv {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) {n : ℕ}
    (f g : l2Matrix N r n) :
    ⟪fourierEquiv hN hr f, fourierEquiv hN hr g⟫_ℂ = ⟪f, g⟫_ℂ := by
  rw [← inner_L2MatrixCoordEquiv, ← inner_l2MatrixCoordEquiv f g]
  have hF : L2MatrixCoordEquiv N n (fourierEquiv hN hr f) =
      matrixMapLinearIsometryEquiv n (omegaLambdaHilbertBasis hN hr).repr.symm
        (l2MatrixCoordEquiv N r n f) := by
    simp [fourierEquiv]
  have hG : L2MatrixCoordEquiv N n (fourierEquiv hN hr g) =
      matrixMapLinearIsometryEquiv n (omegaLambdaHilbertBasis hN hr).repr.symm
        (l2MatrixCoordEquiv N r n g) := by
    simp [fourierEquiv]
  rw [hF, hG, Matrix.frobenius_inner_def, Matrix.frobenius_inner_def]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  change ⟪(omegaLambdaHilbertBasis hN hr).repr.symm (l2MatrixCoordEquiv N r n f m k),
      (omegaLambdaHilbertBasis hN hr).repr.symm (l2MatrixCoordEquiv N r n g m k)⟫_ℂ = _
  exact (omegaLambdaHilbertBasis hN hr).repr.symm.inner_map_map _ _

/-- Plancherel formula for the matrix-valued Fourier transform:
$\|\mathbf{f}\|_{\ell^2} = \|\mathcal{F}(\mathbf{f})\|_{L^2}$. -/
theorem norm_fourierEquiv {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) {n : ℕ}
    (f : l2Matrix N r n) :
    ‖fourierEquiv hN hr f‖ = ‖f‖ :=
  (fourierEquiv hN hr (n := n)).norm_map f

/-- Entrywise unconditional Fourier series convergence in $L^2(\Omega)$. -/
theorem hasSum_fourierEquiv_entry {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) {n : ℕ}
    (f : l2Matrix N r n) (m k : Fin n) :
    HasSum
      (fun μ : Lambda N r ↦
        f μ m k • MeasureTheory.expFreqLp (omegaSet N) (volume_omegaSet_ne_top N) (μ : ℝ))
      (L2MatrixCoordEquiv N n (fourierEquiv hN hr f) m k) := by
  have hcoord :
      L2MatrixCoordEquiv N n (fourierEquiv hN hr f) m k =
        (omegaLambdaHilbertBasis hN hr).repr.symm (l2MatrixCoordEquiv N r n f m k) := by
    simp [fourierEquiv, matrixMapLinearIsometryEquiv]
  rw [hcoord]
  simpa [omegaLambdaHilbertBasis_apply] using
    (omegaLambdaHilbertBasis hN hr).hasSum_repr_symm (l2MatrixCoordEquiv N r n f m k)

/-- Inverse matrix-valued Fourier transform entrywise integral formula:
$(\mathcal{F}^{-1}\mathbf{F})(\lambda)_{m,k} = \int_\Omega F_{m,k}(x) e^{-2\pi i\lambda x}\,dx$. -/
theorem fourierEquiv_symm_apply_eq_integral {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) {n : ℕ}
    (F : L2Matrix N n) (μ : Lambda N r) (m k : Fin n) :
    (fourierEquiv hN hr).symm F μ m k =
      ∫ x in omegaSet N,
        (F : ℝ → Mat n) x m k * Complex.exp (-(2 * Real.pi * Complex.I * (μ : ℝ) * x)) := by
  have h1 :
      (fourierEquiv hN hr).symm F μ m k =
        ⟪omegaLambdaHilbertBasis hN hr μ, L2MatrixCoordEquiv N n F m k⟫_ℂ := by
    rw [← l2MatrixCoordEquiv_apply ((fourierEquiv hN hr).symm F) m k μ]
    have hcoord_gen : ∀ f : l2Matrix N r n,
        L2MatrixCoordEquiv N n (fourierEquiv hN hr f) m k =
          (omegaLambdaHilbertBasis hN hr).repr.symm (l2MatrixCoordEquiv N r n f m k) := by
      intro f; simp [fourierEquiv, matrixMapLinearIsometryEquiv]
    have hcoord := hcoord_gen ((fourierEquiv hN hr).symm F)
    rw [LinearIsometryEquiv.apply_symm_apply] at hcoord
    have hmat :
        l2MatrixCoordEquiv N r n ((fourierEquiv hN hr).symm F) m k =
          (omegaLambdaHilbertBasis hN hr).repr (L2MatrixCoordEquiv N n F m k) := by
      simpa using congrArg (omegaLambdaHilbertBasis hN hr).repr hcoord.symm
    rw [hmat, HilbertBasis.repr_apply_apply]
  rw [h1, omegaLambdaHilbertBasis_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MeasureTheory.coeFn_expFreqLp (omegaSet N) (volume_omegaSet_ne_top N) (μ : ℝ),
    coeFn_L2MatrixCoordEquiv F m k] with x hx1 hx2
  rw [hx1, hx2, RCLike.inner_apply, MeasureTheory.expFreqFun_def, ← Complex.exp_conj]
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  congr 1; congr 1; ring

/-- Fourier transform of a single-frequency matrix atom `l2MatrixSingle μ A`. -/
theorem fourierEquiv_l2MatrixSingle_ae {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) {n : ℕ}
    (μ : Lambda N r) (A : Mat n) :
    (fourierEquiv hN hr (l2MatrixSingle μ A) : ℝ → Mat n) =ᵐ[volume.restrict (omegaSet N)]
      fun x ↦ Complex.exp (2 * Real.pi * Complex.I * ((μ : ℝ) * x)) • A := by
  have hcoord : ∀ m k : Fin n,
      L2MatrixCoordEquiv N n (fourierEquiv hN hr (l2MatrixSingle μ A)) m k =
        A m k • MeasureTheory.expFreqLp (omegaSet N) (volume_omegaSet_ne_top N) (μ : ℝ) := by
    intro m k
    have hsum := hasSum_fourierEquiv_entry hN hr (l2MatrixSingle μ A) m k
    refine hsum.unique ?_
    have hsingle := hasSum_single
      (f := fun ν : Lambda N r ↦
        (l2MatrixSingle μ A ν m k) •
          MeasureTheory.expFreqLp (omegaSet N) (volume_omegaSet_ne_top N) (ν : ℝ))
      μ (fun ν hne ↦ by rw [l2MatrixSingle_apply_of_ne hne, Matrix.zero_apply, zero_smul])
    simpa only [l2MatrixSingle_apply_self] using hsingle
  have hsymm := coeFn_L2MatrixCoordEquiv_symm
    (L2MatrixCoordEquiv N n (fourierEquiv hN hr (l2MatrixSingle μ A)))
  rw [LinearIsometryEquiv.symm_apply_apply] at hsymm
  have hexp := MeasureTheory.coeFn_expFreqLp (omegaSet N) (volume_omegaSet_ne_top N) (μ : ℝ)
  have hsmul : ∀ m k : Fin n,
      (((A m k • MeasureTheory.expFreqLp (omegaSet N) (volume_omegaSet_ne_top N) (μ : ℝ)) :
          Lp ℂ 2 (volume.restrict (omegaSet N))) : ℝ → ℂ)
        =ᵐ[volume.restrict (omegaSet N)]
      fun x ↦ A m k * Complex.exp (2 * Real.pi * Complex.I * ((μ : ℝ) * x)) := fun m k ↦ by
    filter_upwards [Lp.coeFn_smul (A m k)
        (MeasureTheory.expFreqLp (omegaSet N) (volume_omegaSet_ne_top N) (μ : ℝ)),
      hexp] with x hx1 hx2
    rw [hx1, Pi.smul_apply, hx2, smul_eq_mul, MeasureTheory.expFreqFun_def]
  have hall := (ae_ball_iff (Finset.countable_toSet (Finset.univ : Finset (Fin n × Fin n)))).mpr
    fun p _ ↦ by
      have hp := hsmul p.1 p.2
      rwa [← hcoord p.1 p.2] at hp
  filter_upwards [hsymm, hall] with x hx1 hx2
  rw [hx1]
  ext m k
  rw [Matrix.of_apply, hx2 (m, k) (Finset.mem_univ _), Matrix.smul_apply, smul_eq_mul, mul_comm]

private lemma memLp_modulateScalar (N : ℕ) (u : ℝ)
    (g : Lp ℂ 2 (volume.restrict (omegaSet N))) :
    MemLp (fun x : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * ((u : ℝ) * x)) * (g : ℝ → ℂ) x)
      2 (volume.restrict (omegaSet N)) := by
  have hcont : Continuous
      (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ((u : ℝ) * x))) := by fun_prop
  refine (Lp.memLp g).norm.mono'
    (hcont.aestronglyMeasurable.mul (Lp.memLp g).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul,
    show (2 : ℂ) * Real.pi * Complex.I * ((u : ℂ) * (x : ℂ)) =
      ((2 * Real.pi * (u * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

private def modulateScalarL2 (N : ℕ) (u : ℝ) :
    Lp ℂ 2 (volume.restrict (omegaSet N)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict (omegaSet N)) where
  toFun g := (memLp_modulateScalar N u g).toLp _
  map_add' g₁ g₂ := by
    refine Lp.ext ?_
    filter_upwards [(memLp_modulateScalar N u (g₁ + g₂)).coeFn_toLp, Lp.coeFn_add g₁ g₂,
      Lp.coeFn_add ((memLp_modulateScalar N u g₁).toLp _) ((memLp_modulateScalar N u g₂).toLp _),
      (memLp_modulateScalar N u g₁).coeFn_toLp, (memLp_modulateScalar N u g₂).coeFn_toLp]
      with x hxFG_mod hxFG hxAdd hxF hxG
    rw [hxFG_mod, hxAdd, Pi.add_apply, hxF, hxG, hxFG, Pi.add_apply, mul_add]
  map_smul' c g := by
    refine Lp.ext ?_
    filter_upwards [(memLp_modulateScalar N u (c • g)).coeFn_toLp, Lp.coeFn_smul c g,
      Lp.coeFn_smul c ((memLp_modulateScalar N u g).toLp _),
      (memLp_modulateScalar N u g).coeFn_toLp] with x hxcF_mod hxcF hxc hxF
    rw [RingHom.id_apply, hxcF_mod, hxc, Pi.smul_apply, hxF, hxcF, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    ring
  invFun g := (memLp_modulateScalar N (-u) g).toLp _
  left_inv g := by
    refine Lp.ext ?_
    filter_upwards [(memLp_modulateScalar N (-u) ((memLp_modulateScalar N u g).toLp _)).coeFn_toLp,
      (memLp_modulateScalar N u g).coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, ← mul_assoc, ← Complex.exp_add,
      show 2 * Real.pi * Complex.I * (((-u : ℝ) : ℂ) * (x : ℂ)) +
          2 * Real.pi * Complex.I * ((u : ℂ) * (x : ℂ)) = 0 by push_cast; ring,
      Complex.exp_zero, one_mul]
  right_inv g := by
    refine Lp.ext ?_
    filter_upwards [(memLp_modulateScalar N u ((memLp_modulateScalar N (-u) g).toLp _)).coeFn_toLp,
      (memLp_modulateScalar N (-u) g).coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, ← mul_assoc, ← Complex.exp_add,
      show 2 * Real.pi * Complex.I * ((u : ℂ) * (x : ℂ)) +
          2 * Real.pi * Complex.I * (((-u : ℝ) : ℂ) * (x : ℂ)) = 0 by push_cast; ring,
      Complex.exp_zero, one_mul]
  norm_map' g := by
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    rw [MeasureTheory.norm_Lp_sq_eq_integral, MeasureTheory.norm_Lp_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_modulateScalar N u g).coeFn_toLp] with x hx
    dsimp
    rw [hx, norm_mul,
      show (2 : ℂ) * Real.pi * Complex.I * ((u : ℂ) * (x : ℂ)) =
        ((2 * Real.pi * (u * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Unitary frequency-modulation operator multiplying by $e^{2\pi i u x}$ on
$L^2(\Omega, \mathcal{M}_n)$. -/
def modulateL2 (N n : ℕ) (u : ℝ) : L2Matrix N n ≃ₗᵢ[ℂ] L2Matrix N n :=
  (L2MatrixCoordEquiv N n).trans <|
    (matrixMapLinearIsometryEquiv n (modulateScalarL2 N u)).trans
      (L2MatrixCoordEquiv N n).symm

/-- Almost-everywhere evaluation of `modulateL2`. -/
theorem coeFn_modulateL2 {N n : ℕ} (u : ℝ) (F : L2Matrix N n) :
    (modulateL2 N n u F : ℝ → Mat n) =ᵐ[volume.restrict (omegaSet N)]
      fun x ↦ Complex.exp (2 * Real.pi * Complex.I * ((u : ℝ) * x)) • (F : ℝ → Mat n) x := by
  have hsymm := coeFn_L2MatrixCoordEquiv_symm
    (matrixMapLinearIsometryEquiv n (modulateScalarL2 N u) (L2MatrixCoordEquiv N n F))
  have hae : ∀ m k : Fin n,
      (modulateScalarL2 N u (L2MatrixCoordEquiv N n F m k) : ℝ → ℂ)
        =ᵐ[volume.restrict (omegaSet N)]
      fun x ↦ Complex.exp (2 * Real.pi * Complex.I * ((u : ℝ) * x)) * (F : ℝ → Mat n) x m k :=
    fun m k ↦ by
      filter_upwards [(memLp_modulateScalar N u (L2MatrixCoordEquiv N n F m k)).coeFn_toLp,
        coeFn_L2MatrixCoordEquiv F m k] with x hx1 hx2
      change ((memLp_modulateScalar N u (L2MatrixCoordEquiv N n F m k)).toLp _ : ℝ → ℂ) x = _
      rw [hx1, hx2]
  have hall := (ae_ball_iff (Finset.countable_toSet (Finset.univ : Finset (Fin n × Fin n)))).mpr
    fun p _ ↦ hae p.1 p.2
  filter_upwards [hsymm, hall] with x hx1 hx2
  change ((L2MatrixCoordEquiv N n).symm
      (matrixMapLinearIsometryEquiv n (modulateScalarL2 N u) (L2MatrixCoordEquiv N n F)) :
      ℝ → Mat n) x = _
  rw [hx1]
  ext m k
  change (modulateScalarL2 N u (L2MatrixCoordEquiv N n F m k) : ℝ → ℂ) x = _
  rw [hx2 (m, k) (Finset.mem_univ _), Matrix.smul_apply, smul_eq_mul]

/-- Shift-modulation identity in $L^2(\Omega, \mathcal{M}_n)$:
$\mathcal{F}(\mathcal{D}_{2N\lambda}\mathbf{f}) =
e^{4\pi i N\lambda\cdot}\mathcal{F}(\mathbf{f})$. -/
theorem fourierEquiv_shiftOp {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) {n : ℕ}
    (ν : Lambda N r) (f : l2Matrix N r n) :
    fourierEquiv hN hr (shiftOp N r ν f) =
      modulateL2 N n (2 * (N : ℝ) * (ν : ℝ)) (fourierEquiv hN hr f) := by
  classical
  let L₁ : l2Matrix N r n →L[ℂ] L2Matrix N n :=
    (fourierEquiv hN hr (n := n)).toLinearIsometry.toContinuousLinearMap.comp
      (shiftOp N r (n := n) ν).toLinearIsometry.toContinuousLinearMap
  let L₂ : l2Matrix N r n →L[ℂ] L2Matrix N n :=
    (modulateL2 N n (2 * (N : ℝ) * (ν : ℝ))).toLinearIsometry.toContinuousLinearMap.comp
      (fourierEquiv hN hr (n := n)).toLinearIsometry.toContinuousLinearMap
  have hsingle : ∀ μ : Lambda N r, ∀ A : Mat n,
      L₁ (l2MatrixSingle μ A) = L₂ (l2MatrixSingle μ A) := by
    intro μ A
    change fourierEquiv hN hr (shiftOp N r ν (l2MatrixSingle μ A)) =
      modulateL2 N n (2 * (N : ℝ) * (ν : ℝ)) (fourierEquiv hN hr (l2MatrixSingle μ A))
    rw [shiftOp_l2MatrixSingle]
    refine Lp.ext ?_
    filter_upwards [fourierEquiv_l2MatrixSingle_ae hN hr (lambdaShiftAdd μ ν) A,
      coeFn_modulateL2 (2 * (N : ℝ) * (ν : ℝ)) (fourierEquiv hN hr (l2MatrixSingle μ A)),
      fourierEquiv_l2MatrixSingle_ae hN hr μ A] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3, smul_smul, ← Complex.exp_add, coe_lambdaShiftAdd]
    congr 1; congr 1; push_cast; ring
  have hhasSum : HasSum (fun μ : Lambda N r ↦ l2MatrixSingle μ (f μ)) f :=
    hasSum_l2MatrixSingle f
  change L₁ f = L₂ f
  exact (L₁.hasSum hhasSum).unique <|
    (L₂.hasSum hhasSum).congr_fun fun μ ↦ hsingle μ (f μ)

/-- Almost-everywhere shift-modulation formula:
$\mathcal{F}(\mathcal{D}_{2N\lambda}\mathbf{f})(x) =
e^{4\pi i N\lambda x}\mathcal{F}(\mathbf{f})(x)$. -/
theorem fourierEquiv_shiftOp_ae {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) {n : ℕ}
    (ν : Lambda N r) (f : l2Matrix N r n) :
    (fourierEquiv hN hr (shiftOp N r ν f) : ℝ → Mat n) =ᵐ[volume.restrict (omegaSet N)]
      fun x ↦ Complex.exp (4 * Real.pi * Complex.I * (N : ℝ) * (ν : ℝ) * x) •
        (fourierEquiv hN hr f : ℝ → Mat n) x := by
  rw [fourierEquiv_shiftOp hN hr ν f]
  filter_upwards [coeFn_modulateL2 (2 * (N : ℝ) * (ν : ℝ)) (fourierEquiv hN hr f)] with x hx
  rw [hx]
  congr 2; push_cast; ring

/-- Integral representation of the analysis inner product
$\langle \mathcal{D}_{2N\lambda}\mathbf{g}, \mathbf{f}\rangle_{\ell^2}$ in the frequency domain. -/
theorem inner_shiftOp_eq_integral {N : ℕ} (hN : 0 < N) {r : ℤ} (hr : Odd r) {n : ℕ}
    (ν : Lambda N r) (g f : l2Matrix N r n) :
    ⟪shiftOp N r ν g, f⟫_ℂ =
      ∫ x in omegaSet N,
        (∑ m : Fin n, ∑ k : Fin n,
          conj ((fourierEquiv hN hr g : ℝ → Mat n) x m k) *
            (fourierEquiv hN hr f : ℝ → Mat n) x m k) *
          Complex.exp (-(4 * Real.pi * Complex.I * (N : ℝ) * (ν : ℝ) * x)) := by
  rw [← inner_fourierEquiv hN hr (shiftOp N r ν g) f, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [fourierEquiv_shiftOp_ae hN hr ν g] with x hx
  rw [hx, Matrix.frobenius_inner_smul_left, Matrix.frobenius_inner_eq_sum_conj_mul,
    ← Complex.exp_conj, mul_comm]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  congr 1; ring

end Papers.arxiv_2508_00389
