module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zishun Liu, Sam Power, Yongxin Chen, "A New
   Proof of Sub-Gaussian Norm Concentration Inequality", arXiv:2503.14347,
   https://arxiv.org/abs/2503.14347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.SubgaussianProcess
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2503_14347.SphericalLowerBound

/-!
# AMGF Lower Bound and Operator-Norm Concentration for Sub-Gaussian Random Matrices

This module formalizes Section 3 of `arXiv:2503.14347`:
- The definition of a sub-Gaussian random matrix $A \in \mathbb{R}^{m \times n}$ with variance
  proxy $\sigma^2 > 0$ (Equation (28)),
- The matrix spherical energy $\Phi_{m,n}(B) = \mathbb{E}_{u \sim \mathcal{S}^{m-1},
  v \sim \mathcal{S}^{n-1}}[\exp(u^\top B v)]$ (Equation (29)) and the matrix AMGF
  $\Phi_A(\lambda) = \mathbb{E}_A[\Phi_{m,n}(\lambda A)]$,
- **Lemma 3.1**: $\Phi_{m,n}(\lambda A) \ge
  (1 - \varepsilon^2)^{(m+n)/2} \exp(\varepsilon^2 \|\lambda A\|)$ for $\varepsilon \in (0, 1)$,
- **Theorem 4**: operator-norm concentration
  $\mathbb{P}\left(\|A\| \le \sigma \sqrt{\frac{\log(1/(1-\varepsilon^2))}{\varepsilon^4}(m+n)
  + \frac{2}{\varepsilon^4}\log\frac{1}{\delta}}\right) \ge 1 - \delta$,
- A concrete non-vacuity witness on a rank-one sub-Gaussian random matrix with dependent entries,
  illustrating the paper's remark (`main.tex:297`) that Theorem 4 does not require independent
  matrix entries.

## Main declarations

- `Papers.arxiv_2503_14347.IsSubgaussianMatrix`: sub-Gaussian random matrix with variance proxy
  $\sigma^2 > 0$ (Equation (28)).
- `Papers.arxiv_2503_14347.matrixSphericalEnergy`: matrix energy $\Phi_{m,n}(B)$
  (Equation (29)).
- `Papers.arxiv_2503_14347.matrixAMGF`: matrix AMGF $\Phi_A(\lambda)$.
- `Papers.arxiv_2503_14347.matrixSphericalEnergy_ge`: Lemma 3.1.
- `Papers.arxiv_2503_14347.matrixAMGF_le`: Fubini upper bound $\Phi_A(\lambda) \le
  \exp(\lambda^2 \sigma^2 / 2)$.
- `Papers.arxiv_2503_14347.mgf_matrix_opNorm_le`: operator-norm exponential MGF bound
  (Equation (34)).
- `Papers.arxiv_2503_14347.amgf_matrix_norm_concentration`: Theorem 4.
- `Papers.arxiv_2503_14347.dependent_rankOne_matrix_concentration_witness`: non-vacuity witness
  with dependent matrix entries.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.14347`, Section 3):
- Equation (28): `IsSubgaussianMatrix`.
- Equation (29): `matrixSphericalEnergy`, `matrixAMGF`.
- Lemma 3.1: `matrixSphericalEnergy_ge`.
- Equation (34): `mgf_matrix_opNorm_le`.
- Theorem 4: `amgf_matrix_norm_concentration`.
-/

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2503_14347

public section

/-! ### 1. Sub-Gaussian Random Matrices and Matrix AMGF -/

section MatrixAMGF

private noncomputable def matrixOpLin (m n : ℕ) :
    Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) where
  toFun A := (Matrix.toEuclideanLin A).toContinuousLinearMap
  map_add' A B := by ext v; simp [map_add]
  map_smul' c A := by ext v; simp [map_smul]

private lemma continuous_matrixOpCLM (m n : ℕ) :
    Continuous (fun A : Matrix (Fin m) (Fin n) ℝ ↦
      (Matrix.toEuclideanLin A).toContinuousLinearMap) :=
  LinearMap.continuous_of_finiteDimensional (matrixOpLin m n)

private lemma continuous_matrixOpNorm (m n : ℕ) :
    Continuous (fun A : Matrix (Fin m) (Fin n) ℝ ↦
      ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖) :=
  continuous_norm.comp (continuous_matrixOpCLM m n)

/-- **Sub-Gaussian random matrix (Equation (28))**: A random matrix
$A \in \mathbb{R}^{m \times n}$ on $(\Omega, P)$ is sub-Gaussian with variance proxy $\sigma^2 > 0$
if $\mathbb{E}[A] = 0$ and $\mathbb{E}_A[e^{\lambda u^\top A v}] \le e^{\lambda^2 \sigma^2 / 2}$
for all $\lambda \in \mathbb{R}$, $u \in \mathcal{S}^{m-1}$, and $v \in \mathcal{S}^{n-1}$. -/
def IsSubgaussianMatrix {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (A : Ω → Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) (P : Measure Ω) : Prop :=
  0 < σ ∧
    (∀ i j, ∫ ω, A ω i j ∂P = 0) ∧
    ∀ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)
      (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      HasSubgaussianMGF
        (fun ω ↦ inner ℝ (u : EuclideanSpace ℝ (Fin m))
          (Matrix.toEuclideanLin (A ω) (v : EuclideanSpace ℝ (Fin n))))
        (Real.toNNReal (σ ^ 2)) P

/-- Definitional unfolding for `IsSubgaussianMatrix`. -/
lemma isSubgaussianMatrix_def {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (A : Ω → Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) (P : Measure Ω) :
    IsSubgaussianMatrix A σ P =
      (0 < σ ∧
        (∀ i j, ∫ ω, A ω i j ∂P = 0) ∧
        ∀ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)
          (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
          HasSubgaussianMGF
            (fun ω ↦ inner ℝ (u : EuclideanSpace ℝ (Fin m))
              (Matrix.toEuclideanLin (A ω) (v : EuclideanSpace ℝ (Fin n))))
            (Real.toNNReal (σ ^ 2)) P) := by rfl

/-- **Matrix spherical energy (Equation (29))**:
$\Phi_{m,n}(B) := \mathbb{E}_{u \sim \mathcal{S}^{m-1}, v \sim \mathcal{S}^{n-1}}[e^{u^\top B v}]$
for $B \in \mathbb{R}^{m \times n}$. -/
noncomputable def matrixSphericalEnergy (m n : ℕ) (B : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      Real.exp (inner ℝ (u : EuclideanSpace ℝ (Fin m))
        (Matrix.toEuclideanLin B (v : EuclideanSpace ℝ (Fin n))))
      ∂sphereUniformMeasure m
    ∂sphereUniformMeasure n

/-- Definitional unfolding for `matrixSphericalEnergy`. -/
lemma matrixSphericalEnergy_def (m n : ℕ) (B : Matrix (Fin m) (Fin n) ℝ) :
    matrixSphericalEnergy m n B =
      ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
          Real.exp (inner ℝ (u : EuclideanSpace ℝ (Fin m))
            (Matrix.toEuclideanLin B (v : EuclideanSpace ℝ (Fin n))))
          ∂sphereUniformMeasure m
        ∂sphereUniformMeasure n := by rfl

/-- Iterative representation $\Phi_{m,n}(B) =
$\mathbb{E}_{v \sim \mathcal{S}^{n-1}}[\Phi_m(B v)]$. -/
lemma matrixSphericalEnergy_eq_integral_sphericalEnergy (m n : ℕ)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    matrixSphericalEnergy m n B =
      ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        sphericalEnergy m (Matrix.toEuclideanLin B (v : EuclideanSpace ℝ (Fin n)))
        ∂sphereUniformMeasure n := by
  rw [matrixSphericalEnergy_def]
  congr 1 with v
  rw [sphericalEnergy_def]

/-- **Matrix AMGF**: $\Phi_A(\lambda) = \mathbb{E}_A[\Phi_{m,n}(\lambda A)]$. -/
noncomputable def matrixAMGF {Ω : Type*} [MeasurableSpace Ω] (m n : ℕ)
    (A : Ω → Matrix (Fin m) (Fin n) ℝ) (P : Measure Ω) (lam : ℝ) : ℝ :=
  ∫ ω, matrixSphericalEnergy m n (lam • A ω) ∂P

/-- Definitional unfolding for `matrixAMGF`. -/
lemma matrixAMGF_def {Ω : Type*} [MeasurableSpace Ω] (m n : ℕ)
    (A : Ω → Matrix (Fin m) (Fin n) ℝ) (P : Measure Ω) (lam : ℝ) :
    matrixAMGF m n A P lam = ∫ ω, matrixSphericalEnergy m n (lam • A ω) ∂P := by rfl

private lemma continuous_sphericalEnergy_matrix_apply (m n : ℕ) [NeZero m] :
    Continuous (fun p : Matrix (Fin m) (Fin n) ℝ ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        sphericalEnergy m (Matrix.toEuclideanLin p.1 (p.2 : EuclideanSpace ℝ (Fin n)))) := by
  have hrew : (fun p : Matrix (Fin m) (Fin n) ℝ ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        sphericalEnergy m (Matrix.toEuclideanLin p.1 (p.2 : EuclideanSpace ℝ (Fin n)))) =
      fun p ↦ sphericalEnergyRadial m
        ‖((Matrix.toEuclideanLin p.1).toContinuousLinearMap)
          (p.2 : EuclideanSpace ℝ (Fin n))‖ := by
    ext p
    rw [sphericalEnergy_eq_radial_norm]
    rfl
  rw [hrew]
  refine (continuous_sphericalEnergyRadial m).comp (continuous_norm.comp ?_)
  exact ((continuous_matrixOpCLM m n).comp continuous_fst).clm_apply
    (continuous_subtype_val.comp continuous_snd)

private lemma integrable_sphericalEnergy_matrix_sphere (m n : ℕ) [NeZero m] [NeZero n]
    (B : Matrix (Fin m) (Fin n) ℝ) :
    Integrable (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      sphericalEnergy m (Matrix.toEuclideanLin B (v : EuclideanSpace ℝ (Fin n))))
      (sphereUniformMeasure n) := by
  refine Continuous.integrable_of_hasCompactSupport ?_
    (HasCompactSupport.of_compactSpace _)
  exact (continuous_sphericalEnergy_matrix_apply m n).comp (continuous_const.prodMk continuous_id)

end MatrixAMGF

/-! ### 2. Lemma 3.1: Exponential Lower Bound for $\Phi_{m,n}(\lambda A)$ -/

section MatrixLowerBound

/-- Geometric operator-norm realization on unit spheres: for every $B \in \mathbb{R}^{m \times n}$
($m, n \ge 1$), there exist unit vectors $u \in \mathcal{S}^{m-1}$ and
$\ell \in \mathcal{S}^{n-1}$ such that $\|B\|_{\mathrm{op}} \langle \ell, v \rangle =
\langle u, B v \rangle \le \|B v\|$ for every $v \in \mathcal{S}^{n-1}$. -/
theorem exists_unit_inner_le_opNorm {m n : ℕ} [NeZero m] [NeZero n]
    (B : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (_ : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)
      (ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖ *
          inner ℝ (ℓ : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) ≤
          ‖Matrix.toEuclideanLin B (v : EuclideanSpace ℝ (Fin n))‖ := by
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (Matrix.toEuclideanLin B).toContinuousLinearMap
  rcases eq_or_lt_of_le (norm_nonneg T) with hT0 | hTpos
  · let u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    let ℓ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    refine ⟨u₀, ℓ₀, fun v ↦ ?_⟩
    change ‖T‖ * inner ℝ (ℓ₀ : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) ≤ ‖T v‖
    rw [← hT0, zero_mul]
    exact norm_nonneg _
  · have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨v₀, hv₀_mem, hv₀_max⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMaxOn hne
        (continuous_norm.comp T.continuous).continuousOn
    have hv₀_norm : ‖v₀‖ = 1 := mem_sphere_zero_iff_norm.mp hv₀_mem
    have hTv₀ : ‖T v₀‖ = ‖T‖ := by
      refine le_antisymm ?_ ?_
      · calc ‖T v₀‖ ≤ ‖T‖ * ‖v₀‖ := T.le_opNorm v₀
          _ = ‖T‖ := by rw [hv₀_norm, mul_one]
      · refine ContinuousLinearMap.opNorm_le_iff (norm_nonneg (T v₀)) |>.mpr fun x ↦ ?_
        by_cases hx : x = 0
        · subst hx; simp
        · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
          have hmem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
            rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv,
              Real.norm_of_nonneg hxpos.le, inv_mul_cancel₀ hxpos.ne']
          have hle : ‖T (‖x‖⁻¹ • x)‖ ≤ ‖T v₀‖ := hv₀_max hmem
          rw [map_smul, norm_smul, norm_inv, Real.norm_of_nonneg hxpos.le] at hle
          calc ‖T x‖ = ‖x‖ * (‖x‖⁻¹ * ‖T x‖) := by
                rw [← mul_assoc, mul_inv_cancel₀ hxpos.ne', one_mul]
            _ ≤ ‖x‖ * ‖T v₀‖ := mul_le_mul_of_nonneg_left hle hxpos.le
            _ = ‖T v₀‖ * ‖x‖ := mul_comm _ _
    let w₀ : EuclideanSpace ℝ (Fin m) := T v₀
    have hw₀ : ‖w₀‖ = ‖T‖ := hTv₀
    have hw₀_pos : 0 < ‖w₀‖ := hw₀ ▸ hTpos
    let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 :=
      ⟨‖w₀‖⁻¹ • w₀, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv,
          Real.norm_of_nonneg hw₀_pos.le, inv_mul_cancel₀ hw₀_pos.ne']⟩
    let φ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      (innerSL ℝ (u : EuclideanSpace ℝ (Fin m))).comp T
    let z : EuclideanSpace ℝ (Fin n) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm φ
    have hz_inner : ∀ x : EuclideanSpace ℝ (Fin n),
        inner ℝ z x = inner ℝ (u : EuclideanSpace ℝ (Fin m)) (T x) := fun x ↦ by
      simp [z, φ, InnerProductSpace.toDual_symm_apply]
    have hz_norm : ‖z‖ = ‖T‖ := by
      refine le_antisymm ?_ ?_
      · calc ‖z‖ = ‖φ‖ := LinearIsometryEquiv.norm_map _ φ
          _ ≤ ‖innerSL ℝ (u : EuclideanSpace ℝ (Fin m))‖ * ‖T‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖(u : EuclideanSpace ℝ (Fin m))‖ * ‖T‖ :=
              mul_le_mul_of_nonneg_right (innerSL_apply_norm _ _).le (norm_nonneg T)
          _ = ‖T‖ := by rw [mem_sphere_zero_iff_norm.mp u.2, one_mul]
      · have hzv₀ : inner ℝ z v₀ = ‖T‖ := by
          rw [hz_inner v₀]
          change inner ℝ (‖w₀‖⁻¹ • w₀) w₀ = ‖T‖
          rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
            inv_mul_cancel₀ hw₀_pos.ne', one_mul, hw₀]
        calc ‖T‖ = inner ℝ z v₀ := hzv₀.symm
          _ ≤ ‖z‖ * ‖v₀‖ := real_inner_le_norm z v₀
          _ = ‖z‖ := by rw [hv₀_norm, mul_one]
    have hz_pos : 0 < ‖z‖ := hz_norm ▸ hTpos
    let ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨‖z‖⁻¹ • z, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv,
          Real.norm_of_nonneg hz_pos.le, inv_mul_cancel₀ hz_pos.ne']⟩
    refine ⟨u, ℓ, fun v ↦ ?_⟩
    change ‖T‖ * inner ℝ (ℓ : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) ≤ ‖T v‖
    have h1 : ‖T‖ * inner ℝ (ℓ : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) =
        inner ℝ (u : EuclideanSpace ℝ (Fin m)) (T v) := by
      rw [← hz_norm]
      change ‖z‖ * inner ℝ (‖z‖⁻¹ • z) (v : EuclideanSpace ℝ (Fin n)) = _
      rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hz_pos.ne', one_mul, hz_inner]
    rw [h1]
    calc inner ℝ (u : EuclideanSpace ℝ (Fin m)) (T v)
      _ ≤ ‖(u : EuclideanSpace ℝ (Fin m))‖ * ‖T v‖ := real_inner_le_norm _ _
      _ = ‖T v‖ := by rw [mem_sphere_zero_iff_norm.mp u.2, one_mul]

/-- **Lemma 3.1**: For any matrix $A \in \mathbb{R}^{m \times n}$
($m, n \ge 1$), $\lambda \in \mathbb{R}$, and $\varepsilon \in (0, 1)$,
$$\Phi_{m,n}(\lambda A) \ge (1 - \varepsilon^2)^{(m+n)/2} \exp(\varepsilon^2 \|\lambda A\|).$$ -/
theorem matrixSphericalEnergy_ge {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (1 - ε ^ 2) ^ (((m : ℝ) + (n : ℝ)) / 2) *
      Real.exp (ε ^ 2 * ‖(Matrix.toEuclideanLin (lam • A)).toContinuousLinearMap‖) ≤
      matrixSphericalEnergy m n (lam • A) := by
  have h1m2 : 0 < 1 - ε ^ 2 := by nlinarith
  have hm_pos : 0 < (1 - ε ^ 2) ^ ((m : ℝ) / 2) := Real.rpow_pos_of_pos h1m2 _
  let B : Matrix (Fin m) (Fin n) ℝ := lam • A
  let opNormB : ℝ := ‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖
  obtain ⟨_, ℓ, hℓ⟩ := exists_unit_inner_le_opNorm B
  have hℓ1 : ‖(ℓ : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp ℓ.2
  have hpt : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (1 - ε ^ 2) ^ ((m : ℝ) / 2) *
        Real.exp (inner ℝ (v : EuclideanSpace ℝ (Fin n))
          ((ε * opNormB) • (ℓ : EuclideanSpace ℝ (Fin n)))) ≤
        sphericalEnergy m (Matrix.toEuclideanLin B (v : EuclideanSpace ℝ (Fin n))) := fun v ↦ by
    have hstep1 := sphericalEnergy_ge m (Matrix.toEuclideanLin B (v : EuclideanSpace ℝ (Fin n)))
      1 hε0 hε1
    rw [one_smul] at hstep1
    have hexp_le : Real.exp (inner ℝ (v : EuclideanSpace ℝ (Fin n))
          ((ε * opNormB) • (ℓ : EuclideanSpace ℝ (Fin n)))) ≤
        Real.exp (ε * ‖Matrix.toEuclideanLin B (v : EuclideanSpace ℝ (Fin n))‖) := by
      apply Real.exp_le_exp.mpr
      rw [real_inner_smul_right, real_inner_comm]
      have hbv := hℓ v
      have hmul : ε * (opNormB * inner ℝ (ℓ : EuclideanSpace ℝ (Fin n))
          (v : EuclideanSpace ℝ (Fin n))) ≤
          ε * ‖Matrix.toEuclideanLin B (v : EuclideanSpace ℝ (Fin n))‖ :=
        mul_le_mul_of_nonneg_left hbv hε0.le
      linarith
    exact (mul_le_mul_of_nonneg_left hexp_le hm_pos.le).trans hstep1
  have hint_lhs : Integrable (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (1 - ε ^ 2) ^ ((m : ℝ) / 2) *
        Real.exp (inner ℝ (v : EuclideanSpace ℝ (Fin n))
          ((ε * opNormB) • (ℓ : EuclideanSpace ℝ (Fin n)))))
      (sphereUniformMeasure n) :=
    (integrable_exp_inner_sphere n _).const_mul _
  have hint_rhs : Integrable (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      sphericalEnergy m (Matrix.toEuclideanLin B (v : EuclideanSpace ℝ (Fin n))))
      (sphereUniformMeasure n) :=
    integrable_sphericalEnergy_matrix_sphere m n B
  have hstep2 := sphericalEnergy_ge n (ℓ : EuclideanSpace ℝ (Fin n)) (ε * opNormB) hε0 hε1
  have hnorm_smul : ε * ‖(ε * opNormB) • (ℓ : EuclideanSpace ℝ (Fin n))‖ = ε ^ 2 * opNormB := by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hε0.le (norm_nonneg _)), hℓ1, mul_one]
    ring
  rw [hnorm_smul] at hstep2
  have hrpow_add : (1 - ε ^ 2) ^ (((m : ℝ) + (n : ℝ)) / 2) =
      (1 - ε ^ 2) ^ ((m : ℝ) / 2) * (1 - ε ^ 2) ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_add h1m2]
    congr 1
    ring
  calc (1 - ε ^ 2) ^ (((m : ℝ) + (n : ℝ)) / 2) * Real.exp (ε ^ 2 * opNormB)
    _ = (1 - ε ^ 2) ^ ((m : ℝ) / 2) *
          ((1 - ε ^ 2) ^ ((n : ℝ) / 2) * Real.exp (ε ^ 2 * opNormB)) := by
        rw [hrpow_add, mul_assoc]
    _ ≤ (1 - ε ^ 2) ^ ((m : ℝ) / 2) *
          sphericalEnergy n ((ε * opNormB) • (ℓ : EuclideanSpace ℝ (Fin n))) :=
        mul_le_mul_of_nonneg_left hstep2 hm_pos.le
    _ = ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (1 - ε ^ 2) ^ ((m : ℝ) / 2) *
            Real.exp (inner ℝ (v : EuclideanSpace ℝ (Fin n))
              ((ε * opNormB) • (ℓ : EuclideanSpace ℝ (Fin n))))
          ∂sphereUniformMeasure n := by
        rw [sphericalEnergy_def, integral_const_mul]
    _ ≤ matrixSphericalEnergy m n B := by
        rw [matrixSphericalEnergy_eq_integral_sphericalEnergy]
        exact integral_mono hint_lhs hint_rhs hpt

end MatrixLowerBound

/-! ### 3. Matrix AMGF Upper Bound and Theorem 4 -/

section MatrixConcentration

private abbrev MatFn (m n : ℕ) := Fin m → Fin n → ℝ

private lemma integrable_exp_matrix_triple_prod {Ω : Type*} [MeasurableSpace Ω]
    {m n : ℕ} [NeZero m] [NeZero n]
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} {σ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hA : IsSubgaussianMatrix A σ P) (hAm : ∀ i j, Measurable fun ω ↦ A ω i j) (lam : ℝ) :
    Integrable (fun p : Ω × (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) ↦
      Real.exp (lam * inner ℝ (p.2.2 : EuclideanSpace ℝ (Fin m))
        (Matrix.toEuclideanLin (A p.1) (p.2.1 : EuclideanSpace ℝ (Fin n)))))
      (P.prod ((sphereUniformMeasure n).prod (sphereUniformMeasure m))) := by
  have hinner_eq : (fun p : Ω × (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) ↦
        inner ℝ (p.2.2 : EuclideanSpace ℝ (Fin m))
          (Matrix.toEuclideanLin (A p.1) (p.2.1 : EuclideanSpace ℝ (Fin n)))) =
      fun p ↦ ∑ i : Fin m, ∑ j : Fin n,
        (p.2.2 : EuclideanSpace ℝ (Fin m)) i * A p.1 i j *
          (p.2.1 : EuclideanSpace ℝ (Fin n)) j := by
    ext p
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      EuclideanSpace.inner_eq_star_dotProduct, Matrix.mulVec, dotProduct,
      star_trivial, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hmeas_inner : Measurable (fun p : Ω × (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) ↦
        inner ℝ (p.2.2 : EuclideanSpace ℝ (Fin m))
          (Matrix.toEuclideanLin (A p.1) (p.2.1 : EuclideanSpace ℝ (Fin n)))) := by
    rw [hinner_eq]
    refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
    have hu : Measurable (fun p : Ω × (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) ↦
          (p.2.2 : EuclideanSpace ℝ (Fin m)) i) :=
      ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val).measurable.comp
        (measurable_snd.comp measurable_snd)
    have ha : Measurable (fun p : Ω × (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) ↦ A p.1 i j) :=
      (hAm i j).comp measurable_fst
    have hv : Measurable (fun p : Ω × (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) ↦
          (p.2.1 : EuclideanSpace ℝ (Fin n)) j) :=
      ((EuclideanSpace.proj j).continuous.comp continuous_subtype_val).measurable.comp
        (measurable_fst.comp measurable_snd)
    exact (hu.mul ha).mul hv
  have hmeas : Measurable (fun p : Ω × (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) ↦
        Real.exp (lam * inner ℝ (p.2.2 : EuclideanSpace ℝ (Fin m))
          (Matrix.toEuclideanLin (A p.1) (p.2.1 : EuclideanSpace ℝ (Fin n))))) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hmeas_inner)
  rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun uv ↦ (hA.2.2 uv.2 uv.1).integrable_exp_mul lam, ?_⟩
  have hbound : ∀ uv : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      ‖∫ ω, ‖Real.exp (lam * inner ℝ (uv.2 : EuclideanSpace ℝ (Fin m))
        (Matrix.toEuclideanLin (A ω) (uv.1 : EuclideanSpace ℝ (Fin n))))‖ ∂P‖ ≤
        Real.exp (lam ^ 2 * σ ^ 2 / 2) := fun uv ↦ by
    have hnonneg : 0 ≤ ∫ ω, ‖Real.exp (lam * inner ℝ (uv.2 : EuclideanSpace ℝ (Fin m))
        (Matrix.toEuclideanLin (A ω) (uv.1 : EuclideanSpace ℝ (Fin n))))‖ ∂P :=
      integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hnonneg]
    simp only [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hmgf := (hA.2.2 uv.2 uv.1).mgf_le lam
    have hc : ((Real.toNNReal (σ ^ 2) : ℝ≥0) : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ)
    rw [mgf, hc] at hmgf
    convert hmgf using 2
    ring
  refine (integrable_const (Real.exp (lam ^ 2 * σ ^ 2 / 2))).mono' ?_
    (Filter.Eventually.of_forall hbound)
  exact (hmeas.norm.stronglyMeasurable.integral_prod_left' (μ := P)).aestronglyMeasurable

private lemma integrable_exp_sphere_prod {m n : ℕ} [NeZero m] [NeZero n]
    (B : Matrix (Fin m) (Fin n) ℝ) :
    Integrable (fun uv : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦
      Real.exp (inner ℝ (uv.2 : EuclideanSpace ℝ (Fin m))
        (Matrix.toEuclideanLin B (uv.1 : EuclideanSpace ℝ (Fin n)))))
      ((sphereUniformMeasure n).prod (sphereUniformMeasure m)) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
  refine Real.continuous_exp.comp (Continuous.inner ?_ ?_)
  · exact continuous_subtype_val.comp continuous_snd
  · exact ((Matrix.toEuclideanLin B).toContinuousLinearMap.continuous).comp
      (continuous_subtype_val.comp continuous_fst)

/-- **Matrix Fubini AMGF upper bound**: For a sub-Gaussian random matrix
$A \in \mathbb{R}^{m \times n}$ ($m, n \ge 1$) with variance proxy $\sigma^2 > 0$,
$\Phi_A(\lambda) \le \exp(\lambda^2 \sigma^2 / 2)$ for all $\lambda \in \mathbb{R}$. -/
theorem matrixAMGF_le {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ} [NeZero m] [NeZero n]
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} {σ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hA : IsSubgaussianMatrix A σ P) (hAm : ∀ i j, Measurable fun ω ↦ A ω i j) (lam : ℝ) :
    matrixAMGF m n A P lam ≤ Real.exp (lam ^ 2 * σ ^ 2 / 2) := by
  have hint := integrable_exp_matrix_triple_prod hA hAm lam
  have hswap : matrixAMGF m n A P lam =
      ∫ uv : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
        (∫ ω, Real.exp (lam * inner ℝ (uv.2 : EuclideanSpace ℝ (Fin m))
          (Matrix.toEuclideanLin (A ω) (uv.1 : EuclideanSpace ℝ (Fin n)))) ∂P)
        ∂((sphereUniformMeasure n).prod (sphereUniformMeasure m)) := by
    rw [matrixAMGF_def]
    have hrewrite : (fun ω ↦ matrixSphericalEnergy m n (lam • A ω)) =
        fun ω ↦ ∫ uv : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
            Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
          Real.exp (lam * inner ℝ (uv.2 : EuclideanSpace ℝ (Fin m))
            (Matrix.toEuclideanLin (A ω) (uv.1 : EuclideanSpace ℝ (Fin n))))
          ∂((sphereUniformMeasure n).prod (sphereUniformMeasure m)) := by
      ext ω
      rw [matrixSphericalEnergy_def, integral_prod]
      · congr 1 with v
        congr 1 with u
        rw [map_smul]
        simp [real_inner_smul_right]
      · exact (integrable_exp_sphere_prod (lam • A ω)).congr
          (ae_of_all _ fun uv ↦ by
            rw [map_smul]
            simp [real_inner_smul_right])
    rw [hrewrite, integral_integral_swap hint]
  rw [hswap]
  have hpt : ∀ uv : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      (∫ ω, Real.exp (lam * inner ℝ (uv.2 : EuclideanSpace ℝ (Fin m))
        (Matrix.toEuclideanLin (A ω) (uv.1 : EuclideanSpace ℝ (Fin n)))) ∂P) ≤
        Real.exp (lam ^ 2 * σ ^ 2 / 2) := fun uv ↦ by
    have hmgf := (hA.2.2 uv.2 uv.1).mgf_le lam
    have hc : ((Real.toNNReal (σ ^ 2) : ℝ≥0) : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ)
    rw [mgf, hc] at hmgf
    convert hmgf using 2
    ring
  calc ∫ uv : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
        (∫ ω, Real.exp (lam * inner ℝ (uv.2 : EuclideanSpace ℝ (Fin m))
          (Matrix.toEuclideanLin (A ω) (uv.1 : EuclideanSpace ℝ (Fin n)))) ∂P)
        ∂((sphereUniformMeasure n).prod (sphereUniformMeasure m))
    _ ≤ ∫ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
        Real.exp (lam ^ 2 * σ ^ 2 / 2)
        ∂((sphereUniformMeasure n).prod (sphereUniformMeasure m)) :=
        integral_mono hint.integral_prod_right (integrable_const _) hpt
    _ = Real.exp (lam ^ 2 * σ ^ 2 / 2) := by simp

/-- Integrability of $\Phi_{m,n}(\lambda A)$ under $P$. -/
theorem integrable_matrixSphericalEnergy_comp {Ω : Type*} [MeasurableSpace Ω]
    {m n : ℕ} [NeZero m] [NeZero n]
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} {σ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hA : IsSubgaussianMatrix A σ P) (hAm : ∀ i j, Measurable fun ω ↦ A ω i j) (lam : ℝ) :
    Integrable (fun ω ↦ matrixSphericalEnergy m n (lam • A ω)) P := by
  have hint := integrable_exp_matrix_triple_prod hA hAm lam
  refine hint.integral_prod_left.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [matrixSphericalEnergy_def, integral_prod]
  · congr 1 with v
    congr 1 with u
    rw [map_smul]
    simp [real_inner_smul_right]
  · exact (integrable_exp_sphere_prod (lam • A ω)).congr
      (ae_of_all _ fun uv ↦ by
        rw [map_smul]
        simp [real_inner_smul_right])

private lemma measurable_matrixOpNorm_comp {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} (hAm : ∀ i j, Measurable fun ω ↦ A ω i j) :
    Measurable (fun ω ↦ ‖(Matrix.toEuclideanLin (A ω)).toContinuousLinearMap‖) := by
  have hcont : Continuous (fun M : MatFn m n ↦
      ‖(Matrix.toEuclideanLin (M : Matrix (Fin m) (Fin n) ℝ)).toContinuousLinearMap‖) :=
    continuous_matrixOpNorm m n
  have hpi : Measurable (fun ω ↦ (fun i j ↦ A ω i j : MatFn m n)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ hAm i j
  exact hcont.measurable.comp hpi

/-- Exponential operator-norm MGF bound (Equation (34)): for any $t \ge 0$ and
$\varepsilon \in (0, 1)$,
$\mathbb{E}_A[e^{t \|A\|}] \le (1 - \varepsilon^2)^{-(m+n)/2}
\exp\left(\frac{\sigma^2 t^2}{2 \varepsilon^4}\right)$. -/
theorem mgf_matrix_opNorm_le {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ} [NeZero m] [NeZero n]
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} {σ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hA : IsSubgaussianMatrix A σ P) (hAm : ∀ i j, Measurable fun ω ↦ A ω i j)
    {t ε : ℝ} (ht : 0 ≤ t) (hε0 : 0 < ε) (hε1 : ε < 1) :
    Integrable (fun ω ↦ Real.exp (t * ‖(Matrix.toEuclideanLin (A ω)).toContinuousLinearMap‖)) P ∧
      ∫ ω, Real.exp (t * ‖(Matrix.toEuclideanLin (A ω)).toContinuousLinearMap‖) ∂P ≤
        (1 - ε ^ 2) ^ (-(((m : ℝ) + (n : ℝ)) / 2)) *
          Real.exp (σ ^ 2 * t ^ 2 / (2 * ε ^ 4)) := by
  have h1m2 : 0 < 1 - ε ^ 2 := by nlinarith
  have hc_pos : 0 < (1 - ε ^ 2) ^ (((m : ℝ) + (n : ℝ)) / 2) := Real.rpow_pos_of_pos h1m2 _
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  let lam : ℝ := t / ε ^ 2
  have hlam_nonneg : 0 ≤ lam := div_nonneg ht hε2_pos.le
  have h_eq_fn : (fun ω ↦ Real.exp (t * ‖(Matrix.toEuclideanLin (A ω)).toContinuousLinearMap‖)) =
      fun ω ↦ Real.exp (ε ^ 2 *
        ‖(Matrix.toEuclideanLin (lam • A ω)).toContinuousLinearMap‖) := by
    ext ω
    congr 1
    have hclm_smul : (Matrix.toEuclideanLin (lam • A ω)).toContinuousLinearMap =
        lam • (Matrix.toEuclideanLin (A ω)).toContinuousLinearMap := by
      ext v
      simp [map_smul]
    rw [hclm_smul, norm_smul, Real.norm_of_nonneg hlam_nonneg]
    dsimp [lam]
    field_simp [hε2_pos.ne']
  have hdom : ∀ ω : Ω,
      ‖Real.exp (t * ‖(Matrix.toEuclideanLin (A ω)).toContinuousLinearMap‖)‖ ≤
        ((1 - ε ^ 2) ^ (((m : ℝ) + (n : ℝ)) / 2))⁻¹ *
          matrixSphericalEnergy m n (lam • A ω) := fun ω ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, congrFun h_eq_fn ω]
    have hlb := matrixSphericalEnergy_ge (A ω) lam hε0 hε1
    calc Real.exp (ε ^ 2 * ‖(Matrix.toEuclideanLin (lam • A ω)).toContinuousLinearMap‖)
      _ = ((1 - ε ^ 2) ^ (((m : ℝ) + (n : ℝ)) / 2))⁻¹ *
            ((1 - ε ^ 2) ^ (((m : ℝ) + (n : ℝ)) / 2) *
              Real.exp (ε ^ 2 *
                ‖(Matrix.toEuclideanLin (lam • A ω)).toContinuousLinearMap‖)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
      _ ≤ ((1 - ε ^ 2) ^ (((m : ℝ) + (n : ℝ)) / 2))⁻¹ *
            matrixSphericalEnergy m n (lam • A ω) :=
          mul_le_mul_of_nonneg_left hlb (inv_nonneg.mpr hc_pos.le)
  have hmeas : Measurable
      (fun ω ↦ Real.exp (t * ‖(Matrix.toEuclideanLin (A ω)).toContinuousLinearMap‖)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_matrixOpNorm_comp hAm))
  have hint : Integrable
      (fun ω ↦ Real.exp (t * ‖(Matrix.toEuclideanLin (A ω)).toContinuousLinearMap‖)) P :=
    ((integrable_matrixSphericalEnergy_comp hA hAm lam).const_mul _).mono'
      hmeas.aestronglyMeasurable (Filter.Eventually.of_forall hdom)
  refine ⟨hint, ?_⟩
  have h_int_le : ∫ ω, Real.exp (t * ‖(Matrix.toEuclideanLin (A ω)).toContinuousLinearMap‖) ∂P ≤
      ((1 - ε ^ 2) ^ (((m : ℝ) + (n : ℝ)) / 2))⁻¹ * matrixAMGF m n A P lam := by
    rw [matrixAMGF_def, ← integral_const_mul]
    refine integral_mono hint
      ((integrable_matrixSphericalEnergy_comp hA hAm lam).const_mul _) fun ω ↦ ?_
    have := hdom ω
    rwa [Real.norm_of_nonneg (Real.exp_pos _).le] at this
  have hamgf_ub := matrixAMGF_le hA hAm lam
  have hinv_rpow : ((1 - ε ^ 2) ^ (((m : ℝ) + (n : ℝ)) / 2))⁻¹ =
      (1 - ε ^ 2) ^ (-(((m : ℝ) + (n : ℝ)) / 2)) :=
    (Real.rpow_neg h1m2.le (((m : ℝ) + (n : ℝ)) / 2)).symm
  have hexp_eq : Real.exp (lam ^ 2 * σ ^ 2 / 2) = Real.exp (σ ^ 2 * t ^ 2 / (2 * ε ^ 4)) := by
    congr 1
    dsimp [lam]
    field_simp [hε0.ne']
  calc ∫ ω, Real.exp (t * ‖(Matrix.toEuclideanLin (A ω)).toContinuousLinearMap‖) ∂P
    _ ≤ ((1 - ε ^ 2) ^ (((m : ℝ) + (n : ℝ)) / 2))⁻¹ * matrixAMGF m n A P lam := h_int_le
    _ ≤ ((1 - ε ^ 2) ^ (((m : ℝ) + (n : ℝ)) / 2))⁻¹ * Real.exp (lam ^ 2 * σ ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hamgf_ub (inv_nonneg.mpr hc_pos.le)
    _ = (1 - ε ^ 2) ^ (-(((m : ℝ) + (n : ℝ)) / 2)) *
          Real.exp (σ ^ 2 * t ^ 2 / (2 * ε ^ 4)) := by
        rw [hinv_rpow, hexp_eq]

private theorem probReal_opNorm_gt_le_of_mgf_bound {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {t r B : ℝ} (ht : 0 < t)
    (hint : Integrable
      (fun ω ↦ Real.exp (t * ‖(Matrix.toEuclideanLin (A ω)).toContinuousLinearMap‖)) P)
    (hmgf : ∫ ω, Real.exp (t * ‖(Matrix.toEuclideanLin (A ω)).toContinuousLinearMap‖) ∂P ≤ B) :
    P.real {ω | r < ‖(Matrix.toEuclideanLin (A ω)).toContinuousLinearMap‖} ≤
      B * Real.exp (-t * r) := by
  have hsub : {ω | r < ‖(Matrix.toEuclideanLin (A ω)).toContinuousLinearMap‖} ⊆
      {ω | Real.exp (t * r) ≤
        Real.exp (t * ‖(Matrix.toEuclideanLin (A ω)).toContinuousLinearMap‖)} := by
    intro ω (hω : r < ‖(Matrix.toEuclideanLin (A ω)).toContinuousLinearMap‖)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω.le ht.le)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hint (Real.exp (t * r))
  have hmono : P.real {ω | r < ‖(Matrix.toEuclideanLin (A ω)).toContinuousLinearMap‖} ≤
      P.real {ω | Real.exp (t * r) ≤
        Real.exp (t * ‖(Matrix.toEuclideanLin (A ω)).toContinuousLinearMap‖)} :=
    measureReal_mono hsub
  have hexp_pos : 0 < Real.exp (t * r) := Real.exp_pos _
  have hmarkov_div : P.real {ω | Real.exp (t * r) ≤
      Real.exp (t * ‖(Matrix.toEuclideanLin (A ω)).toContinuousLinearMap‖)} ≤
      (∫ ω, Real.exp (t * ‖(Matrix.toEuclideanLin (A ω)).toContinuousLinearMap‖) ∂P) /
        Real.exp (t * r) :=
    (le_div_iff₀' hexp_pos).mpr hmarkov
  have hdiv : P.real {ω | Real.exp (t * r) ≤
      Real.exp (t * ‖(Matrix.toEuclideanLin (A ω)).toContinuousLinearMap‖)} ≤
      B * Real.exp (-t * r) := by
    calc P.real {ω | Real.exp (t * r) ≤
          Real.exp (t * ‖(Matrix.toEuclideanLin (A ω)).toContinuousLinearMap‖)}
      _ ≤ (∫ ω, Real.exp (t * ‖(Matrix.toEuclideanLin (A ω)).toContinuousLinearMap‖) ∂P) /
            Real.exp (t * r) := hmarkov_div
      _ ≤ B / Real.exp (t * r) := div_le_div_of_nonneg_right hmgf hexp_pos.le
      _ = B * Real.exp (-t * r) := by
          rw [div_eq_mul_inv, ← Real.exp_neg]
          ring_nf
  exact hmono.trans hdiv

/-- **Theorem 4**: Let $A \in \mathbb{R}^{m \times n}$ ($m, n \ge 1$) be
a sub-Gaussian random matrix with variance proxy $\sigma^2 > 0$. Then for any $\delta \in (0, 1)$
and $\varepsilon \in (0, 1)$,
$$\mathbb{P}\left(\|A\| \le \sigma \sqrt{\frac{\log\frac{1}{1-\varepsilon^2}}{\varepsilon^4}(m+n)
+ \frac{2}{\varepsilon^4}\log\frac{1}{\delta}}\right) \ge 1 - \delta.$$ -/
theorem amgf_matrix_norm_concentration {Ω : Type*} [MeasurableSpace Ω]
    {m n : ℕ} [NeZero m] [NeZero n]
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} {σ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hA : IsSubgaussianMatrix A σ P) (hAm : ∀ i j, Measurable fun ω ↦ A ω i j)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 - δ ≤ P.real {ω | ‖(Matrix.toEuclideanLin (A ω)).toContinuousLinearMap‖ ≤
      σ * Real.sqrt (Real.log (1 / (1 - ε ^ 2)) / ε ^ 4 * ((m : ℝ) + (n : ℝ)) +
        2 / ε ^ 4 * Real.log (1 / δ))} := by
  have hσ : 0 < σ := hA.1
  let r : ℝ := σ * Real.sqrt (Real.log (1 / (1 - ε ^ 2)) / ε ^ 4 * ((m : ℝ) + (n : ℝ)) +
    2 / ε ^ 4 * Real.log (1 / δ))
  have h1m2 : 0 < 1 - ε ^ 2 := by nlinarith
  have hlog1 : 0 < Real.log (1 / (1 - ε ^ 2)) :=
    Real.log_pos ((one_lt_div h1m2).mpr (by nlinarith))
  have hlogδ : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hmn : 0 < (m : ℝ) + (n : ℝ) := by
    have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    positivity
  have hrad_pos : 0 < Real.log (1 / (1 - ε ^ 2)) / ε ^ 4 * ((m : ℝ) + (n : ℝ)) +
      2 / ε ^ 4 * Real.log (1 / δ) := by positivity
  have hr_pos : 0 < r := mul_pos hσ (Real.sqrt_pos.mpr hrad_pos)
  let t : ℝ := ε ^ 4 * r / σ ^ 2
  have ht_pos : 0 < t := by positivity
  obtain ⟨hint, hmgf⟩ := mgf_matrix_opNorm_le hA hAm ht_pos.le hε0 hε1
  have htail := probReal_opNorm_gt_le_of_mgf_bound (r := r) ht_pos hint hmgf
  have hexp_opt : σ ^ 2 * t ^ 2 / (2 * ε ^ 4) + -t * r = -(ε ^ 4 * r ^ 2 / (2 * σ ^ 2)) := by
    dsimp [t]
    field_simp [hσ.ne', hε0.ne']
    ring
  have hr_sq : r ^ 2 = σ ^ 2 *
      (Real.log (1 / (1 - ε ^ 2)) / ε ^ 4 * ((m : ℝ) + (n : ℝ)) +
        2 / ε ^ 4 * Real.log (1 / δ)) := by
    dsimp [r]
    rw [mul_pow, Real.sq_sqrt hrad_pos.le]
  have hbound_δ : (1 - ε ^ 2) ^ (-(((m : ℝ) + (n : ℝ)) / 2)) *
      Real.exp (σ ^ 2 * t ^ 2 / (2 * ε ^ 4)) * Real.exp (-t * r) = δ := by
    rw [mul_assoc, ← Real.exp_add, hexp_opt, hr_sq]
    have harg : -(ε ^ 4 * (σ ^ 2 * (Real.log (1 / (1 - ε ^ 2)) / ε ^ 4 * ((m : ℝ) + (n : ℝ)) +
        2 / ε ^ 4 * Real.log (1 / δ))) / (2 * σ ^ 2)) =
        (((m : ℝ) + (n : ℝ)) / 2) * Real.log (1 - ε ^ 2) + Real.log δ := by
      rw [one_div, Real.log_inv, one_div, Real.log_inv]
      field_simp [hσ.ne', hε0.ne']
      ring
    have hrpow2 : Real.exp ((((m : ℝ) + (n : ℝ)) / 2) * Real.log (1 - ε ^ 2)) =
        (1 - ε ^ 2) ^ (((m : ℝ) + (n : ℝ)) / 2) := by
      rw [mul_comm, ← Real.rpow_def_of_pos h1m2]
    rw [harg, Real.exp_add, Real.exp_log hδ0, hrpow2, ← mul_assoc, ← Real.rpow_add h1m2]
    norm_num
  have hcompl : 1 - P.real {ω | ‖(Matrix.toEuclideanLin (A ω)).toContinuousLinearMap‖ ≤ r} =
      P.real {ω | r < ‖(Matrix.toEuclideanLin (A ω)).toContinuousLinearMap‖} := by
    have hset : {ω | r < ‖(Matrix.toEuclideanLin (A ω)).toContinuousLinearMap‖} =
        {ω | ‖(Matrix.toEuclideanLin (A ω)).toContinuousLinearMap‖ ≤ r}ᶜ := by
      ext ω; simp [not_le]
    have hsum := measureReal_add_measureReal_compl
      (s := {ω | ‖(Matrix.toEuclideanLin (A ω)).toContinuousLinearMap‖ ≤ r})
      (measurableSet_le (measurable_matrixOpNorm_comp hAm) measurable_const)
      (μ := P)
    rw [probReal_univ] at hsum
    rw [hset]
    linarith
  linarith

end MatrixConcentration

/-! ### 4. Non-Vacuity Witness with Dependent Matrix Entries -/

section NonVacuity

/-- Concrete non-vacuity witness (`main.tex:297`): the $2 \times 2$ rank-one random matrix
$A(\omega) = X(\omega) e_0^\top$ built from `ProbabilityTheory.rademacherEuclideanVec (Fin 2)`
has dependent entries ($A(\omega)_{00}, A(\omega)_{10}$ and $A(\omega)_{01} = A(\omega)_{11} = 0$),
satisfies `IsSubgaussianMatrix` with variance proxy $\sigma^2 = 1$, and achieves nontrivial
operator-norm concentration under Theorem 4. -/
noncomputable def dependentRankOneMatrix (ω : Fin 2 → Bool) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then rademacherEuclideanVec (Fin 2) ω i else 0

/-- Definitional unfolding for `dependentRankOneMatrix`. -/
lemma dependentRankOneMatrix_def (ω : Fin 2 → Bool) :
    dependentRankOneMatrix ω =
      Matrix.of fun i j ↦ if j = 0 then rademacherEuclideanVec (Fin 2) ω i else 0 := by rfl

/-- Verification that `dependentRankOneMatrix` is a sub-Gaussian random matrix with variance
proxy $\sigma^2 = 1$ and satisfies Theorem 4. -/
theorem dependent_rankOne_matrix_concentration_witness :
    IsSubgaussianMatrix dependentRankOneMatrix 1 (rademacherProductMeasure (Fin 2)) ∧
      (3 / 4 : ℝ) ≤ (rademacherProductMeasure (Fin 2)).real
        {ω | ‖(Matrix.toEuclideanLin (dependentRankOneMatrix ω)).toContinuousLinearMap‖ ≤
          1 * Real.sqrt (Real.log (1 / (1 - (1 / 2 : ℝ) ^ 2)) / (1 / 2 : ℝ) ^ 4 *
            ((2 : ℕ) + (2 : ℕ)) + 2 / (1 / 2 : ℝ) ^ 4 * Real.log (1 / (1 / 4 : ℝ)))} := by
  have hvec := isSubgaussianVec_rademacherEuclideanVec (Fin 2)
  have hvec_norm : ∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ ≤ 1 →
      HasSubgaussianMGF (fun ω ↦ inner ℝ w (rademacherEuclideanVec (Fin 2) ω)) 1
        (rademacherProductMeasure (Fin 2)) :=
    (isSubgaussianVec_iff_forall_norm_le_one
      (Z := rademacherEuclideanVec (Fin 2)) (c := 1)
      (μ := rademacherProductMeasure (Fin 2))).mp hvec
  have hsubg : IsSubgaussianMatrix dependentRankOneMatrix 1
      (rademacherProductMeasure (Fin 2)) := by
    refine ⟨zero_lt_one, fun i j ↦ ?_, fun u v ↦ ?_⟩
    · fin_cases j
      · have heq : (fun ω ↦ dependentRankOneMatrix ω i 0) =
            fun ω ↦ inner ℝ (EuclideanSpace.single i (1 : ℝ))
              (rademacherEuclideanVec (Fin 2) ω) := by
          ext ω
          simp [dependentRankOneMatrix_def, EuclideanSpace.inner_single_left]
        change ∫ ω, dependentRankOneMatrix ω i 0 ∂rademacherProductMeasure (Fin 2) = 0
        rw [heq]
        exact (hvec_norm (EuclideanSpace.single i 1) (by simp)).integral_eq_zero
      · simp [dependentRankOneMatrix_def]
    · have hinner_eq : (fun ω ↦ inner ℝ (u : EuclideanSpace ℝ (Fin 2))
          (Matrix.toEuclideanLin (dependentRankOneMatrix ω) (v : EuclideanSpace ℝ (Fin 2)))) =
          fun ω ↦ inner ℝ ((v : EuclideanSpace ℝ (Fin 2)) 0 • (u : EuclideanSpace ℝ (Fin 2)))
            (rademacherEuclideanVec (Fin 2) ω) := by
        ext ω
        simp [dependentRankOneMatrix_def, EuclideanSpace.inner_eq_star_dotProduct,
          Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hinner_eq]
      have hnorm_le : ‖(v : EuclideanSpace ℝ (Fin 2)) 0 • (u : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := by
        rw [norm_smul, mem_sphere_zero_iff_norm.mp u.2, mul_one]
        have hv1 : ‖(v : EuclideanSpace ℝ (Fin 2))‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
        calc ‖(v : EuclideanSpace ℝ (Fin 2)) 0‖ ≤ ‖(v : EuclideanSpace ℝ (Fin 2))‖ :=
              PiLp.norm_apply_le (v : EuclideanSpace ℝ (Fin 2)) 0
          _ = 1 := hv1
      simpa using hvec_norm _ hnorm_le
  have hmeas : ∀ i j, Measurable fun ω ↦ dependentRankOneMatrix ω i j := fun _ _ ↦
    Measurable.of_discrete
  have hconc := amgf_matrix_norm_concentration hsubg hmeas
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  exact ⟨hsubg, by linarith⟩

end NonVacuity

end

end Papers.arxiv_2503_14347
