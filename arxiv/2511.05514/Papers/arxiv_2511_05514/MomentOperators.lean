module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Barkman, "From Kinetic
   Nonequilibrium to Deviatoric Stress: An Operator Formulation of the First-Order
   Chapman--Enskog Transport Map", arXiv:2511.05514, https://arxiv.org/abs/2511.05514, DOI:
   https://doi.org/10.1515/tp-2026-0121. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2511_05514.CollisionInvariants

/-!
# Macroscopic Velocity Moments and Bounded Moment Operators

Macroscopic velocity moments, bounded moment operators on `L²_v(M⁻¹ dv)`, orthogonality to
collision invariants, and kernel nontriviality (`arXiv:2511.05514`), proved under standard Lean
axioms:

1. **Macroscopic moments and equilibrium evaluations**:
   * `velMassMoment`, `velMomentumMoment`, `velKineticEnergyMoment`, `pressureTensor`,
     `deviatoricStress` (`Elasticity.deviatoric (pressureTensor u g)`), `heatFluxVector`.
   * Exact Maxwellian moments `velMassMoment_maxwellianRT`, `velMomentumMoment_maxwellianRT`,
     and `velKineticEnergyMoment_maxwellianRT`.
2. **Bounded moment operators on `WeightedVelL2 R ρ u T`**:
   * `pressureMomentCLM`, `deviatoricMomentCLM` ($\mathcal{M}_2^{\mathrm{dev}}$), and
     `heatFluxMomentCLM` ($\mathcal{M}_3^{\mathrm{heat}}$), with sharp Cauchy--Schwarz operator
     norm bounds `norm_pressureMomentCLM_le`, `norm_deviatoricMomentCLM_le`, and
     `norm_heatFluxMomentCLM_le`.
   * Orthogonality and restriction identities: `deviatoricMomentCLM_comp_collProj_eq_zero`
     ($\mathcal{M}_2^{\mathrm{dev}} \circ \Pi = 0$),
     `pressureMomentCLM_eq_deviatoricMomentCLM_of_mem_orthog`
     ($P|_{N(L)^\perp} = \mathcal{M}_2^{\mathrm{dev}}|_{N(L)^\perp}$),
     `pressureMomentCLM_maxwellianLp` ($P(M) = (\rho R T) I$), and
     `exists_nonzero_mem_orthog_ker_deviatoricMomentCLM` ($\ker \mathcal{M}_2^{\mathrm{dev}}
     \cap N(L)^\perp \neq \{0\}$ for $d \ge 1$).

## Main declarations

* `Papers.arxiv_2511_05514.pressureMomentCLM`: bounded centered second-moment operator $P$.
* `Papers.arxiv_2511_05514.deviatoricMomentCLM`: bounded deviatoric second-moment operator
  $\mathcal{M}_2^{\mathrm{dev}}$.
* `Papers.arxiv_2511_05514.heatFluxMomentCLM`: bounded heat-flux third-moment operator
  $\mathcal{M}_3^{\mathrm{heat}}$.
* `Papers.arxiv_2511_05514.deviatoricQuadLp`: entrywise Riesz kernel mode
  $K_{ij} M \in N(L)^\perp$.

## Source correspondence (`Molecular_Seeds_of_Shear_final.tex`)

* `\label{eq:macrostats}`: `velMassMoment`, `velMomentumMoment`, `velKineticEnergyMoment`,
  `velMassMoment_maxwellianRT`, `velMomentumMoment_maxwellianRT`,
  `velKineticEnergyMoment_maxwellianRT`.
* `\label{eq:pressure-tensor}`, `\label{eq:tau}`: `pressureTensor`, `deviatoricStress`,
  `pressureMomentCLM`, `pressureMomentCLM_maxwellianLp`.
* `\label{eq:M2dev}`, `\label{eq:K-bound}`: `deviatoricMomentCLM`, `norm_deviatoricMomentCLM_le`,
  `deviatoricMomentCLM_comp_collProj_eq_zero`,
  `exists_nonzero_mem_orthog_ker_deviatoricMomentCLM`.
* Discussion heat-flux extension (lines 800--807): `heatFluxVector`, `heatFluxMomentCLM`,
  `norm_heatFluxMomentCLM_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_05514

open MeasureTheory Real Set
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-- Operator-normed additive group structure on `E →L[ℝ] Matrix m n ℝ` for the Frobenius norm. -/
scoped instance instNormedAddCommGroupCLMMatrix {E m n : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype m] [Fintype n] :
    NormedAddCommGroup (E →L[ℝ] Matrix m n ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ E (Matrix m n ℝ)
    _ Matrix.frobeniusNormedAddCommGroup _ _ _ Matrix.frobeniusNormedSpace (RingHom.id ℝ) _

/-- Operator-normed real vector space structure on `E →L[ℝ] Matrix m n ℝ` for the Frobenius norm. -/
scoped instance instNormedSpaceCLMMatrix {E m n : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype m] [Fintype n] :
    NormedSpace ℝ (E →L[ℝ] Matrix m n ℝ) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ E (Matrix m n ℝ)
    _ Matrix.frobeniusSeminormedAddCommGroup _ _ _ Matrix.frobeniusNormedSpace
    (RingHom.id ℝ) _ ℝ _ Matrix.frobeniusNormedSpace _

private lemma frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

/-! ### 1. Macroscopic Velocity Moments -/

section MomentDefinitions

/-- Mass moment `∫ g(v) dv`. -/
def velMassMoment {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ v, g v

/-- Defining formula for `velMassMoment`. -/
theorem velMassMoment_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    velMassMoment g = ∫ v, g v := by rfl

/-- Mass moment of the local Maxwellian `M[ρ, u, T]` equals `ρ`. -/
@[simp] theorem velMassMoment_maxwellianRT {d : ℕ} {R : ℝ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    velMassMoment (maxwellianRT R ρ u T) = ρ := by
  rw [velMassMoment_def, integral_maxwellianRT ρ u hR hT]

/-- Momentum moment `i ↦ ∫ v_i g(v) dv` in `EuclideanSpace ℝ (Fin d)`. -/
def velMomentumMoment {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ ∫ v, v i * g v

/-- Coordinate evaluation of `velMomentumMoment`. -/
@[simp, grind =] theorem velMomentumMoment_apply {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d) :
    velMomentumMoment g i = ∫ v, v i * g v := by rfl

/-- Momentum moment of the local Maxwellian `M[ρ, u, T]` equals `ρ • u`. -/
@[simp] theorem velMomentumMoment_maxwellianRT {d : ℕ} {R : ℝ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    velMomentumMoment (maxwellianRT R ρ u T) = ρ • u := by
  ext i
  rw [velMomentumMoment_apply, integral_coord_mul_maxwellianRT ρ u hR hT i,
    PiLp.smul_apply, smul_eq_mul]

/-- Kinetic energy moment `(1/2) * ∫ ‖v‖² g(v) dv`. -/
def velKineticEnergyMoment {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ v, ‖v‖ ^ 2 * g v

/-- Defining formula for `velKineticEnergyMoment`. -/
theorem velKineticEnergyMoment_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    velKineticEnergyMoment g = (1 / 2 : ℝ) * ∫ v, ‖v‖ ^ 2 * g v := by rfl

/-- Kinetic energy moment of `M[ρ, u, T]` equals `(1/2) ρ ‖u‖² + (d/2) ρ R T`. -/
@[simp] theorem velKineticEnergyMoment_maxwellianRT {d : ℕ} {R : ℝ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    velKineticEnergyMoment (maxwellianRT R ρ u T) =
      (1 / 2 : ℝ) * ρ * ‖u‖ ^ 2 + ((d : ℝ) / 2) * ρ * R * T := by
  rw [velKineticEnergyMoment_def, ← integral_const_mul]
  simpa only [mul_assoc] using integral_half_norm_sq_mul_maxwellianRT ρ u hR hT

/-- Centered pressure tensor `P_{ij}(u, g) = ∫ (v_i - u_i)(v_j - u_j) g(v) dv`. -/
def pressureTensor {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ v, (v i - u i) * (v j - u j) * g v

/-- Defining formula for `pressureTensor`. -/
theorem pressureTensor_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    pressureTensor u g = Matrix.of fun i j ↦ ∫ v, (v i - u i) * (v j - u j) * g v := by rfl

/-- Entrywise evaluation of `pressureTensor`. -/
@[simp, grind =] theorem pressureTensor_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin d) :
    pressureTensor u g i j = ∫ v, (v i - u i) * (v j - u j) * g v := by rfl

/-- `pressureTensor u g` is a symmetric matrix. -/
theorem isSymm_pressureTensor {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : (pressureTensor u g).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, pressureTensor_apply]; congr 1; ext v; ring

/-- Deviatoric stress tensor `τ = Elasticity.deviatoric (pressureTensor u g)`. -/
def deviatoricStress {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Elasticity.deviatoric (pressureTensor u g)

/-- Defining formula for `deviatoricStress`. -/
theorem deviatoricStress_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    deviatoricStress u g = Elasticity.deviatoric (pressureTensor u g) := by rfl

/-- Entrywise evaluation of `deviatoricStress`. -/
@[simp, grind =] theorem deviatoricStress_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin d) :
    deviatoricStress u g i j = pressureTensor u g i j -
      (d : ℝ)⁻¹ * (pressureTensor u g).trace * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  simp [deviatoricStress_def, Elasticity.deviatoric_apply]

/-- Trace of `deviatoricStress` vanishes whenever `1 ≤ d`. -/
@[simp] theorem trace_deviatoricStress {d : ℕ} (hd : 1 ≤ d) (u : EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : (deviatoricStress u g).trace = 0 :=
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  Elasticity.trace_deviatoric (pressureTensor u g)

/-- `deviatoricStress u g` is a symmetric matrix. -/
theorem isSymm_deviatoricStress {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : (deviatoricStress u g).IsSymm :=
  Elasticity.isSymm_deviatoric (isSymm_pressureTensor u g)

/-- Heat-flux vector `q(u, g)_i = (1/2) ∫ ‖v - u‖² (v_i - u_i) g(v) dv`. -/
def heatFluxVector {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ ∫ v, (1 / 2 : ℝ) * ‖v - u‖ ^ 2 * (v i - u i) * g v

/-- Coordinate evaluation of `heatFluxVector`. -/
@[simp, grind =] theorem heatFluxVector_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d) :
    heatFluxVector u g i = ∫ v, (1 / 2 : ℝ) * ‖v - u‖ ^ 2 * (v i - u i) * g v := by rfl

end MomentDefinitions

/-! ### 2. Bounded Moment Operators on `WeightedVelL2` -/

section MomentOperators

private lemma integrable_centered_second_weight {d : ℕ} {R : ℝ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hR : 0 < R) (hT : 0 < T) (i j : Fin d) :
    Integrable (fun v ↦ ((v i - u i) * (v j - u j)) ^ 2 * maxwellianRT R ρ u T v) volume :=
  (integrable_sub_coord_pair_mul_maxwellianRT ρ u hR hT i j 2 2).congr
    (Filter.Eventually.of_forall fun v ↦ by dsimp only; ring)

/-- Deviatoric quadratic polynomial weight `(v_i - u_i)(v_j - u_j) - d⁻¹ ‖v - u‖² δ_{ij}`. -/
def deviatoricQuadWeight {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (i j : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (v i - u i) * (v j - u j) - (d : ℝ)⁻¹ * ‖v - u‖ ^ 2 * (1 : Matrix (Fin d) (Fin d) ℝ) i j

/-- Pointwise evaluation of `deviatoricQuadWeight`. -/
@[simp, grind =] theorem deviatoricQuadWeight_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    deviatoricQuadWeight u i j v =
      (v i - u i) * (v j - u j) -
        (d : ℝ)⁻¹ * ‖v - u‖ ^ 2 * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by rfl

/-- Defining formula for `deviatoricQuadWeight`. -/
theorem deviatoricQuadWeight_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    deviatoricQuadWeight u i j = fun v ↦
      (v i - u i) * (v j - u j) -
        (d : ℝ)⁻¹ * ‖v - u‖ ^ 2 * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by rfl

private lemma continuous_deviatoricQuadWeight {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) : Continuous (deviatoricQuadWeight u i j) := by
  rw [deviatoricQuadWeight_def]; fun_prop

private lemma integrable_dev_kernel_weight {d : ℕ} {R : ℝ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hR : 0 < R) (hT : 0 < T) (i j : Fin d) :
    Integrable (fun v ↦ deviatoricQuadWeight u i j v ^ 2 * maxwellianRT R ρ u T v) volume :=
  integrable_of_poly_bound_mul_maxwellianRT ρ u hR hT
    (continuous_deviatoricQuadWeight u i j |>.pow 2).aestronglyMeasurable
    (C := 2 * (1 + (d : ℝ)⁻¹) ^ 2) (m := 4) fun v ↦ by
      simp only [deviatoricQuadWeight_apply]
      have h1 : |(v i - u i) * (v j - u j)| ≤ ‖v - u‖ ^ 2 := by
        rw [abs_mul, sq]
        exact mul_le_mul (PiLp.norm_apply_le (v - u) i) (PiLp.norm_apply_le (v - u) j)
          (abs_nonneg _) (norm_nonneg _)
      have hone : |(1 : Matrix (Fin d) (Fin d) ℝ) i j| ≤ 1 := by
        by_cases h : i = j <;> simp [Matrix.one_apply, h]
      have h2 : |(d : ℝ)⁻¹ * ‖v - u‖ ^ 2 * (1 : Matrix (Fin d) (Fin d) ℝ) i j| ≤
          (d : ℝ)⁻¹ * ‖v - u‖ ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg d)),
          abs_of_nonneg (sq_nonneg _)]
        exact mul_le_of_le_one_right (by positivity) hone
      have hker : |(v i - u i) * (v j - u j) -
          (d : ℝ)⁻¹ * ‖v - u‖ ^ 2 * (1 : Matrix (Fin d) (Fin d) ℝ) i j| ≤
          (1 + (d : ℝ)⁻¹) * (1 + ‖v - u‖ ^ 2) := by
        have htri := abs_sub ((v i - u i) * (v j - u j))
          ((d : ℝ)⁻¹ * ‖v - u‖ ^ 2 * (1 : Matrix (Fin d) (Fin d) ℝ) i j)
        have hd0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg d)
        nlinarith [sq_nonneg ‖v - u‖]
      have hsq : |((v i - u i) * (v j - u j) -
          (d : ℝ)⁻¹ * ‖v - u‖ ^ 2 * (1 : Matrix (Fin d) (Fin d) ℝ) i j) ^ 2| ≤
          (1 + (d : ℝ)⁻¹) ^ 2 * (1 + ‖v - u‖ ^ 2) ^ 2 := by
        rw [abs_pow]
        exact (pow_le_pow_left₀ (abs_nonneg _) hker 2).trans_eq (by ring)
      have hpow4 : (1 + ‖v - u‖ ^ 2) ^ 2 ≤ 2 * (1 + ‖v - u‖ ^ 4) := by
        nlinarith [sq_nonneg (‖v - u‖ ^ 2 - 1)]
      exact hsq.trans ((mul_le_mul_of_nonneg_left hpow4 (sq_nonneg _)).trans_eq (by ring))

private lemma integrable_heat_kernel_weight {d : ℕ} {R : ℝ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hR : 0 < R) (hT : 0 < T) (i : Fin d) :
    Integrable (fun v ↦ ((1 / 2 : ℝ) * ‖v - u‖ ^ 2 * (v i - u i)) ^ 2 *
      maxwellianRT R ρ u T v) volume :=
  integrable_of_poly_bound_mul_maxwellianRT ρ u hR hT (by fun_prop) (C := 1) (m := 6) fun v ↦ by
    have h1 : |(1 / 2 : ℝ) * ‖v - u‖ ^ 2 * (v i - u i)| ≤ ‖v - u‖ ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_nonneg (sq_nonneg _)]
      calc (1 / 2 : ℝ) * ‖v - u‖ ^ 2 * |v i - u i|
          ≤ 1 * ‖v - u‖ ^ 2 * ‖v - u‖ := by
            gcongr
            · norm_num
            · exact PiLp.norm_apply_le (v - u) i
        _ = ‖v - u‖ ^ 3 := by ring
    rw [abs_pow]
    calc |((1 / 2 : ℝ) * ‖v - u‖ ^ 2 * (v i - u i))| ^ 2
        ≤ (‖v - u‖ ^ 3) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = ‖v - u‖ ^ 6 := by ring
      _ ≤ 1 * (1 + ‖v - u‖ ^ 6) := by linarith

/-- Integral kernel representation of `deviatoricStress u g` for `g ∈ WeightedVelL2 R ρ u T`. -/
theorem deviatoricStress_eq_integral {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (g : WeightedVelL2 R ρ u T) (i j : Fin d) :
    deviatoricStress u g i j = ∫ v, deviatoricQuadWeight u i j v * g v := by
  have h1 (k : Fin d) : Integrable (fun v ↦ (v k - u k) * (v k - u k) * g v) volume :=
    (integrable_mul_of_weightedVelL2 hR hρ hT g
      (ψ := fun v ↦ (v k - u k) * (v k - u k)) (by fun_prop)
      (integrable_centered_second_weight ρ u hR hT k k)).congr
      (Filter.Eventually.of_forall fun v ↦ by dsimp only; ring)
  have h2 : Integrable (fun v ↦ (v i - u i) * (v j - u j) * g v) volume :=
    (integrable_mul_of_weightedVelL2 hR hρ hT g
      (ψ := fun v ↦ (v i - u i) * (v j - u j)) (by fun_prop)
      (integrable_centered_second_weight ρ u hR hT i j)).congr
      (Filter.Eventually.of_forall fun v ↦ by dsimp only; ring)
  have h3 : Integrable (fun v ↦ (d : ℝ)⁻¹ * ‖v - u‖ ^ 2 *
      (1 : Matrix (Fin d) (Fin d) ℝ) i j * g v) volume := by
    have h4 : Integrable (fun v ↦ ‖v - u‖ ^ 2 * g v) volume :=
      (integrable_mul_of_weightedVelL2 hR hρ hT g (ψ := fun v ↦ ‖v - u‖ ^ 2) (by fun_prop)
        ((integrable_norm_sub_pow_mul_maxwellianRT ρ u hR hT 4).congr
          (Filter.Eventually.of_forall fun v ↦ by dsimp only; ring))).congr
        (Filter.Eventually.of_forall fun v ↦ by dsimp only; ring)
    exact (h4.const_mul ((d : ℝ)⁻¹ * (1 : Matrix (Fin d) (Fin d) ℝ) i j)).congr
      (Filter.Eventually.of_forall fun v ↦ by dsimp only; ring)
  have htr : (pressureTensor u g).trace = ∫ v, ‖v - u‖ ^ 2 * g v := by
    rw [Matrix.trace]
    simp_rw [Matrix.diag_apply, pressureTensor_apply]
    rw [← integral_finsetSum _ fun k _ ↦ h1 k]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [PiLp.sub_apply, sq]
  rw [deviatoricStress_apply, pressureTensor_apply, htr,
    show (fun v ↦ deviatoricQuadWeight u i j v * g v) =
      fun v ↦ (v i - u i) * (v j - u j) * g v -
        (d : ℝ)⁻¹ * ‖v - u‖ ^ 2 * (1 : Matrix (Fin d) (Fin d) ℝ) i j * g v by
      ext v; simp only [deviatoricQuadWeight_apply]; ring,
    integral_sub h2 h3,
    show (fun v ↦ (d : ℝ)⁻¹ * ‖v - u‖ ^ 2 * (1 : Matrix (Fin d) (Fin d) ℝ) i j * g v) =
      fun v ↦ ((d : ℝ)⁻¹ * (1 : Matrix (Fin d) (Fin d) ℝ) i j) * (‖v - u‖ ^ 2 * g v) by
      ext v; ring,
    integral_const_mul]; ring

private lemma pressureTensor_linear_add {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (g₁ g₂ : WeightedVelL2 R ρ u T) :
    pressureTensor u (⇑(g₁ + g₂)) = pressureTensor u g₁ + pressureTensor u g₂ := by
  ext i j
  have hi₁ : Integrable (fun v ↦ (v i - u i) * (v j - u j) * g₁ v) volume :=
    (integrable_mul_of_weightedVelL2 hR hρ hT g₁ (ψ := fun v ↦ (v i - u i) * (v j - u j))
      (by fun_prop) (integrable_centered_second_weight ρ u hR hT i j)).congr
      (Filter.Eventually.of_forall fun v ↦ by dsimp only; ring)
  have hi₂ : Integrable (fun v ↦ (v i - u i) * (v j - u j) * g₂ v) volume :=
    (integrable_mul_of_weightedVelL2 hR hρ hT g₂ (ψ := fun v ↦ (v i - u i) * (v j - u j))
      (by fun_prop) (integrable_centered_second_weight ρ u hR hT i j)).congr
      (Filter.Eventually.of_forall fun v ↦ by dsimp only; ring)
  have hcoe : (⇑(g₁ + g₂) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] fun v ↦ g₁ v + g₂ v :=
    (ae_eq_velWeightMeasure_iff hR hρ hT).mp (Lp.coeFn_add g₁ g₂)
  simp only [pressureTensor_apply, Matrix.add_apply]
  refine (integral_congr_ae (hcoe.mono fun v hv ↦ ?_)).trans (integral_add hi₁ hi₂)
  dsimp only at hv ⊢
  rw [hv]; ring

private lemma pressureTensor_linear_smul {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (c : ℝ) (g : WeightedVelL2 R ρ u T) :
    pressureTensor u (⇑(c • g)) = c • pressureTensor u g := by
  ext i j
  have hcoe : (⇑(c • g) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] fun v ↦ c * g v :=
    (ae_eq_velWeightMeasure_iff hR hρ hT).mp (Lp.coeFn_smul c g)
  simp only [pressureTensor_apply, Matrix.smul_apply, smul_eq_mul]
  refine (integral_congr_ae (hcoe.mono fun v hv ↦ ?_)).trans (integral_const_mul c _)
  dsimp only at hv ⊢
  rw [hv]; ring

private lemma norm_sq_pressureTensor_le {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (g : WeightedVelL2 R ρ u T) :
    ‖pressureTensor u g‖ ^ 2 ≤ ((d : ℝ) * ((d : ℝ) + 2) * ρ * (R * T) ^ 2) * ‖g‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq]
  have hentry (i j : Fin d) :
      |pressureTensor u g i j| ^ 2 ≤
        ‖g‖ ^ 2 * ∫ v, ((v i - u i) * (v j - u j)) ^ 2 * maxwellianRT R ρ u T v := by
    have hcs := abs_integral_mul_le_norm_mul_sqrt hR hρ hT g
      (ψ := fun v ↦ (v i - u i) * (v j - u j)) (by fun_prop)
      (integrable_centered_second_weight ρ u hR hT i j)
    have h_eq : ∫ v, (v i - u i) * (v j - u j) * g v = ∫ v, g v * ((v i - u i) * (v j - u j)) :=
      integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by ring)
    rw [pressureTensor_apply, h_eq]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    have hint_nn : 0 ≤ ∫ v, ((v i - u i) * (v j - u j)) ^ 2 * maxwellianRT R ρ u T v :=
      integral_nonneg fun v ↦ mul_nonneg (sq_nonneg _) (maxwellianRT_nonneg hR.le hρ.le hT.le v)
    rwa [mul_pow, Real.sq_sqrt hint_nn] at hsq
  calc ∑ i : Fin d, ∑ j : Fin d, ‖pressureTensor u g i j‖ ^ 2
      = ∑ i : Fin d, ∑ j : Fin d, |pressureTensor u g i j| ^ 2 := by
          simp_rw [Real.norm_eq_abs]
    _ ≤ ∑ i : Fin d, ∑ j : Fin d,
          ‖g‖ ^ 2 * ∫ v, ((v i - u i) * (v j - u j)) ^ 2 * maxwellianRT R ρ u T v :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
    _ = ‖g‖ ^ 2 * ∑ i : Fin d, ∑ j : Fin d,
          ∫ v, ((v i - u i) * (v j - u j)) ^ 2 * maxwellianRT R ρ u T v := by
          simp_rw [← Finset.mul_sum]
    _ = ‖g‖ ^ 2 * ∫ v, ‖v - u‖ ^ 4 * maxwellianRT R ρ u T v := by
          congr 1
          simp_rw [← integral_finsetSum _ fun j _ ↦ integrable_centered_second_weight ρ u hR hT _ j]
          rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
            integrable_centered_second_weight ρ u hR hT i j]
          refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
          dsimp only
          rw [show ‖v - u‖ ^ 4 = (‖v - u‖ ^ 2) ^ 2 by ring, EuclideanSpace.real_norm_sq_eq,
            sq, Finset.sum_mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by simp only [PiLp.sub_apply]; ring
    _ = ((d : ℝ) * ((d : ℝ) + 2) * ρ * (R * T) ^ 2) * ‖g‖ ^ 2 := by
          rw [integral_norm_sub_pow_four_mul_maxwellianRT ρ u hR hT, mul_comm]

/-- Bounded pressure-tensor moment operator `P : L²_v(M⁻¹) →L[ℝ] Matrix (Fin d) (Fin d) ℝ`. -/
def pressureMomentCLM {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    WeightedVelL2 R ρ u T →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ pressureTensor u g
      map_add' := pressureTensor_linear_add hR hρ hT
      map_smul' := fun c g ↦ by simpa using pressureTensor_linear_smul hR hρ hT c g }
    (√((d : ℝ) * ((d : ℝ) + 2) * ρ) * (R * T))
    fun g ↦ by
      have hsq : ‖pressureTensor u g‖ ^ 2 ≤
          ((√((d : ℝ) * ((d : ℝ) + 2) * ρ) * (R * T)) * ‖g‖) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), mul_assoc]
        exact (norm_sq_pressureTensor_le hR hρ hT g).trans_eq (by ring)
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- Defining action of `pressureMomentCLM`. -/
@[simp, grind =] theorem pressureMomentCLM_apply {d : ℕ} {R ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    (g : WeightedVelL2 R ρ u T) :
    pressureMomentCLM R ρ u T hR hρ hT g = pressureTensor u g := by rfl

/-- Sharp operator norm bound on `pressureMomentCLM`. -/
theorem norm_pressureMomentCLM_le {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    ‖pressureMomentCLM R ρ u T hR hρ hT‖ ≤ √((d : ℝ) * ((d : ℝ) + 2) * ρ) * (R * T) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Bounded deviatoric second-moment operator
`M₂^{dev} : L²_v(M⁻¹) →L[ℝ] Matrix (Fin d) (Fin d) ℝ`. -/
def deviatoricMomentCLM {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    WeightedVelL2 R ρ u T →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ deviatoricStress u g
      map_add' := fun g₁ g₂ ↦ by
        simp only [deviatoricStress_def]
        rw [pressureTensor_linear_add hR hρ hT, Elasticity.deviatoric_add]
      map_smul' := fun c g ↦ by
        simp only [deviatoricStress_def, RingHom.id_apply]
        rw [pressureTensor_linear_smul hR hρ hT, Elasticity.deviatoric_smul] }
    (√((d : ℝ) * ((d : ℝ) + 2) * ρ) * (R * T))
    fun g ↦ by
      have hdev : ‖deviatoricStress u g‖ ≤ ‖pressureTensor u g‖ := by
        rcases Nat.eq_zero_or_pos d with rfl | hd
        · simp [Subsingleton.elim (deviatoricStress u g) 0]
        · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
          have hsq : ‖deviatoricStress u g‖ ^ 2 ≤ ‖pressureTensor u g‖ ^ 2 := by
            have hpyth := Elasticity.frobenius_norm_sq_eq_trace_add_deviatoric (pressureTensor u g)
            have hnn : (0 : ℝ) ≤ (Fintype.card (Fin d) : ℝ)⁻¹ * (pressureTensor u g).trace ^ 2 :=
              mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (sq_nonneg _)
            rw [deviatoricStress_def]
            linarith
          exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq
      exact hdev.trans ((pressureMomentCLM R ρ u T hR hρ hT).le_opNorm g |>.trans
        (mul_le_mul_of_nonneg_right (norm_pressureMomentCLM_le hR hρ hT) (norm_nonneg g)))

/-- Defining action of `deviatoricMomentCLM`. -/
@[simp, grind =] theorem deviatoricMomentCLM_apply {d : ℕ} {R ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    (g : WeightedVelL2 R ρ u T) :
    deviatoricMomentCLM R ρ u T hR hρ hT g = deviatoricStress u g := by rfl

/-- Maxwellian-weighted deviatoric kernel mode `K_{ij}(v) M(v)` in `WeightedVelL2 R ρ u T`,
representing entry `(i, j)` of `deviatoricMomentCLM` via Riesz inner product. -/
def deviatoricQuadLp {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (i j : Fin d) : WeightedVelL2 R ρ u T :=
  maxwellianMulLp hR hρ hT (continuous_deviatoricQuadWeight u i j).aestronglyMeasurable
    (integrable_dev_kernel_weight ρ u hR hT i j)

/-- Pointwise a.e. formula for `deviatoricQuadLp`. -/
theorem coeFn_deviatoricQuadLp {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (i j : Fin d) :
    deviatoricQuadLp R ρ u T hR hρ hT i j =ᵐ[volume]
      fun v ↦ deviatoricQuadWeight u i j v * maxwellianRT R ρ u T v :=
  coeFn_maxwellianMulLp hR hρ hT (continuous_deviatoricQuadWeight u i j).aestronglyMeasurable
    (integrable_dev_kernel_weight ρ u hR hT i j)

/-- Inner-product representation of `deviatoricMomentCLM`:
`⟪g, deviatoricQuadLp ... i j⟫_ℝ = (deviatoricMomentCLM ... g) i j`. -/
theorem inner_deviatoricQuadLp_right {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (g : WeightedVelL2 R ρ u T) (i j : Fin d) :
    ⟪g, deviatoricQuadLp R ρ u T hR hρ hT i j⟫_ℝ =
      deviatoricMomentCLM R ρ u T hR hρ hT g i j := by
  have hdef : deviatoricQuadLp R ρ u T hR hρ hT i j =
      maxwellianMulLp hR hρ hT (continuous_deviatoricQuadWeight u i j).aestronglyMeasurable
        (integrable_dev_kernel_weight ρ u hR hT i j) := rfl
  rw [hdef, inner_maxwellianMulLp_right, deviatoricMomentCLM_apply,
    deviatoricStress_eq_integral hR hρ hT g i j]
  exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by ring)

/-- Sharp operator norm bound `‖M₂^{dev}‖ ≤ √((d - 1)(d + 2) ρ) R T` for `1 ≤ d`. -/
theorem norm_deviatoricMomentCLM_le {d : ℕ} (hd : 1 ≤ d) {R ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    ‖deviatoricMomentCLM R ρ u T hR hρ hT‖ ≤
      √(((d : ℝ) - 1) * ((d : ℝ) + 2) * ρ) * (R * T) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hd)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦ ?_
  have hsq : ‖deviatoricMomentCLM R ρ u T hR hρ hT g‖ ^ 2 ≤
      (√(((d : ℝ) - 1) * ((d : ℝ) + 2) * ρ) * (R * T) * ‖g‖) ^ 2 := by
    rw [deviatoricMomentCLM_apply, frobenius_norm_sq_eq_sum_sq]
    have hentry (i j : Fin d) :
        ‖deviatoricStress u g i j‖ ^ 2 ≤
          ‖g‖ ^ 2 * ∫ v, deviatoricQuadWeight u i j v ^ 2 * maxwellianRT R ρ u T v := by
      have hcs := abs_integral_mul_le_norm_mul_sqrt hR hρ hT g
        (ψ := deviatoricQuadWeight u i j)
        (continuous_deviatoricQuadWeight u i j).aestronglyMeasurable
        (integrable_dev_kernel_weight ρ u hR hT i j)
      have h_eq : deviatoricStress u g i j = ∫ v, g v * deviatoricQuadWeight u i j v := by
        rw [deviatoricStress_eq_integral hR hρ hT g i j]
        exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by ring)
      rw [Real.norm_eq_abs, h_eq]
      have hsq' := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      have hint_nn : 0 ≤ ∫ v, deviatoricQuadWeight u i j v ^ 2 * maxwellianRT R ρ u T v :=
        integral_nonneg fun v ↦ mul_nonneg (sq_nonneg _) (maxwellianRT_nonneg hR.le hρ.le hT.le v)
      rwa [mul_pow, Real.sq_sqrt hint_nn] at hsq'
    have hsum_ker (v : EuclideanSpace ℝ (Fin d)) :
        ∑ i : Fin d, ∑ j : Fin d, deviatoricQuadWeight u i j v ^ 2 =
          (1 - (d : ℝ)⁻¹) * ‖v - u‖ ^ 4 := by
      have h1 : ∑ i : Fin d, ∑ j : Fin d, ((v i - u i) * (v j - u j)) ^ 2 = ‖v - u‖ ^ 4 := by
        rw [show ‖v - u‖ ^ 4 = (‖v - u‖ ^ 2) ^ 2 by ring, EuclideanSpace.real_norm_sq_eq,
          sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [PiLp.sub_apply]; ring
      have h2 : ∑ i : Fin d, ∑ j : Fin d,
          (v i - u i) * (v j - u j) * (1 : Matrix (Fin d) (Fin d) ℝ) i j = ‖v - u‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · simp [PiLp.sub_apply, sq]
        · intro j _ hji; simp [Ne.symm hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have h3 : ∑ i : Fin d, ∑ j : Fin d, ((1 : Matrix (Fin d) (Fin d) ℝ) i j) ^ 2 = (d : ℝ) := by
        have hi (i : Fin d) : ∑ j : Fin d, ((1 : Matrix (Fin d) (Fin d) ℝ) i j) ^ 2 = 1 := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Ne.symm hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        simp [hi]
      calc ∑ i : Fin d, ∑ j : Fin d, deviatoricQuadWeight u i j v ^ 2
          = ∑ i : Fin d, ∑ j : Fin d, (((v i - u i) * (v j - u j)) ^ 2 -
              2 * ((d : ℝ)⁻¹ * ‖v - u‖ ^ 2) *
                ((v i - u i) * (v j - u j) * (1 : Matrix (Fin d) (Fin d) ℝ) i j) +
              ((d : ℝ)⁻¹ * ‖v - u‖ ^ 2) ^ 2 * ((1 : Matrix (Fin d) (Fin d) ℝ) i j) ^ 2) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
              simp only [deviatoricQuadWeight_apply]; ring
        _ = (∑ i : Fin d, ∑ j : Fin d, ((v i - u i) * (v j - u j)) ^ 2) -
              2 * ((d : ℝ)⁻¹ * ‖v - u‖ ^ 2) *
                (∑ i : Fin d, ∑ j : Fin d,
                  (v i - u i) * (v j - u j) * (1 : Matrix (Fin d) (Fin d) ℝ) i j) +
              ((d : ℝ)⁻¹ * ‖v - u‖ ^ 2) ^ 2 *
                (∑ i : Fin d, ∑ j : Fin d, ((1 : Matrix (Fin d) (Fin d) ℝ) i j) ^ 2) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = ‖v - u‖ ^ 4 - 2 * ((d : ℝ)⁻¹ * ‖v - u‖ ^ 2) * ‖v - u‖ ^ 2 +
              ((d : ℝ)⁻¹ * ‖v - u‖ ^ 2) ^ 2 * (d : ℝ) := by rw [h1, h2, h3]
        _ = (1 - (d : ℝ)⁻¹) * ‖v - u‖ ^ 4 := by field_simp [hd_pos.ne']; ring
    calc ∑ i : Fin d, ∑ j : Fin d, ‖deviatoricStress u g i j‖ ^ 2
        ≤ ∑ i : Fin d, ∑ j : Fin d,
            ‖g‖ ^ 2 * ∫ v, deviatoricQuadWeight u i j v ^ 2 * maxwellianRT R ρ u T v :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
      _ = ‖g‖ ^ 2 * ∑ i : Fin d, ∑ j : Fin d,
            ∫ v, deviatoricQuadWeight u i j v ^ 2 * maxwellianRT R ρ u T v := by
            simp_rw [← Finset.mul_sum]
      _ = ‖g‖ ^ 2 * ∫ v, (∑ i : Fin d, ∑ j : Fin d, deviatoricQuadWeight u i j v ^ 2) *
            maxwellianRT R ρ u T v := by
            congr 1
            simp_rw [← integral_finsetSum _ fun j _ ↦ integrable_dev_kernel_weight ρ u hR hT _ j]
            rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
              integrable_dev_kernel_weight ρ u hR hT i j]
            refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
            dsimp only
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_mul]
      _ = ‖g‖ ^ 2 * ((1 - (d : ℝ)⁻¹) * ∫ v, ‖v - u‖ ^ 4 * maxwellianRT R ρ u T v) := by
            simp_rw [hsum_ker, show ∀ v : EuclideanSpace ℝ (Fin d),
              (1 - (d : ℝ)⁻¹) * ‖v - u‖ ^ 4 * maxwellianRT R ρ u T v =
                (1 - (d : ℝ)⁻¹) * (‖v - u‖ ^ 4 * maxwellianRT R ρ u T v) by intro v; ring,
              integral_const_mul]
      _ = (√(((d : ℝ) - 1) * ((d : ℝ) + 2) * ρ) * (R * T) * ‖g‖) ^ 2 := by
            rw [integral_norm_sub_pow_four_mul_maxwellianRT ρ u hR hT, mul_pow, mul_pow, mul_pow,
              Real.sq_sqrt (by positivity)]
            field_simp [hd_pos.ne']
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- Dimension-uniform upper bound `‖M₂^{dev}‖ ≤ √(d (d + 2) ρ) R T`. -/
theorem norm_deviatoricMomentCLM_le_dim {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)}
    {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    ‖deviatoricMomentCLM R ρ u T hR hρ hT‖ ≤ √((d : ℝ) * ((d : ℝ) + 2) * ρ) * (R * T) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

private lemma heatFluxVector_linear_add {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (g₁ g₂ : WeightedVelL2 R ρ u T) :
    heatFluxVector u (⇑(g₁ + g₂)) = heatFluxVector u g₁ + heatFluxVector u g₂ := by
  ext i
  have hi₁ : Integrable (fun v ↦ (1 / 2 : ℝ) * ‖v - u‖ ^ 2 * (v i - u i) * g₁ v) volume :=
    (integrable_mul_of_weightedVelL2 hR hρ hT g₁
      (ψ := fun v ↦ (1 / 2 : ℝ) * ‖v - u‖ ^ 2 * (v i - u i)) (by fun_prop)
      (integrable_heat_kernel_weight ρ u hR hT i)).congr
      (Filter.Eventually.of_forall fun v ↦ by dsimp only; ring)
  have hi₂ : Integrable (fun v ↦ (1 / 2 : ℝ) * ‖v - u‖ ^ 2 * (v i - u i) * g₂ v) volume :=
    (integrable_mul_of_weightedVelL2 hR hρ hT g₂
      (ψ := fun v ↦ (1 / 2 : ℝ) * ‖v - u‖ ^ 2 * (v i - u i)) (by fun_prop)
      (integrable_heat_kernel_weight ρ u hR hT i)).congr
      (Filter.Eventually.of_forall fun v ↦ by dsimp only; ring)
  have hcoe : (⇑(g₁ + g₂) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] fun v ↦ g₁ v + g₂ v :=
    (ae_eq_velWeightMeasure_iff hR hρ hT).mp (Lp.coeFn_add g₁ g₂)
  simp only [heatFluxVector_apply, PiLp.add_apply]
  refine (integral_congr_ae (hcoe.mono fun v hv ↦ ?_)).trans (integral_add hi₁ hi₂)
  dsimp only at hv ⊢
  rw [hv]; ring

private lemma heatFluxVector_linear_smul {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (c : ℝ) (g : WeightedVelL2 R ρ u T) :
    heatFluxVector u (⇑(c • g)) = c • heatFluxVector u g := by
  ext i
  have hcoe : (⇑(c • g) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] fun v ↦ c * g v :=
    (ae_eq_velWeightMeasure_iff hR hρ hT).mp (Lp.coeFn_smul c g)
  simp only [heatFluxVector_apply, PiLp.smul_apply, smul_eq_mul]
  refine (integral_congr_ae (hcoe.mono fun v hv ↦ ?_)).trans (integral_const_mul c _)
  dsimp only at hv ⊢
  rw [hv]; ring

/-- Bounded heat-flux moment operator `M₃^{heat} : L²_v(M⁻¹) →L[ℝ] EuclideanSpace ℝ (Fin d)`. -/
def heatFluxMomentCLM {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    WeightedVelL2 R ρ u T →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ heatFluxVector u g
      map_add' := heatFluxVector_linear_add hR hρ hT
      map_smul' := fun c g ↦ by simpa using heatFluxVector_linear_smul hR hρ hT c g }
    (√((1 / 4 : ℝ) * (d : ℝ) * ((d : ℝ) + 2) * ((d : ℝ) + 4) * ρ * (R * T) ^ 3))
    fun g ↦ by
      let C := √((1 / 4 : ℝ) * (d : ℝ) * ((d : ℝ) + 2) * ((d : ℝ) + 4) * ρ * (R * T) ^ 3)
      have hentry (i : Fin d) :
          ‖heatFluxVector u g i‖ ^ 2 ≤
            ‖g‖ ^ 2 * ∫ v, ((1 / 2 : ℝ) * ‖v - u‖ ^ 2 * (v i - u i)) ^ 2 *
              maxwellianRT R ρ u T v := by
        have hcs := abs_integral_mul_le_norm_mul_sqrt hR hρ hT g
          (ψ := fun v ↦ (1 / 2 : ℝ) * ‖v - u‖ ^ 2 * (v i - u i)) (by fun_prop)
          (integrable_heat_kernel_weight ρ u hR hT i)
        have h_eq : heatFluxVector u g i =
            ∫ v, g v * ((1 / 2 : ℝ) * ‖v - u‖ ^ 2 * (v i - u i)) := by
          rw [heatFluxVector_apply]
          exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by ring)
        rw [Real.norm_eq_abs, h_eq]
        have hsq' := pow_le_pow_left₀ (abs_nonneg _) hcs 2
        have hint_nn : 0 ≤ ∫ v, ((1 / 2 : ℝ) * ‖v - u‖ ^ 2 * (v i - u i)) ^ 2 *
            maxwellianRT R ρ u T v :=
          integral_nonneg fun v ↦ mul_nonneg (sq_nonneg _) (maxwellianRT_nonneg hR.le hρ.le hT.le v)
        rwa [mul_pow, Real.sq_sqrt hint_nn] at hsq'
      have hsq : ‖heatFluxVector u g‖ ^ 2 ≤ (C * ‖g‖) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        calc ∑ i : Fin d, (heatFluxVector u g i) ^ 2
            = ∑ i : Fin d, ‖heatFluxVector u g i‖ ^ 2 := by simp [Real.norm_eq_abs]
          _ ≤ ∑ i : Fin d, ‖g‖ ^ 2 * ∫ v, ((1 / 2 : ℝ) * ‖v - u‖ ^ 2 * (v i - u i)) ^ 2 *
                maxwellianRT R ρ u T v := Finset.sum_le_sum fun i _ ↦ hentry i
          _ = ‖g‖ ^ 2 * ∑ i : Fin d, ∫ v, ((1 / 2 : ℝ) * ‖v - u‖ ^ 2 * (v i - u i)) ^ 2 *
                maxwellianRT R ρ u T v := by rw [Finset.mul_sum]
          _ = ‖g‖ ^ 2 * ((1 / 4 : ℝ) * ∫ v, ‖v - u‖ ^ 6 * maxwellianRT R ρ u T v) := by
                congr 1
                rw [← integral_finsetSum _ fun i _ ↦ integrable_heat_kernel_weight ρ u hR hT i,
                  ← integral_const_mul]
                refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
                dsimp only
                have hv6 : ∑ i : Fin d, ((1 / 2 : ℝ) * ‖v - u‖ ^ 2 * (v i - u i)) ^ 2 =
                    (1 / 4 : ℝ) * ‖v - u‖ ^ 6 := by
                  calc ∑ i : Fin d, ((1 / 2 : ℝ) * ‖v - u‖ ^ 2 * (v i - u i)) ^ 2
                      = (1 / 4 : ℝ) * ‖v - u‖ ^ 4 * ∑ i : Fin d, (v i - u i) ^ 2 := by
                          rw [Finset.mul_sum]
                          exact Finset.sum_congr rfl fun i _ ↦ by ring
                    _ = (1 / 4 : ℝ) * ‖v - u‖ ^ 4 * ‖v - u‖ ^ 2 := by
                          rw [EuclideanSpace.real_norm_sq_eq]; rfl
                    _ = (1 / 4 : ℝ) * ‖v - u‖ ^ 6 := by ring
                calc ∑ i : Fin d, ((1 / 2 : ℝ) * ‖v - u‖ ^ 2 * (v i - u i)) ^ 2 *
                      maxwellianRT R ρ u T v
                    = (∑ i : Fin d, ((1 / 2 : ℝ) * ‖v - u‖ ^ 2 * (v i - u i)) ^ 2) *
                        maxwellianRT R ρ u T v := (Finset.sum_mul _ _ _).symm
                  _ = (1 / 4 : ℝ) * (‖v - u‖ ^ 6 * maxwellianRT R ρ u T v) := by rw [hv6]; ring
          _ = (C * ‖g‖) ^ 2 := by
                have hC2 : (C * ‖g‖) ^ 2 = ‖g‖ ^ 2 * ((1 / 4 : ℝ) *
                    ((d : ℝ) * ((d : ℝ) + 2) * ((d : ℝ) + 4) * ρ * (R * T) ^ 3)) := by
                  dsimp [C]
                  rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
                rw [integral_norm_sub_pow_six_mul_maxwellianRT ρ u hR hT, hC2]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- Defining action of `heatFluxMomentCLM`. -/
@[simp, grind =] theorem heatFluxMomentCLM_apply {d : ℕ} {R ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    (g : WeightedVelL2 R ρ u T) :
    heatFluxMomentCLM R ρ u T hR hρ hT g = heatFluxVector u g := by rfl

/-- Sharp operator norm bound on `heatFluxMomentCLM`. -/
theorem norm_heatFluxMomentCLM_le {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    ‖heatFluxMomentCLM R ρ u T hR hρ hT‖ ≤
      √((1 / 4 : ℝ) * (d : ℝ) * ((d : ℝ) + 2) * ((d : ℝ) + 4) * ρ * (R * T) ^ 3) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- `pressureMomentCLM` evaluated on the equilibrium Maxwellian `M` equals `(ρ R T) • 1` (`p I`). -/
theorem pressureMomentCLM_maxwellianLp {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    pressureMomentCLM R ρ u T hR hρ hT (maxwellianLp R ρ u T hR hρ hT) =
      (ρ * R * T) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext i j
  rw [pressureMomentCLM_apply, pressureTensor_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply]
  have hcoe := coeFn_maxwellianLp R ρ u T hR hρ hT
  have hcongr : ∫ v, (v i - u i) * (v j - u j) * maxwellianLp R ρ u T hR hρ hT v =
      ∫ v, (v i - u i) * (v j - u j) * maxwellianRT R ρ u T v :=
    integral_congr_ae (hcoe.mono fun v hv ↦ by dsimp only at hv ⊢; rw [hv])
  rw [hcongr, integral_sub_coord_mul_sub_coord_mul_maxwellianRT ρ u hR hT i j]
  split_ifs <;> ring

/-- Integrability of `(v_i - u_i)(v_j - u_j)(v_k - u_k) M(v)`. -/
theorem integrable_sub_coord_triple_mul_maxwellianRT {d : ℕ} {R : ℝ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hR : 0 < R) (hT : 0 < T) (i j k : Fin d) :
    Integrable (fun v ↦ (v i - u i) * (v j - u j) * (v k - u k) * maxwellianRT R ρ u T v)
      volume :=
  integrable_of_poly_bound_mul_maxwellianRT ρ u hR hT (by fun_prop) (C := 1) (m := 3) fun v ↦ by
    have h1 : |(v i - u i) * (v j - u j) * (v k - u k)| ≤ ‖v - u‖ ^ 3 := by
      rw [abs_mul, abs_mul, show (3 : ℕ) = 1 + 1 + 1 by rfl, pow_add, pow_add, pow_one]
      exact mul_le_mul (mul_le_mul (PiLp.norm_apply_le (v - u) i) (PiLp.norm_apply_le (v - u) j)
        (abs_nonneg _) (norm_nonneg _)) (PiLp.norm_apply_le (v - u) k) (abs_nonneg _)
        (by positivity)
    linarith [pow_nonneg (norm_nonneg (v - u)) 3]

/-- Collision invariants produce zero deviatoric stress:
`deviatoricMomentCLM g = 0` for every `g ∈ collisionInvariantSubspace R ρ u T`. -/
theorem deviatoricMomentCLM_eq_zero_of_mem {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)}
    {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) {g : WeightedVelL2 R ρ u T}
    (hg : g ∈ collisionInvariantSubspace R ρ u T) :
    deviatoricMomentCLM R ρ u T hR hρ hT g = 0 := by
  rw [collisionInvariantSubspace_eq_centered_span R ρ u T hR hρ hT] at hg
  refine Submodule.span_induction ?_ (map_zero _)
    (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
    (fun c x _ hx ↦ by rw [map_smul, hx, smul_zero]) hg
  rintro y (rfl | rfl | ⟨k, rfl⟩)
  · have hP := pressureMomentCLM_maxwellianLp (u := u) hR hρ hT
    rw [pressureMomentCLM_apply] at hP
    rw [deviatoricMomentCLM_apply, deviatoricStress_def, hP, Elasticity.deviatoric_smul]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · ext i; exact Fin.elim0 i
    · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      rw [Elasticity.deviatoric_one, smul_zero]
  · have hP : pressureTensor u (maxwellianCenteredEnergyOrthogLp R ρ u T hR hρ hT) =
        (2 * ρ * (R * T) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      ext i j
      rw [pressureTensor_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      have hcoe := coeFn_maxwellianCenteredEnergyOrthogLp R ρ u T hR hρ hT
      have ha1 : Integrable (fun v ↦ ‖v - u‖ ^ 2 * (v i - u i) * (v j - u j) *
          maxwellianRT R ρ u T v) volume :=
        integrable_sub_coord_pow_mul_norm_sub_pow_mul_maxwellianRT ρ u hR hT 2 i j
      have ha2 : Integrable (fun v ↦ ((d : ℝ) * R * T) *
          ((v i - u i) * (v j - u j) * maxwellianRT R ρ u T v)) volume :=
        ((integrable_sub_coord_pair_mul_maxwellianRT ρ u hR hT i j 1 1).congr
          (Filter.Eventually.of_forall fun v ↦ by dsimp only; ring)).const_mul _
      have hcongr : ∫ v, (v i - u i) * (v j - u j) *
            maxwellianCenteredEnergyOrthogLp R ρ u T hR hρ hT v =
          ∫ v, (‖v - u‖ ^ 2 * (v i - u i) * (v j - u j) * maxwellianRT R ρ u T v -
            ((d : ℝ) * R * T) * ((v i - u i) * (v j - u j) * maxwellianRT R ρ u T v)) :=
        integral_congr_ae (hcoe.mono fun v hv ↦ by dsimp only at hv ⊢; rw [hv]; ring)
      rw [hcongr, integral_sub ha1 ha2, integral_const_mul,
        integral_norm_sub_sq_mul_sub_coord_sq_mul_maxwellianRT ρ u hR hT i j,
        integral_sub_coord_mul_sub_coord_mul_maxwellianRT ρ u hR hT i j]
      split_ifs <;> ring
    rw [deviatoricMomentCLM_apply, deviatoricStress_def, hP, Elasticity.deviatoric_smul]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · ext i; exact Fin.elim0 i
    · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      rw [Elasticity.deviatoric_one, smul_zero]
  · have hP : pressureTensor u (maxwellianCenteredCoordLp R ρ u T hR hρ hT k) = 0 := by
      ext i j
      rw [pressureTensor_apply, Matrix.zero_apply]
      have hcoe := coeFn_maxwellianCenteredCoordLp R ρ u T hR hρ hT k
      refine (integral_congr_ae (hcoe.mono fun v hv ↦ ?_)).trans
        (integral_sub_coord_mul_three_maxwellianRT ρ u hR hT i j k)
      dsimp only at hv ⊢
      rw [hv]; ring
    rw [deviatoricMomentCLM_apply, deviatoricStress_def, hP, Elasticity.deviatoric_zero]

/-- Every entry kernel `deviatoricQuadLp ... i j` lies in `N(L)ᗮ`. -/
theorem deviatoricQuadLp_mem_orthog {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (i j : Fin d) :
    deviatoricQuadLp R ρ u T hR hρ hT i j ∈ (collisionInvariantSubspace R ρ u T)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro φ hφ
  rw [inner_deviatoricQuadLp_right hR hρ hT φ i j,
    deviatoricMomentCLM_eq_zero_of_mem hR hρ hT hφ, Matrix.zero_apply]

/-- `M₂^{dev} ∘ Π = 0` on `WeightedVelL2 R ρ u T`. -/
@[simp] theorem deviatoricMomentCLM_comp_collProj_eq_zero {d : ℕ} {R ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    (deviatoricMomentCLM R ρ u T hR hρ hT).comp (collProj R ρ u T) = 0 :=
  ContinuousLinearMap.ext fun g ↦
    deviatoricMomentCLM_eq_zero_of_mem hR hρ hT (collProj_apply_mem hR hρ hT g)

/-- `M₂^{dev}(Π g) = 0` pointwise. -/
theorem deviatoricMomentCLM_collProj {d : ℕ} {R ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    (g : WeightedVelL2 R ρ u T) :
    deviatoricMomentCLM R ρ u T hR hρ hT (collProj R ρ u T g) = 0 :=
  deviatoricMomentCLM_eq_zero_of_mem hR hρ hT (collProj_apply_mem hR hρ hT g)

/-- `M₂^{dev}(g) = M₂^{dev}((I - Π) g)`. -/
theorem deviatoricMomentCLM_eq_sub_collProj {d : ℕ} {R ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    (g : WeightedVelL2 R ρ u T) :
    deviatoricMomentCLM R ρ u T hR hρ hT g =
      deviatoricMomentCLM R ρ u T hR hρ hT (g - collProj R ρ u T g) := by
  rw [map_sub, deviatoricMomentCLM_collProj, sub_zero]

/-- On `N(L)ᗮ`, the pressure tensor and deviatoric stress coincide: `P g = M₂^{dev} g`. -/
theorem pressureMomentCLM_eq_deviatoricMomentCLM_of_mem_orthog {d : ℕ} {R ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    {g : WeightedVelL2 R ρ u T} (hg : g ∈ (collisionInvariantSubspace R ρ u T)ᗮ) :
    pressureMomentCLM R ρ u T hR hρ hT g = deviatoricMomentCLM R ρ u T hR hρ hT g := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · ext i; exact Fin.elim0 i
  · have htr_zero : (pressureTensor u g).trace = 0 := by
      have h1 (k : Fin d) : Integrable (fun v ↦ (v k - u k) * (v k - u k) * g v) volume :=
        (integrable_mul_of_weightedVelL2 hR hρ hT g (ψ := fun v ↦ (v k - u k) * (v k - u k))
          (by fun_prop) (integrable_centered_second_weight ρ u hR hT k k)).congr
          (Filter.Eventually.of_forall fun v ↦ by dsimp only; ring)
      rw [Matrix.trace]
      simp_rw [Matrix.diag_apply, pressureTensor_apply]
      rw [← integral_finsetSum _ fun k _ ↦ h1 k]
      have heq : ∫ v, (∑ k : Fin d, (v k - u k) * (v k - u k) * g v) =
          ∫ v, ‖v - u‖ ^ 2 * g v := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
        dsimp only
        rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by simp only [PiLp.sub_apply, sq]
      rw [heq]
      exact ((collProj_eq_zero_iff_centered_moments hR hρ hT).mp
        ((collProj_eq_zero_iff R ρ u T).mpr hg)).2.2
    ext i j
    simp [pressureMomentCLM_apply, deviatoricMomentCLM_apply, deviatoricStress_apply, htr_zero]

/-- Nontriviality of `ker M₂^{dev} ∩ N(L)ᗮ` for every `1 ≤ d`: there exists `g ≠ 0` in `N(L)ᗮ`
with `deviatoricMomentCLM R ρ u T hR hρ hT g = 0`, realized by the radial quartic mode
`(‖v - u‖⁴ - 2(d + 2) R T ‖v - u‖² + d(d + 2)(R T)²) M`. -/
theorem exists_nonzero_mem_orthog_ker_deviatoricMomentCLM {d : ℕ} (hd : 1 ≤ d) {R ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    ∃ g : WeightedVelL2 R ρ u T, g ≠ 0 ∧ g ∈ (collisionInvariantSubspace R ρ u T)ᗮ ∧
      deviatoricMomentCLM R ρ u T hR hρ hT g = 0 := by
  let a : ℝ := 2 * ((d : ℝ) + 2) * (R * T)
  let b : ℝ := (d : ℝ) * ((d : ℝ) + 2) * (R * T) ^ 2
  have ha_nn : 0 ≤ a := by dsimp [a]; positivity
  have hb_pos : 0 < b := by
    have : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    dsimp [b]; positivity
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ ‖v - u‖ ^ 4 - a * ‖v - u‖ ^ 2 + b
  have hψcont : Continuous ψ := by dsimp [ψ]; fun_prop
  have hψ2 : Integrable (fun v ↦ ψ v ^ 2 * maxwellianRT R ρ u T v) volume :=
    integrable_of_poly_bound_mul_maxwellianRT ρ u hR hT (hψcont.pow 2).aestronglyMeasurable
      (C := 3 * (1 + a ^ 2 + b ^ 2)) (m := 8) fun v ↦ by
        have htri : |ψ v| ≤ ‖v - u‖ ^ 4 + a * ‖v - u‖ ^ 2 + b := by
          have h1 := abs_add_le (‖v - u‖ ^ 4 - a * ‖v - u‖ ^ 2) b
          have h2 := abs_sub (‖v - u‖ ^ 4) (a * ‖v - u‖ ^ 2)
          have h4_nn : 0 ≤ ‖v - u‖ ^ 4 := pow_nonneg (norm_nonneg _) 4
          have ha2_nn : 0 ≤ a * ‖v - u‖ ^ 2 := mul_nonneg ha_nn (sq_nonneg _)
          rw [abs_of_nonneg h4_nn, abs_of_nonneg ha2_nn] at h2
          rw [abs_of_pos hb_pos] at h1
          exact h1.trans (add_le_add_left h2 b)
        have hsq : |ψ v ^ 2| ≤ 3 * (‖v - u‖ ^ 8 + a ^ 2 * ‖v - u‖ ^ 4 + b ^ 2) := by
          rw [abs_pow]
          have h3 : (‖v - u‖ ^ 4 + a * ‖v - u‖ ^ 2 + b) ^ 2 ≤
              3 * ((‖v - u‖ ^ 4) ^ 2 + (a * ‖v - u‖ ^ 2) ^ 2 + b ^ 2) := by
            nlinarith [sq_nonneg (‖v - u‖ ^ 4 - a * ‖v - u‖ ^ 2),
              sq_nonneg (‖v - u‖ ^ 4 - b), sq_nonneg (a * ‖v - u‖ ^ 2 - b)]
          exact (pow_le_pow_left₀ (abs_nonneg _) htri 2).trans (h3.trans_eq (by ring))
        have hp8 : ‖v - u‖ ^ 8 ≤ 1 + ‖v - u‖ ^ 8 := by linarith
        have hp4 : ‖v - u‖ ^ 4 ≤ 1 + ‖v - u‖ ^ 8 := by nlinarith [sq_nonneg (‖v - u‖ ^ 4 - 1)]
        have hp0 : (1 : ℝ) ≤ 1 + ‖v - u‖ ^ 8 := by linarith [pow_nonneg (norm_nonneg (v - u)) 8]
        calc |ψ v ^ 2|
            ≤ 3 * (‖v - u‖ ^ 8 + a ^ 2 * ‖v - u‖ ^ 4 + b ^ 2 * 1) := by simpa using hsq
          _ ≤ 3 * ((1 + ‖v - u‖ ^ 8) + a ^ 2 * (1 + ‖v - u‖ ^ 8) +
                b ^ 2 * (1 + ‖v - u‖ ^ 8)) := by gcongr
          _ = 3 * (1 + a ^ 2 + b ^ 2) * (1 + ‖v - u‖ ^ 8) := by ring
  let g := maxwellianMulLp hR hρ hT hψcont.aestronglyMeasurable hψ2
  have hcoe : g =ᵐ[volume] fun v ↦ ψ v * maxwellianRT R ρ u T v :=
    coeFn_maxwellianMulLp hR hρ hT hψcont.aestronglyMeasurable hψ2
  have hint_pow (k : ℕ) : Integrable (fun v ↦ ‖v - u‖ ^ k * maxwellianRT R ρ u T v) volume :=
    integrable_norm_sub_pow_mul_maxwellianRT ρ u hR hT k
  have hm : ∫ v, g v = 0 := by
    have hsub : Integrable (fun v ↦ ‖v - u‖ ^ 4 * maxwellianRT R ρ u T v -
        a * (‖v - u‖ ^ 2 * maxwellianRT R ρ u T v)) volume :=
      (hint_pow 4).sub ((hint_pow 2).const_mul a)
    have hcongr : ∫ v, g v = ∫ v, ((‖v - u‖ ^ 4 * maxwellianRT R ρ u T v -
        a * (‖v - u‖ ^ 2 * maxwellianRT R ρ u T v)) + b * maxwellianRT R ρ u T v) :=
      integral_congr_ae (hcoe.mono fun v hv ↦ by dsimp only [ψ] at hv ⊢; rw [hv]; ring)
    rw [hcongr, integral_add hsub ((integrable_maxwellianRT ρ u hR hT).const_mul b),
      integral_sub (hint_pow 4) ((hint_pow 2).const_mul a), integral_const_mul,
      integral_const_mul, integral_norm_sub_pow_four_mul_maxwellianRT ρ u hR hT,
      integral_norm_sub_sq_mul_maxwellianRT ρ u hR hT, integral_maxwellianRT ρ u hR hT]
    dsimp [a, b]; ring
  have hc (i : Fin d) : ∫ v, (v i - u i) * g v = 0 := by
    have h6 : Integrable (fun v ↦ (v i - u i) * ‖v - u‖ ^ 4 * maxwellianRT R ρ u T v) volume :=
      integrable_of_poly_bound_mul_maxwellianRT ρ u hR hT (by fun_prop) (C := 1) (m := 5) fun v ↦ by
        have h : |(v i - u i) * ‖v - u‖ ^ 4| ≤ ‖v - u‖ ^ 5 := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg (v - u)) 4),
            show (5 : ℕ) = 1 + 4 by rfl, pow_add, pow_one]
          exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (v - u) i) (by positivity)
        linarith [pow_nonneg (norm_nonneg (v - u)) 5]
    have h4 : Integrable (fun v ↦ a * ((v i - u i) * ‖v - u‖ ^ 2 * maxwellianRT R ρ u T v))
        volume :=
      (integrable_of_poly_bound_mul_maxwellianRT ρ u hR hT (by fun_prop) (C := 1) (m := 3)
        fun v ↦ by
          have h : |(v i - u i) * ‖v - u‖ ^ 2| ≤ ‖v - u‖ ^ 3 := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg ‖v - u‖),
              show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one]
            exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (v - u) i) (by positivity)
          linarith [pow_nonneg (norm_nonneg (v - u)) 3]).const_mul a
    have h2 : Integrable (fun v ↦ b * ((v i - u i) * maxwellianRT R ρ u T v)) volume :=
      ((integrable_sub_coord_pair_mul_maxwellianRT ρ u hR hT i i 1 0).congr
        (Filter.Eventually.of_forall fun v ↦ by dsimp only; ring)).const_mul b
    have hsub : Integrable (fun v ↦ (v i - u i) * ‖v - u‖ ^ 4 * maxwellianRT R ρ u T v -
        a * ((v i - u i) * ‖v - u‖ ^ 2 * maxwellianRT R ρ u T v)) volume := h6.sub h4
    have hcongr : ∫ v, (v i - u i) * g v = ∫ v, (((v i - u i) * ‖v - u‖ ^ 4 *
          maxwellianRT R ρ u T v - a * ((v i - u i) * ‖v - u‖ ^ 2 * maxwellianRT R ρ u T v)) +
        b * ((v i - u i) * maxwellianRT R ρ u T v)) :=
      integral_congr_ae (hcoe.mono fun v hv ↦ by dsimp only [ψ] at hv ⊢; rw [hv]; ring)
    rw [hcongr, integral_add hsub h2, integral_sub h6 h4, integral_const_mul,
      integral_const_mul,
      show ∫ v, (v i - u i) * ‖v - u‖ ^ 4 * maxwellianRT R ρ u T v = 0 from by
        simpa only [show 2 * 2 = 4 by rfl] using
          integral_sub_coord_mul_norm_sub_pow_mul_maxwellianRT ρ u hR hT i 2,
      show ∫ v, (v i - u i) * ‖v - u‖ ^ 2 * maxwellianRT R ρ u T v = 0 from by
        simpa only [mul_one, pow_mul] using
          integral_sub_coord_mul_norm_sub_pow_mul_maxwellianRT ρ u hR hT i 1,
      integral_sub_coord_mul_maxwellianRT ρ u hR hT i]; ring
  have he : ∫ v, ‖v - u‖ ^ 2 * g v = 0 := by
    have hsub : Integrable (fun v ↦ ‖v - u‖ ^ 6 * maxwellianRT R ρ u T v -
        a * (‖v - u‖ ^ 4 * maxwellianRT R ρ u T v)) volume :=
      (hint_pow 6).sub ((hint_pow 4).const_mul a)
    have hcongr : ∫ v, ‖v - u‖ ^ 2 * g v = ∫ v, ((‖v - u‖ ^ 6 * maxwellianRT R ρ u T v -
        a * (‖v - u‖ ^ 4 * maxwellianRT R ρ u T v)) + b * (‖v - u‖ ^ 2 * maxwellianRT R ρ u T v)) :=
      integral_congr_ae (hcoe.mono fun v hv ↦ by dsimp only [ψ] at hv ⊢; rw [hv]; ring)
    rw [hcongr, integral_add hsub ((hint_pow 2).const_mul b),
      integral_sub (hint_pow 6) ((hint_pow 4).const_mul a), integral_const_mul,
      integral_const_mul, integral_norm_sub_pow_six_mul_maxwellianRT ρ u hR hT,
      integral_norm_sub_pow_four_mul_maxwellianRT ρ u hR hT,
      integral_norm_sub_sq_mul_maxwellianRT ρ u hR hT]
    dsimp [a, b]; ring
  have hg_orth : g ∈ (collisionInvariantSubspace R ρ u T)ᗮ :=
    (collProj_eq_zero_iff R ρ u T).mp
      ((collProj_eq_zero_iff_centered_moments hR hρ hT).mpr ⟨hm, hc, he⟩)
  have hP0 : pressureMomentCLM R ρ u T hR hρ hT g = 0 := by
    ext i j
    rw [pressureMomentCLM_apply, pressureTensor_apply, Matrix.zero_apply]
    have h6 : Integrable (fun v ↦ ‖v - u‖ ^ 4 * (v i - u i) * (v j - u j) *
        maxwellianRT R ρ u T v) volume :=
      integrable_sub_coord_pow_mul_norm_sub_pow_mul_maxwellianRT ρ u hR hT 4 i j
    have h4 : Integrable (fun v ↦ a * (‖v - u‖ ^ 2 * (v i - u i) * (v j - u j) *
        maxwellianRT R ρ u T v)) volume :=
      (integrable_sub_coord_pow_mul_norm_sub_pow_mul_maxwellianRT ρ u hR hT 2 i j).const_mul a
    have h2 : Integrable (fun v ↦ b * ((v i - u i) * (v j - u j) * maxwellianRT R ρ u T v))
        volume :=
      ((integrable_sub_coord_pair_mul_maxwellianRT ρ u hR hT i j 1 1).congr
        (Filter.Eventually.of_forall fun v ↦ by dsimp only; ring)).const_mul b
    have hsub : Integrable (fun v ↦ ‖v - u‖ ^ 4 * (v i - u i) * (v j - u j) *
        maxwellianRT R ρ u T v - a * (‖v - u‖ ^ 2 * (v i - u i) * (v j - u j) *
        maxwellianRT R ρ u T v)) volume := h6.sub h4
    have hcongr : ∫ v, (v i - u i) * (v j - u j) * g v = ∫ v, ((‖v - u‖ ^ 4 * (v i - u i) *
          (v j - u j) * maxwellianRT R ρ u T v - a * (‖v - u‖ ^ 2 * (v i - u i) * (v j - u j) *
          maxwellianRT R ρ u T v)) + b * ((v i - u i) * (v j - u j) * maxwellianRT R ρ u T v)) :=
      integral_congr_ae (hcoe.mono fun v hv ↦ by dsimp only [ψ] at hv ⊢; rw [hv]; ring)
    rw [hcongr, integral_add hsub h2, integral_sub h6 h4, integral_const_mul,
      integral_const_mul,
      integral_norm_sub_pow_four_mul_sub_coord_sq_mul_maxwellianRT ρ u hR hT i j,
      integral_norm_sub_sq_mul_sub_coord_sq_mul_maxwellianRT ρ u hR hT i j,
      integral_sub_coord_mul_sub_coord_mul_maxwellianRT ρ u hR hT i j]
    by_cases hij : i = j
    · simp [hij, a, b]; ring
    · simp [hij]
  have hdev0 : deviatoricMomentCLM R ρ u T hR hρ hT g = 0 := by
    rw [← pressureMomentCLM_eq_deviatoricMomentCLM_of_mem_orthog hR hρ hT hg_orth, hP0]
  have hg_ne : g ≠ 0 := by
    intro h0
    have hcoe0 : (g : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
        (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) :=
      ((ae_eq_velWeightMeasure_iff hR hρ hT).mp (h0 ▸ Lp.coeFn_zero ℝ 2 _)).mono
        fun _ hv ↦ hv
    have hcont : Continuous (fun v ↦ ψ v * maxwellianRT R ρ u T v) :=
      hψcont.mul (continuous_maxwellianRT R ρ u T)
    have hae0 : (fun v ↦ ψ v * maxwellianRT R ρ u T v) =ᵐ[volume]
        (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) :=
      hcoe.symm.trans hcoe0
    have h_u : ψ u * maxwellianRT R ρ u T u = 0 :=
      congrFun ((hcont.ae_eq_iff_eq volume continuous_zero).mp hae0) u
    have h_pos : 0 < ψ u * maxwellianRT R ρ u T u := by
      have hψu : ψ u = b := by simp [ψ]
      rw [hψu]
      exact mul_pos hb_pos (maxwellianRT_pos hR hρ hT u)
    linarith
  exact ⟨g, hg_ne, hg_orth, hdev0⟩

end MomentOperators

end Papers.arxiv_2511_05514
