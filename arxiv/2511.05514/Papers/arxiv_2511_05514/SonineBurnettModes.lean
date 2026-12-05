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

public import Papers.arxiv_2511_05514.MomentOperators

/-!
# Burnett Shear and Sonine Heat-Flux Modes in `N(L)ᗮ`

Traceless quadratic Burnett modes and cubic Sonine thermal modes in `L²_v(M⁻¹ dv)` around a local
Maxwellian (`arXiv:2511.05514`), proved under standard Lean axioms:

1. **Traceless quadratic Burnett shear mode `shearBurnettLp`**:
   * Membership in `N(L)ᗮ` (`shearBurnettLp_mem_orthog`, `collProj_shearBurnettLp = 0`),
   * Exact deviatoric second moment `deviatoricMomentCLM_shearBurnettLp` (`(2 ρ R T) • S` for
     symmetric traceless `S`),
   * Vanishing heat-flux third moment `heatFluxMomentCLM_shearBurnettLp = 0` by parity.
2. **Cubic Sonine heat-flux mode `thermalSonineLp`**:
   * Membership in `N(L)ᗮ` (`thermalSonineLp_mem_orthog`, `collProj_thermalSonineLp = 0`),
   * Vanishing deviatoric second moment `deviatoricMomentCLM_thermalSonineLp = 0` by parity,
   * Exact heat-flux third moment `heatFluxMomentCLM_thermalSonineLp`
     (`(((d + 2) / 2) * ρ * R² * T) • gT`).

## Main declarations

* `Papers.arxiv_2511_05514.shearBurnettLp`: traceless quadratic Burnett mode in `N(L)ᗮ`.
* `Papers.arxiv_2511_05514.thermalSonineLp`: cubic Sonine thermal mode in `N(L)ᗮ`.
* `Papers.arxiv_2511_05514.deviatoricMomentCLM_shearBurnettLp`: exact stress projection of the
  Burnett shear mode.
* `Papers.arxiv_2511_05514.heatFluxMomentCLM_thermalSonineLp`: exact heat-flux projection of the
  Sonine thermal mode.

## Source correspondence (`Molecular_Seeds_of_Shear_final.tex`)

* `\label{eq:Soperator}`, `\label{eq:projection}`: non-hydrodynamic Burnett and Sonine components
  of $(\partial_t^{(0)} + v \cdot \nabla_x) M$.
* `\label{eq:tau1-evaluated}`, `\label{eq:bgk-viscosity}`: `deviatoricMomentCLM_shearBurnettLp`,
  `deviatoricMomentCLM_thermalSonineLp`.
* Discussion heat-flux extension (lines 800--807): `heatFluxMomentCLM_thermalSonineLp`,
  `heatFluxMomentCLM_shearBurnettLp`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_05514

open MeasureTheory Real Set
open scoped InnerProductSpace Matrix.Norms.Frobenius

section SonineBurnettModes

private lemma coeFn_finset_sum_ae {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (s : Finset (Fin d))
    (f : Fin d → WeightedVelL2 R ρ u T) :
    (⇑(∑ a ∈ s, f a) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] fun v ↦ ∑ a ∈ s, f a v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact ((ae_eq_velWeightMeasure_iff hR hρ hT).mp (Lp.coeFn_zero ℝ 2 _)).mono fun _ hv ↦ hv
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [(ae_eq_velWeightMeasure_iff hR hρ hT).mp
        (Lp.coeFn_add (f a) (∑ b ∈ s, f b)), ih] with v hv1 hv2
      dsimp only [Pi.add_apply] at hv1 ⊢
      rw [hv1, hv2, Finset.sum_insert ha]

/-- Traceless quadratic Burnett mode
`B[S](v) = (R T)⁻¹ ∑_{i,j} S_{ij} ((v_i - u_i)(v_j - u_j) - d⁻¹ ‖v - u‖² δ_{ij}) M(v)`
in `WeightedVelL2 R ρ u T`. -/
def shearBurnettLp {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (S : Matrix (Fin d) (Fin d) ℝ) :
    WeightedVelL2 R ρ u T :=
  (R * T)⁻¹ • ∑ i : Fin d, ∑ j : Fin d, S i j • deviatoricQuadLp R ρ u T hR hρ hT i j

/-- Defining formula for `shearBurnettLp`. -/
theorem shearBurnettLp_def {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (S : Matrix (Fin d) (Fin d) ℝ) :
    shearBurnettLp R ρ u T hR hρ hT S =
      (R * T)⁻¹ • ∑ i : Fin d, ∑ j : Fin d, S i j • deviatoricQuadLp R ρ u T hR hρ hT i j := by rfl

/-- Pointwise a.e. formula for `shearBurnettLp`. -/
theorem coeFn_shearBurnettLp {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (S : Matrix (Fin d) (Fin d) ℝ) :
    shearBurnettLp R ρ u T hR hρ hT S =ᵐ[volume] fun v ↦
      (R * T)⁻¹ * (∑ i : Fin d, ∑ j : Fin d, S i j * deviatoricQuadWeight u i j v) *
        maxwellianRT R ρ u T v := by
  rw [shearBurnettLp_def]
  have houter := coeFn_finset_sum_ae hR hρ hT Finset.univ
    (fun i : Fin d ↦ ∑ j : Fin d, S i j • deviatoricQuadLp R ρ u T hR hρ hT i j)
  have hinner (i : Fin d) := coeFn_finset_sum_ae hR hρ hT Finset.univ
    (fun j : Fin d ↦ S i j • deviatoricQuadLp R ρ u T hR hρ hT i j)
  have hsmul (i j : Fin d) :
      (⇑(S i j • deviatoricQuadLp R ρ u T hR hρ hT i j) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
        fun v ↦ S i j * (deviatoricQuadWeight u i j v * maxwellianRT R ρ u T v) := by
    filter_upwards [(ae_eq_velWeightMeasure_iff hR hρ hT).mp
      (Lp.coeFn_smul (S i j) (deviatoricQuadLp R ρ u T hR hρ hT i j)),
      coeFn_deviatoricQuadLp R ρ u T hR hρ hT i j] with v hv1 hv2
    dsimp only [Pi.smul_apply, smul_eq_mul] at hv1 ⊢
    rw [hv1, hv2]
  filter_upwards [(ae_eq_velWeightMeasure_iff hR hρ hT).mp
      (Lp.coeFn_smul (R * T)⁻¹ (∑ i : Fin d, ∑ j : Fin d,
        S i j • deviatoricQuadLp R ρ u T hR hρ hT i j)),
    houter, Filter.eventually_all.mpr hinner,
    Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr (hsmul i)] with v hv0 hv1 hv2 hv3
  dsimp only [Pi.smul_apply, smul_eq_mul] at hv0
  rw [hv0, hv1, mul_assoc]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hv2 i, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hv3 i j]; ring

/-- `shearBurnettLp` lies in the orthogonal complement `N(L)ᗮ`. -/
theorem shearBurnettLp_mem_orthog {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (S : Matrix (Fin d) (Fin d) ℝ) :
    shearBurnettLp R ρ u T hR hρ hT S ∈ (collisionInvariantSubspace R ρ u T)ᗮ := by
  rw [shearBurnettLp_def]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (deviatoricQuadLp_mem_orthog hR hρ hT i j))

/-- `collProj` annihilates `shearBurnettLp`. -/
@[simp] theorem collProj_shearBurnettLp {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (S : Matrix (Fin d) (Fin d) ℝ) :
    collProj R ρ u T (shearBurnettLp R ρ u T hR hρ hT S) = 0 :=
  (collProj_eq_zero_iff R ρ u T).mpr (shearBurnettLp_mem_orthog hR hρ hT S)

/-- Deviatoric second moment of `shearBurnettLp`: for symmetric traceless `S` (`1 ≤ d`),
`deviatoricMomentCLM (shearBurnettLp ... S) = (2 * ρ * R * T) • S`. -/
theorem deviatoricMomentCLM_shearBurnettLp {d : ℕ} (hd : 1 ≤ d) {R ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    {S : Matrix (Fin d) (Fin d) ℝ} (hSymm : S.IsSymm) (hTrace : S.trace = 0) :
    deviatoricMomentCLM R ρ u T hR hρ hT (shearBurnettLp R ρ u T hR hρ hT S) =
      (2 * ρ * R * T) • S := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd)
  have hRT_ne : R * T ≠ 0 := (mul_pos hR hT).ne'
  have hdiag_sum : ∑ k : Fin d, ∑ l : Fin d,
      (1 : Matrix (Fin d) (Fin d) ℝ) k l * S k l = 0 := by
    have h1 : ∑ k : Fin d, ∑ l : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) k l * S k l = S.trace := by
      rw [Matrix.trace]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk; rw [Matrix.one_apply_ne (Ne.symm hlk), zero_mul]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    exact h1.trans hTrace
  have hquad_pair (k l i j : Fin d) :
      deviatoricMomentCLM R ρ u T hR hρ hT (deviatoricQuadLp R ρ u T hR hρ hT k l) i j =
        ρ * (R * T) ^ 2 *
          ((if i = k then (1 : ℝ) else 0) * (if j = l then 1 else 0) +
           (if i = l then (1 : ℝ) else 0) * (if j = k then 1 else 0) -
           2 * (d : ℝ)⁻¹ * ((1 : Matrix (Fin d) (Fin d) ℝ) i j *
             (1 : Matrix (Fin d) (Fin d) ℝ) k l)) := by
    rw [← pressureMomentCLM_eq_deviatoricMomentCLM_of_mem_orthog hR hρ hT
      (deviatoricQuadLp_mem_orthog hR hρ hT k l), pressureMomentCLM_apply, pressureTensor_apply]
    have hcoe := coeFn_deviatoricQuadLp R ρ u T hR hρ hT k l
    have h_int1 : Integrable (fun v ↦ (v i - u i) * (v j - u j) * (v k - u k) * (v l - u l) *
        maxwellianRT R ρ u T v) volume :=
      (integrable_prod_pow_sub_mul_maxwellianRT ρ u hR hT (fun m ↦
        (if m = i then 1 else 0) + (if m = j then 1 else 0) +
          (if m = k then 1 else 0) + (if m = l then 1 else 0))).congr
        (Filter.Eventually.of_forall fun v ↦ by
          dsimp only
          simp_rw [pow_add, Finset.prod_mul_distrib]
          have hp (a : Fin d) : (∏ m : Fin d, (v m - u m) ^ (if m = a then 1 else 0)) =
              v a - u a := by
            rw [Finset.prod_eq_single a (fun m _ hma ↦ by simp [hma])
              (fun ha ↦ absurd (Finset.mem_univ a) ha)]; simp
          rw [hp i, hp j, hp k, hp l])
    have h_int2 : Integrable (fun v ↦ ((d : ℝ)⁻¹ * (1 : Matrix (Fin d) (Fin d) ℝ) k l) *
        (‖v - u‖ ^ 2 * (v i - u i) * (v j - u j) * maxwellianRT R ρ u T v)) volume :=
      (integrable_sub_coord_pow_mul_norm_sub_pow_mul_maxwellianRT ρ u hR hT 2 i j).const_mul _
    have hcongr : ∫ v, (v i - u i) * (v j - u j) * deviatoricQuadLp R ρ u T hR hρ hT k l v =
        ∫ v, ((v i - u i) * (v j - u j) * (v k - u k) * (v l - u l) * maxwellianRT R ρ u T v -
          ((d : ℝ)⁻¹ * (1 : Matrix (Fin d) (Fin d) ℝ) k l) *
            (‖v - u‖ ^ 2 * (v i - u i) * (v j - u j) * maxwellianRT R ρ u T v)) :=
      integral_congr_ae (hcoe.mono fun v hv ↦ by
        dsimp only at hv ⊢; rw [hv, deviatoricQuadWeight_apply]; ring)
    rw [hcongr, integral_sub h_int1 h_int2, integral_const_mul,
      integral_sub_coord_four_mul_maxwellianRT ρ u hR hT i j k l,
      integral_norm_sub_sq_mul_sub_coord_sq_mul_maxwellianRT ρ u hR hT i j]
    by_cases hij : i = j <;> by_cases hkl : k = l
    · subst hij; subst hkl; simp; field_simp [hd_ne]; ring
    · simp [hij, hkl]
    · simp [hij, hkl]
    · simp [hij, hkl]
  have hlhs (i j : Fin d) : ∑ k : Fin d, ∑ l : Fin d,
      S k l * deviatoricStress u (deviatoricQuadLp R ρ u T hR hρ hT k l) i j =
      2 * ρ * (R * T) ^ 2 * S i j := by
    have hstep (k l : Fin d) :
        deviatoricStress u (deviatoricQuadLp R ρ u T hR hρ hT k l) i j =
          ρ * (R * T) ^ 2 *
            ((if i = k then (1 : ℝ) else 0) * (if j = l then 1 else 0) +
             (if i = l then (1 : ℝ) else 0) * (if j = k then 1 else 0) -
             2 * (d : ℝ)⁻¹ * ((1 : Matrix (Fin d) (Fin d) ℝ) i j *
               (1 : Matrix (Fin d) (Fin d) ℝ) k l)) := by
      simpa only [deviatoricMomentCLM_apply] using hquad_pair k l i j
    simp_rw [hstep]
    have hA : ∑ k : Fin d, ∑ l : Fin d,
        S k l * ((if i = k then (1 : ℝ) else 0) * (if j = l then 1 else 0)) = S i j := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro l _ hlj; simp [Ne.symm hlj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro k _ hki
        exact Finset.sum_eq_zero fun l _ ↦ by simp [Ne.symm hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hB : ∑ k : Fin d, ∑ l : Fin d,
        S k l * ((if i = l then (1 : ℝ) else 0) * (if j = k then 1 else 0)) = S i j := by
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · have hji : S j i = S i j := by
            simpa only [Matrix.transpose_apply] using congrFun₂ hSymm i j
          simp [hji]
        · intro l _ hli; simp [Ne.symm hli]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro k _ hkj
        exact Finset.sum_eq_zero fun l _ ↦ by simp [Ne.symm hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hC : ∑ k : Fin d, ∑ l : Fin d,
        S k l * (2 * (d : ℝ)⁻¹ * ((1 : Matrix (Fin d) (Fin d) ℝ) i j *
          (1 : Matrix (Fin d) (Fin d) ℝ) k l)) = 0 := by
      calc ∑ k : Fin d, ∑ l : Fin d,
            S k l * (2 * (d : ℝ)⁻¹ * ((1 : Matrix (Fin d) (Fin d) ℝ) i j *
              (1 : Matrix (Fin d) (Fin d) ℝ) k l))
          = (2 * (d : ℝ)⁻¹ * (1 : Matrix (Fin d) (Fin d) ℝ) i j) *
              ∑ k : Fin d, ∑ l : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) k l * S k l := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
        _ = 0 := by rw [hdiag_sum, mul_zero]
    calc ∑ k : Fin d, ∑ l : Fin d, S k l * (ρ * (R * T) ^ 2 *
          ((if i = k then (1 : ℝ) else 0) * (if j = l then 1 else 0) +
           (if i = l then (1 : ℝ) else 0) * (if j = k then 1 else 0) -
           2 * (d : ℝ)⁻¹ * ((1 : Matrix (Fin d) (Fin d) ℝ) i j *
             (1 : Matrix (Fin d) (Fin d) ℝ) k l)))
        = ρ * (R * T) ^ 2 *
            ((∑ k : Fin d, ∑ l : Fin d,
                S k l * ((if i = k then (1 : ℝ) else 0) * (if j = l then 1 else 0))) +
             (∑ k : Fin d, ∑ l : Fin d,
                S k l * ((if i = l then (1 : ℝ) else 0) * (if j = k then 1 else 0))) -
             (∑ k : Fin d, ∑ l : Fin d,
                S k l * (2 * (d : ℝ)⁻¹ * ((1 : Matrix (Fin d) (Fin d) ℝ) i j *
                  (1 : Matrix (Fin d) (Fin d) ℝ) k l)))) := by
          rw [mul_sub, mul_add]
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
      _ = 2 * ρ * (R * T) ^ 2 * S i j := by rw [hA, hB, hC]; ring
  rw [shearBurnettLp_def, map_smul, map_sum]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sum_apply, map_sum, map_smul, smul_eq_mul,
    deviatoricMomentCLM_apply]
  rw [hlhs i j]
  field_simp [hRT_ne]

/-- Heat-flux moment of `shearBurnettLp` vanishes by parity (even quadratic × odd cubic = odd). -/
theorem heatFluxMomentCLM_shearBurnettLp {d : ℕ} {R ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    heatFluxMomentCLM R ρ u T hR hρ hT (shearBurnettLp R ρ u T hR hρ hT S) = 0 := by
  have hquad_zero (k l : Fin d) :
      heatFluxMomentCLM R ρ u T hR hρ hT (deviatoricQuadLp R ρ u T hR hρ hT k l) = 0 := by
    ext i
    rw [heatFluxMomentCLM_apply, heatFluxVector_apply, PiLp.zero_apply]
    have hcoe := coeFn_deviatoricQuadLp R ρ u T hR hρ hT k l
    have ha : Integrable (fun v ↦ (1 / 2 : ℝ) *
        (‖v - u‖ ^ 2 * (v i - u i) * (v k - u k) * (v l - u l) * maxwellianRT R ρ u T v))
        volume := by
      refine (integrable_of_poly_bound_mul_maxwellianRT ρ u hR hT (by fun_prop) (C := 1) (m := 5)
        fun v ↦ ?_).const_mul (1 / 2 : ℝ)
      have h1 : |‖v - u‖ ^ 2 * (v i - u i) * (v k - u k) * (v l - u l)| ≤ ‖v - u‖ ^ 5 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖v - u‖),
          show (5 : ℕ) = 2 + 1 + 1 + 1 by rfl, pow_add, pow_add, pow_add, pow_one]
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (v - u) i)
          (sq_nonneg _)) (PiLp.norm_apply_le (v - u) k) (abs_nonneg _) (by positivity))
          (PiLp.norm_apply_le (v - u) l) (abs_nonneg _) (by positivity)
      linarith [pow_nonneg (norm_nonneg (v - u)) 5]
    have hb : Integrable (fun v ↦ ((1 / 2 : ℝ) * (d : ℝ)⁻¹ * (1 : Matrix (Fin d) (Fin d) ℝ) k l) *
        ((v i - u i) * ‖v - u‖ ^ 4 * maxwellianRT R ρ u T v)) volume := by
      refine (integrable_of_poly_bound_mul_maxwellianRT ρ u hR hT (by fun_prop) (C := 1) (m := 5)
        fun v ↦ ?_).const_mul _
      have h1 : |(v i - u i) * ‖v - u‖ ^ 4| ≤ ‖v - u‖ ^ 5 := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg (v - u)) 4),
          show (5 : ℕ) = 1 + 4 by rfl, pow_add, pow_one]
        exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (v - u) i) (by positivity)
      linarith [pow_nonneg (norm_nonneg (v - u)) 5]
    have ha0 : ∫ v, ‖v - u‖ ^ 2 * (v i - u i) * (v k - u k) * (v l - u l) *
        maxwellianRT R ρ u T v = 0 := by
      have hint_m (m : Fin d) : Integrable (fun v ↦ (v m - u m) ^ 2 * (v i - u i) *
          (v k - u k) * (v l - u l) * maxwellianRT R ρ u T v) volume :=
        (integrable_prod_pow_sub_mul_maxwellianRT ρ u hR hT (fun r ↦
          (if r = m then 2 else 0) + (if r = i then 1 else 0) +
            (if r = k then 1 else 0) + (if r = l then 1 else 0))).congr
          (Filter.Eventually.of_forall fun v ↦ by
            dsimp only; simp_rw [pow_add, Finset.prod_mul_distrib]
            have hp (a : Fin d) (p : ℕ) :
                (∏ r : Fin d, (v r - u r) ^ (if r = a then p else 0)) = (v a - u a) ^ p := by
              rw [Finset.prod_eq_single a (fun r _ hra ↦ by simp [hra])
                (fun ha ↦ absurd (Finset.mem_univ a) ha)]; simp
            rw [hp m 2, hp i 1, hp k 1, hp l 1, pow_one]; ring)
      rw [show (fun v ↦ ‖v - u‖ ^ 2 * (v i - u i) * (v k - u k) * (v l - u l) *
            maxwellianRT R ρ u T v) =
          fun v ↦ ∑ m : Fin d, (v m - u m) ^ 2 * (v i - u i) * (v k - u k) * (v l - u l) *
            maxwellianRT R ρ u T v by
          ext v; rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul, Finset.sum_mul,
            Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun m _ ↦ by simp only [PiLp.sub_apply],
        integral_finsetSum _ fun m _ ↦ hint_m m]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      let exp_fn : Fin d → ℕ := fun r ↦
        (if r = m then 2 else 0) + (if r = i then 1 else 0) +
          (if r = k then 1 else 0) + (if r = l then 1 else 0)
      have hodd : Odd (∑ r : Fin d, exp_fn r) := by
        have hsum5 : ∑ r : Fin d, exp_fn r = 5 := by
          simp only [exp_fn, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte]
        rw [hsum5]; exact ⟨2, rfl⟩
      refine (integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)).trans
        (integral_prod_pow_sub_mul_maxwellianRT_eq_zero_of_odd ρ u hR hT exp_fn hodd)
      dsimp only [exp_fn]
      simp_rw [pow_add, Finset.prod_mul_distrib]
      have hp (a : Fin d) (p : ℕ) :
          (∏ r : Fin d, (v r - u r) ^ (if r = a then p else 0)) = (v a - u a) ^ p := by
        rw [Finset.prod_eq_single a (fun r _ hra ↦ by simp [hra])
          (fun ha ↦ absurd (Finset.mem_univ a) ha)]; simp
      rw [hp m 2, hp i 1, hp k 1, hp l 1, pow_one]; ring
    have hcongr : ∫ v, (1 / 2 : ℝ) * ‖v - u‖ ^ 2 * (v i - u i) *
          deviatoricQuadLp R ρ u T hR hρ hT k l v =
        ∫ v, ((1 / 2 : ℝ) *
            (‖v - u‖ ^ 2 * (v i - u i) * (v k - u k) * (v l - u l) * maxwellianRT R ρ u T v) -
          ((1 / 2 : ℝ) * (d : ℝ)⁻¹ * (1 : Matrix (Fin d) (Fin d) ℝ) k l) *
            ((v i - u i) * ‖v - u‖ ^ 4 * maxwellianRT R ρ u T v)) :=
      integral_congr_ae (hcoe.mono fun v hv ↦ by
        dsimp only at hv ⊢; rw [hv, deviatoricQuadWeight_apply]; ring)
    rw [hcongr, integral_sub ha hb, integral_const_mul, integral_const_mul, ha0,
      show ∫ v, (v i - u i) * ‖v - u‖ ^ 4 * maxwellianRT R ρ u T v = 0 from by
        simpa only [show 2 * 2 = 4 by rfl] using
          integral_sub_coord_mul_norm_sub_pow_mul_maxwellianRT ρ u hR hT i 2]
    ring
  rw [shearBurnettLp_def, map_smul, map_sum]
  have hsum0 : ∑ i : Fin d, (heatFluxMomentCLM R ρ u T hR hρ hT)
      (∑ j : Fin d, S i j • deviatoricQuadLp R ρ u T hR hρ hT i j) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, hquad_zero i j, smul_zero]
  rw [hsum0, smul_zero]

/-- Cubic Sonine polynomial coordinate weight
`A_k(v) = (‖v - u‖² / (2 R T) - (d + 2) / 2) * (v_k - u_k)`. -/
def sonineCoordWeight {d : ℕ} (R : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) (k : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (‖v - u‖ ^ 2 / (2 * R * T) - ((d : ℝ) + 2) / 2) * (v k - u k)

/-- Defining formula for `sonineCoordWeight`. -/
theorem sonineCoordWeight_def {d : ℕ} (R : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (k : Fin d) :
    sonineCoordWeight R u T k = fun v ↦
      (‖v - u‖ ^ 2 / (2 * R * T) - ((d : ℝ) + 2) / 2) * (v k - u k) := by rfl

/-- Pointwise evaluation of `sonineCoordWeight`. -/
@[simp, grind =] theorem sonineCoordWeight_apply {d : ℕ} (R : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (T : ℝ) (k : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    sonineCoordWeight R u T k v =
      (‖v - u‖ ^ 2 / (2 * R * T) - ((d : ℝ) + 2) / 2) * (v k - u k) := by rfl

private lemma continuous_sonineCoordWeight {d : ℕ} (R : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (T : ℝ) (k : Fin d) : Continuous (sonineCoordWeight R u T k) := by
  rw [sonineCoordWeight_def]; fun_prop

private lemma integrable_sonine_sq_mul_maxwellianRT {d : ℕ} {R : ℝ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hR : 0 < R) (hT : 0 < T) (k : Fin d) :
    Integrable (fun v ↦ sonineCoordWeight R u T k v ^ 2 * maxwellianRT R ρ u T v) volume := by
  let c1 : ℝ := (2 * R * T)⁻¹
  let c2 : ℝ := ((d : ℝ) + 2) / 2
  have hc1 : 0 ≤ c1 := by dsimp [c1]; positivity
  have hc2 : 0 ≤ c2 := by dsimp [c2]; positivity
  exact integrable_of_poly_bound_mul_maxwellianRT ρ u hR hT
    (continuous_sonineCoordWeight R u T k |>.pow 2).aestronglyMeasurable
    (C := 2 * (c1 + c2) ^ 2) (m := 6) fun v ↦ by
      have hrew : sonineCoordWeight R u T k v = (c1 * ‖v - u‖ ^ 2 - c2) * (v k - u k) := by
        rw [sonineCoordWeight_apply]; dsimp [c1, c2]; ring
      rw [hrew]
      have h1 : |(c1 * ‖v - u‖ ^ 2 - c2) * (v k - u k)| ≤ (c1 + c2) * (1 + ‖v - u‖ ^ 3) := by
        rw [abs_mul]
        have ha : |c1 * ‖v - u‖ ^ 2 - c2| ≤ c1 * ‖v - u‖ ^ 2 + c2 := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_of_nonneg hc1, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hc2]
        have hb : |v k - u k| ≤ ‖v - u‖ := PiLp.norm_apply_le (v - u) k
        have hmul : |c1 * ‖v - u‖ ^ 2 - c2| * |v k - u k| ≤
            (c1 * ‖v - u‖ ^ 2 + c2) * ‖v - u‖ :=
          mul_le_mul ha hb (abs_nonneg _) (by positivity)
        have hv1 : ‖v - u‖ ≤ 1 + ‖v - u‖ ^ 3 := by
          rcases le_or_gt ‖v - u‖ 1 with hle | hgt
          · linarith [pow_nonneg (norm_nonneg (v - u)) 3]
          · have : ‖v - u‖ ≤ ‖v - u‖ ^ 3 := by nlinarith [sq_nonneg ‖v - u‖]
            linarith
        nlinarith [pow_nonneg (norm_nonneg (v - u)) 3]
      rw [abs_pow]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hp6 : (1 + ‖v - u‖ ^ 3) ^ 2 ≤ 2 * (1 + ‖v - u‖ ^ 6) := by
        nlinarith [sq_nonneg (‖v - u‖ ^ 3 - 1)]
      calc |(c1 * ‖v - u‖ ^ 2 - c2) * (v k - u k)| ^ 2
          ≤ ((c1 + c2) * (1 + ‖v - u‖ ^ 3)) ^ 2 := hsq
        _ = (c1 + c2) ^ 2 * (1 + ‖v - u‖ ^ 3) ^ 2 := by ring
        _ ≤ (c1 + c2) ^ 2 * (2 * (1 + ‖v - u‖ ^ 6)) :=
            mul_le_mul_of_nonneg_left hp6 (sq_nonneg _)
        _ = 2 * (c1 + c2) ^ 2 * (1 + ‖v - u‖ ^ 6) := by ring

/-- Coordinate Sonine mode `A_k(v) M(v)` in `WeightedVelL2 R ρ u T`. -/
def sonineCoordLp {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (k : Fin d) : WeightedVelL2 R ρ u T :=
  maxwellianMulLp hR hρ hT (continuous_sonineCoordWeight R u T k).aestronglyMeasurable
    (integrable_sonine_sq_mul_maxwellianRT ρ u hR hT k)

/-- Pointwise a.e. formula for `sonineCoordLp`. -/
theorem coeFn_sonineCoordLp {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (k : Fin d) :
    sonineCoordLp R ρ u T hR hρ hT k =ᵐ[volume]
      fun v ↦ sonineCoordWeight R u T k v * maxwellianRT R ρ u T v :=
  coeFn_maxwellianMulLp hR hρ hT (continuous_sonineCoordWeight R u T k).aestronglyMeasurable
    (integrable_sonine_sq_mul_maxwellianRT ρ u hR hT k)

/-- Every coordinate Sonine mode `sonineCoordLp ... k` lies in `N(L)ᗮ`. -/
theorem sonineCoordLp_mem_orthog {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (k : Fin d) :
    sonineCoordLp R ρ u T hR hρ hT k ∈ (collisionInvariantSubspace R ρ u T)ᗮ := by
  have hRT_ne : R * T ≠ 0 := (mul_pos hR hT).ne'
  have hcoe := coeFn_sonineCoordLp (u := u) hR hρ hT k
  have hint3 : Integrable (fun v ↦ (v k - u k) * ‖v - u‖ ^ 2 * maxwellianRT R ρ u T v) volume :=
    integrable_of_poly_bound_mul_maxwellianRT ρ u hR hT (by fun_prop) (C := 1) (m := 3) fun v ↦ by
      have h : |(v k - u k) * ‖v - u‖ ^ 2| ≤ ‖v - u‖ ^ 3 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg ‖v - u‖),
          show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one]
        exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (v - u) k) (by positivity)
      linarith [pow_nonneg (norm_nonneg (v - u)) 3]
  have hint1 : Integrable (fun v ↦ (v k - u k) * maxwellianRT R ρ u T v) volume := by
    simpa using integrable_sub_coord_pair_mul_maxwellianRT ρ u hR hT k k 1 0
  have hm : ∫ v, sonineCoordLp R ρ u T hR hρ hT k v = 0 := by
    have hcongr : ∫ v, sonineCoordLp R ρ u T hR hρ hT k v =
        ∫ v, ((2 * R * T)⁻¹ * ((v k - u k) * ‖v - u‖ ^ 2 * maxwellianRT R ρ u T v) -
          (((d : ℝ) + 2) / 2) * ((v k - u k) * maxwellianRT R ρ u T v)) :=
      integral_congr_ae (hcoe.mono fun v hv ↦ by
        dsimp only at hv ⊢; rw [hv, sonineCoordWeight_apply, div_eq_inv_mul]; ring)
    rw [hcongr, integral_sub (hint3.const_mul _) (hint1.const_mul _), integral_const_mul,
      integral_const_mul,
      show ∫ v, (v k - u k) * ‖v - u‖ ^ 2 * maxwellianRT R ρ u T v = 0 from by
        simpa only [mul_one, pow_mul] using
          integral_sub_coord_mul_norm_sub_pow_mul_maxwellianRT ρ u hR hT k 1,
      integral_sub_coord_mul_maxwellianRT ρ u hR hT k]; ring
  have hc (i : Fin d) : ∫ v, (v i - u i) * sonineCoordLp R ρ u T hR hρ hT k v = 0 := by
    have ha : Integrable (fun v ↦ (2 * R * T)⁻¹ *
        (‖v - u‖ ^ 2 * (v i - u i) * (v k - u k) * maxwellianRT R ρ u T v)) volume :=
      (integrable_sub_coord_pow_mul_norm_sub_pow_mul_maxwellianRT ρ u hR hT 2 i k).const_mul _
    have hb : Integrable (fun v ↦ (((d : ℝ) + 2) / 2) *
        ((v i - u i) * (v k - u k) * maxwellianRT R ρ u T v)) volume :=
      ((integrable_sub_coord_pair_mul_maxwellianRT ρ u hR hT i k 1 1).congr
        (Filter.Eventually.of_forall fun v ↦ by dsimp only; ring)).const_mul _
    have hcongr : ∫ v, (v i - u i) * sonineCoordLp R ρ u T hR hρ hT k v =
        ∫ v, ((2 * R * T)⁻¹ *
            (‖v - u‖ ^ 2 * (v i - u i) * (v k - u k) * maxwellianRT R ρ u T v) -
          (((d : ℝ) + 2) / 2) * ((v i - u i) * (v k - u k) * maxwellianRT R ρ u T v)) :=
      integral_congr_ae (hcoe.mono fun v hv ↦ by
        dsimp only at hv ⊢; rw [hv, sonineCoordWeight_apply, div_eq_inv_mul]; ring)
    rw [hcongr, integral_sub ha hb, integral_const_mul, integral_const_mul,
      integral_norm_sub_sq_mul_sub_coord_sq_mul_maxwellianRT ρ u hR hT i k,
      integral_sub_coord_mul_sub_coord_mul_maxwellianRT ρ u hR hT i k]
    by_cases hik : i = k
    · simp [hik]; field_simp [hRT_ne]; ring
    · simp [hik]
  have he : ∫ v, ‖v - u‖ ^ 2 * sonineCoordLp R ρ u T hR hρ hT k v = 0 := by
    have hint5 : Integrable (fun v ↦ (2 * R * T)⁻¹ *
        ((v k - u k) * ‖v - u‖ ^ 4 * maxwellianRT R ρ u T v)) volume :=
      (integrable_of_poly_bound_mul_maxwellianRT ρ u hR hT (by fun_prop) (C := 1) (m := 5)
        fun v ↦ by
          have h : |(v k - u k) * ‖v - u‖ ^ 4| ≤ ‖v - u‖ ^ 5 := by
            rw [abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg (v - u)) 4),
              show (5 : ℕ) = 1 + 4 by rfl, pow_add, pow_one]
            exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (v - u) k) (by positivity)
          linarith [pow_nonneg (norm_nonneg (v - u)) 5]).const_mul _
    have hcongr : ∫ v, ‖v - u‖ ^ 2 * sonineCoordLp R ρ u T hR hρ hT k v =
        ∫ v, ((2 * R * T)⁻¹ * ((v k - u k) * ‖v - u‖ ^ 4 * maxwellianRT R ρ u T v) -
          (((d : ℝ) + 2) / 2) * ((v k - u k) * ‖v - u‖ ^ 2 * maxwellianRT R ρ u T v)) :=
      integral_congr_ae (hcoe.mono fun v hv ↦ by
        dsimp only at hv ⊢; rw [hv, sonineCoordWeight_apply, div_eq_inv_mul]; ring)
    rw [hcongr, integral_sub hint5 (hint3.const_mul _), integral_const_mul, integral_const_mul,
      show ∫ v, (v k - u k) * ‖v - u‖ ^ 4 * maxwellianRT R ρ u T v = 0 from by
        simpa only [show 2 * 2 = 4 by rfl] using
          integral_sub_coord_mul_norm_sub_pow_mul_maxwellianRT ρ u hR hT k 2,
      show ∫ v, (v k - u k) * ‖v - u‖ ^ 2 * maxwellianRT R ρ u T v = 0 from by
        simpa only [mul_one, pow_mul] using
          integral_sub_coord_mul_norm_sub_pow_mul_maxwellianRT ρ u hR hT k 1]; ring
  exact (collProj_eq_zero_iff R ρ u T).mp
    ((collProj_eq_zero_iff_centered_moments hR hρ hT).mpr ⟨hm, hc, he⟩)

/-- Thermal Sonine mode `A[gT](v) = ∑_k (gT_k / T) A_k(v) M(v)` in `WeightedVelL2 R ρ u T`. -/
def thermalSonineLp {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (gT : EuclideanSpace ℝ (Fin d)) :
    WeightedVelL2 R ρ u T :=
  ∑ k : Fin d, (gT k / T) • sonineCoordLp R ρ u T hR hρ hT k

/-- Defining formula for `thermalSonineLp`. -/
theorem thermalSonineLp_def {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (gT : EuclideanSpace ℝ (Fin d)) :
    thermalSonineLp R ρ u T hR hρ hT gT =
      ∑ k : Fin d, (gT k / T) • sonineCoordLp R ρ u T hR hρ hT k := by rfl

/-- Pointwise a.e. formula for `thermalSonineLp`. -/
theorem coeFn_thermalSonineLp {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (gT : EuclideanSpace ℝ (Fin d)) :
    thermalSonineLp R ρ u T hR hρ hT gT =ᵐ[volume] fun v ↦
      (∑ k : Fin d, (gT k / T) * sonineCoordWeight R u T k v) * maxwellianRT R ρ u T v := by
  rw [thermalSonineLp_def]
  have hsmul (k : Fin d) :
      (⇑((gT k / T) • sonineCoordLp R ρ u T hR hρ hT k) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
        fun v ↦ (gT k / T) * (sonineCoordWeight R u T k v * maxwellianRT R ρ u T v) := by
    filter_upwards [(ae_eq_velWeightMeasure_iff hR hρ hT).mp
      (Lp.coeFn_smul (gT k / T) (sonineCoordLp R ρ u T hR hρ hT k)),
      coeFn_sonineCoordLp (u := u) hR hρ hT k] with v hv1 hv2
    dsimp only [Pi.smul_apply, smul_eq_mul] at hv1 ⊢
    rw [hv1, hv2]
  filter_upwards [coeFn_finset_sum_ae hR hρ hT Finset.univ
      (fun k : Fin d ↦ (gT k / T) • sonineCoordLp R ρ u T hR hρ hT k),
    Filter.eventually_all.mpr hsmul] with v hv1 hv2
  rw [hv1, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hv2 k]; ring

/-- `thermalSonineLp` lies in the orthogonal complement `N(L)ᗮ`. -/
theorem thermalSonineLp_mem_orthog {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (gT : EuclideanSpace ℝ (Fin d)) :
    thermalSonineLp R ρ u T hR hρ hT gT ∈ (collisionInvariantSubspace R ρ u T)ᗮ := by
  rw [thermalSonineLp_def]
  exact Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (sonineCoordLp_mem_orthog hR hρ hT k)

/-- `collProj` annihilates `thermalSonineLp`. -/
@[simp] theorem collProj_thermalSonineLp {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (gT : EuclideanSpace ℝ (Fin d)) :
    collProj R ρ u T (thermalSonineLp R ρ u T hR hρ hT gT) = 0 :=
  (collProj_eq_zero_iff R ρ u T).mpr (thermalSonineLp_mem_orthog hR hρ hT gT)

/-- Deviatoric second moment of `thermalSonineLp` vanishes by parity
(odd cubic × even quadratic). -/
theorem deviatoricMomentCLM_thermalSonineLp {d : ℕ} {R ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    (gT : EuclideanSpace ℝ (Fin d)) :
    deviatoricMomentCLM R ρ u T hR hρ hT (thermalSonineLp R ρ u T hR hρ hT gT) = 0 := by
  have hcoord (k : Fin d) :
      deviatoricMomentCLM R ρ u T hR hρ hT (sonineCoordLp R ρ u T hR hρ hT k) = 0 := by
    rw [← pressureMomentCLM_eq_deviatoricMomentCLM_of_mem_orthog hR hρ hT
      (sonineCoordLp_mem_orthog hR hρ hT k)]
    ext i j
    rw [pressureMomentCLM_apply, pressureTensor_apply, Matrix.zero_apply]
    have hcoe := coeFn_sonineCoordLp (u := u) hR hρ hT k
    have ha : Integrable (fun v ↦ (2 * R * T)⁻¹ *
        (‖v - u‖ ^ 2 * (v i - u i) * (v j - u j) * (v k - u k) * maxwellianRT R ρ u T v))
        volume := by
      refine (integrable_of_poly_bound_mul_maxwellianRT ρ u hR hT (by fun_prop) (C := 1) (m := 5)
        fun v ↦ ?_).const_mul _
      have h1 : |‖v - u‖ ^ 2 * (v i - u i) * (v j - u j) * (v k - u k)| ≤ ‖v - u‖ ^ 5 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖v - u‖),
          show (5 : ℕ) = 2 + 1 + 1 + 1 by rfl, pow_add, pow_add, pow_add, pow_one]
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (v - u) i)
          (sq_nonneg _)) (PiLp.norm_apply_le (v - u) j) (abs_nonneg _) (by positivity))
          (PiLp.norm_apply_le (v - u) k) (abs_nonneg _) (by positivity)
      linarith [pow_nonneg (norm_nonneg (v - u)) 5]
    have hb : Integrable (fun v ↦ (((d : ℝ) + 2) / 2) *
        ((v i - u i) * (v j - u j) * (v k - u k) * maxwellianRT R ρ u T v)) volume :=
      (integrable_sub_coord_triple_mul_maxwellianRT ρ u hR hT i j k).const_mul _
    have ha0 : ∫ v, ‖v - u‖ ^ 2 * (v i - u i) * (v j - u j) * (v k - u k) *
        maxwellianRT R ρ u T v = 0 := by
      have hint_m (m : Fin d) : Integrable (fun v ↦ (v m - u m) ^ 2 * (v i - u i) *
          (v j - u j) * (v k - u k) * maxwellianRT R ρ u T v) volume :=
        (integrable_prod_pow_sub_mul_maxwellianRT ρ u hR hT (fun r ↦
          (if r = m then 2 else 0) + (if r = i then 1 else 0) +
            (if r = j then 1 else 0) + (if r = k then 1 else 0))).congr
          (Filter.Eventually.of_forall fun v ↦ by
            dsimp only; simp_rw [pow_add, Finset.prod_mul_distrib]
            have hp (a : Fin d) (p : ℕ) :
                (∏ r : Fin d, (v r - u r) ^ (if r = a then p else 0)) = (v a - u a) ^ p := by
              rw [Finset.prod_eq_single a (fun r _ hra ↦ by simp [hra])
                (fun ha ↦ absurd (Finset.mem_univ a) ha)]; simp
            rw [hp m 2, hp i 1, hp j 1, hp k 1, pow_one]; ring)
      rw [show (fun v ↦ ‖v - u‖ ^ 2 * (v i - u i) * (v j - u j) * (v k - u k) *
            maxwellianRT R ρ u T v) =
          fun v ↦ ∑ m : Fin d, (v m - u m) ^ 2 * (v i - u i) * (v j - u j) * (v k - u k) *
            maxwellianRT R ρ u T v by
          ext v; rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul, Finset.sum_mul,
            Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun m _ ↦ by simp only [PiLp.sub_apply],
        integral_finsetSum _ fun m _ ↦ hint_m m]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      let exp_fn : Fin d → ℕ := fun r ↦
        (if r = m then 2 else 0) + (if r = i then 1 else 0) +
          (if r = j then 1 else 0) + (if r = k then 1 else 0)
      have hodd : Odd (∑ r : Fin d, exp_fn r) := by
        have hsum5 : ∑ r : Fin d, exp_fn r = 5 := by
          simp only [exp_fn, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte]
        rw [hsum5]; exact ⟨2, rfl⟩
      refine (integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)).trans
        (integral_prod_pow_sub_mul_maxwellianRT_eq_zero_of_odd ρ u hR hT exp_fn hodd)
      dsimp only [exp_fn]
      simp_rw [pow_add, Finset.prod_mul_distrib]
      have hp (a : Fin d) (p : ℕ) :
          (∏ r : Fin d, (v r - u r) ^ (if r = a then p else 0)) = (v a - u a) ^ p := by
        rw [Finset.prod_eq_single a (fun r _ hra ↦ by simp [hra])
          (fun ha ↦ absurd (Finset.mem_univ a) ha)]; simp
      rw [hp m 2, hp i 1, hp j 1, hp k 1, pow_one]; ring
    have hcongr : ∫ v, (v i - u i) * (v j - u j) * sonineCoordLp R ρ u T hR hρ hT k v =
        ∫ v, ((2 * R * T)⁻¹ *
            (‖v - u‖ ^ 2 * (v i - u i) * (v j - u j) * (v k - u k) * maxwellianRT R ρ u T v) -
          (((d : ℝ) + 2) / 2) *
            ((v i - u i) * (v j - u j) * (v k - u k) * maxwellianRT R ρ u T v)) :=
      integral_congr_ae (hcoe.mono fun v hv ↦ by
        dsimp only at hv ⊢; rw [hv, sonineCoordWeight_apply, div_eq_inv_mul]; ring)
    rw [hcongr, integral_sub ha hb, integral_const_mul, integral_const_mul, ha0,
      integral_sub_coord_mul_three_maxwellianRT ρ u hR hT i j k]; ring
  rw [thermalSonineLp_def, map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [map_smul, hcoord k, smul_zero]

/-- Exact heat-flux moment of `thermalSonineLp`:
`heatFluxMomentCLM (thermalSonineLp ... gT) = (((d + 2) / 2) * ρ * R² * T) • gT`. -/
theorem heatFluxMomentCLM_thermalSonineLp {d : ℕ} {R ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    (gT : EuclideanSpace ℝ (Fin d)) :
    heatFluxMomentCLM R ρ u T hR hρ hT (thermalSonineLp R ρ u T hR hρ hT gT) =
      (((d : ℝ) + 2) / 2 * ρ * R ^ 2 * T) • gT := by
  have hRT_ne : R * T ≠ 0 := (mul_pos hR hT).ne'
  have hcoord (k i : Fin d) :
      heatFluxMomentCLM R ρ u T hR hρ hT (sonineCoordLp R ρ u T hR hρ hT k) i =
        if i = k then ((d : ℝ) + 2) / 2 * ρ * (R * T) ^ 2 else 0 := by
    rw [heatFluxMomentCLM_apply, heatFluxVector_apply]
    have hcoe := coeFn_sonineCoordLp (u := u) hR hρ hT k
    have ha : Integrable (fun v ↦ (4 * R * T)⁻¹ *
        (‖v - u‖ ^ 4 * (v i - u i) * (v k - u k) * maxwellianRT R ρ u T v)) volume :=
      (integrable_sub_coord_pow_mul_norm_sub_pow_mul_maxwellianRT ρ u hR hT 4 i k).const_mul _
    have hb : Integrable (fun v ↦ (((d : ℝ) + 2) / 4) *
        (‖v - u‖ ^ 2 * (v i - u i) * (v k - u k) * maxwellianRT R ρ u T v)) volume :=
      (integrable_sub_coord_pow_mul_norm_sub_pow_mul_maxwellianRT ρ u hR hT 2 i k).const_mul _
    have hcongr : ∫ v, (1 / 2 : ℝ) * ‖v - u‖ ^ 2 * (v i - u i) *
          sonineCoordLp R ρ u T hR hρ hT k v =
        ∫ v, ((4 * R * T)⁻¹ *
            (‖v - u‖ ^ 4 * (v i - u i) * (v k - u k) * maxwellianRT R ρ u T v) -
          (((d : ℝ) + 2) / 4) *
            (‖v - u‖ ^ 2 * (v i - u i) * (v k - u k) * maxwellianRT R ρ u T v)) :=
      integral_congr_ae (hcoe.mono fun v hv ↦ by
        dsimp only at hv ⊢; rw [hv, sonineCoordWeight_apply]; field_simp [hRT_ne]; ring)
    rw [hcongr, integral_sub ha hb, integral_const_mul, integral_const_mul,
      integral_norm_sub_pow_four_mul_sub_coord_sq_mul_maxwellianRT ρ u hR hT i k,
      integral_norm_sub_sq_mul_sub_coord_sq_mul_maxwellianRT ρ u hR hT i k]
    by_cases hik : i = k
    · simp [hik]; field_simp [hRT_ne]; ring
    · simp [hik]
  rw [thermalSonineLp_def, map_sum]
  ext i
  change (EuclideanSpace.proj (𝕜 := ℝ) i)
      (∑ k : Fin d, (heatFluxMomentCLM R ρ u T hR hρ hT)
        ((gT k / T) • sonineCoordLp R ρ u T hR hρ hT k)) =
    (((d : ℝ) + 2) / 2 * ρ * R ^ 2 * T) * gT i
  rw [map_sum]
  have hterm (k : Fin d) :
      (EuclideanSpace.proj (𝕜 := ℝ) i)
          ((heatFluxMomentCLM R ρ u T hR hρ hT)
            ((gT k / T) • sonineCoordLp R ρ u T hR hρ hT k)) =
        (gT k / T) * (if i = k then ((d : ℝ) + 2) / 2 * ρ * (R * T) ^ 2 else 0) := by
    rw [map_smul, map_smul, smul_eq_mul, ← hcoord k i]
    rfl
  simp_rw [hterm]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]
    field_simp [hT.ne']
  · intro k _ hki
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hki, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

end SonineBurnettModes

end Papers.arxiv_2511_05514
