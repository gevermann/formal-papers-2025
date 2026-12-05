module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamad T. Shahab, "Adaptive Control with Set-Point Tracking and Linear-like Closed-loop Behavior",
arXiv:2508.12225 (v1), https://arxiv.org/abs/2508.12225v1. Original paper copyright (c) 2025 the
author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2508_12225.MainResult

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Second-Order Unstable Non-Minimum-Phase Simulation Example (Section VI)

This module formalizes Section VI of Mohamad T. Shahab, *"Adaptive Control with Set-Point Tracking
and Linear-like Closed-loop Behavior"* (`arXiv:2508.12225v1`, lines 1306–1381):

1. **Uncertainty box $\mathcal{S} \subset \mathbb{R}^4$ (`simSet`, lines 1319–1327)**:
   $\mathcal{S} = [-2, 0] \times [-3, -1] \times [-1, 0] \times [-5, -3]$, verified to satisfy
   Standing Assumptions 1 and 2 (`isAdmissibleParamSet_simSet`, `hasNonzeroStaticGain_simSet`),
   with every admissible plant unstable (`unstable_of_mem_simSet`).
2. **Auxiliary parameter box $\overline{\mathcal{S}}_{\mathrm{box}} \subset \mathbb{R}^5$
   (`simAuxBox`, lines 1330–1338) and inclusion (`auxParamSet_simSet_subset_simAuxBox`)**:
   $\overline{\mathcal{S}} = \mathcal{V}_2([1, \mathcal{S}]^\top) \subseteq
   [-1, 1] \times [-3, 1] \times [1, 3] \times [-1, 0] \times [-5, -3]$.
3. **Simulation parameters (`simAStar`, `simTheta`, `simTheta0`, lines 1346–1355)**:
   $\mathbf{A}^*(z^{-1}) = 1 - \frac{3}{5} z^{-1}$ (`underlineLambda_simAStar` $= \frac{3}{5} < 1$,
   `isSchurTargetPoly_simAStar`), true parameter $\theta = [-\frac{1}{2}, -\frac{3}{2},
   -\frac{3}{4}, -3]^\top \in \mathcal{S}$ (non-minimum-phase zero at $z = -4$,
   `nonminimum_phase_simTheta`), initial estimate $\theta_0 = [0, -1, 2, -\frac{1}{2}, -4]^\top
   \in \overline{\mathcal{S}}$, and constructive closed-loop trajectory inhabitation of Theorem 1
   (`exists_sim_closedLoopTrajectory_theorem_1`).

## Main declarations

- `Papers.arxiv_2508_12225.simSet`, `Papers.arxiv_2508_12225.simAuxBox`,
  `Papers.arxiv_2508_12225.simAStar`, `Papers.arxiv_2508_12225.simTheta`,
  `Papers.arxiv_2508_12225.simTheta0`.
- `Papers.arxiv_2508_12225.isAdmissibleParamSet_simSet`,
  `Papers.arxiv_2508_12225.hasNonzeroStaticGain_simSet`,
  `Papers.arxiv_2508_12225.auxParamSet_simSet_subset_simAuxBox`.
- `Papers.arxiv_2508_12225.unstable_of_mem_simSet`,
  `Papers.arxiv_2508_12225.nonminimum_phase_simTheta`,
  `Papers.arxiv_2508_12225.isSchurTargetPoly_simAStar`,
  `Papers.arxiv_2508_12225.underlineLambda_simAStar`.
- `Papers.arxiv_2508_12225.exists_sim_closedLoopTrajectory_theorem_1`.

## Source correspondence

- `cdc25_pp_arxiv_v1.tex` (`arXiv:2508.12225v1`):
  - Section VI (lines 1306–1381): `simSet`, `simAuxBox`, `simAStar`, `simTheta`, `simTheta0`,
    `isAdmissibleParamSet_simSet`, `hasNonzeroStaticGain_simSet`,
    `auxParamSet_simSet_subset_simAuxBox`, `unstable_of_mem_simSet`, `nonminimum_phase_simTheta`,
    `isSchurTargetPoly_simAStar`, `exists_sim_closedLoopTrajectory_theorem_1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2508_12225

/-! ### 1. Simulation Parameter Sets and Nominal Vectors -/

section SimDefinitions

/-- Uncertainty set $\mathcal{S} = [-2, 0] \times [-3, -1] \times [-1, 0] \times [-5, -3] \subset
\mathbb{R}^4$. -/
def simSet : Set (EuclideanSpace ℝ (Fin 4)) :=
  {θ | θ 0 ∈ Set.Icc (-2) 0 ∧ θ 1 ∈ Set.Icc (-3) (-1) ∧
       θ 2 ∈ Set.Icc (-1) 0 ∧ θ 3 ∈ Set.Icc (-5) (-3)}

/-- Definitional unfolding of `simSet`. -/
theorem simSet_def :
    simSet = {θ : EuclideanSpace ℝ (Fin 4) |
      θ 0 ∈ Set.Icc (-2) 0 ∧ θ 1 ∈ Set.Icc (-3) (-1) ∧
      θ 2 ∈ Set.Icc (-1) 0 ∧ θ 3 ∈ Set.Icc (-5) (-3)} := by
  rw [simSet]

/-- Outer bounding box $\overline{\mathcal{S}}_{\mathrm{box}} =
[-1, 1] \times [-3, 1] \times [1, 3] \times [-1, 0] \times [-5, -3] \subset \mathbb{R}^5$. -/
def simAuxBox : Set (EuclideanSpace ℝ (Fin 5)) :=
  {θstar | θstar 0 ∈ Set.Icc (-1) 1 ∧ θstar 1 ∈ Set.Icc (-3) 1 ∧
           θstar 2 ∈ Set.Icc 1 3 ∧ θstar 3 ∈ Set.Icc (-1) 0 ∧
           θstar 4 ∈ Set.Icc (-5) (-3)}

/-- Definitional unfolding of `simAuxBox`. -/
theorem simAuxBox_def :
    simAuxBox = {θstar : EuclideanSpace ℝ (Fin 5) |
      θstar 0 ∈ Set.Icc (-1) 1 ∧ θstar 1 ∈ Set.Icc (-3) 1 ∧
      θstar 2 ∈ Set.Icc 1 3 ∧ θstar 3 ∈ Set.Icc (-1) 0 ∧
      θstar 4 ∈ Set.Icc (-5) (-3)} := by
  rw [simAuxBox]

/-- Target polynomial coefficients $\mathbf{A}^*(z^{-1}) = 1 - \frac{3}{5} z^{-1}$. -/
def simAStar : Fin 5 → ℝ :=
  ![(-3 / 5 : ℝ), 0, 0, 0, 0]

/-- Definitional unfolding of `simAStar`. -/
theorem simAStar_def : simAStar = ![(-3 / 5 : ℝ), 0, 0, 0, 0] := by
  rw [simAStar]

/-- True plant parameter $\theta = [-\frac{1}{2}, -\frac{3}{2}, -\frac{3}{4}, -3]^\top \in
\mathcal{S}$. -/
def simTheta : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![(-1 / 2 : ℝ), (-3 / 2 : ℝ), (-3 / 4 : ℝ), (-3 : ℝ)]

/-- Definitional unfolding of `simTheta`. -/
theorem simTheta_def :
    simTheta = WithLp.toLp 2 ![(-1 / 2 : ℝ), (-3 / 2 : ℝ), (-3 / 4 : ℝ), (-3 : ℝ)] := by
  rw [simTheta]

/-- Initial parameter estimate $\theta_0 = [0, -1, 2, -\frac{1}{2}, -4]^\top$. -/
def simTheta0 : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![(0 : ℝ), (-1 : ℝ), (2 : ℝ), (-1 / 2 : ℝ), (-4 : ℝ)]

/-- Definitional unfolding of `simTheta0`. -/
theorem simTheta0_def :
    simTheta0 = WithLp.toLp 2 ![(0 : ℝ), (-1 : ℝ), (2 : ℝ), (-1 / 2 : ℝ), (-4 : ℝ)] := by
  rw [simTheta0]

end SimDefinitions

/-! ### 2. Verification of Standing Assumptions, Instability, and Schur Target -/

section SimProperties

/-- `simTheta ∈ simSet`. -/
theorem simTheta_mem_simSet : simTheta ∈ simSet := by
  rw [simSet_def, simTheta_def]
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three]
  norm_num

/-- `simSet` is convex. -/
theorem convex_simSet : Convex ℝ simSet := by
  intro θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab
  rw [simSet_def] at hθ₁ hθ₂ ⊢
  rcases hθ₁ with ⟨h10, h11, h12, h13⟩
  rcases hθ₂ with ⟨h20, h21, h22, h23⟩
  simp only [Set.mem_ofPred_eq, Set.mem_Icc] at h10 h11 h12 h13 h20 h21 h22 h23 ⊢
  have hc : ∀ i : Fin 4, (a • θ₁ + b • θ₂) i = a * θ₁ i + b * θ₂ i := fun _ ↦ rfl
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> rw [hc] <;> nlinarith

/-- `simSet` is convex, compact, and has coprime plant numerator and denominator polynomials
everywhere (`IsAdmissibleParamSet 2 simSet`). -/
theorem isAdmissibleParamSet_simSet : IsAdmissibleParamSet 2 simSet := by
  refine ⟨convex_simSet, ?_, ?_⟩
  · refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · rw [simSet_def]
      have hcoord : ∀ i : Fin 4, Continuous fun θ : EuclideanSpace ℝ (Fin 4) ↦ θ i :=
        fun i ↦ (PiLp.continuous_apply 2 _ i).comp continuous_id
      have hcl : ∀ (i : Fin 4) (l u : ℝ),
          IsClosed {θ : EuclideanSpace ℝ (Fin 4) | θ i ∈ Set.Icc l u} := by
        intro i l u
        exact isClosed_Icc.preimage (hcoord i)
      exact ((hcl 0 (-2) 0).inter ((hcl 1 (-3) (-1)).inter
        ((hcl 2 (-1) 0).inter (hcl 3 (-5) (-3)))))
    · rw [isBounded_iff_forall_norm_le]
      refine ⟨10, fun θ hθ ↦ ?_⟩
      rw [simSet_def] at hθ
      rcases hθ with ⟨h0, h1, h2, h3⟩
      simp only [Set.mem_Icc] at h0 h1 h2 h3
      rw [PiLp.norm_eq_of_L2]
      have hsum : (∑ i : Fin 4, ‖θ i‖ ^ 2) ≤ 10 ^ 2 := by
        rw [Fin.sum_univ_four]
        simp only [Real.norm_eq_abs, sq_abs]
        nlinarith
      exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by norm_num))
  · intro θ hθ
    rw [simSet_def] at hθ
    rcases hθ with ⟨h0, h1, h2, h3⟩
    simp only [Set.mem_Icc] at h0 h1 h2 h3
    have hP : plantDenomPoly 2 θ = X ^ 2 - C (θ 0) * X - C (θ 1) := by
      rw [plantDenomPoly_def, Fin.sum_univ_two, plantA_def, plantA_def]
      simp [sub_sub]
    have hQ : plantNumerPoly 2 θ = C (θ 2) * X + C (θ 3) := by
      rw [plantNumerPoly_def, Fin.sum_univ_two, plantB_def, plantB_def]
      simp
    rw [hP, hQ]
    by_cases hb1 : θ 2 = 0
    · rw [hb1, map_zero, zero_mul, zero_add]
      refine ⟨0, C (θ 3)⁻¹, ?_⟩
      rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ (by linarith), map_one]
    · let z₀ : ℝ := -(θ 3) / (θ 2)
      have hz₀_le : z₀ ≤ -3 := by
        have hneg : θ 2 < 0 := lt_of_le_of_ne h2.2 hb1
        dsimp [z₀]
        rw [div_le_iff_of_neg hneg]
        nlinarith
      let val : ℝ := z₀ ^ 2 - θ 0 * z₀ - θ 1
      have hval_pos : 0 < val := by
        dsimp [val]
        nlinarith
      have hval_ne : val ≠ 0 := hval_pos.ne'
      refine ⟨C val⁻¹, C (-val⁻¹ / θ 2) * (X + C (z₀ - θ 0)), ?_⟩
      have hpoly : C val⁻¹ * (X ^ 2 - C (θ 0) * X - C (θ 1)) +
          C (-val⁻¹ / θ 2) * (X + C (z₀ - θ 0)) * (C (θ 2) * X + C (θ 3)) =
          C (val⁻¹ * (z₀ ^ 2 - θ 0 * z₀ - θ 1)) := by
        have hθ3 : θ 3 = -θ 2 * z₀ := by
          dsimp [z₀]
          field_simp [hb1]
        rw [hθ3]
        have hdiv : -val⁻¹ / θ 2 = -val⁻¹ * (θ 2)⁻¹ := div_eq_mul_inv (-val⁻¹) (θ 2)
        have hpoly_lhs :
            C val⁻¹ * (X ^ 2 - C (θ 0) * X - C (θ 1)) +
              C (-val⁻¹ / θ 2) * (X + C (z₀ - θ 0)) * (C (θ 2) * X + C (-θ 2 * z₀)) =
            C val⁻¹ * (X ^ 2 - C (θ 0) * X - C (θ 1)) +
              (C (-val⁻¹ * (θ 2)⁻¹ * θ 2)) * (X + C (z₀ - θ 0)) * (X - C z₀) := by
          rw [hdiv]
          simp only [map_mul, map_neg, map_sub]
          ring
        have hcoeff : -val⁻¹ * (θ 2)⁻¹ * θ 2 = -val⁻¹ := by
          rw [mul_assoc, inv_mul_cancel₀ hb1, mul_one]
        rw [hpoly_lhs, hcoeff]
        simp only [map_mul, map_neg, map_sub, map_pow]
        ring
      rw [hpoly]
      change C (val⁻¹ * val) = 1
      rw [inv_mul_cancel₀ hval_ne, map_one]

/-- `simSet` has nonzero static gain (`HasNonzeroStaticGain 2 simSet`). -/
theorem hasNonzeroStaticGain_simSet : HasNonzeroStaticGain 2 simSet := by
  intro θ hθ
  rw [simSet_def] at hθ
  rcases hθ with ⟨_, _, h2, h3⟩
  simp only [Set.mem_Icc] at h2 h3
  rw [eval_one_plantNumerPoly, Fin.sum_univ_two, plantB_def, plantB_def]
  change θ 2 + θ 3 ≠ 0
  linarith

/-- Inclusion $\overline{\mathcal{S}} \subseteq \overline{\mathcal{S}}_{\mathrm{box}}$. -/
theorem auxParamSet_simSet_subset_simAuxBox : auxParamSet 2 simSet ⊆ simAuxBox := by
  rintro θstar ⟨θ, hθ, rfl⟩
  rw [simSet_def] at hθ
  rcases hθ with ⟨h0, h1, h2, h3⟩
  simp only [Set.mem_Icc] at h0 h1 h2 h3
  rw [simAuxBox_def]
  have c0 : liftParam 2 θ 0 = 1 + θ 0 := by
    rw [liftParam_def]; simp
  have c1 : liftParam 2 θ 1 = θ 1 - θ 0 := by
    rw [liftParam_def]; simp
  have c2 : liftParam 2 θ 2 = -θ 1 := by
    rw [liftParam_def]; simp
  have c3 : liftParam 2 θ 3 = θ 2 := by
    rw [liftParam_def]; simp
  have c4 : liftParam 2 θ 4 = θ 3 := by
    rw [liftParam_def]; simp
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    [change -1 ≤ liftParam 2 θ 0; change liftParam 2 θ 0 ≤ 1;
     change -3 ≤ liftParam 2 θ 1; change liftParam 2 θ 1 ≤ 1;
     change 1 ≤ liftParam 2 θ 2; change liftParam 2 θ 2 ≤ 3;
     change -1 ≤ liftParam 2 θ 3; change liftParam 2 θ 3 ≤ 0;
     change -5 ≤ liftParam 2 θ 4; change liftParam 2 θ 4 ≤ -3] <;>
    simp only [c0, c1, c2, c3, c4] <;>
    linarith

/-- `simTheta0 ∈ auxParamSet 2 simSet` (witnessed by `[-1, -2, -1/2, -4]ᵀ ∈ simSet`). -/
theorem simTheta0_mem_auxParamSet_simSet : simTheta0 ∈ auxParamSet 2 simSet := by
  let θ_pre : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 ![(-1 : ℝ), (-2 : ℝ), (-1 / 2 : ℝ), (-4 : ℝ)]
  have hpre : θ_pre ∈ simSet := by
    rw [simSet_def]
    dsimp [θ_pre]
    simp only [Set.mem_Icc]
    norm_num
  refine ⟨θ_pre, hpre, ?_⟩
  ext i
  fin_cases i
  · simp [simTheta0_def, liftParam_def, θ_pre]
  · simp [simTheta0_def, liftParam_def, θ_pre]; norm_num
  · simp [simTheta0_def, liftParam_def, θ_pre]
  · simp [simTheta0_def, liftParam_def, θ_pre]
  · simp [simTheta0_def, liftParam_def, θ_pre]

/-- Every admissible plant in `simSet` is open-loop unstable: its denominator
$z^2 - a_1 z - a_2$ has root product $-a_2 \in [1, 3]$, so not all roots lie in the open unit
disk. -/
theorem unstable_of_mem_simSet {θ : EuclideanSpace ℝ (Fin 4)} (hθ : θ ∈ simSet) :
    ¬ ∀ z : ℂ, (plantDenomPoly 2 θ).eval₂ Complex.ofRealHom z = 0 → ‖z‖ < 1 := by
  intro hschur
  rw [simSet_def] at hθ
  rcases hθ with ⟨_, h1, _, _⟩
  simp only [Set.mem_Icc] at h1
  let Pℂ : Polynomial ℂ := (plantDenomPoly 2 θ).map Complex.ofRealHom
  have hP : plantDenomPoly 2 θ = X ^ 2 - (C (plantA 2 θ 0) * X + C (plantA 2 θ 1)) := by
    rw [plantDenomPoly_def, Fin.sum_univ_two]
    simp
  have hdeg_lt :
      (C (plantA 2 θ 0) * X + C (plantA 2 θ 1)).degree < ((2 : ℕ) : WithBot ℕ) := by
    refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact (Polynomial.degree_C_mul_X_le _).trans_lt (WithBot.coe_lt_coe.mpr (by omega))
    · exact Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by omega))
  have hnat_lt :
      (C (plantA 2 θ 0) * X + C (plantA 2 θ 1)).natDegree < (X ^ 2 : Polynomial ℝ).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    have hnd1 : (C (plantA 2 θ 0) * X).natDegree ≤ 1 :=
      Polynomial.natDegree_le_of_degree_le (Polynomial.degree_C_mul_X_le _)
    have hnd2 : (C (plantA 2 θ 1)).natDegree ≤ 0 := by simp
    exact (Polynomial.natDegree_add_le _ _).trans_lt (by omega)
  have hdegP : (plantDenomPoly 2 θ).natDegree = 2 := by
    rw [hP, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hnat_lt, Polynomial.natDegree_X_pow]
  have hmonP : (plantDenomPoly 2 θ).Monic := by
    rw [hP]
    exact Polynomial.monic_X_pow_sub hdeg_lt
  have hmonPℂ : Pℂ.Monic := hmonP.map Complex.ofRealHom
  have hsplits : Pℂ.Splits := IsAlgClosed.splits Pℂ
  have hcard : Pℂ.roots.card = 2 := by
    rw [← hsplits.natDegree_eq_card_roots,
      Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective, hdegP]
  have hprod : ‖Pℂ.roots.prod‖ < 1 := by
    have hlt_all : ∀ z ∈ Pℂ.roots, ‖z‖ < 1 := fun z hz ↦
      hschur z
        (by simpa [Pℂ, Polynomial.eval_map] using (Polynomial.mem_roots hmonPℂ.ne_zero).mp hz)
    have hnorm_prod : ∀ m : Multiset ℂ, m ≠ 0 → (∀ z ∈ m, ‖z‖ < 1) → ‖m.prod‖ < 1 := by
      intro m
      induction m using Multiset.induction with
      | empty => intro h; exact False.elim (h rfl)
      | cons a s ih =>
        intro _ hmem
        rw [Multiset.prod_cons, norm_mul]
        have ha : ‖a‖ < 1 := hmem a (Multiset.mem_cons_self a s)
        by_cases hs : s = 0
        · subst hs; simpa using ha
        · have ihs := ih hs (fun z hz ↦ hmem z (Multiset.mem_cons_of_mem hz))
          have h1 : ‖a‖ * ‖s.prod‖ ≤ ‖a‖ * 1 :=
            mul_le_mul_of_nonneg_left ihs.le (norm_nonneg a)
          linarith
    have hcard_pos : 0 < Pℂ.roots.card := by omega
    have hne : Pℂ.roots ≠ 0 := Multiset.card_pos.mp hcard_pos
    exact hnorm_prod Pℂ.roots hne hlt_all
  have hcoeff0 : Pℂ.coeff 0 = ((-1 : ℂ) ^ Pℂ.natDegree) * Pℂ.roots.prod :=
    hsplits.coeff_zero_eq_prod_roots_of_monic hmonPℂ
  have hP0 : (plantDenomPoly 2 θ).coeff 0 = -θ 1 := by
    rw [plantDenomPoly_def, Fin.sum_univ_two]
    simp [plantA_def]
  have hnorm0 : ‖Pℂ.coeff 0‖ = ‖Pℂ.roots.prod‖ := by
    rw [hcoeff0, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [Polynomial.coeff_map, hP0] at hnorm0
  change ‖((-θ 1 : ℝ) : ℂ)‖ = ‖Pℂ.roots.prod‖ at hnorm0
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hnorm0
  linarith

/-- The nominal plant at `simTheta` has a non-minimum-phase zero at $z = -4$ (`‖-4‖ = 4 > 1`). -/
theorem nonminimum_phase_simTheta :
    (plantNumerPoly 2 simTheta).eval₂ Complex.ofRealHom (-4) = 0 ∧ 1 < ‖(-4 : ℂ)‖ := by
  refine ⟨?_, ?_⟩
  · rw [plantNumerPoly_def, Fin.sum_univ_two, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_X_pow]
    have hb0 : plantB 2 simTheta 0 = -3 / 4 := by
      rw [plantB_def, simTheta_def]
      simp [Matrix.cons_val_two]
    have hb1 : plantB 2 simTheta 1 = -3 := by
      rw [plantB_def, simTheta_def]
      simp [Matrix.cons_val_three]
    rw [hb0, hb1]
    norm_num
  · norm_num

private lemma charTargetPoly_simAStar :
    charTargetPoly 2 simAStar = X ^ 4 * (X - C (3 / 5)) := by
  rw [charTargetPoly_def, Fin.sum_univ_five, simAStar_def]
  have ha0 : ![(-3 / 5 : ℝ), 0, 0, 0, 0] 0 = -3 / 5 := rfl
  have ha1 : ![(-3 / 5 : ℝ), 0, 0, 0, 0] 1 = 0 := rfl
  have ha2 : ![(-3 / 5 : ℝ), 0, 0, 0, 0] 2 = 0 := rfl
  have ha3 : ![(-3 / 5 : ℝ), 0, 0, 0, 0] 3 = 0 := rfl
  have ha4 : ![(-3 / 5 : ℝ), 0, 0, 0, 0] 4 = 0 := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [ha0, ha1, ha2, ha3, ha4]
  simp only [map_zero, zero_mul, add_zero]
  rw [show (-3 / 5 : ℝ) = -(3 / 5) by norm_num, map_neg]
  ring

/-- `simAStar` defines a Schur-stable target polynomial (`IsSchurTargetPoly 2 simAStar`). -/
theorem isSchurTargetPoly_simAStar : IsSchurTargetPoly 2 simAStar := by
  rw [isSchurTargetPoly_iff]
  intro z hz
  rw [charTargetPoly_simAStar, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow,
    Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, mul_eq_zero] at hz
  rcases hz with hz0 | hz1
  · have hz' : z = 0 := eq_zero_of_pow_eq_zero hz0
    subst hz'
    norm_num
  · have hz' : z = ((3 / 5 : ℝ) : ℂ) := sub_eq_zero.mp hz1
    rw [hz', Complex.norm_real, Real.norm_eq_abs]
    norm_num

/-- Maximum root modulus $\underline{\lambda} = \frac{3}{5}$ for `simAStar`. -/
theorem underlineLambda_simAStar : underlineLambda 2 simAStar = 3 / 5 := by
  refine le_antisymm ?_ ?_
  · rw [underlineLambda_def]
    have hle :
        ((charTargetPoly 2 simAStar).map Complex.ofRealHom).roots.toFinset.sup (fun z ↦ ‖z‖₊) ≤
          (3 / 5 : NNReal) := by
      refine Finset.sup_le fun z hz ↦ ?_
      rw [Multiset.mem_toFinset, Polynomial.mem_roots
        (Polynomial.map_ne_zero (charTargetPoly_ne_zero 2 simAStar))] at hz
      have hev : (charTargetPoly 2 simAStar).eval₂ Complex.ofRealHom z = 0 := by
        simpa [Polynomial.eval_map] using hz
      rw [charTargetPoly_simAStar, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow,
        Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, mul_eq_zero] at hev
      rcases hev with hz0 | hz1
      · have hz' : z = 0 := eq_zero_of_pow_eq_zero hz0
        subst hz'
        simp
      · have hz' : z = ((3 / 5 : ℝ) : ℂ) := sub_eq_zero.mp hz1
        rw [← NNReal.coe_le_coe]
        change ‖z‖ ≤ (3 / 5 : ℝ)
        rw [hz', Complex.norm_real, Real.norm_eq_abs]
        norm_num
    exact_mod_cast hle
  · have hev : (charTargetPoly 2 simAStar).eval₂ Complex.ofRealHom ((3 / 5 : ℝ) : ℂ) = 0 := by
      rw [charTargetPoly_simAStar, Polynomial.eval₂_mul, Polynomial.eval₂_sub,
        Polynomial.eval₂_X, Polynomial.eval₂_C]
      simp
    have hle := norm_le_underlineLambda_of_eval_eq_zero hev
    rw [Complex.norm_real, Real.norm_eq_abs] at hle
    linarith

/-! ### 3. Constructive Trajectory Inhabitation of Theorem 1 -/

/-- Constructive trajectory inhabitation of the linear-like exponential bound and asymptotic
set-point tracking on the second-order simulation system (`n = 2`, `simSet`, `simAStar`,
`simTheta`, `simTheta0`, initial conditions `y(0) = y(-1) = y(-2) = -1`,
`u(0) = u(-1) = u(-2) = 0`, constant set-point `r = 2`, and constant disturbance `w(t) = 1/2`). -/
theorem exists_sim_closedLoopTrajectory_theorem_1 :
    ∃ (y u : ℤ → ℝ) (θHat : ℤ → EuclideanSpace ℝ (Fin 5)) (γ : ℝ),
      0 < γ ∧
      y 0 = -1 ∧ y (-1) = -1 ∧ y (-2) = -1 ∧
      u 0 = 0 ∧ u (-1) = 0 ∧ u (-2) = 0 ∧
      IsClosedLoopTrajectory 2 simSet ⟨simTheta, simTheta_mem_simSet⟩
        isAdmissibleParamSet_simSet.2.1 isAdmissibleParamSet_simSet.1
        simAStar 1 2 0 simTheta simTheta0 y u
        (fun _ ↦ (1 / 2 : ℝ)) θHat ∧
      (∀ t ≥ 0,
        ‖overallStateVec 2 y u t‖ ≤
          γ * (4 / 5 : ℝ) ^ t * ‖overallStateVec 2 y u 0‖ +
            γ * (|(2 : ℝ)| + Real.sqrt 1) +
            γ * ∑ j ∈ Finset.Ico 0 t, (4 / 5 : ℝ) ^ (t - 1 - j) * |(1 / 2 : ℝ)|) ∧
      Tendsto (fun k : ℕ ↦ y (k : ℤ)) atTop (𝓝 2) := by
  let y₀ : ℤ → ℝ := fun _ ↦ -1
  let u₀ : ℤ → ℝ := fun _ ↦ 0
  let w : ℤ → ℝ := fun _ ↦ (1 / 2 : ℝ)
  obtain ⟨y, u, θHat, hy_hist, hu_hist, hcl⟩ :=
    exists_closedLoopTrajectory 2 simSet ⟨simTheta, simTheta_mem_simSet⟩
      isAdmissibleParamSet_simSet.2.1 isAdmissibleParamSet_simSet.1
      simAStar 1 2 0 simTheta simTheta0 y₀ u₀ w
  have hlam_gt : underlineLambda 2 simAStar < 4 / 5 := by
    rw [underlineLambda_simAStar]; norm_num
  have hlam_lt : (4 / 5 : ℝ) < 1 := by norm_num
  obtain ⟨γ, hγ_pos, hthm⟩ := theorem_1_main isAdmissibleParamSet_simSet
    hasNonzeroStaticGain_simSet isSchurTargetPoly_simAStar hlam_gt hlam_lt
  obtain ⟨hbound, htrack⟩ := hthm 0 simTheta simTheta_mem_simSet simTheta0
    simTheta0_mem_auxParamSet_simSet 1 zero_lt_one 2 y u w θHat hcl
  exact ⟨y, u, θHat, γ, hγ_pos,
    hy_hist 0 le_rfl, hy_hist (-1) (by omega), hy_hist (-2) (by omega),
    hu_hist 0 le_rfl, hu_hist (-1) (by omega), hu_hist (-2) (by omega),
    hcl, by simpa only [sub_zero] using hbound,
    by simpa only [zero_add] using htrack ⟨1 / 2, fun _ _ ↦ rfl⟩⟩

end SimProperties

end Papers.arxiv_2508_12225
