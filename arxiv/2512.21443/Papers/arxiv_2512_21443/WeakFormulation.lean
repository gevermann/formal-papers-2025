module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. M. Mallikarjunaiah, "An $hp$-adaptive
   finite element framework for static cracks: The impact of pointwise density variations on
   mode I, mode II, and mixed-mode fracture", arXiv:2512.21443 (v1),
   https://arxiv.org/abs/2512.21443. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.KornElasticity
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Papers.arxiv_2512_21443.Constitutive
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Nonlinear Elliptic Weak Formulation and Operator Monotonicity

Formalization of Section 3.1-3.2 of Mallikarjunaiah (`arXiv:2512.21443v1`): pointwise strong
monotonicity and Lipschitz continuity of the reduced implicit Cauchy stress tensor
`constitutiveStress` on subcritical volumetric strain intervals, the continuous mixed-boundary weak
formulation on `TauCeti.PDE.SobolevH1Vec` and `TauCeti.PDE.MixedDirichletH1Vec`, pure-Neumann
external force compatibility (Assumption A2), and strict/strong monotonicity and Lipschitz
continuity of the Riesz-represented nonlinear weak operator (Proposition 1, repaired with the
dimension-weighted bulk modulus `1 / E₁ + d h'(ξ)`). All results are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
- Pointwise monotonicity and Lipschitz continuity of the stress tensor:
  `scalarVolumetricStress_sub_eq_slope_mul`, `constitutiveStress_strictMono_pointwise`,
  `constitutiveStress_strongMono_pointwise`, `constitutiveStress_lipschitz_pointwise`.
- Continuous weak formulation, admissible elliptic set, and pure-Neumann compatibility:
  `nonlinearElasticPairing`, `nonlinearElasticPairing_eq_inner_add_integral`,
  `IsWeakNonlinearElasticSolution`, `pureNeumann_force_compatibility_of_weak_sol`,
  `ellipticAdmissibleSet`, `isClosed_ellipticAdmissibleSet`, `convex_ellipticAdmissibleSet`,
  `isComplete_ellipticAdmissibleSet`, `riesz_diff_cancel`, `nonlinearElasticOp`,
  `inner_nonlinearElasticOp_eq`.
- Strict/strong monotonicity and Lipschitz continuity of the weak operator (Proposition 1):
  `nonlinearElasticOp_stronglyMonotoneOn`, `nonlinearElasticOp_strictlyMonotoneOn`,
  `nonlinearElasticOp_lipschitzOn`.

## Source correspondence
- Mixed Dirichlet/traction BVP, Assumptions A1-A3, and continuous weak formulation Eq. (17):
  Section 3.1-3.2 (`hp_DDM_draft.tex`, lines 336-373).
- Critical volumetric strain singularity and elliptic regime:
  Section 3.2, Remark 2 (`hp_DDM_draft.tex`, lines 382-389).
- Strict/strong monotonicity of the nonlinear weak operator:
  Section 3.2, Proposition 1 (`hp_DDM_draft.tex`, lines 391-406).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_21443

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

section PointwiseEllipticBounds

private lemma scalarVolumetricStress_sub_eq_slope_mul_of_lt
    {E₁ E₂ dim β ξMin ξMax DMin a b : ℝ} (hDMin : 0 < DMin)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ dim β t)
    (ha : a ∈ Set.Icc ξMin ξMax) (hb : b ∈ Set.Icc ξMin ξMax) (hlt : a < b) :
    ∃ ξBar ∈ Set.Icc ξMin ξMax,
      scalarVolumetricStress E₁ E₂ dim β b - scalarVolumetricStress E₁ E₂ dim β a =
        scalarVolumetricStressDeriv E₁ E₂ dim β ξBar * (b - a) := by
  have hsub : Set.Icc a b ⊆ Set.Icc ξMin ξMax := Set.Icc_subset_Icc ha.1 hb.2
  have hdiff : ∀ x ∈ Set.Icc a b,
      HasDerivAt (fun t ↦ scalarVolumetricStress E₁ E₂ dim β t)
        (scalarVolumetricStressDeriv E₁ E₂ dim β x) x := fun x hx ↦
    hasDerivAt_scalarVolumetricStress (lt_of_lt_of_le hDMin (hDen x (hsub hx))).ne'
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun t ↦ scalarVolumetricStress E₁ E₂ dim β t) (scalarVolumetricStressDeriv E₁ E₂ dim β)
    hlt (fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hdiff x (Set.Ioo_subset_Icc_self hx))
  exact ⟨c, hsub (Set.Ioo_subset_Icc_self hc),
    (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hslope.symm⟩

/-- Mean-value slope factorization `h(ξ₁) - h(ξ₂) = h'(ξBar) (ξ₁ - ξ₂)` on `[ξMin, ξMax]`. -/
theorem scalarVolumetricStress_sub_eq_slope_mul {E₁ E₂ dim β ξMin ξMax DMin ξ₁ ξ₂ : ℝ}
    (hDMin : 0 < DMin)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ dim β t)
    (hξ₁ : ξ₁ ∈ Set.Icc ξMin ξMax) (hξ₂ : ξ₂ ∈ Set.Icc ξMin ξMax) :
    ∃ ξBar ∈ Set.Icc ξMin ξMax,
      scalarVolumetricStress E₁ E₂ dim β ξ₁ - scalarVolumetricStress E₁ E₂ dim β ξ₂ =
        scalarVolumetricStressDeriv E₁ E₂ dim β ξBar * (ξ₁ - ξ₂) := by
  rcases lt_trichotomy ξ₁ ξ₂ with hlt | rfl | hgt
  · obtain ⟨c, hc, hmul⟩ := scalarVolumetricStress_sub_eq_slope_mul_of_lt hDMin hDen hξ₁ hξ₂ hlt
    exact ⟨c, hc, by linarith⟩
  · exact ⟨ξ₁, hξ₁, by simp⟩
  · exact scalarVolumetricStress_sub_eq_slope_mul_of_lt hDMin hDen hξ₂ hξ₁ hgt

private lemma frobeniusInner_constitutiveStress_sub_eq_aux {d : ℕ} (hd : 0 < d) (E₁ E₂ β : ℝ)
    (eps₁ eps₂ : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner (constitutiveStress E₁ E₂ β eps₁ - constitutiveStress E₁ E₂ β eps₂)
        (eps₁ - eps₂) =
      (1 / E₁) * frobeniusNormSq (deviatoricPart (eps₁ - eps₂)) +
        (1 / (d : ℝ)) *
          ((1 / E₁) * (Matrix.trace (eps₁ - eps₂)) ^ 2 +
            (d : ℝ) * (scalarVolumetricStress E₁ E₂ (d : ℝ) β (Matrix.trace eps₁) -
              scalarVolumetricStress E₁ E₂ (d : ℝ) β (Matrix.trace eps₂)) *
              Matrix.trace (eps₁ - eps₂)) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  set eta := eps₁ - eps₂
  have hdiff : constitutiveStress E₁ E₂ β eps₁ - constitutiveStress E₁ E₂ β eps₂ =
      (1 / E₁) • eta +
        (scalarVolumetricStress E₁ E₂ (d : ℝ) β (Matrix.trace eps₁) -
          scalarVolumetricStress E₁ E₂ (d : ℝ) β (Matrix.trace eps₂)) • 1 := by
    rw [constitutiveStress_eq_add_scalarVolumetricStress,
      constitutiveStress_eq_add_scalarVolumetricStress, add_sub_add_comm, ← smul_sub, ← sub_smul]
  rw [hdiff, frobeniusInner_add_left, frobeniusInner_smul_left, frobeniusInner_smul_left,
    frobeniusInner_one_left, ← frobeniusNormSq_def,
    frobeniusNormSq_eq_deviatoric_add_spherical hd eta]
  field_simp [hd0]; ring

/-- **Pointwise strict monotonicity of `constitutiveStress`** in the elliptic regime: whenever
`0 < E₁`, `0 < DMin ≤ constitutiveDenom E₁ E₂ d β t`, and `0 < 1 / E₁ + d * h'(t)` on
`[ξMin, ξMax]`, any distinct tensors `eps₁ ≠ eps₂` with traces in `[ξMin, ξMax]` satisfy
`0 < frobeniusInner (T(eps₁) - T(eps₂)) (eps₁ - eps₂)`. -/
theorem constitutiveStress_strictMono_pointwise {d : ℕ} (hd : 0 < d)
    {E₁ E₂ β ξMin ξMax DMin : ℝ} (hE₁ : 0 < E₁) (hDMin : 0 < DMin)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ (d : ℝ) β t)
    (hEll : ∀ t ∈ Set.Icc ξMin ξMax,
      0 < 1 / E₁ + (d : ℝ) * scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β t)
    {eps₁ eps₂ : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : Matrix.trace eps₁ ∈ Set.Icc ξMin ξMax) (h₂ : Matrix.trace eps₂ ∈ Set.Icc ξMin ξMax)
    (hne : eps₁ ≠ eps₂) :
    0 < frobeniusInner (constitutiveStress E₁ E₂ β eps₁ - constitutiveStress E₁ E₂ β eps₂)
      (eps₁ - eps₂) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [frobeniusInner_constitutiveStress_sub_eq_aux hd]
  obtain ⟨ξBar, hBar, hslope⟩ := scalarVolumetricStress_sub_eq_slope_mul hDMin hDen h₁ h₂
  rw [Matrix.trace_sub, hslope]
  have hsphere_eq :
      (1 / E₁) * (Matrix.trace eps₁ - Matrix.trace eps₂) ^ 2 +
        (d : ℝ) * (scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β ξBar *
          (Matrix.trace eps₁ - Matrix.trace eps₂)) * (Matrix.trace eps₁ - Matrix.trace eps₂) =
      (1 / E₁ + (d : ℝ) * scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β ξBar) *
        (Matrix.trace eps₁ - Matrix.trace eps₂) ^ 2 := by ring
  rw [hsphere_eq]
  have hdev_nonneg : 0 ≤ (1 / E₁) * frobeniusNormSq (deviatoricPart (eps₁ - eps₂)) :=
    mul_nonneg (one_div_nonneg.mpr hE₁.le) (frobeniusNormSq_nonneg _)
  rcases eq_or_ne (Matrix.trace eps₁) (Matrix.trace eps₂) with htr_eq | htr_ne
  · have hdev_ne : deviatoricPart (eps₁ - eps₂) ≠ 0 := by
      intro h0
      have hsub0 : eps₁ - eps₂ = 0 := by
        rw [← deviatoricPart_add_sphericalPart (eps₁ - eps₂), h0, zero_add, sphericalPart_def,
          Matrix.trace_sub, htr_eq, sub_self, zero_div, zero_smul]
      exact hne (sub_eq_zero.mp hsub0)
    have hdev_pos : 0 < frobeniusNormSq (deviatoricPart (eps₁ - eps₂)) := by
      rw [frobeniusNormSq_def]
      exact lt_of_le_of_ne (frobeniusInner_self_nonneg _)
        (Ne.symm (mt (frobeniusInner_self_eq_zero_iff _).mp hdev_ne))
    have h1 : 0 < (1 / E₁) * frobeniusNormSq (deviatoricPart (eps₁ - eps₂)) :=
      mul_pos (one_div_pos.mpr hE₁) hdev_pos
    rw [htr_eq, sub_self, zero_pow two_ne_zero, mul_zero, mul_zero, add_zero]
    exact h1
  · have htr_pos : 0 < (Matrix.trace eps₁ - Matrix.trace eps₂) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr htr_ne)
    have h2 : 0 < (1 / (d : ℝ)) *
        ((1 / E₁ + (d : ℝ) * scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β ξBar) *
          (Matrix.trace eps₁ - Matrix.trace eps₂) ^ 2) :=
      mul_pos (one_div_pos.mpr hd_pos) (mul_pos (hEll ξBar hBar) htr_pos)
    linarith

/-- **Pointwise uniform strong monotonicity of `constitutiveStress`** in the elliptic regime:
when `cBulk ≤ 1 / E₁ + d * h'(t)` on `[ξMin, ξMax]`,
`min (1 / E₁) cBulk * frobeniusNormSq (eps₁ - eps₂) ≤
  frobeniusInner (T(eps₁) - T(eps₂)) (eps₁ - eps₂)`. -/
theorem constitutiveStress_strongMono_pointwise {d : ℕ} (hd : 0 < d)
    {E₁ E₂ β ξMin ξMax DMin cBulk : ℝ} (hDMin : 0 < DMin)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ (d : ℝ) β t)
    (hEll : ∀ t ∈ Set.Icc ξMin ξMax,
      cBulk ≤ 1 / E₁ + (d : ℝ) * scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β t)
    {eps₁ eps₂ : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : Matrix.trace eps₁ ∈ Set.Icc ξMin ξMax) (h₂ : Matrix.trace eps₂ ∈ Set.Icc ξMin ξMax) :
    min (1 / E₁) cBulk * frobeniusNormSq (eps₁ - eps₂) ≤
      frobeniusInner (constitutiveStress E₁ E₂ β eps₁ - constitutiveStress E₁ E₂ β eps₂)
        (eps₁ - eps₂) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [frobeniusInner_constitutiveStress_sub_eq_aux hd,
    frobeniusNormSq_eq_deviatoric_add_spherical hd (eps₁ - eps₂)]
  obtain ⟨ξBar, hBar, hslope⟩ := scalarVolumetricStress_sub_eq_slope_mul hDMin hDen h₁ h₂
  rw [Matrix.trace_sub, hslope]
  have hsphere_eq :
      (1 / E₁) * (Matrix.trace eps₁ - Matrix.trace eps₂) ^ 2 +
        (d : ℝ) * (scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β ξBar *
          (Matrix.trace eps₁ - Matrix.trace eps₂)) * (Matrix.trace eps₁ - Matrix.trace eps₂) =
      (1 / E₁ + (d : ℝ) * scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β ξBar) *
        (Matrix.trace eps₁ - Matrix.trace eps₂) ^ 2 := by ring
  rw [hsphere_eq, mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (frobeniusNormSq_nonneg _)) ?_
  have hmod : cBulk * (Matrix.trace eps₁ - Matrix.trace eps₂) ^ 2 ≤
      (1 / E₁ + (d : ℝ) * scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β ξBar) *
        (Matrix.trace eps₁ - Matrix.trace eps₂) ^ 2 :=
    mul_le_mul_of_nonneg_right (hEll ξBar hBar) (sq_nonneg _)
  have hmin : min (1 / E₁) cBulk * ((Matrix.trace eps₁ - Matrix.trace eps₂) ^ 2 / (d : ℝ)) ≤
      (1 / (d : ℝ)) * (cBulk * (Matrix.trace eps₁ - Matrix.trace eps₂) ^ 2) := by
    have h1 : min (1 / E₁) cBulk * ((Matrix.trace eps₁ - Matrix.trace eps₂) ^ 2 / (d : ℝ)) =
        (1 / (d : ℝ)) * (min (1 / E₁) cBulk * (Matrix.trace eps₁ - Matrix.trace eps₂) ^ 2) := by
      ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)) (one_div_nonneg.mpr hd_pos.le)
  exact hmin.trans (mul_le_mul_of_nonneg_left hmod (one_div_nonneg.mpr hd_pos.le))

private lemma abs_trace_le_sqrt_dim_mul_frobeniusNorm {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) :
    |Matrix.trace A| ≤ Real.sqrt (d : ℝ) * frobeniusNorm A := by
  have h1 : |Matrix.trace A| ^ 2 ≤ (Real.sqrt (d : ℝ) * frobeniusNorm A) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), frobeniusNorm_sq, frobeniusNormSq_def]
    have hcs := frobeniusInner_sq_le (1 : Matrix (Fin d) (Fin d) ℝ) A
    rw [frobeniusInner_one_left] at hcs
    have hone : frobeniusInner (1 : Matrix (Fin d) (Fin d) ℝ) 1 = (d : ℝ) := by
      rw [frobeniusInner_one_left, Matrix.trace_one, Fintype.card_fin]
    rwa [hone] at hcs
  exact le_of_sq_le_sq h1 (mul_nonneg (Real.sqrt_nonneg _) (frobeniusNorm_nonneg A))

private lemma frobeniusNorm_one {d : ℕ} :
    frobeniusNorm (1 : Matrix (Fin d) (Fin d) ℝ) = Real.sqrt (d : ℝ) := by
  rw [frobeniusNorm_def, frobeniusNormSq_def, frobeniusInner_one_left, Matrix.trace_one,
    Fintype.card_fin]

/-- **Pointwise Lipschitz continuity of `constitutiveStress`** on `[ξMin, ξMax]`: whenever
`|h'(t)| ≤ Mh` on `[ξMin, ξMax]`,
`frobeniusNorm (T(eps₁) - T(eps₂)) ≤ (|1 / E₁| + d * Mh) * frobeniusNorm (eps₁ - eps₂)`. -/
theorem constitutiveStress_lipschitz_pointwise {d : ℕ}
    {E₁ E₂ β ξMin ξMax DMin Mh : ℝ} (hDMin : 0 < DMin) (hMh : 0 ≤ Mh)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ (d : ℝ) β t)
    (hDeriv : ∀ t ∈ Set.Icc ξMin ξMax,
      |scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β t| ≤ Mh)
    {eps₁ eps₂ : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : Matrix.trace eps₁ ∈ Set.Icc ξMin ξMax) (h₂ : Matrix.trace eps₂ ∈ Set.Icc ξMin ξMax) :
    frobeniusNorm (constitutiveStress E₁ E₂ β eps₁ - constitutiveStress E₁ E₂ β eps₂) ≤
      (|1 / E₁| + (d : ℝ) * Mh) * frobeniusNorm (eps₁ - eps₂) := by
  set eta := eps₁ - eps₂
  have hdiff : constitutiveStress E₁ E₂ β eps₁ - constitutiveStress E₁ E₂ β eps₂ =
      (1 / E₁) • eta +
        (scalarVolumetricStress E₁ E₂ (d : ℝ) β (Matrix.trace eps₁) -
          scalarVolumetricStress E₁ E₂ (d : ℝ) β (Matrix.trace eps₂)) • 1 := by
    rw [constitutiveStress_eq_add_scalarVolumetricStress,
      constitutiveStress_eq_add_scalarVolumetricStress, add_sub_add_comm, ← smul_sub, ← sub_smul]
  obtain ⟨ξBar, hBar, hslope⟩ := scalarVolumetricStress_sub_eq_slope_mul hDMin hDen h₁ h₂
  have htr_abs :
      |Matrix.trace eps₁ - Matrix.trace eps₂| ≤ Real.sqrt (d : ℝ) * frobeniusNorm eta := by
    rw [← Matrix.trace_sub]; exact abs_trace_le_sqrt_dim_mul_frobeniusNorm eta
  have hscal_abs :
      |scalarVolumetricStress E₁ E₂ (d : ℝ) β (Matrix.trace eps₁) -
        scalarVolumetricStress E₁ E₂ (d : ℝ) β (Matrix.trace eps₂)| ≤
      Mh * (Real.sqrt (d : ℝ) * frobeniusNorm eta) := by
    rw [hslope, abs_mul]
    exact mul_le_mul (hDeriv ξBar hBar) htr_abs (abs_nonneg _) hMh
  calc frobeniusNorm (constitutiveStress E₁ E₂ β eps₁ - constitutiveStress E₁ E₂ β eps₂)
      ≤ frobeniusNorm ((1 / E₁) • eta) +
          frobeniusNorm ((scalarVolumetricStress E₁ E₂ (d : ℝ) β (Matrix.trace eps₁) -
            scalarVolumetricStress E₁ E₂ (d : ℝ) β (Matrix.trace eps₂)) •
            (1 : Matrix (Fin d) (Fin d) ℝ)) := by
          rw [hdiff]; exact frobeniusNorm_add_le _ _
    _ = |1 / E₁| * frobeniusNorm eta +
          |scalarVolumetricStress E₁ E₂ (d : ℝ) β (Matrix.trace eps₁) -
            scalarVolumetricStress E₁ E₂ (d : ℝ) β (Matrix.trace eps₂)| * Real.sqrt (d : ℝ) := by
          rw [frobeniusNorm_smul, frobeniusNorm_smul, frobeniusNorm_one]
    _ ≤ |1 / E₁| * frobeniusNorm eta +
          (Mh * (Real.sqrt (d : ℝ) * frobeniusNorm eta)) * Real.sqrt (d : ℝ) := by gcongr
    _ = (|1 / E₁| + Mh * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ))) * frobeniusNorm eta := by ring
    _ = (|1 / E₁| + (d : ℝ) * Mh) * frobeniusNorm eta := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg d)]; ring

end PointwiseEllipticBounds

section AbstractSubspaceOperators

private lemma convex_comb_add {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (u₀ v₁ v₂ : M) {a b : ℝ} (hab : a + b = 1) :
    u₀ + (a • v₁ + b • v₂) = a • (u₀ + v₁) + b • (u₀ + v₂) := by
  calc u₀ + (a • v₁ + b • v₂)
      = (a + b) • u₀ + (a • v₁ + b • v₂) := by rw [hab, one_smul]
    _ = (a • u₀ + b • u₀) + (a • v₁ + b • v₂) := by rw [add_smul]
    _ = a • (u₀ + v₁) + b • (u₀ + v₂) := by rw [smul_add, smul_add]; abel

private lemma convex_preimage_affine_submodule {E L : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup L] [Module ℝ L]
    (D : E →ₗ[ℝ] L) (V : Submodule ℝ E) (u₀ : E) {S : Set L} (hS : Convex ℝ S) :
    Convex ℝ {w : V | D (u₀ + (w : E)) ∈ S} := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  change D (u₀ + ((a • w₁ + b • w₂ : V) : E)) ∈ S
  have hcoe : ((a • w₁ + b • w₂ : V) : E) = a • (w₁ : E) + b • (w₂ : E) := rfl
  have h1 : D (u₀ + (a • (w₁ : E) + b • (w₂ : E))) =
      a • D (u₀ + (w₁ : E)) + b • D (u₀ + (w₂ : E)) := by
    rw [map_add, map_add, map_smul, map_smul, map_add, map_add]
    exact convex_comb_add (D u₀) (D (w₁ : E)) (D (w₂ : E)) hab
  rw [hcoe, h1]
  exact hS hw₁ hw₂ ha hb hab

/-- Riesz-represented continuous linear functional `v ↦ aForm (u₀ + w) v - ⟪f, J v⟫ - G_N v`
on a Hilbert subspace `V ≤ E`. -/
def hilbertRieszSubspaceFunctional {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : Submodule ℝ E) (J : E →L[ℝ] H) (hJ : ∀ v : E, ‖J v‖ ≤ ‖v‖)
    (aForm : E → E → ℝ) (u₀ : E) (f : H) (G_N : StrongDual ℝ V) (w : V)
    (ha_add : ∀ v₁ v₂ : E, aForm (u₀ + (w : E)) (v₁ + v₂) =
      aForm (u₀ + (w : E)) v₁ + aForm (u₀ + (w : E)) v₂)
    (ha_smul : ∀ (c : ℝ) (v : E), aForm (u₀ + (w : E)) (c • v) = c * aForm (u₀ + (w : E)) v)
    (C_a : ℝ) (ha_bound : ∀ v : E, |aForm (u₀ + (w : E)) v| ≤ C_a * ‖v‖) :
    StrongDual ℝ V :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ aForm (u₀ + (w : E)) (v : E) - ⟪f, J (v : E)⟫_ℝ - G_N v
      map_add' := fun v₁ v₂ ↦ by
        change aForm (u₀ + (w : E)) ((v₁ : E) + (v₂ : E)) -
          ⟪f, J ((v₁ : E) + (v₂ : E))⟫_ℝ - G_N (v₁ + v₂) = _
        rw [ha_add, J.map_add, inner_add_right, G_N.map_add]; ring
      map_smul' := fun c v ↦ by
        change aForm (u₀ + (w : E)) (c • (v : E)) -
          ⟪f, J (c • (v : E))⟫_ℝ - G_N (c • v) = _
        rw [ha_smul, J.map_smul, real_inner_smul_right, G_N.map_smul,
          RingHom.id_apply, smul_eq_mul]; ring }
    (C_a + ‖f‖ + ‖G_N‖)
    fun v ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      have ha := (ha_bound (v : E)).trans_eq (by rw [Submodule.norm_coe])
      have hf : |⟪f, J (v : E)⟫_ℝ| ≤ ‖f‖ * ‖v‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left ((hJ (v : E)).trans_eq (Submodule.norm_coe v))
            (norm_nonneg f))
      have hG : |G_N v| ≤ ‖G_N‖ * ‖v‖ := by
        simpa [Real.norm_eq_abs] using G_N.le_opNorm v
      calc |aForm (u₀ + (w : E)) (v : E) - ⟪f, J (v : E)⟫_ℝ - G_N v|
          ≤ |aForm (u₀ + (w : E)) (v : E) - ⟪f, J (v : E)⟫_ℝ| + |G_N v| := abs_sub _ _
        _ ≤ (|aForm (u₀ + (w : E)) (v : E)| + |⟪f, J (v : E)⟫_ℝ|) + |G_N v| :=
            add_le_add (abs_sub _ _) le_rfl
        _ ≤ (C_a * ‖v‖ + ‖f‖ * ‖v‖) + ‖G_N‖ * ‖v‖ := add_le_add (add_le_add ha hf) hG
        _ = (C_a + ‖f‖ + ‖G_N‖) * ‖v‖ := by ring

/-- Riesz-represented subspace operator `V → V` supported on `K₀ ⊆ V`. -/
def hilbertRieszSubspaceOp {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : Submodule ℝ E) [CompleteSpace V] (J : E →L[ℝ] H) (hJ : ∀ v : E, ‖J v‖ ≤ ‖v‖)
    (aForm : E → E → ℝ) (u₀ : E) (f : H) (G_N : StrongDual ℝ V) (K₀ : Set V)
    (ha_add : ∀ w ∈ K₀, ∀ v₁ v₂ : E, aForm (u₀ + (w : E)) (v₁ + v₂) =
      aForm (u₀ + (w : E)) v₁ + aForm (u₀ + (w : E)) v₂)
    (ha_smul : ∀ w ∈ K₀, ∀ (c : ℝ) (v : E),
      aForm (u₀ + (w : E)) (c • v) = c * aForm (u₀ + (w : E)) v)
    (ha_bound : ∀ w ∈ K₀, ∃ C_a : ℝ, ∀ v : E, |aForm (u₀ + (w : E)) v| ≤ C_a * ‖v‖)
    (w : V) : V := by
  classical
  exact if hw : w ∈ K₀ then
    (InnerProductSpace.toDual ℝ V).symm
      (hilbertRieszSubspaceFunctional V J hJ aForm u₀ f G_N w
        (ha_add w hw) (ha_smul w hw) (ha_bound w hw).choose (ha_bound w hw).choose_spec)
  else 0

theorem inner_hilbertRieszSubspaceOp_eq {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : Submodule ℝ E) [CompleteSpace V] (J : E →L[ℝ] H) (hJ : ∀ v : E, ‖J v‖ ≤ ‖v‖)
    (aForm : E → E → ℝ) (u₀ : E) (f : H) (G_N : StrongDual ℝ V) (K₀ : Set V)
    (ha_add : ∀ w ∈ K₀, ∀ v₁ v₂ : E, aForm (u₀ + (w : E)) (v₁ + v₂) =
      aForm (u₀ + (w : E)) v₁ + aForm (u₀ + (w : E)) v₂)
    (ha_smul : ∀ w ∈ K₀, ∀ (c : ℝ) (v : E),
      aForm (u₀ + (w : E)) (c • v) = c * aForm (u₀ + (w : E)) v)
    (ha_bound : ∀ w ∈ K₀, ∃ C_a : ℝ, ∀ v : E, |aForm (u₀ + (w : E)) v| ≤ C_a * ‖v‖)
    {w : V} (hw : w ∈ K₀) (v : V) :
    ⟪hilbertRieszSubspaceOp V J hJ aForm u₀ f G_N K₀ ha_add ha_smul ha_bound w, v⟫_ℝ =
      aForm (u₀ + (w : E)) (v : E) - ⟪f, J (v : E)⟫_ℝ - G_N v := by
  classical
  unfold hilbertRieszSubspaceOp
  rw [dite_eq_left_of_eq_true (eq_true hw), InnerProductSpace.toDual_symm_apply]
  rfl

theorem riesz_diff_cancel (a₁ a₂ b c : ℝ) : (a₁ - b - c) - (a₂ - b - c) = a₁ - a₂ := by ring

theorem op_lipschitzOn_of_inner_sub_le {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K₀ : Set V} {A : V → V} {L₀ : ℝ} (hL₀ : 0 ≤ L₀)
    (hlip_pair : ∀ w₁ ∈ K₀, ∀ w₂ ∈ K₀, ∀ v : V,
      ⟪A w₁ - A w₂, v⟫_ℝ ≤ L₀ * ‖w₁ - w₂‖ * ‖v‖) :
    ∃ L : ℝ, 0 < L ∧ ∀ w₁ ∈ K₀, ∀ w₂ ∈ K₀, ‖A w₁ - A w₂‖ ≤ L * ‖w₁ - w₂‖ := by
  refine ⟨L₀ + 1, by positivity, fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  set v : V := A w₁ - A w₂
  have hv_sq : ‖v‖ ^ 2 ≤ L₀ * ‖w₁ - w₂‖ * ‖v‖ := by
    rw [← real_inner_self_eq_norm_sq v]
    exact hlip_pair w₁ hw₁ w₂ hw₂ v
  set nv : ℝ := ‖v‖
  set nw : ℝ := ‖w₁ - w₂‖
  have hnv : 0 ≤ nv := norm_nonneg v
  have hnw : 0 ≤ nw := norm_nonneg (w₁ - w₂)
  rcases eq_or_lt_of_le hnv with h0 | hpos
  · rw [← h0]; exact mul_nonneg (by positivity) hnw
  · nlinarith

theorem norm_op_le_of_inner_le {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {A : V → V} {w : V} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ v : V, ⟪A w, v⟫_ℝ ≤ C * ‖v‖) :
    ‖A w‖ ≤ C := by
  rcases eq_or_lt_of_le (norm_nonneg (A w)) with hz0 | hz_pos
  · rw [← hz0]; exact hC
  · have hsq : ‖A w‖ ^ 2 ≤ C * ‖A w‖ := by
      rw [← real_inner_self_eq_norm_sq (A w)]
      exact hb (A w)
    nlinarith

end AbstractSubspaceOperators

section WeakFormAndMonotonicity

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Continuous nonlinear elastic weak-form pairing `a(u; v) = ∫_Ω T(ε(u)) : ε(v) dx` on
`TauCeti.PDE.SobolevH1Vec Ω` (Section 3.2, Eq. (17)). -/
def nonlinearElasticPairing (E₁ E₂ β : ℝ) (u v : SobolevH1Vec Ω) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
    ((1 / E₁) * ∑ i : Fin d, ∑ j : Fin d,
        sobolevSymmStrainL u i j x * sobolevSymmStrainL v i j x +
      scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL u x) * sobolevDivL v x)

theorem nonlinearElasticPairing_def (E₁ E₂ β : ℝ) (u v : SobolevH1Vec Ω) :
    nonlinearElasticPairing E₁ E₂ β u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ((1 / E₁) * ∑ i : Fin d, ∑ j : Fin d,
            sobolevSymmStrainL u i j x * sobolevSymmStrainL v i j x +
          scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL u x) * sobolevDivL v x) := by
  unfold nonlinearElasticPairing; rfl

/-- Weak variational solution predicate for the nonlinear density-dependent elasticity BVP
(Section 3.2, Eq. (17)): `u - u₀ ∈ H¹_{Γ_D}(Ω; ℝ^d)` and
`a(u; v) = ⟪f, v⟫_{L²} + G_N(v)` for every test displacement `v ∈ H¹_{Γ_D}(Ω; ℝ^d)`. -/
def IsWeakNonlinearElasticSolution (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (E₁ E₂ β : ℝ)
    (f : PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u₀ : SobolevH1Vec Ω) (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD))
    (u : SobolevH1Vec Ω) : Prop :=
  u - u₀ ∈ mixedDirichletSubmodule hd hΩ ΓD ∧
    ∀ v : MixedDirichletH1Vec hd hΩ ΓD,
      nonlinearElasticPairing E₁ E₂ β u (v : SobolevH1Vec Ω) =
        ⟪f, sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ + G_N v

theorem isWeakNonlinearElasticSolution_def (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (E₁ E₂ β : ℝ)
    (f : PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u₀ : SobolevH1Vec Ω) (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD))
    (u : SobolevH1Vec Ω) :
    IsWeakNonlinearElasticSolution hd hΩ ΓD E₁ E₂ β f u₀ G_N u =
      (u - u₀ ∈ mixedDirichletSubmodule hd hΩ ΓD ∧
        ∀ v : MixedDirichletH1Vec hd hΩ ΓD,
          nonlinearElasticPairing E₁ E₂ β u (v : SobolevH1Vec Ω) =
            ⟪f, sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ + G_N v) := by
  unfold IsWeakNonlinearElasticSolution; rfl

@[simp]
theorem isWeakNonlinearElasticSolution_iff (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (E₁ E₂ β : ℝ)
    (f : PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u₀ : SobolevH1Vec Ω) (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD))
    (u : SobolevH1Vec Ω) :
    IsWeakNonlinearElasticSolution hd hΩ ΓD E₁ E₂ β f u₀ G_N u ↔
      u - u₀ ∈ mixedDirichletSubmodule hd hΩ ΓD ∧
        ∀ v : MixedDirichletH1Vec hd hΩ ΓD,
          nonlinearElasticPairing E₁ E₂ β u (v : SobolevH1Vec Ω) =
            ⟪f, sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ + G_N v := by
  rw [isWeakNonlinearElasticSolution_def]

/-- **Assumption A2 (Pure-Neumann external force compatibility)**: when `Γ_D = ∅` on a bounded
Lipschitz domain `Ω`, any weak solution `u` to Eq. (17) forces the external body force `f` and
surface traction functional `G_N` to be equilibrated against every rigid translation
`c ∈ ℝ^d`: `∑ i, c_i ∫_Ω f_i dx + G_N(c) = 0`. -/
theorem pureNeumann_force_compatibility_of_weak_sol (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) {E₁ E₂ β : ℝ}
    {f : PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u₀ : SobolevH1Vec Ω} {G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ∅)}
    {u : SobolevH1Vec Ω}
    (hsol : IsWeakNonlinearElasticSolution hd hΩ ∅ E₁ E₂ β f u₀ G_N u)
    (c : EuclideanSpace ℝ (Fin d)) :
    let hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
      (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
    let vc : MixedDirichletH1Vec hd hΩ ∅ :=
      ⟨constW1pVec hfin c, by
        change constW1pVec hfin c ∈ mixedDirichletSubmodule hd hΩ ∅
        rw [mixedDirichletSubmodule_pureNeumann_eq_top hd hΩ]; trivial⟩
    ⟪f, sobolevH1VecValueL (constW1pVec hfin c)⟫_ℝ + G_N vc = 0 ∧
      (∑ i : Fin d, c i *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), f i x) + G_N vc = 0 := by
  intro hfin vc
  have hpair0 : nonlinearElasticPairing E₁ E₂ β u (constW1pVec hfin c) = 0 := by
    rw [nonlinearElasticPairing_def]
    have hae : (fun x ↦ (1 / E₁) * ∑ i : Fin d, ∑ j : Fin d,
          sobolevSymmStrainL u i j x * sobolevSymmStrainL (constW1pVec hfin c) i j x +
        scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL u x) *
          sobolevDivL (constW1pVec hfin c) x) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ (0 : ℝ) := by
      have hstr : ∀ i j : Fin d,
          sobolevSymmStrainL (constW1pVec hfin c) i j =ᵐ[
            volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ (0 : ℝ) := fun i j ↦ by
        rw [sobolevSymmStrainL_constW1pVec]; exact Lp.coeFn_zero ℝ 2 _
      have hdiv : sobolevDivL (constW1pVec hfin c) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ (0 : ℝ) := by
        rw [sobolevDivL_constW1pVec]; exact Lp.coeFn_zero ℝ 2 _
      filter_upwards [ae_all_iff.mpr fun i : Fin d ↦ ae_all_iff.mpr fun j : Fin d ↦ hstr i j,
        hdiv] with x h1 h2
      have hsum0 : ∑ i : Fin d, ∑ j : Fin d,
          sobolevSymmStrainL u i j x * sobolevSymmStrainL (constW1pVec hfin c) i j x = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
          have hij : sobolevSymmStrainL (constW1pVec hfin c) i j x = 0 := h1 i j
          rw [hij, mul_zero]
      have hdiv0 : sobolevDivL (constW1pVec hfin c) x = 0 := h2
      rw [hsum0, hdiv0, mul_zero, mul_zero, add_zero]
    rw [integral_congr_ae hae, integral_zero]
  have htest : ⟪f, sobolevH1VecValueL (constW1pVec hfin c)⟫_ℝ + G_N vc = 0 := by
    have h := ((isWeakNonlinearElasticSolution_iff ..).mp hsol).2 vc
    rw [← h]; exact hpair0
  refine ⟨htest, ?_⟩
  have hinner : ⟪f, sobolevH1VecValueL (constW1pVec hfin c)⟫_ℝ =
      ∑ i : Fin d, c i * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), f i x := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sobolevH1VecValueL_apply, constW1pVec_apply, L2.inner_def]
    have hae : (fun x ↦ ⟪f i x, W1p.value (constW1p hfin (c i)) x⟫_ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun x ↦ c i * f i x := by
      filter_upwards [value_constW1p_ae hfin (c i)] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [integral_congr_ae hae, integral_const_mul]
  rw [← hinner]; exact htest

private def ellipticAdmissibleSubspaceSet (W : Submodule ℝ (SobolevH1Vec Ω))
    (u₀ : SobolevH1Vec Ω) (ξMin ξMax : ℝ) : Set W :=
  {w : W | ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
    sobolevDivL (u₀ + (w : SobolevH1Vec Ω)) x ∈ Set.Icc ξMin ξMax}

private lemma isClosed_ellipticAdmissibleSubspaceSet (W : Submodule ℝ (SobolevH1Vec Ω))
    (u₀ : SobolevH1Vec Ω) (ξMin ξMax : ℝ) :
    IsClosed (ellipticAdmissibleSubspaceSet W u₀ ξMin ξMax) := by
  let S : Set (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
    {g | ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), g x ∈ Set.Icc ξMin ξMax}
  have hS : IsClosed S := by
    refine isSeqClosed_iff_isClosed.mp fun gSeq g hgSeq hgLim ↦ ?_
    obtain ⟨ns, _, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hgLim).exists_seq_tendsto_ae
    filter_upwards [hae, ae_all_iff.mpr fun i : ℕ ↦ hgSeq (ns i)] with x hx hmem
    exact isClosed_Icc.mem_of_tendsto hx (Filter.Eventually.of_forall hmem)
  let Φ : W → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    fun w ↦ sobolevDivL (u₀ + (w : SobolevH1Vec Ω))
  have hΦ : Continuous Φ :=
    sobolevDivL.continuous.comp (continuous_const.add W.subtypeL.continuous)
  exact hS.preimage hΦ

private lemma convex_ellipticAdmissibleSubspaceSet (W : Submodule ℝ (SobolevH1Vec Ω))
    (u₀ : SobolevH1Vec Ω) (ξMin ξMax : ℝ) :
    Convex ℝ (ellipticAdmissibleSubspaceSet W u₀ ξMin ξMax) := by
  let S : Set (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
    {g | ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), g x ∈ Set.Icc ξMin ξMax}
  have hS : Convex ℝ S := by
    intro g₁ hg₁ g₂ hg₂ a b ha hb hab
    filter_upwards [hg₁, hg₂, Lp.coeFn_add (a • g₁) (b • g₂),
      Lp.coeFn_smul a g₁, Lp.coeFn_smul b g₂] with x h1 h2 hadd hsmul1 hsmul2
    rw [hadd, Pi.add_apply, hsmul1, Pi.smul_apply, hsmul2, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact convex_Icc ξMin ξMax h1 h2 ha hb hab
  exact convex_preimage_affine_submodule sobolevDivL.toLinearMap W u₀ hS

/-- Admissible Sobolev elliptic regime `K_ell ⊆ H¹_{Γ_D}(Ω; ℝ^d)` of perturbations `w` for which
the volumetric strain `div(u₀ + w)` lies almost everywhere in `[ξMin, ξMax]`. -/
def ellipticAdmissibleSet (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (u₀ : SobolevH1Vec Ω)
    (ξMin ξMax : ℝ) : Set (MixedDirichletH1Vec hd hΩ ΓD) :=
  ellipticAdmissibleSubspaceSet (mixedDirichletSubmodule hd hΩ ΓD) u₀ ξMin ξMax

theorem ellipticAdmissibleSet_def (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (u₀ : SobolevH1Vec Ω) (ξMin ξMax : ℝ) :
    ellipticAdmissibleSet hd hΩ ΓD u₀ ξMin ξMax =
      {w : MixedDirichletH1Vec hd hΩ ΓD |
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          sobolevDivL (u₀ + (w : SobolevH1Vec Ω)) x ∈ Set.Icc ξMin ξMax} := by
  unfold ellipticAdmissibleSet ellipticAdmissibleSubspaceSet; rfl

@[simp]
theorem mem_ellipticAdmissibleSet_iff (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (u₀ : SobolevH1Vec Ω)
    (ξMin ξMax : ℝ) (w : MixedDirichletH1Vec hd hΩ ΓD) :
    w ∈ ellipticAdmissibleSet hd hΩ ΓD u₀ ξMin ξMax ↔
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        sobolevDivL (u₀ + (w : SobolevH1Vec Ω)) x ∈ Set.Icc ξMin ξMax := by
  rw [ellipticAdmissibleSet_def]; exact Iff.rfl

theorem zero_mem_ellipticAdmissibleSet (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (u₀ : SobolevH1Vec Ω) {ξMin ξMax : ℝ}
    (hu₀ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      sobolevDivL u₀ x ∈ Set.Icc ξMin ξMax) :
    (0 : MixedDirichletH1Vec hd hΩ ΓD) ∈ ellipticAdmissibleSet hd hΩ ΓD u₀ ξMin ξMax := by
  rw [mem_ellipticAdmissibleSet_iff]; simpa using hu₀

/-- The elliptic admissible set `ellipticAdmissibleSet` is norm-closed in
`MixedDirichletH1Vec hd hΩ ΓD`. -/
theorem isClosed_ellipticAdmissibleSet (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (u₀ : SobolevH1Vec Ω) (ξMin ξMax : ℝ) :
    IsClosed (ellipticAdmissibleSet hd hΩ ΓD u₀ ξMin ξMax) :=
  isClosed_ellipticAdmissibleSubspaceSet (mixedDirichletSubmodule hd hΩ ΓD) u₀ ξMin ξMax

/-- The elliptic admissible set `ellipticAdmissibleSet` is convex in
`MixedDirichletH1Vec hd hΩ ΓD`. -/
theorem convex_ellipticAdmissibleSet (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (u₀ : SobolevH1Vec Ω) (ξMin ξMax : ℝ) :
    Convex ℝ (ellipticAdmissibleSet hd hΩ ΓD u₀ ξMin ξMax) :=
  convex_ellipticAdmissibleSubspaceSet (mixedDirichletSubmodule hd hΩ ΓD) u₀ ξMin ξMax

/-- The elliptic admissible set `ellipticAdmissibleSet` is complete in the Hilbert space
`MixedDirichletH1Vec hd hΩ ΓD`. -/
theorem isComplete_ellipticAdmissibleSet (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (u₀ : SobolevH1Vec Ω) (ξMin ξMax : ℝ) :
    IsComplete (ellipticAdmissibleSet hd hΩ ΓD u₀ ξMin ξMax) :=
  (isClosed_ellipticAdmissibleSet hd hΩ ΓD u₀ ξMin ξMax).isComplete

private def epsMatrixAt (u : SobolevH1Vec Ω)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ sobolevSymmStrainL u i j x

private lemma epsMatrixAt_sub (u₁ u₂ : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      epsMatrixAt (u₁ - u₂) x = epsMatrixAt u₁ x - epsMatrixAt u₂ x := by
  have hij : ∀ i j : Fin d,
      sobolevSymmStrainL (u₁ - u₂) i j =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ sobolevSymmStrainL u₁ i j x - sobolevSymmStrainL u₂ i j x := fun i j ↦ by
    rw [map_sub, PiLp.sub_apply, PiLp.sub_apply]; exact Lp.coeFn_sub _ _
  filter_upwards [ae_all_iff.mpr fun i : Fin d ↦ ae_all_iff.mpr fun j : Fin d ↦ hij i j] with x hx
  ext i j; simp only [epsMatrixAt, Matrix.of_apply, Matrix.sub_apply, hx i j]

private lemma epsMatrixAt_add (u₁ u₂ : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      epsMatrixAt (u₁ + u₂) x = epsMatrixAt u₁ x + epsMatrixAt u₂ x := by
  have hij : ∀ i j : Fin d,
      sobolevSymmStrainL (u₁ + u₂) i j =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ sobolevSymmStrainL u₁ i j x + sobolevSymmStrainL u₂ i j x := fun i j ↦ by
    rw [map_add, PiLp.add_apply, PiLp.add_apply]; exact Lp.coeFn_add _ _
  filter_upwards [ae_all_iff.mpr fun i : Fin d ↦ ae_all_iff.mpr fun j : Fin d ↦ hij i j] with x hx
  ext i j; simp only [epsMatrixAt, Matrix.of_apply, Matrix.add_apply, hx i j]

private lemma epsMatrixAt_smul (c : ℝ) (u : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      epsMatrixAt (c • u) x = c • epsMatrixAt u x := by
  have hij : ∀ i j : Fin d,
      sobolevSymmStrainL (c • u) i j =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ c * sobolevSymmStrainL u i j x := fun i j ↦ by
    rw [map_smul, PiLp.smul_apply, PiLp.smul_apply]; exact Lp.coeFn_smul _ _
  filter_upwards [ae_all_iff.mpr fun i : Fin d ↦ ae_all_iff.mpr fun j : Fin d ↦ hij i j] with x hx
  ext i j; simp only [epsMatrixAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hx i j]

private lemma trace_epsMatrixAt_ae (u : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      Matrix.trace (epsMatrixAt u x) = sobolevDivL u x := by
  have hdiv : sobolevDivL u = ∑ i : Fin d, sobolevSymmStrainL u i i := by
    simp only [sobolevDivL_apply, sobolevSymmStrainL_diag]
  have hsum : (∑ i : Fin d, sobolevSymmStrainL u i i) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ∑ i : Fin d, sobolevSymmStrainL u i i x := by
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => exact Lp.coeFn_zero ℝ 2 _
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (sobolevSymmStrainL u a a) (∑ i ∈ s, sobolevSymmStrainL u i i),
        ih] with x hadd hih
      rw [hadd, Pi.add_apply, hih]
  filter_upwards [hsum] with x hx
  rw [hdiv, hx]; simp only [epsMatrixAt, Matrix.trace, Matrix.diag, Matrix.of_apply]

theorem integrable_symmStrain_prod (u v : SobolevH1Vec Ω) :
    Integrable (fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
        sobolevSymmStrainL u i j x * sobolevSymmStrainL v i j x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    (Lp.memLp (sobolevSymmStrainL u i j)).integrable_mul (Lp.memLp (sobolevSymmStrainL v i j))

private lemma integrable_symmStrain_sq (u : SobolevH1Vec Ω) (i j : Fin d) :
    Integrable (fun x ↦ (sobolevSymmStrainL u i j x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  simpa [sq_abs] using (Lp.memLp (sobolevSymmStrainL u i j)).norm.integrable_sq

private lemma frobeniusNormSq_epsMatrixAt_eq (u : SobolevH1Vec Ω) :
    (fun x ↦ frobeniusNormSq (epsMatrixAt u x)) =
      fun x ↦ ∑ i : Fin d, ∑ j : Fin d, (sobolevSymmStrainL u i j x) ^ 2 := by
  ext x; rw [frobeniusNormSq_def, frobeniusInner_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [epsMatrixAt, Matrix.of_apply, sq]

private lemma frobeniusNormSq_epsMatrixAt_integrable (u : SobolevH1Vec Ω) :
    Integrable (fun x ↦ frobeniusNormSq (epsMatrixAt u x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  rw [frobeniusNormSq_epsMatrixAt_eq]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ integrable_symmStrain_sq u i j

private lemma integral_frobeniusNormSq_epsMatrixAt_eq (u : SobolevH1Vec Ω) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), frobeniusNormSq (epsMatrixAt u x) =
      ‖sobolevSymmStrainL u‖ ^ 2 := by
  rw [frobeniusNormSq_epsMatrixAt_eq,
    integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      integrable_symmStrain_sq u i j,
    PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ integrable_symmStrain_sq u i j,
    PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [sq_abs])

theorem integral_symmStrain_prod_eq_inner (u v : SobolevH1Vec Ω) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∑ i : Fin d, ∑ j : Fin d, sobolevSymmStrainL u i j x * sobolevSymmStrainL v i j x =
    ⟪sobolevSymmStrainL u, sobolevSymmStrainL v⟫_ℝ := by
  have hint (i j : Fin d) : Integrable
      (fun x ↦ sobolevSymmStrainL u i j x * sobolevSymmStrainL v i j x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (Lp.memLp (sobolevSymmStrainL u i j)).integrable_mul (Lp.memLp (sobolevSymmStrainL v i j))
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint i j,
    PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint i j, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- Inner-product and divergence-integral decomposition of `nonlinearElasticPairing` whenever the
volumetric stress contribution is integrable. -/
theorem nonlinearElasticPairing_eq_inner_add_integral {E₁ E₂ β : ℝ}
    {u v : SobolevH1Vec Ω}
    (hint : Integrable (fun x ↦
      scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL u x) * sobolevDivL v x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    nonlinearElasticPairing E₁ E₂ β u v =
      (1 / E₁) * ⟪sobolevSymmStrainL u, sobolevSymmStrainL v⟫_ℝ +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL u x) * sobolevDivL v x := by
  rw [nonlinearElasticPairing_def,
    integral_add ((integrable_symmStrain_prod u v).const_mul (1 / E₁)) hint,
    integral_const_mul, integral_symmStrain_prod_eq_inner]

private lemma memLp_scalarVolumetricStress_div
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {E₁ E₂ β ξMin ξMax DMin : ℝ} (hDMin : 0 < DMin)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ (d : ℝ) β t)
    {u : SobolevH1Vec Ω}
    (hu : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      sobolevDivL u x ∈ Set.Icc ξMin ξMax) :
    MemLp (fun x ↦ scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL u x)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]; exact (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top⟩
  let C_h : ℝ := |E₂| * ((max |ξMin| |ξMax| + |β| * (max |ξMin| |ξMax|) ^ 2) / DMin)
  have hmeas_scal : Measurable (fun t : ℝ ↦ scalarVolumetricStress E₁ E₂ (d : ℝ) β t) := by
    have heq : (fun t : ℝ ↦ scalarVolumetricStress E₁ E₂ (d : ℝ) β t) =
        fun t ↦ -E₂ * ((t + β * t ^ 2) / (E₁ + (d : ℝ) * E₂ * (1 + β * t))) := by
      ext t; rw [scalarVolumetricStress_def, constitutiveDenom_def]
    rw [heq]
    exact ((measurable_id.add (measurable_const.mul (measurable_id.pow_const 2))).div
      (measurable_const.add (measurable_const.mul
        (measurable_const.add (measurable_const.mul measurable_id))))).const_mul (-E₂)
  refine MemLp.of_bound
    (hmeas_scal.comp_aemeasurable (Lp.aestronglyMeasurable _).aemeasurable).aestronglyMeasurable
    C_h ?_
  filter_upwards [hu] with x hx
  rw [Real.norm_eq_abs]; exact abs_scalarVolumetricStress_le hDMin hDen hx

private lemma frobeniusInner_constitutiveStress_eq (E₁ E₂ β : ℝ)
    (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner (constitutiveStress E₁ E₂ β A) B =
      (1 / E₁) * ∑ i : Fin d, ∑ j : Fin d, A i j * B i j +
        scalarVolumetricStress E₁ E₂ (d : ℝ) β (Matrix.trace A) * Matrix.trace B := by
  rw [constitutiveStress_eq_add_scalarVolumetricStress,
    frobeniusInner_add_left, frobeniusInner_smul_left, frobeniusInner_smul_left,
    frobeniusInner_one_left, frobeniusInner_eq_sum]

private lemma frobeniusInner_constitutiveStress_epsMatrixAt_ae
    (E₁ E₂ β : ℝ) (u v : SobolevH1Vec Ω) :
    (fun x ↦ frobeniusInner (constitutiveStress E₁ E₂ β (epsMatrixAt u x)) (epsMatrixAt v x)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ (1 / E₁) * ∑ i : Fin d, ∑ j : Fin d,
          sobolevSymmStrainL u i j x * sobolevSymmStrainL v i j x +
        scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL u x) * sobolevDivL v x := by
  filter_upwards [trace_epsMatrixAt_ae u, trace_epsMatrixAt_ae v] with x htu htv
  rw [frobeniusInner_constitutiveStress_eq, htu, htv]
  simp only [epsMatrixAt, Matrix.of_apply]

private lemma frobeniusInner_constitutiveStress_epsMatrixAt_integrable
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {E₁ E₂ β ξMin ξMax DMin : ℝ} (hDMin : 0 < DMin)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ (d : ℝ) β t)
    {u : SobolevH1Vec Ω}
    (hu : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      sobolevDivL u x ∈ Set.Icc ξMin ξMax)
    (v : SobolevH1Vec Ω) :
    Integrable (fun x ↦ frobeniusInner (constitutiveStress E₁ E₂ β (epsMatrixAt u x))
      (epsMatrixAt v x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hint_vol : Integrable (fun x ↦
      scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL u x) * sobolevDivL v x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (memLp_scalarVolumetricStress_div hΩ hDMin hDen hu).integrable_mul (Lp.memLp (sobolevDivL v))
  exact (((integrable_symmStrain_prod u v).const_mul (1 / E₁)).add hint_vol).congr
    (frobeniusInner_constitutiveStress_epsMatrixAt_ae E₁ E₂ β u v).symm

private lemma integral_frobeniusInner_constitutiveStress_eq
    (E₁ E₂ β : ℝ) (u v : SobolevH1Vec Ω) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      frobeniusInner (constitutiveStress E₁ E₂ β (epsMatrixAt u x)) (epsMatrixAt v x) =
    nonlinearElasticPairing E₁ E₂ β u v := by
  rw [nonlinearElasticPairing_def]
  exact integral_congr_ae (frobeniusInner_constitutiveStress_epsMatrixAt_ae E₁ E₂ β u v)

theorem norm_sobolevSymmStrainL_le_h1 (v : SobolevH1Vec Ω) :
    ‖sobolevSymmStrainL v‖ ≤ ‖v‖ := by
  calc ‖sobolevSymmStrainL v‖ ≤ ‖sobolevGradL v‖ := norm_sobolevSymmStrainL_le_norm_sobolevGradL v
    _ ≤ ‖v‖ := by
        have hsq := norm_sobolevH1Vec_sq_eq v
        set nv := ‖v‖
        set ng := ‖sobolevGradL v‖
        set nval := ‖sobolevH1VecValueL v‖
        have h1 : 0 ≤ nv := norm_nonneg v
        have h2 : 0 ≤ ng := norm_nonneg _
        nlinarith [sq_nonneg nval]

theorem norm_sobolevDivL_le_sqrt_dim_mul_h1 (v : SobolevH1Vec Ω) :
    ‖sobolevDivL v‖ ≤ Real.sqrt (d : ℝ) * ‖v‖ := by
  have h1 : ‖sobolevDivL v‖ ≤ Real.sqrt (d : ℝ) * ‖sobolevSymmStrainL v‖ :=
    le_of_sq_le_sq
      (by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
          exact norm_sobolevDivL_sq_le_dim_mul_norm_sobolevSymmStrainL_sq v)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  exact h1.trans (mul_le_mul_of_nonneg_left (norm_sobolevSymmStrainL_le_h1 v) (Real.sqrt_nonneg d))

private lemma integral_mul_le_of_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hg2 : Integrable (fun x ↦ g x ^ 2) μ) (hfg : Integrable (fun x ↦ f x * g x) μ) :
    ∫ x, f x * g x ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  set A : ℝ := ∫ x, f x ^ 2 ∂μ
  set B : ℝ := ∫ x, g x ^ 2 ∂μ
  set I : ℝ := ∫ x, f x * g x ∂μ
  have hA : 0 ≤ A := integral_nonneg fun x ↦ sq_nonneg (f x)
  have hB : 0 ≤ B := integral_nonneg fun x ↦ sq_nonneg (g x)
  set a : ℝ := Real.sqrt A
  set b : ℝ := Real.sqrt B
  have ha : 0 ≤ a := Real.sqrt_nonneg A
  have hb : 0 ≤ b := Real.sqrt_nonneg B
  have ha2 : a ^ 2 = A := Real.sq_sqrt hA
  have hb2 : b ^ 2 = B := Real.sq_sqrt hB
  rcases eq_or_lt_of_le ha with ha0 | ha_pos
  · have hA0 : A = 0 := by rw [← ha2, ← ha0, zero_pow two_ne_zero]
    have hae0 : (fun x ↦ f x ^ 2) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (f x)) hf2).mp hA0
    have hae_fg : (fun x ↦ f x * g x) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hae0] with x hx; rw [sq_eq_zero_iff.mp hx, zero_mul]
    change I ≤ a * b
    dsimp only [I]; rw [integral_congr_ae hae_fg, integral_zero, ← ha0, zero_mul]
  · rcases eq_or_lt_of_le hb with hb0 | hb_pos
    · have hB0 : B = 0 := by rw [← hb2, ← hb0, zero_pow two_ne_zero]
      have hae0 : (fun x ↦ g x ^ 2) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
        (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (g x)) hg2).mp hB0
      have hae_fg : (fun x ↦ f x * g x) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hae0] with x hx; rw [sq_eq_zero_iff.mp hx, mul_zero]
      change I ≤ a * b
      dsimp only [I]; rw [integral_congr_ae hae_fg, integral_zero, ← hb0, mul_zero]
    · have hquad : 0 ≤ ∫ x, (b * f x - a * g x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : ∀ x, (b * f x - a * g x) ^ 2 =
          (b ^ 2 * f x ^ 2 - 2 * a * b * (f x * g x)) + a ^ 2 * g x ^ 2 := fun _ ↦ by ring
      rw [integral_congr_ae (Filter.Eventually.of_forall hexp),
        integral_add (f := fun x ↦ b ^ 2 * f x ^ 2 - 2 * a * b * (f x * g x))
          (g := fun x ↦ a ^ 2 * g x ^ 2)
          ((hf2.const_mul (b ^ 2)).sub (hfg.const_mul (2 * a * b)))
          (hg2.const_mul (a ^ 2)),
        integral_sub (f := fun x ↦ b ^ 2 * f x ^ 2) (g := fun x ↦ 2 * a * b * (f x * g x))
          (hf2.const_mul (b ^ 2)) (hfg.const_mul (2 * a * b)),
        integral_const_mul, integral_const_mul, integral_const_mul] at hquad
      change 0 ≤ (b ^ 2 * A - 2 * a * b * I) + a ^ 2 * B at hquad
      rw [← ha2, ← hb2] at hquad
      have hfac : 0 ≤ 2 * a * b * (a * b - I) := by linarith
      have hdiff : 0 ≤ a * b - I := nonneg_of_mul_nonneg_right hfac (by positivity)
      linarith

theorem integral_abs_sobolevDivL_le
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (v : SobolevH1Vec Ω) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), |sobolevDivL v x| ≤
      Real.sqrt (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal * ‖sobolevDivL v‖ := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]; exact (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top⟩
  have hint_abs : Integrable (fun x ↦ |sobolevDivL v x|) μ :=
    ((Lp.memLp (sobolevDivL v)).integrable one_le_two).abs
  have hint_sq : Integrable (fun x ↦ |sobolevDivL v x| ^ 2) μ := by
    simpa [sq_abs] using (Lp.memLp (sobolevDivL v)).norm.integrable_sq
  have hcs := integral_mul_le_of_sq (integrable_const ((1 : ℝ) ^ 2)) hint_sq
    (by simpa using hint_abs)
  have h1_eq : ∫ _ : EuclideanSpace ℝ (Fin d), (1 : ℝ) ^ 2 ∂μ =
      (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal := by
    rw [one_pow, integral_const, smul_eq_mul, mul_one, Measure.real_def,
      Measure.restrict_apply_univ]
  have h2_eq : ∫ x, |sobolevDivL v x| ^ 2 ∂μ = ‖sobolevDivL v‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [sq_abs])
  simp only [one_mul] at hcs
  rw [h1_eq, h2_eq, Real.sqrt_sq (norm_nonneg _)] at hcs
  exact hcs

private lemma abs_integral_scalarVolumetricStress_mul_le
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {E₁ E₂ β ξMin ξMax DMin : ℝ} (hDMin : 0 < DMin)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ (d : ℝ) β t)
    {u : SobolevH1Vec Ω}
    (hu : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      sobolevDivL u x ∈ Set.Icc ξMin ξMax)
    (v : SobolevH1Vec Ω) :
    let C_h : ℝ := |E₂| * ((max |ξMin| |ξMax| + |β| * (max |ξMin| |ξMax|) ^ 2) / DMin)
    let volΩ : ℝ := (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal
    |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL u x) * sobolevDivL v x| ≤
    (C_h * Real.sqrt volΩ * Real.sqrt (d : ℝ)) * ‖v‖ := by
  intro C_h volΩ
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := ⟨by
    rw [Measure.restrict_apply_univ]; exact (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top⟩
  have hint_vol : Integrable (fun x ↦
      scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL u x) * sobolevDivL v x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (memLp_scalarVolumetricStress_div hΩ hDMin hDen hu).integrable_mul (Lp.memLp _)
  have hCh_nonneg : 0 ≤ C_h := by
    have hR : 0 ≤ max |ξMin| |ξMax| := le_trans (abs_nonneg ξMin) (le_max_left _ _)
    dsimp only [C_h]; positivity
  have h1 : |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL u x) * sobolevDivL v x| ≤
      C_h * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), |sobolevDivL v x| := by
    rw [← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono_ae hint_vol.abs
      (((Lp.memLp (sobolevDivL v)).integrable one_le_two).abs.const_mul C_h) ?_)
    filter_upwards [hu] with x hx
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_scalarVolumetricStress_le hDMin hDen hx) (abs_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left (integral_abs_sobolevDivL_le hΩ v) hCh_nonneg
  have h3 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (norm_sobolevDivL_le_sqrt_dim_mul_h1 v) (Real.sqrt_nonneg volΩ))
    hCh_nonneg
  have h4 : C_h * (Real.sqrt volΩ * (Real.sqrt (d : ℝ) * ‖v‖)) =
      (C_h * Real.sqrt volΩ * Real.sqrt (d : ℝ)) * ‖v‖ := by ring
  exact h1.trans (h2.trans (h3.trans_eq h4))

private lemma abs_mul_inner_le_of_norm_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (c : ℝ) (x y : H) {nv : ℝ} (hy : ‖y‖ ≤ nv) :
    |c * ⟪x, y⟫_ℝ| ≤ (|c| * ‖x‖) * nv := by
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((abs_real_inner_le_norm x y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg x)))
    (abs_nonneg c)

private lemma abs_add_le_add_mul {a b c₁ c₂ n : ℝ}
    (ha : |a| ≤ c₁ * n) (hb : |b| ≤ c₂ * n) :
    |a + b| ≤ (c₁ + c₂) * n := by
  linarith [abs_add_le a b]

private lemma nonlinearElasticPairing_bound
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {E₁ E₂ β ξMin ξMax DMin : ℝ} (hDMin : 0 < DMin)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ (d : ℝ) β t)
    {u : SobolevH1Vec Ω}
    (hu : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      sobolevDivL u x ∈ Set.Icc ξMin ξMax)
    (v : SobolevH1Vec Ω) :
    let C_h : ℝ := |E₂| * ((max |ξMin| |ξMax| + |β| * (max |ξMin| |ξMax|) ^ 2) / DMin)
    let volΩ : ℝ := (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal
    |nonlinearElasticPairing E₁ E₂ β u v| ≤
      (|1 / E₁| * ‖sobolevSymmStrainL u‖ + C_h * Real.sqrt volΩ * Real.sqrt (d : ℝ)) * ‖v‖ := by
  intro C_h volΩ
  have hint_vol : Integrable (fun x ↦
      scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL u x) * sobolevDivL v x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (memLp_scalarVolumetricStress_div hΩ hDMin hDen hu).integrable_mul (Lp.memLp _)
  rw [nonlinearElasticPairing_eq_inner_add_integral hint_vol]
  exact abs_add_le_add_mul
    (abs_mul_inner_le_of_norm_le (1 / E₁) (sobolevSymmStrainL u) (sobolevSymmStrainL v)
      (norm_sobolevSymmStrainL_le_h1 v))
    (abs_integral_scalarVolumetricStress_mul_le hΩ hDMin hDen hu v)

private lemma nonlinearElasticPairing_add_right
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {E₁ E₂ β ξMin ξMax DMin : ℝ} (hDMin : 0 < DMin)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ (d : ℝ) β t)
    {u : SobolevH1Vec Ω}
    (hu : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      sobolevDivL u x ∈ Set.Icc ξMin ξMax)
    (v₁ v₂ : SobolevH1Vec Ω) :
    nonlinearElasticPairing E₁ E₂ β u (v₁ + v₂) =
      nonlinearElasticPairing E₁ E₂ β u v₁ + nonlinearElasticPairing E₁ E₂ β u v₂ := by
  rw [← integral_frobeniusInner_constitutiveStress_eq,
    ← integral_frobeniusInner_constitutiveStress_eq,
    ← integral_frobeniusInner_constitutiveStress_eq,
    ← integral_add (frobeniusInner_constitutiveStress_epsMatrixAt_integrable hΩ hDMin hDen hu v₁)
      (frobeniusInner_constitutiveStress_epsMatrixAt_integrable hΩ hDMin hDen hu v₂)]
  refine integral_congr_ae ?_
  filter_upwards [epsMatrixAt_add v₁ v₂] with x hx
  rw [hx, frobeniusInner_add_right]

private lemma nonlinearElasticPairing_smul_right
    (E₁ E₂ β : ℝ) (u : SobolevH1Vec Ω) (c : ℝ) (v : SobolevH1Vec Ω) :
    nonlinearElasticPairing E₁ E₂ β u (c • v) = c * nonlinearElasticPairing E₁ E₂ β u v := by
  rw [← integral_frobeniusInner_constitutiveStress_eq,
    ← integral_frobeniusInner_constitutiveStress_eq, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [epsMatrixAt_smul c v] with x hx
  rw [hx, frobeniusInner_smul_right]

/-- Riesz-represented nonlinear weak operator `𝒜 : H¹_{Γ_D}(Ω; ℝ^d) → H¹_{Γ_D}(Ω; ℝ^d)`
corresponding to Eq. (17) (`⟨𝒜(w), v⟩ = a(u₀ + w; v) - ⟪f, v⟫_{L²} - G_N(v)` on the elliptic
admissible set). -/
def nonlinearElasticOp (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (E₁ E₂ β : ℝ) (u₀ : SobolevH1Vec Ω)
    (f : PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD))
    (ξMin ξMax DMin : ℝ) (hDMin : 0 < DMin)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ (d : ℝ) β t)
    (w : MixedDirichletH1Vec hd hΩ ΓD) : MixedDirichletH1Vec hd hΩ ΓD :=
  hilbertRieszSubspaceOp (mixedDirichletSubmodule hd hΩ ΓD) sobolevH1VecValueL
    norm_sobolevH1VecValueL_le (nonlinearElasticPairing E₁ E₂ β) u₀ f G_N
    (ellipticAdmissibleSet hd hΩ ΓD u₀ ξMin ξMax)
    (fun _ hw v₁ v₂ ↦ nonlinearElasticPairing_add_right hΩ hDMin hDen hw v₁ v₂)
    (fun _ _ c v ↦ nonlinearElasticPairing_smul_right E₁ E₂ β _ c v)
    (fun _ hw ↦ ⟨_, fun v ↦ nonlinearElasticPairing_bound hΩ hDMin hDen hw v⟩)
    w

/-- Riesz pairing evaluation of `nonlinearElasticOp` on `ellipticAdmissibleSet`. -/
theorem inner_nonlinearElasticOp_eq (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (E₁ E₂ β : ℝ) (u₀ : SobolevH1Vec Ω)
    (f : PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD))
    (ξMin ξMax DMin : ℝ) (hDMin : 0 < DMin)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ (d : ℝ) β t)
    {w : MixedDirichletH1Vec hd hΩ ΓD}
    (hw : w ∈ ellipticAdmissibleSet hd hΩ ΓD u₀ ξMin ξMax)
    (v : MixedDirichletH1Vec hd hΩ ΓD) :
    ⟪nonlinearElasticOp hd hΩ ΓD E₁ E₂ β u₀ f G_N ξMin ξMax DMin hDMin hDen w, v⟫_ℝ =
      nonlinearElasticPairing E₁ E₂ β (u₀ + (w : SobolevH1Vec Ω)) (v : SobolevH1Vec Ω) -
        ⟪f, sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ - G_N v :=
  inner_hilbertRieszSubspaceOp_eq (mixedDirichletSubmodule hd hΩ ΓD) sobolevH1VecValueL
    norm_sobolevH1VecValueL_le (nonlinearElasticPairing E₁ E₂ β) u₀ f G_N
    (ellipticAdmissibleSet hd hΩ ΓD u₀ ξMin ξMax)
    (fun _ hw' v₁ v₂ ↦ nonlinearElasticPairing_add_right hΩ hDMin hDen hw' v₁ v₂)
    (fun _ _ c v' ↦ nonlinearElasticPairing_smul_right E₁ E₂ β _ c v')
    (fun _ hw' ↦ ⟨_, fun v' ↦ nonlinearElasticPairing_bound hΩ hDMin hDen hw' v'⟩)
    hw v

theorem inner_nonlinearElasticOp_sub_eq (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (E₁ E₂ β : ℝ) (u₀ : SobolevH1Vec Ω)
    (f : PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD))
    (ξMin ξMax DMin : ℝ) (hDMin : 0 < DMin)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ (d : ℝ) β t)
    {w₁ w₂ : MixedDirichletH1Vec hd hΩ ΓD}
    (hw₁ : w₁ ∈ ellipticAdmissibleSet hd hΩ ΓD u₀ ξMin ξMax)
    (hw₂ : w₂ ∈ ellipticAdmissibleSet hd hΩ ΓD u₀ ξMin ξMax)
    (v : MixedDirichletH1Vec hd hΩ ΓD) :
    ⟪nonlinearElasticOp hd hΩ ΓD E₁ E₂ β u₀ f G_N ξMin ξMax DMin hDMin hDen w₁ -
        nonlinearElasticOp hd hΩ ΓD E₁ E₂ β u₀ f G_N ξMin ξMax DMin hDMin hDen w₂, v⟫_ℝ =
      nonlinearElasticPairing E₁ E₂ β (u₀ + (w₁ : SobolevH1Vec Ω)) (v : SobolevH1Vec Ω) -
        nonlinearElasticPairing E₁ E₂ β (u₀ + (w₂ : SobolevH1Vec Ω)) (v : SobolevH1Vec Ω) :=
  (inner_sub_left _ _ v).trans
    ((congrArg₂ Sub.sub
      (inner_nonlinearElasticOp_eq hd hΩ ΓD E₁ E₂ β u₀ f G_N ξMin ξMax DMin hDMin hDen hw₁ v)
      (inner_nonlinearElasticOp_eq hd hΩ ΓD E₁ E₂ β u₀ f G_N ξMin ξMax DMin hDMin hDen hw₂ v)).trans
      (riesz_diff_cancel _ _ _ _))

private lemma integral_frobeniusInner_constitutiveStress_sub_ge
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (hd : 0 < d) {E₁ E₂ β ξMin ξMax DMin cBulk : ℝ} (hDMin : 0 < DMin)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ (d : ℝ) β t)
    (hEll : ∀ t ∈ Set.Icc ξMin ξMax,
      cBulk ≤ 1 / E₁ + (d : ℝ) * scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β t)
    {eps₁ eps₂ deps : α → Matrix (Fin d) (Fin d) ℝ}
    (htr₁ : ∀ᵐ x ∂μ, Matrix.trace (eps₁ x) ∈ Set.Icc ξMin ξMax)
    (htr₂ : ∀ᵐ x ∂μ, Matrix.trace (eps₂ x) ∈ Set.Icc ξMin ξMax)
    (heps : ∀ᵐ x ∂μ, deps x = eps₁ x - eps₂ x)
    (hint_norm : Integrable (fun x ↦ frobeniusNormSq (deps x)) μ)
    (hint₁ : Integrable (fun x ↦ frobeniusInner (constitutiveStress E₁ E₂ β (eps₁ x)) (deps x)) μ)
    (hint₂ : Integrable (fun x ↦ frobeniusInner (constitutiveStress E₁ E₂ β (eps₂ x)) (deps x)) μ) :
    min (1 / E₁) cBulk * ∫ x, frobeniusNormSq (deps x) ∂μ ≤
      ∫ x, (frobeniusInner (constitutiveStress E₁ E₂ β (eps₁ x)) (deps x) -
        frobeniusInner (constitutiveStress E₁ E₂ β (eps₂ x)) (deps x)) ∂μ := by
  rw [← integral_const_mul]
  refine integral_mono_ae (hint_norm.const_mul _) (hint₁.sub hint₂) ?_
  filter_upwards [htr₁, htr₂, heps] with x h1 h2 hsub
  rw [← frobeniusInner_sub_left, hsub]
  exact constitutiveStress_strongMono_pointwise hd hDMin hDen hEll h1 h2

private lemma integral_constitutiveStress_sub_ge_of_strongMono
    (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {E₁ E₂ β ξMin ξMax DMin cBulk : ℝ} (hDMin : 0 < DMin)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ (d : ℝ) β t)
    (hEll : ∀ t ∈ Set.Icc ξMin ξMax,
      cBulk ≤ 1 / E₁ + (d : ℝ) * scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β t)
    {u₁ u₂ dw : SobolevH1Vec Ω}
    (hu₁ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      sobolevDivL u₁ x ∈ Set.Icc ξMin ξMax)
    (hu₂ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      sobolevDivL u₂ x ∈ Set.Icc ξMin ξMax)
    (hdiff : u₁ - u₂ = dw) :
    min (1 / E₁) cBulk * ‖sobolevSymmStrainL dw‖ ^ 2 ≤
      nonlinearElasticPairing E₁ E₂ β u₁ dw - nonlinearElasticPairing E₁ E₂ β u₂ dw := by
  have hi₁ := frobeniusInner_constitutiveStress_epsMatrixAt_integrable hΩ hDMin hDen hu₁ dw
  have hi₂ := frobeniusInner_constitutiveStress_epsMatrixAt_integrable hΩ hDMin hDen hu₂ dw
  have htr₁ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      Matrix.trace (epsMatrixAt u₁ x) ∈ Set.Icc ξMin ξMax := by
    filter_upwards [hu₁, trace_epsMatrixAt_ae u₁] with x h1 htr; rwa [htr]
  have htr₂ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      Matrix.trace (epsMatrixAt u₂ x) ∈ Set.Icc ξMin ξMax := by
    filter_upwards [hu₂, trace_epsMatrixAt_ae u₂] with x h2 htr; rwa [htr]
  have heps : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      epsMatrixAt dw x = epsMatrixAt u₁ x - epsMatrixAt u₂ x := by
    rw [← hdiff]; exact epsMatrixAt_sub u₁ u₂
  rw [← integral_frobeniusInner_constitutiveStress_eq,
    ← integral_frobeniusInner_constitutiveStress_eq, ← integral_sub hi₁ hi₂,
    ← integral_frobeniusNormSq_epsMatrixAt_eq]
  exact integral_frobeniusInner_constitutiveStress_sub_ge hd hDMin hDen hEll htr₁ htr₂ heps
    (frobeniusNormSq_epsMatrixAt_integrable dw) hi₁ hi₂

private lemma mul_mul_sq_le {a c x y : ℝ} (ha : 0 ≤ a) (hk : c * x ≤ y) :
    (a * c) * x ≤ a * y := by
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hk ha

/-- **Proposition 1 (`prop:monotonicity`, strong monotonicity)**: on a connected bounded Lipschitz
domain `Ω ⊆ ℝ^d` with positive Dirichlet clamping `σ_∂(Γ_D) > 0`, whenever `0 < E₁` and the
effective volumetric tangent modulus satisfies `0 < cBulk ≤ 1 / E₁ + d * h'(t)` on `[ξMin, ξMax]`,
`nonlinearElasticOp` is `α`-strongly monotone on `ellipticAdmissibleSet` with
`α = min (1 / E₁) cBulk * C_K > 0`. -/
theorem nonlinearElasticOp_stronglyMonotoneOn (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓD_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD)
    {E₁ E₂ β ξMin ξMax DMin cBulk : ℝ}
    (hE₁ : 0 < E₁) (hDMin : 0 < DMin) (hcBulk : 0 < cBulk)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ (d : ℝ) β t)
    (hEll : ∀ t ∈ Set.Icc ξMin ξMax,
      cBulk ≤ 1 / E₁ + (d : ℝ) * scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β t)
    (u₀ : SobolevH1Vec Ω)
    (f : PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD)) :
    ∃ α : ℝ, 0 < α ∧
      GameTheory.IsStronglyMonotoneOperatorOn
        (ellipticAdmissibleSet hd hΩ ΓD u₀ ξMin ξMax) α
        (nonlinearElasticOp hd hΩ ΓD E₁ E₂ β u₀ f G_N ξMin ξMax DMin hDMin hDen) := by
  obtain ⟨C_K, hCK, hKorn⟩ :=
    korn_first_clamped_inequality hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos
  let α_pt : ℝ := min (1 / E₁) cBulk
  have hα_pt : 0 < α_pt := lt_min (one_div_pos.mpr hE₁) hcBulk
  refine ⟨α_pt * C_K, mul_pos hα_pt hCK, fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  have hdiff_u : (u₀ + (w₁ : SobolevH1Vec Ω)) - (u₀ + (w₂ : SobolevH1Vec Ω)) =
      ((w₁ - w₂ : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω) :=
    add_sub_add_left_eq_sub (w₁ : SobolevH1Vec Ω) (w₂ : SobolevH1Vec Ω) u₀
  exact ((mul_mul_sq_le hα_pt.le (hKorn (w₁ - w₂))).trans
    (integral_constitutiveStress_sub_ge_of_strongMono hd hΩ hDMin hDen hEll hw₁ hw₂
      hdiff_u)).trans_eq
    (inner_nonlinearElasticOp_sub_eq hd hΩ ΓD E₁ E₂ β u₀ f G_N ξMin ξMax DMin hDMin hDen
      hw₁ hw₂ (w₁ - w₂)).symm

/-- **Proposition 1 (`prop:monotonicity`, strict monotonicity)**: under the clamped elliptic
hypotheses of Proposition 1, `nonlinearElasticOp` is strictly monotone on
`ellipticAdmissibleSet`. -/
theorem nonlinearElasticOp_strictlyMonotoneOn (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓD_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD)
    {E₁ E₂ β ξMin ξMax DMin cBulk : ℝ}
    (hE₁ : 0 < E₁) (hDMin : 0 < DMin) (hcBulk : 0 < cBulk)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ (d : ℝ) β t)
    (hEll : ∀ t ∈ Set.Icc ξMin ξMax,
      cBulk ≤ 1 / E₁ + (d : ℝ) * scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β t)
    (u₀ : SobolevH1Vec Ω)
    (f : PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD)) :
    GameTheory.IsStrictlyMonotoneOperatorOn
      (ellipticAdmissibleSet hd hΩ ΓD u₀ ξMin ξMax)
      (nonlinearElasticOp hd hΩ ΓD E₁ E₂ β u₀ f G_N ξMin ξMax DMin hDMin hDen) := by
  obtain ⟨α, hα, hstrong⟩ := nonlinearElasticOp_stronglyMonotoneOn hd hΩ hconn hΓD_meas hΓD_sub
    hΓD_pos hE₁ hDMin hcBulk hDen hEll u₀ f G_N
  exact hstrong.isStrictlyMonotoneOperatorOn hα

private lemma integrable_frobeniusNorm_mul (u v : SobolevH1Vec Ω) :
    Integrable (fun x ↦ frobeniusNorm (epsMatrixAt u x) * frobeniusNorm (epsMatrixAt v x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have h1 : Integrable (fun x ↦ (frobeniusNorm (epsMatrixAt u x)) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    simpa [frobeniusNorm_sq] using frobeniusNormSq_epsMatrixAt_integrable u
  have h2 : Integrable (fun x ↦ (frobeniusNorm (epsMatrixAt v x)) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    simpa [frobeniusNorm_sq] using frobeniusNormSq_epsMatrixAt_integrable v
  have hmeas (z : SobolevH1Vec Ω) :
      AEStronglyMeasurable (fun x ↦ frobeniusNorm (epsMatrixAt z x))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    have heq : (fun x ↦ frobeniusNorm (epsMatrixAt z x)) =
        fun x ↦ Real.sqrt (frobeniusNormSq (epsMatrixAt z x)) :=
      funext fun x ↦ frobeniusNorm_def _
    rw [heq]
    exact Real.continuous_sqrt.comp_aestronglyMeasurable
      (frobeniusNormSq_epsMatrixAt_integrable z).aestronglyMeasurable
  refine (h1.add h2).mono' ((hmeas u).mul (hmeas v)) (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _))]
  nlinarith [sq_nonneg (frobeniusNorm (epsMatrixAt u x) - frobeniusNorm (epsMatrixAt v x))]

private lemma integral_frobeniusNorm_mul_le (u v : SobolevH1Vec Ω) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      frobeniusNorm (epsMatrixAt u x) * frobeniusNorm (epsMatrixAt v x) ≤
    ‖sobolevSymmStrainL u‖ * ‖sobolevSymmStrainL v‖ := by
  have hcs := integral_mul_le_of_sq
    (by simpa [frobeniusNorm_sq] using frobeniusNormSq_epsMatrixAt_integrable u)
    (by simpa [frobeniusNorm_sq] using frobeniusNormSq_epsMatrixAt_integrable v)
    (integrable_frobeniusNorm_mul u v)
  have hu_eq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (frobeniusNorm (epsMatrixAt u x)) ^ 2 = ‖sobolevSymmStrainL u‖ ^ 2 := by
    simpa [frobeniusNorm_sq] using integral_frobeniusNormSq_epsMatrixAt_eq u
  have hv_eq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (frobeniusNorm (epsMatrixAt v x)) ^ 2 = ‖sobolevSymmStrainL v‖ ^ 2 := by
    simpa [frobeniusNorm_sq] using integral_frobeniusNormSq_epsMatrixAt_eq v
  rw [hu_eq, hv_eq, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hcs
  exact hcs

private lemma integral_frobeniusInner_constitutiveStress_sub_le
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E₁ E₂ β ξMin ξMax DMin Mh : ℝ} (hDMin : 0 < DMin) (hMh : 0 ≤ Mh)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ (d : ℝ) β t)
    (hDeriv : ∀ t ∈ Set.Icc ξMin ξMax,
      |scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β t| ≤ Mh)
    {eps₁ eps₂ deps bmat : α → Matrix (Fin d) (Fin d) ℝ}
    (htr₁ : ∀ᵐ x ∂μ, Matrix.trace (eps₁ x) ∈ Set.Icc ξMin ξMax)
    (htr₂ : ∀ᵐ x ∂μ, Matrix.trace (eps₂ x) ∈ Set.Icc ξMin ξMax)
    (heps : ∀ᵐ x ∂μ, deps x = eps₁ x - eps₂ x)
    (hint_prod : Integrable (fun x ↦ frobeniusNorm (deps x) * frobeniusNorm (bmat x)) μ)
    (hint₁ : Integrable (fun x ↦ frobeniusInner (constitutiveStress E₁ E₂ β (eps₁ x)) (bmat x)) μ)
    (hint₂ : Integrable (fun x ↦ frobeniusInner (constitutiveStress E₁ E₂ β (eps₂ x)) (bmat x)) μ) :
    ∫ x, (frobeniusInner (constitutiveStress E₁ E₂ β (eps₁ x)) (bmat x) -
        frobeniusInner (constitutiveStress E₁ E₂ β (eps₂ x)) (bmat x)) ∂μ ≤
      (|1 / E₁| + (d : ℝ) * Mh) * ∫ x, frobeniusNorm (deps x) * frobeniusNorm (bmat x) ∂μ := by
  let L_pt : ℝ := |1 / E₁| + (d : ℝ) * Mh
  rw [← integral_const_mul]
  refine integral_mono_ae (hint₁.sub hint₂) (hint_prod.const_mul L_pt) ?_
  filter_upwards [htr₁, htr₂, heps] with x h1 h2 hsub
  rw [← frobeniusInner_sub_left]
  have hcs : frobeniusInner
      (constitutiveStress E₁ E₂ β (eps₁ x) - constitutiveStress E₁ E₂ β (eps₂ x)) (bmat x) ≤
      frobeniusNorm (constitutiveStress E₁ E₂ β (eps₁ x) - constitutiveStress E₁ E₂ β (eps₂ x)) *
        frobeniusNorm (bmat x) := by
    have hsq := frobeniusInner_sq_le
      (constitutiveStress E₁ E₂ β (eps₁ x) - constitutiveStress E₁ E₂ β (eps₂ x)) (bmat x)
    rw [← frobeniusNormSq_def, ← frobeniusNormSq_def, ← frobeniusNorm_sq, ← frobeniusNorm_sq,
      ← mul_pow] at hsq
    exact le_of_sq_le_sq hsq (mul_nonneg (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _))
  have hlip_pt := constitutiveStress_lipschitz_pointwise hDMin hMh hDen hDeriv h1 h2
  rw [← hsub] at hlip_pt
  calc frobeniusInner
        (constitutiveStress E₁ E₂ β (eps₁ x) - constitutiveStress E₁ E₂ β (eps₂ x)) (bmat x)
      ≤ frobeniusNorm
          (constitutiveStress E₁ E₂ β (eps₁ x) - constitutiveStress E₁ E₂ β (eps₂ x)) *
          frobeniusNorm (bmat x) := hcs
    _ ≤ (L_pt * frobeniusNorm (deps x)) * frobeniusNorm (bmat x) :=
        mul_le_mul_of_nonneg_right hlip_pt (frobeniusNorm_nonneg _)
    _ = L_pt * (frobeniusNorm (deps x) * frobeniusNorm (bmat x)) := by ring

private lemma pairing_sub_le_of_lipschitz
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {E₁ E₂ β ξMin ξMax DMin Mh : ℝ} (hDMin : 0 < DMin) (hMh : 0 ≤ Mh)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ (d : ℝ) β t)
    (hDeriv : ∀ t ∈ Set.Icc ξMin ξMax,
      |scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β t| ≤ Mh)
    {u₁ u₂ dw dv : SobolevH1Vec Ω}
    (hu₁ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      sobolevDivL u₁ x ∈ Set.Icc ξMin ξMax)
    (hu₂ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      sobolevDivL u₂ x ∈ Set.Icc ξMin ξMax)
    (hdiff : u₁ - u₂ = dw) :
    nonlinearElasticPairing E₁ E₂ β u₁ dv - nonlinearElasticPairing E₁ E₂ β u₂ dv ≤
      (|1 / E₁| + (d : ℝ) * Mh) * (‖sobolevSymmStrainL dw‖ * ‖sobolevSymmStrainL dv‖) := by
  have hi₁ := frobeniusInner_constitutiveStress_epsMatrixAt_integrable hΩ hDMin hDen hu₁ dv
  have hi₂ := frobeniusInner_constitutiveStress_epsMatrixAt_integrable hΩ hDMin hDen hu₂ dv
  have htr₁ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      Matrix.trace (epsMatrixAt u₁ x) ∈ Set.Icc ξMin ξMax := by
    filter_upwards [hu₁, trace_epsMatrixAt_ae u₁] with x h1 htr; rwa [htr]
  have htr₂ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      Matrix.trace (epsMatrixAt u₂ x) ∈ Set.Icc ξMin ξMax := by
    filter_upwards [hu₂, trace_epsMatrixAt_ae u₂] with x h2 htr; rwa [htr]
  have heps : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      epsMatrixAt dw x = epsMatrixAt u₁ x - epsMatrixAt u₂ x := by
    rw [← hdiff]; exact epsMatrixAt_sub u₁ u₂
  rw [← integral_frobeniusInner_constitutiveStress_eq,
    ← integral_frobeniusInner_constitutiveStress_eq, ← integral_sub hi₁ hi₂]
  exact (integral_frobeniusInner_constitutiveStress_sub_le hDMin hMh hDen hDeriv htr₁ htr₂ heps
    (integrable_frobeniusNorm_mul dw dv) hi₁ hi₂).trans
    (mul_le_mul_of_nonneg_left (integral_frobeniusNorm_mul_le dw dv) (by positivity))

private lemma mul_mul_le_of_le {L a₁ a₂ b₁ b₂ : ℝ} (hL : 0 ≤ L) (ha0 : 0 ≤ a₁) (hb0 : 0 ≤ b₁)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    L * (a₁ * b₁) ≤ L * a₂ * b₂ := by
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul ha hb hb0 (ha0.trans ha)) hL

/-- **Lipschitz continuity of `nonlinearElasticOp`** on `ellipticAdmissibleSet`. -/
theorem nonlinearElasticOp_lipschitzOn (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d)))
    {E₁ E₂ β ξMin ξMax DMin : ℝ} (hDMin : 0 < DMin)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ (d : ℝ) β t)
    (u₀ : SobolevH1Vec Ω)
    (f : PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD)) :
    ∃ L : ℝ, 0 < L ∧
      ∀ w₁ ∈ ellipticAdmissibleSet hd hΩ ΓD u₀ ξMin ξMax,
        ∀ w₂ ∈ ellipticAdmissibleSet hd hΩ ΓD u₀ ξMin ξMax,
          ‖nonlinearElasticOp hd hΩ ΓD E₁ E₂ β u₀ f G_N ξMin ξMax DMin hDMin hDen w₁ -
            nonlinearElasticOp hd hΩ ΓD E₁ E₂ β u₀ f G_N ξMin ξMax DMin hDMin hDen w₂‖ ≤
            L * ‖w₁ - w₂‖ := by
  let R : ℝ := max |ξMin| |ξMax|
  let Mh : ℝ := |E₂| * ((|E₁| * (1 + 2 * |β| * R) +
    |(d : ℝ)| * |E₂| * (1 + |β| * R) ^ 2) / DMin ^ 2)
  have hR_nonneg : 0 ≤ R := le_trans (abs_nonneg ξMin) (le_max_left _ _)
  have hMh_nonneg : 0 ≤ Mh := by dsimp only [Mh]; positivity
  let L_pt : ℝ := |1 / E₁| + (d : ℝ) * Mh
  have hL_pt : 0 ≤ L_pt := by dsimp only [L_pt]; positivity
  refine op_lipschitzOn_of_inner_sub_le
    (K₀ := ellipticAdmissibleSet hd hΩ ΓD u₀ ξMin ξMax)
    (A := nonlinearElasticOp hd hΩ ΓD E₁ E₂ β u₀ f G_N ξMin ξMax DMin hDMin hDen)
    hL_pt fun w₁ hw₁ w₂ hw₂ v ↦ ?_
  have hdiff_u : (u₀ + (w₁ : SobolevH1Vec Ω)) - (u₀ + (w₂ : SobolevH1Vec Ω)) =
      ((w₁ - w₂ : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω) :=
    add_sub_add_left_eq_sub (w₁ : SobolevH1Vec Ω) (w₂ : SobolevH1Vec Ω) u₀
  have hdw_le : ‖sobolevSymmStrainL ((w₁ - w₂ : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω)‖ ≤
      ‖w₁ - w₂‖ :=
    (norm_sobolevSymmStrainL_le_h1 _).trans_eq (Submodule.norm_coe _)
  have hdv_le : ‖sobolevSymmStrainL (v : SobolevH1Vec Ω)‖ ≤ ‖v‖ :=
    (norm_sobolevSymmStrainL_le_h1 _).trans_eq (Submodule.norm_coe _)
  exact (inner_nonlinearElasticOp_sub_eq hd hΩ ΓD E₁ E₂ β u₀ f G_N ξMin ξMax DMin hDMin hDen
      hw₁ hw₂ v).trans_le
    ((pairing_sub_le_of_lipschitz hΩ hDMin hMh_nonneg hDen
      (fun t ht ↦ abs_scalarVolumetricStressDeriv_le hDMin hDen ht) hw₁ hw₂ hdiff_u).trans
      (mul_mul_le_of_le hL_pt (norm_nonneg _) (norm_nonneg _) hdw_le hdv_le))

end WeakFormAndMonotonicity

end Papers.arxiv_2512_21443
