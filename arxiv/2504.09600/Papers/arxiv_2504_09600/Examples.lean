module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Phoebus Rosakis,
"Uniqueness for Some Mixed Problems of Nonlinear Elastostatics", arXiv:2504.09600 (v1),
https://arxiv.org/abs/2504.09600. Original paper copyright (c) 2025 Phoebus Rosakis,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See Papers/arxiv-2504.09600/README.md.
-/

public import Papers.arxiv_2504_09600.CauchyPressure
public import Papers.arxiv_2504_09600.Domains

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2504_09600.ConformalRigidity
import Papers.arxiv_2504_09600.DeadLoadUniqueness
import Papers.arxiv_2504_09600.DilatationMinimization
import Papers.arxiv_2504_09600.NeoHookeanExample

/-!
# Partition Condition Omission and Nonuniqueness Counterexample

This module formalizes Section 6.4 (`\label{63}`, `\eqref{wsp}`–`\eqref{root}`) of Rosakis,
*Uniqueness for Some Mixed Problems of Nonlinear Elastostatics*:

On the 2D annulus $\Omega = \{x \in \mathbb{R}^2 : 1 \le |x| \le 5\}$ with inner Dirichlet boundary
$\mathcal{D} = \{|x| = 1\}$ and outer traction boundary $\mathcal{L} = \{|x| = 5\}$ (so the
Partition Condition is violated on both boundary components), the Varga-type isotropic stored
energy
$$W_k(F) = \sqrt{|F|^2 + 2\det F} + \frac{k}{2}\left(\det F - \frac{1 + k}{k}\right)^2$$
satisfies all constitutive hypotheses at $F_0 = I$ ($J_0 = 1$) for every $k \ge 2$. Choosing
$J_* = 1/20$ and $k_* = \frac{20}{19}(5\sqrt{5/11} - 1) > 2$, both the identity map $y_0(x) = x$
and the inhomogeneous radial deformation
$$y_*(x) = \sqrt{\frac{1}{20}|x|^2 + \frac{19}{20}}\,\frac{x}{|x|}$$
are classical equilibrium solutions of both Problem A ($F_0 = I$) and Problem B ($J_0 = 1$).
Conversely, interchanging $\mathcal{D}$ and $\mathcal{L}$ restores the Partition Condition and
forces uniqueness.

## Main declarations

- `Papers.«arxiv-2504.09600».vargaCounterexampleEnergy`,
  `Papers.«arxiv-2504.09600».vargaRadialDeformation`,
  `Papers.«arxiv-2504.09600».vargaCounterexampleParam`: the Varga-type stored-energy function
  $W_k$, the inhomogeneous radial deformation $y_*$, and the parameter $k_* > 2$.
- `Papers.«arxiv-2504.09600».isStoredEnergy_vargaCounterexampleEnergy`,
  `Papers.«arxiv-2504.09600».isIsotropicEnergy_vargaCounterexampleEnergy`,
  `Papers.«arxiv-2504.09600».isStrictRankOneConvexEnergy_vargaCounterexampleEnergy`,
  `Papers.«arxiv-2504.09600».vargaCounterexampleEnergy_strict_min_on_orthPos`,
  `Papers.«arxiv-2504.09600».isIsolatedConvexAt_stretchRep_vargaCounterexampleEnergy_one`,
  `Papers.«arxiv-2504.09600».isConvexAt_dilatationEnergy_vargaCounterexampleEnergy_one`:
  verification of all constitutive hypotheses at $F_0 = I$ ($J_0 = 1$) for $k \ge 2$.
- `Papers.«arxiv-2504.09600».vargaCounterexample_outward_uniqueness`,
  `Papers.«arxiv-2504.09600».vargaCounterexample_inward_nonuniqueness`: uniqueness on the outward
  annulus `shellOutwardRegion 0 1 5` and explicit nonuniqueness on the inward annulus
  `shellInwardRegion 0 1 5`.

## Source correspondence

Corresponds to `UniquenessMixed.tex`:
- Section 6.4 (`\label{63}`), `\eqref{wsp}`–`\eqref{root}`:
  `Papers.«arxiv-2504.09600».vargaCounterexampleEnergy`,
  `Papers.«arxiv-2504.09600».vargaRadialDeformation`,
  `Papers.«arxiv-2504.09600».vargaCounterexample_outward_uniqueness`,
  `Papers.«arxiv-2504.09600».vargaCounterexample_inward_nonuniqueness`.
-/

public section

namespace Papers.arxiv_2504_09600

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped Matrix Matrix.Norms.Frobenius ContDiff RealInnerProductSpace Topology

/-! ### Varga-Type Counterexample Energy and Constitutive Properties -/

/-- The Varga-type isotropic stored-energy function (`\eqref{wsp}`):
$W_k(F) = \sqrt{|F|^2 + 2\det F} + \frac{k}{2}(\det F - \frac{1 + k}{k})^2$. -/
noncomputable def vargaCounterexampleEnergy (k : ℝ) (F : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  Real.sqrt (‖F‖ ^ 2 + 2 * F.det) + (k / 2) * (F.det - (1 + k) / k) ^ 2

theorem vargaCounterexampleEnergy_def (k : ℝ) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    vargaCounterexampleEnergy k F =
      Real.sqrt (‖F‖ ^ 2 + 2 * F.det) + (k / 2) * (F.det - (1 + k) / k) ^ 2 := by rfl

/-- The explicit inhomogeneous radial deformation (`\eqref{solr}`)
$y_*(x) = \sqrt{J |x|^2 + (1 - J)}\,\frac{x}{|x|}$ on $\mathbb{R}^2 \setminus \{0\}$. -/
noncomputable def vargaRadialDeformation (J : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  Real.sqrt (J * ‖x‖ ^ 2 + (1 - J)) • (‖x‖⁻¹ • x)

theorem vargaRadialDeformation_def (J : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    vargaRadialDeformation J x = Real.sqrt (J * ‖x‖ ^ 2 + (1 - J)) • (‖x‖⁻¹ • x) := by rfl

private def vargaLinVec (F : Matrix (Fin 2) (Fin 2) ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ if i = 0 then F 0 0 + F 1 1 else F 0 1 - F 1 0

private noncomputable def vargaLinCLM :
    Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := vargaLinVec
      map_add' := fun M₁ M₂ ↦ by ext i; fin_cases i <;> simp [vargaLinVec] <;> ring
      map_smul' := fun c M ↦ by ext i; fin_cases i <;> simp [vargaLinVec] <;> ring }

private lemma vargaLinCLM_apply (M : Matrix (Fin 2) (Fin 2) ℝ) :
    vargaLinCLM M = vargaLinVec M := rfl

private lemma norm_sq_vargaLinVec (F : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖vargaLinVec F‖ ^ 2 = ‖F‖ ^ 2 + 2 * F.det := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, norm_sq_finTwo, Matrix.det_fin_two]
  simp [vargaLinVec, Real.norm_eq_abs, sq_abs]
  ring

private lemma vargaLinVec_ne_zero_of_mem_linPos {F : Matrix (Fin 2) (Fin 2) ℝ} (hF : F ∈ linPos 2) :
    vargaLinVec F ≠ 0 := by
  intro h0
  have c0 : F 0 0 + F 1 1 = 0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h0
  have c1 : F 0 1 - F 1 0 = 0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) h0
  have h11 : F 1 1 = -F 0 0 := by linarith
  have h10 : F 1 0 = F 0 1 := by linarith
  have hdet : F.det ≤ 0 := by
    rw [Matrix.det_fin_two, h11, h10]
    nlinarith [sq_nonneg (F 0 0), sq_nonneg (F 0 1)]
  linarith [mem_linPos_iff.mp hF]

/-- `vargaCounterexampleEnergy k` is a $C^2$ stored-energy function on $\mathrm{Lin}_2^+$. -/
theorem isStoredEnergy_vargaCounterexampleEnergy (k : ℝ) :
    IsStoredEnergy (vargaCounterexampleEnergy k) := by
  rw [isStoredEnergy_iff]
  have h1 : ContDiffOn ℝ 2 (fun F : Matrix (Fin 2) (Fin 2) ℝ ↦ ‖F‖ ^ 2 + 2 * F.det) (linPos 2) :=
    ((contDiff_norm_sq_matrix.add (contDiff_const.mul contDiff_det_finTwo)).of_le le_top).contDiffOn
  have hpos : ∀ F ∈ linPos 2, ‖F‖ ^ 2 + 2 * F.det ≠ 0 := fun F hF ↦ by
    rw [← norm_sq_vargaLinVec]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (vargaLinVec_ne_zero_of_mem_linPos hF))
  have hsqrt : ContDiffOn ℝ 2
      (fun F : Matrix (Fin 2) (Fin 2) ℝ ↦ Real.sqrt (‖F‖ ^ 2 + 2 * F.det)) (linPos 2) :=
    h1.sqrt hpos
  have hquad : ContDiffOn ℝ 2
      (fun F : Matrix (Fin 2) (Fin 2) ℝ ↦ (k / 2) * (F.det - (1 + k) / k) ^ 2) (linPos 2) :=
    ((contDiff_const.mul ((contDiff_det_finTwo.sub contDiff_const).pow 2)).of_le le_top).contDiffOn
  exact hsqrt.add hquad

/-- `vargaCounterexampleEnergy k` is isotropic on $\mathrm{Lin}_2^+$. -/
theorem isIsotropicEnergy_vargaCounterexampleEnergy (k : ℝ) :
    IsIsotropicEnergy (vargaCounterexampleEnergy k) := by
  rw [isIsotropicEnergy_iff]
  intro F _ Q hQ R hR
  simp only [vargaCounterexampleEnergy_def, norm_mul_orthPos hQ hR, Matrix.det_mul,
    (mem_orthPos_iff.mp hQ).2, (mem_orthPos_iff.mp hR).2, one_mul, mul_one]

/-- On $\mathbb{R}_+^2$, `stretchRep (vargaCounterexampleEnergy k)` equals
$\Phi_k(\mu_0, \mu_1) = \mu_0 + \mu_1 + \frac{k}{2}(\mu_0 \mu_1 - \frac{1+k}{k})^2$. -/
theorem stretchRep_vargaCounterexampleEnergy_eqOn (k : ℝ) :
    EqOn (stretchRep (vargaCounterexampleEnergy k))
      (fun μ ↦ μ 0 + μ 1 + (k / 2) * (μ 0 * μ 1 - (1 + k) / k) ^ 2) (posOrthant 2) := by
  intro μ hμ
  rw [stretchRep_apply, vargaCounterexampleEnergy_def, norm_sq_finTwo, Matrix.det_diagonal,
    Fin.prod_univ_two]
  have hsq : (Matrix.diagonal μ 0 0 ^ 2 + Matrix.diagonal μ 0 1 ^ 2 +
      Matrix.diagonal μ 1 0 ^ 2 + Matrix.diagonal μ 1 1 ^ 2) +
      2 * (μ 0 * μ 1) = (μ 0 + μ 1) ^ 2 := by
    simp; ring
  rw [hsq, Real.sqrt_sq (add_pos (mem_posOrthant_iff.mp hμ 0) (mem_posOrthant_iff.mp hμ 1)).le]

private lemma fderiv_det_finTwo (F H : Matrix (Fin 2) (Fin 2) ℝ) :
    fderiv ℝ Matrix.det F H = Matrix.frobInner (cofactorMatrix F) H := by
  have hd : HasFDerivAt (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M.det)
      (fderiv ℝ Matrix.det F) F :=
    (contDiff_det_finTwo.differentiable (by decide) F).hasFDerivAt
  have hline_fd : HasFDerivAt (fun t : ℝ ↦ F + t • H)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight H) 0 :=
    ((hasFDerivAt_id (0 : ℝ)).smul_const H).const_add F
  have h0_eq : F + (0 : ℝ) • H = F := by simp
  have hcd0 : HasFDerivAt (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M.det)
      (fderiv ℝ Matrix.det F) (F + (0 : ℝ) • H) := by
    rw [h0_eq]; exact hd
  have hfc := (hcd0.comp (0 : ℝ) hline_fd).hasDerivAt
  have hline_eq : ((fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M.det) ∘ fun t : ℝ ↦ F + t • H) =
      fun t : ℝ ↦ F.det + t * Matrix.frobInner (cofactorMatrix F) H + t ^ 2 * H.det := by
    ext t
    simp only [Function.comp_apply, Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.frobInner_eq_sum, Fin.sum_univ_two, cofactorMatrix_apply,
      Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hd_line : HasDerivAt
      (fun t : ℝ ↦ F.det + t * Matrix.frobInner (cofactorMatrix F) H + t ^ 2 * H.det)
      (Matrix.frobInner (cofactorMatrix F) H) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).mul_const
      (Matrix.frobInner (cofactorMatrix F) H)).const_add F.det).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const H.det)
    refine h.congr_deriv ?_
    simp
  rw [hline_eq] at hfc
  have huniq := hfc.unique hd_line
  change fderiv ℝ Matrix.det F ((1 : ℝ) • H) = Matrix.frobInner (cofactorMatrix F) H at huniq
  rwa [one_smul] at huniq

private lemma hasFDerivAt_vargaCounterexampleEnergy {k : ℝ} {F : Matrix (Fin 2) (Fin 2) ℝ}
    (hF : F ∈ linPos 2) :
    HasFDerivAt (vargaCounterexampleEnergy k)
      ((‖vargaLinVec F‖⁻¹) •
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (vargaLinVec F)).comp
            vargaLinCLM) +
        (k * (F.det - (1 + k) / k)) • fderiv ℝ Matrix.det F) F := by
  have hLF_ne : vargaLinVec F ≠ 0 := vargaLinVec_ne_zero_of_mem_linPos hF
  have hLF_pos : 0 < ‖vargaLinVec F‖ := norm_pos_iff.mpr hLF_ne
  have hfd_sqrt : HasFDerivAt
      (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ Real.sqrt (‖M‖ ^ 2 + 2 * M.det))
      ((‖vargaLinVec F‖⁻¹) •
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (vargaLinVec F)).comp
          vargaLinCLM)) F := by
    have hnsq_L := (hasFDerivAt_id (vargaLinVec F)).norm_sq.sqrt (sq_pos_of_pos hLF_pos).ne'
    dsimp only [id_eq] at hnsq_L
    have heq_n : (fun v : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (‖v‖ ^ 2)) =
        fun v ↦ ‖v‖ := funext fun v ↦ Real.sqrt_sq (norm_nonneg v)
    rw [heq_n] at hnsq_L
    have hnorm_L : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖v‖)
        ((‖vargaLinVec F‖⁻¹) •
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (vargaLinVec F))
        (vargaLinVec F) := by
      refine hnsq_L.congr_fderiv ?_
      ext v
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, InnerProductSpace.toDual_apply_apply,
        smul_eq_mul, Real.sqrt_sq hLF_pos.le, div_eq_mul_inv]
      ring
    have heq : (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ Real.sqrt (‖M‖ ^ 2 + 2 * M.det)) =
        fun M ↦ ‖vargaLinCLM M‖ := funext fun M ↦ by
      rw [vargaLinCLM_apply, ← norm_sq_vargaLinVec, Real.sqrt_sq (norm_nonneg _)]
    rw [heq]
    exact hnorm_L.comp F vargaLinCLM.hasFDerivAt
  have hfd_quad : HasFDerivAt
      (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ (k / 2) * (M.det - (1 + k) / k) ^ 2)
      ((k * (F.det - (1 + k) / k)) • fderiv ℝ Matrix.det F) F := by
    have hd : HasFDerivAt (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M.det)
        (fderiv ℝ Matrix.det F) F :=
      (contDiff_det_finTwo.differentiable (by decide) F).hasFDerivAt
    have hq : HasDerivAt (fun d : ℝ ↦ (k / 2) * (d - (1 + k) / k) ^ 2)
        (k * (F.det - (1 + k) / k)) F.det := by
      refine ((((hasDerivAt_id F.det).sub_const ((1 + k) / k)).pow 2).const_mul (k / 2)).congr_deriv
        ?_
      simp; ring
    exact hq.comp_hasFDerivAt F hd
  exact hfd_sqrt.add hfd_quad

/-- For every $k > 0$, `vargaCounterexampleEnergy k` is strictly rank-one convex on
$\mathrm{Lin}_2^+$. -/
theorem isStrictRankOneConvexEnergy_vargaCounterexampleEnergy {k : ℝ} (hk : 0 < k) :
    IsStrictRankOneConvexEnergy (vargaCounterexampleEnergy k) := by
  rw [isStrictRankOneConvexEnergy_iff]
  intro A hA F hF hne ⟨a, b, hab⟩
  let H : Matrix (Fin 2) (Fin 2) ℝ := A - F
  have hA_eq : A = F + H := (add_sub_cancel F A).symm
  have hLA_eq : vargaLinVec A = vargaLinVec F + vargaLinVec H := by
    rw [hA_eq, ← vargaLinCLM_apply, ← vargaLinCLM_apply, ← vargaLinCLM_apply, map_add]
  have hLF_ne : vargaLinVec F ≠ 0 := vargaLinVec_ne_zero_of_mem_linPos hF
  have hLF_norm_pos : 0 < ‖vargaLinVec F‖ := norm_pos_iff.mpr hLF_ne
  have hsqrt_eq : ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
      Real.sqrt (‖M‖ ^ 2 + 2 * M.det) = ‖vargaLinVec M‖ := fun M ↦ by
    rw [← norm_sq_vargaLinVec, Real.sqrt_sq (norm_nonneg _)]
  have hfrob_S : Matrix.frobInner (piolaStress (vargaCounterexampleEnergy k) F) H =
      ‖vargaLinVec F‖⁻¹ * ⟪vargaLinVec F, vargaLinVec H⟫_ℝ +
        k * (F.det - (1 + k) / k) * Matrix.frobInner (cofactorMatrix F) H := by
    rw [frobInner_piolaStress_eq_fderiv, (hasFDerivAt_vargaCounterexampleEnergy hF).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, vargaLinCLM_apply,
      smul_eq_mul, InnerProductSpace.toDual_apply_apply, fderiv_det_finTwo]
  have hdet_id : A.det - F.det = Matrix.frobInner (cofactorMatrix F) H := by
    rw [hA_eq, show H = Matrix.vecMulVec a b from hab, det_add_vecMulVec_finTwo]; ring
  have hquad_id : (k / 2) * (A.det - (1 + k) / k) ^ 2 - (k / 2) * (F.det - (1 + k) / k) ^ 2 =
      k * (F.det - (1 + k) / k) * (A.det - F.det) + (k / 2) * (A.det - F.det) ^ 2 := by ring
  have hcs_ge : ‖vargaLinVec F‖ * ‖vargaLinVec A‖ ≥
      ‖vargaLinVec F‖ ^ 2 + ⟪vargaLinVec F, vargaLinVec H⟫_ℝ := by
    calc ‖vargaLinVec F‖ ^ 2 + ⟪vargaLinVec F, vargaLinVec H⟫_ℝ
        = ⟪vargaLinVec F, vargaLinVec F⟫_ℝ + ⟪vargaLinVec F, vargaLinVec H⟫_ℝ := by
            rw [real_inner_self_eq_norm_sq]
      _ = ⟪vargaLinVec F, vargaLinVec A⟫_ℝ := by rw [hLA_eq, inner_add_right]
      _ ≤ ‖vargaLinVec F‖ * ‖vargaLinVec A‖ := real_inner_le_norm _ _
  have hnorm_ge : ‖vargaLinVec A‖ - ‖vargaLinVec F‖ ≥
      ‖vargaLinVec F‖⁻¹ * ⟪vargaLinVec F, vargaLinVec H⟫_ℝ := by
    have hmul : ‖vargaLinVec F‖ * (‖vargaLinVec A‖ - ‖vargaLinVec F‖) ≥
        ⟪vargaLinVec F, vargaLinVec H⟫_ℝ := by linarith
    calc ‖vargaLinVec F‖⁻¹ * ⟪vargaLinVec F, vargaLinVec H⟫_ℝ
        ≤ ‖vargaLinVec F‖⁻¹ * (‖vargaLinVec F‖ * (‖vargaLinVec A‖ - ‖vargaLinVec F‖)) :=
            mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hLF_norm_pos.le)
      _ = ‖vargaLinVec A‖ - ‖vargaLinVec F‖ := by
            rw [← mul_assoc, inv_mul_cancel₀ hLF_norm_pos.ne', one_mul]
  change (Real.sqrt (‖A‖ ^ 2 + 2 * A.det) + (k / 2) * (A.det - (1 + k) / k) ^ 2) -
      (Real.sqrt (‖F‖ ^ 2 + 2 * F.det) + (k / 2) * (F.det - (1 + k) / k) ^ 2) >
    Matrix.frobInner (piolaStress (vargaCounterexampleEnergy k) F) H
  rw [hsqrt_eq A, hsqrt_eq F, hfrob_S]
  have hsub_split : (‖vargaLinVec A‖ + (k / 2) * (A.det - (1 + k) / k) ^ 2) -
      (‖vargaLinVec F‖ + (k / 2) * (F.det - (1 + k) / k) ^ 2) =
      (‖vargaLinVec A‖ - ‖vargaLinVec F‖) +
        ((k / 2) * (A.det - (1 + k) / k) ^ 2 - (k / 2) * (F.det - (1 + k) / k) ^ 2) := by ring
  rw [hsub_split, hquad_id, hdet_id]
  rcases eq_or_ne (Matrix.frobInner (cofactorMatrix F) H) 0 with hdet0 | hdet_ne
  · rw [hdet0]
    have hcs_strict : ⟪vargaLinVec F, vargaLinVec A⟫_ℝ < ‖vargaLinVec F‖ * ‖vargaLinVec A‖ := by
      by_contra! hge
      have heq_in : ⟪vargaLinVec F, vargaLinVec A⟫_ℝ = ‖vargaLinVec F‖ * ‖vargaLinVec A‖ :=
        le_antisymm (real_inner_le_norm _ _) hge
      let c : ℝ := ‖vargaLinVec A‖ / ‖vargaLinVec F‖
      have hc_eq : vargaLinVec A = c • vargaLinVec F := by
        have hdiff_sq :
            ‖‖vargaLinVec A‖ • vargaLinVec F - ‖vargaLinVec F‖ • vargaLinVec A‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
            Real.norm_of_nonneg (norm_nonneg _), real_inner_smul_left, real_inner_smul_right,
            heq_in]
          ring
        have hdiff0 : ‖vargaLinVec A‖ • vargaLinVec F - ‖vargaLinVec F‖ • vargaLinVec A = 0 :=
          norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq)
        have h1 : ‖vargaLinVec F‖ • vargaLinVec A = ‖vargaLinVec A‖ • vargaLinVec F :=
          (sub_eq_zero.mp hdiff0).symm
        calc vargaLinVec A = ‖vargaLinVec F‖⁻¹ • (‖vargaLinVec F‖ • vargaLinVec A) := by
              rw [smul_smul, inv_mul_cancel₀ hLF_norm_pos.ne', one_smul]
          _ = ‖vargaLinVec F‖⁻¹ • (‖vargaLinVec A‖ • vargaLinVec F) := by rw [h1]
          _ = c • vargaLinVec F := by simp [c, smul_smul, div_eq_inv_mul]
      have hL_diff : vargaLinVec (A - c • F) = 0 := by
        rw [← vargaLinCLM_apply, map_sub, map_smul, vargaLinCLM_apply, vargaLinCLM_apply,
          hc_eq, sub_self]
      have hdet_le : (A - c • F).det ≤ 0 := by
        have c0 : (A - c • F) 0 0 + (A - c • F) 1 1 = 0 :=
          congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hL_diff
        have c1 : (A - c • F) 0 1 - (A - c • F) 1 0 = 0 :=
          congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hL_diff
        have h11 : (A - c • F) 1 1 = -(A - c • F) 0 0 := by linarith
        have h10 : (A - c • F) 1 0 = (A - c • F) 0 1 := by linarith
        rw [Matrix.det_fin_two, h11, h10]
        nlinarith [sq_nonneg ((A - c • F) 0 0), sq_nonneg ((A - c • F) 0 1)]
      have hdet_expand : (A - c • F).det = (1 - c) ^ 2 * F.det := by
        have hrew : A - c • F = (1 - c) • F + Matrix.vecMulVec a b := by
          rw [hA_eq, ← hab, sub_smul, one_smul]; module
        rw [hrew, det_add_vecMulVec_finTwo, Matrix.det_smul, Fintype.card_fin]
        have hcof : cofactorMatrix ((1 - c) • F) = (1 - c) • cofactorMatrix F := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [cofactorMatrix_apply, Matrix.adjugate_fin_two]
        rw [hcof, Matrix.frobInner_smul_left, ← hab, hdet0]
        ring
      have hc_eq1 : c = 1 := by
        have hprod_le : (1 - c) ^ 2 * F.det ≤ 0 := hdet_expand ▸ hdet_le
        have hsq0 : (1 - c) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left hprod_le (mem_linPos_iff.mp hF)
        have hsq : (1 - c) ^ 2 = 0 := le_antisymm hsq0 (sq_nonneg (1 - c))
        linarith [sq_eq_zero_iff.mp hsq]
      rw [hc_eq1, one_smul] at hL_diff
      have hH_det : H.det = 0 := by
        rw [show H = Matrix.vecMulVec a b from hab, Matrix.det_fin_two]
        simp [Matrix.vecMulVec_apply]; ring
      have hc0 : H 0 0 + H 1 1 = 0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hL_diff
      have hc1 : H 0 1 - H 1 0 = 0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hL_diff
      have hH_det_eq : H.det = -H 0 0 ^ 2 - H 0 1 ^ 2 := by
        rw [Matrix.det_fin_two, show H 1 1 = -H 0 0 by linarith, show H 1 0 = H 0 1 by linarith]
        ring
      have hH00 : H 0 0 = 0 := by nlinarith [sq_nonneg (H 0 1)]
      have hH01 : H 0 1 = 0 := by nlinarith [sq_nonneg (H 0 0)]
      have hH0 : H = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
      exact hne (sub_eq_zero.mp hH0)
    have hnorm_strict : ‖vargaLinVec A‖ - ‖vargaLinVec F‖ >
        ‖vargaLinVec F‖⁻¹ * ⟪vargaLinVec F, vargaLinVec H⟫_ℝ := by
      have hlt1 : ‖vargaLinVec F‖ ^ 2 + ⟪vargaLinVec F, vargaLinVec H⟫_ℝ <
          ‖vargaLinVec F‖ * ‖vargaLinVec A‖ := by
        rw [← real_inner_self_eq_norm_sq, ← inner_add_right, ← hLA_eq]; exact hcs_strict
      have hmul : ⟪vargaLinVec F, vargaLinVec H⟫_ℝ <
          ‖vargaLinVec F‖ * (‖vargaLinVec A‖ - ‖vargaLinVec F‖) := by linarith
      calc ‖vargaLinVec F‖⁻¹ * ⟪vargaLinVec F, vargaLinVec H⟫_ℝ
          < ‖vargaLinVec F‖⁻¹ * (‖vargaLinVec F‖ * (‖vargaLinVec A‖ - ‖vargaLinVec F‖)) :=
              mul_lt_mul_of_pos_left hmul (inv_pos.mpr hLF_norm_pos)
        _ = ‖vargaLinVec A‖ - ‖vargaLinVec F‖ := by
              rw [← mul_assoc, inv_mul_cancel₀ hLF_norm_pos.ne', one_mul]
    linarith
  · have hq_pos : 0 < (k / 2) * Matrix.frobInner (cofactorMatrix F) H ^ 2 :=
      mul_pos (half_pos hk) (sq_pos_of_ne_zero hdet_ne)
    linarith

/-- At the identity $F_0 = I$, `vargaCounterexampleEnergy k` ($k > 0$) has zero Piola stress
$S_k(I) = 0$. -/
theorem piolaStress_vargaCounterexampleEnergy_one {k : ℝ} (hk : 0 < k) :
    piolaStress (vargaCounterexampleEnergy k) 1 = 0 := by
  ext i j
  rw [piolaStress_apply, (hasFDerivAt_vargaCounterexampleEnergy (one_mem_linPos 2)).fderiv]
  have hL1 : vargaLinVec 1 = EuclideanSpace.single 0 2 := by
    ext r; fin_cases r
    · simp [vargaLinVec]; norm_num
    · simp [vargaLinVec]
  have hL1_norm : ‖vargaLinVec 1‖ = 2 := by rw [hL1, PiLp.norm_single]; norm_num
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, vargaLinCLM_apply,
    smul_eq_mul, InnerProductSpace.toDual_apply_apply, Matrix.det_one]
  rw [hL1_norm, hL1]
  have hdet_s : fderiv ℝ Matrix.det (1 : Matrix (Fin 2) (Fin 2) ℝ) (Matrix.single i j 1) =
      if i = j then 1 else 0 := by
    rw [fderiv_det_finTwo, cofactorMatrix_one]
    simp [Matrix.frobInner_eq_sum, Matrix.single, Matrix.one_apply, ite_and]
  have hL_s : ⟪EuclideanSpace.single (0 : Fin 2) (2 : ℝ), vargaLinVec (Matrix.single i j 1)⟫_ℝ =
      if i = j then 2 else 0 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      PiLp.single_apply, vargaLinVec, Matrix.single_apply]
    fin_cases i <;> fin_cases j <;> norm_num
  rw [hdet_s, hL_s]
  rcases eq_or_ne i j with rfl | hij
  · simp; field_simp [hk.ne']; ring
  · simp [hij]

/-- For $k > 0$, the dilatation energy of `vargaCounterexampleEnergy k` has zero derivative at
$J_0 = 1$: $\varphi_k'(1) = 0$. -/
theorem deriv_dilatationEnergy_vargaCounterexampleEnergy_one {k : ℝ} (hk : 0 < k) :
    deriv (dilatationEnergy (vargaCounterexampleEnergy k)) 1 = 0 := by
  have hS := piolaStress_dilatation (by decide : 1 ≤ 2)
    (isStoredEnergy_vargaCounterexampleEnergy k)
    (isIsotropicEnergy_vargaCounterexampleEnergy k) zero_lt_one
  rw [Real.one_rpow, one_smul, piolaStress_vargaCounterexampleEnergy_one hk, cofactorMatrix_one]
    at hS
  have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hS.symm
  simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one] at h0
  exact h0

/-- For $k \ge 2$, `vargaCounterexampleEnergy k` is globally minimized on $\mathrm{Lin}_2^+$ along
$\mathrm{Orth}_2^+$, with strict inequality $W_k(F) > W_k(R) = W_k(I)$ for all
$F \in \mathrm{Lin}_2^+ \setminus \mathrm{Orth}_2^+$. -/
theorem vargaCounterexampleEnergy_strict_min_on_orthPos {k : ℝ} (hk : 2 ≤ k)
    {F : Matrix (Fin 2) (Fin 2) ℝ} (hF : F ∈ linPos 2 \ orthPos 2) :
    vargaCounterexampleEnergy k F > vargaCounterexampleEnergy k 1 := by
  have hk_pos : 0 < k := by linarith
  have hge := ge_dilatationEnergy_of_mem_linPos (isStoredEnergy_vargaCounterexampleEnergy k)
    (isIsotropicEnergy_vargaCounterexampleEnergy k)
    (isStrictRankOneConvexEnergy_vargaCounterexampleEnergy hk_pos) hF.1
  have hdil_eq : ∀ J : ℝ, 0 < J → dilatationEnergy (vargaCounterexampleEnergy k) J =
      2 * Real.sqrt J + (k / 2) * (J - (1 + k) / k) ^ 2 := by
    intro J hJ
    rw [dilatationEnergy_apply, vargaCounterexampleEnergy_def, norm_sq_finTwo,
      Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    dsimp only [Nat.cast_ofNat]
    have hpow : (J ^ (1 / (2 : ℝ))) ^ 2 = J := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hJ.le]; norm_num
    have hsq : ((J ^ (1 / (2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 ^ 2 +
        (J ^ (1 / (2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 ^ 2 +
        (J ^ (1 / (2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 0 ^ 2 +
        (J ^ (1 / (2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 1 ^ 2) +
        2 * (J ^ (1 / (2 : ℝ))) ^ 2 = (2 * Real.sqrt J) ^ 2 := by
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
        zero_ne_one, one_ne_zero, not_false_eq_true, smul_eq_mul, mul_one, mul_zero]
      rw [hpow, mul_pow, Real.sq_sqrt hJ.le]
      ring
    rw [hsq, Real.sqrt_sq (by positivity), hpow]
  have hdil1 : dilatationEnergy (vargaCounterexampleEnergy k) 1 =
      vargaCounterexampleEnergy k 1 := by
    rw [dilatationEnergy_apply, Real.one_rpow, one_smul]
  rcases eq_or_ne F.det 1 with hdet1 | hdet_ne1
  · have hnot_conf : F ∉ conformalSet 2 := by
      intro hconf
      obtain ⟨δ, hδ, R, hR, rfl⟩ := mem_conformalSet_iff.mp hconf
      rw [Matrix.det_smul, Fintype.card_fin, (mem_orthPos_iff.mp hR).2, mul_one] at hdet1
      have hδ1 : δ = 1 := by nlinarith
      rw [hδ1, one_smul] at hF
      exact hF.2 hR
    have hgt :
        vargaCounterexampleEnergy k F > dilatationEnergy (vargaCounterexampleEnergy k) F.det := by
      by_contra! hle
      have heq := le_antisymm hle hge
      exact hnot_conf ((eq_dilatationEnergy_iff_mem_conformalSet
        (isStoredEnergy_vargaCounterexampleEnergy k)
        (isIsotropicEnergy_vargaCounterexampleEnergy k)
        (isStrictRankOneConvexEnergy_vargaCounterexampleEnergy hk_pos) hF.1).mp heq)
    rw [hdet1, hdil1] at hgt
    exact hgt
  · let s : ℝ := Real.sqrt F.det
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (mem_linPos_iff.mp hF.1)
    have hs_sq : s ^ 2 = F.det := Real.sq_sqrt (mem_linPos_iff.mp hF.1).le
    have hs_ne1 : s ≠ 1 := fun hs1 ↦ hdet_ne1 (by rw [← hs_sq, hs1, one_pow])
    rw [hdil_eq F.det (mem_linPos_iff.mp hF.1)] at hge
    rw [hdil_eq 1 zero_lt_one, Real.sqrt_one] at hdil1
    have hfact : (2 * s + (k / 2) * (s ^ 2 - (1 + k) / k) ^ 2) -
        (2 * 1 + (k / 2) * (1 - (1 + k) / k) ^ 2) =
        (s - 1) ^ 2 * ((k / 2) * (s + 1) ^ 2 - 1) := by
      field_simp [hk_pos.ne']
      ring
    have hsq_pos : 0 < (s - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hs_ne1)
    have hfac2_pos : 0 < (k / 2) * (s + 1) ^ 2 - 1 := by
      have hs1_gt : 1 < (s + 1) ^ 2 := by nlinarith
      nlinarith
    have hdiff_pos : 0 < (2 * s + (k / 2) * (s ^ 2 - (1 + k) / k) ^ 2) -
        (2 * 1 + (k / 2) * (1 - (1 + k) / k) ^ 2) := by
      rw [hfact]; exact mul_pos hsq_pos hfac2_pos
    rw [← hs_sq, Real.sqrt_sq hs_pos.le] at hge
    linarith

/-- For $k \ge 2$, $J_0 = 1$ is a point of convexity of the dilatation energy of
`vargaCounterexampleEnergy k`. -/
theorem isConvexAt_dilatationEnergy_vargaCounterexampleEnergy_one {k : ℝ} (hk : 2 ≤ k)
    {J : ℝ} (hJ : 0 < J) :
    dilatationEnergy (vargaCounterexampleEnergy k) J ≥
      dilatationEnergy (vargaCounterexampleEnergy k) 1 +
        deriv (dilatationEnergy (vargaCounterexampleEnergy k)) 1 * (J - 1) := by
  have hk_pos : 0 < k := by linarith
  rw [deriv_dilatationEnergy_vargaCounterexampleEnergy_one hk_pos, zero_mul, add_zero]
  rcases eq_or_ne J 1 with rfl | hJ_ne
  · exact le_rfl
  · have hF : ((J ^ (1 / (2 : ℝ))) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∈ linPos 2 \ orthPos 2 := by
      refine ⟨?_, ?_⟩
      · rw [mem_linPos_iff, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
        exact pow_pos (Real.rpow_pos_of_pos hJ _) 2
      · intro horth
        have hdet1 := (mem_orthPos_iff.mp horth).2
        rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, ← Real.rpow_natCast,
          ← Real.rpow_mul hJ.le] at hdet1
        norm_num at hdet1
        exact hJ_ne hdet1
    have hgt := vargaCounterexampleEnergy_strict_min_on_orthPos hk hF
    rw [dilatationEnergy_apply, dilatationEnergy_apply, Real.one_rpow, one_smul]
    exact hgt.le

private lemma vargaStretch_strictConvex_on_ball {k : ℝ} (hk : 2 ≤ k) :
    StrictConvexOn ℝ (ball (1 : Fin 2 → ℝ) (1 / (4 * k)))
      (fun μ ↦ μ 0 + μ 1 + (k / 2) * (μ 0 * μ 1 - (1 + k) / k) ^ 2) := by
  have hk_pos : 0 < k := by linarith
  have hr_pos : 0 < 1 / (4 * k) := by positivity
  refine ⟨convex_ball 1 (1 / (4 * k)), fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  let h : Fin 2 → ℝ := y - x
  have hd_ne : h 0 ≠ 0 ∨ h 1 ≠ 0 := by
    by_contra! hall
    apply hxy; ext i; fin_cases i <;> simp [sub_eq_zero.mp hall.1, sub_eq_zero.mp hall.2]
  let Φ₀ : (Fin 2 → ℝ) → ℝ := fun μ ↦ μ 0 + μ 1 + (k / 2) * (μ 0 * μ 1 - (1 + k) / k) ^ 2
  let seg : ℝ → Fin 2 → ℝ := fun t ↦ x + t • h
  have hseg_ball : ∀ t ∈ Icc (0 : ℝ) 1, seg t ∈ ball (1 : Fin 2 → ℝ) (1 / (4 * k)) := by
    intro t ht
    have heq : seg t = (1 - t) • x + t • y := by
      ext i; simp [seg, h]; ring
    rw [heq]
    exact (convex_ball (1 : Fin 2 → ℝ) (1 / (4 * k))) hx hy (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t)
  have hcoord_bd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i : Fin 2, |seg t i - 1| < 1 / (4 * k) := by
    intro t ht i
    have hm := mem_ball_iff_norm.mp (hseg_ball t ht)
    rw [pi_norm_lt_iff hr_pos] at hm
    simpa using hm i
  let ψ : ℝ → ℝ := fun t ↦ Φ₀ (seg t)
  let ψ' : ℝ → ℝ := fun t ↦
    h 0 + h 1 + k * (seg t 0 * seg t 1 - (1 + k) / k) * (h 0 * seg t 1 + seg t 0 * h 1)
  let ψ'' : ℝ → ℝ := fun t ↦
    k * ((h 0 * seg t 1 + seg t 0 * h 1) ^ 2 +
      2 * (seg t 0 * seg t 1 - (1 + k) / k) * h 0 * h 1)
  have hψ1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := by
    intro t _
    have h0d : HasDerivAt (fun s : ℝ ↦ seg s 0) (h 0) t := by
      simpa [seg] using ((hasDerivAt_id t).mul_const (h 0)).const_add (x 0)
    have h1d : HasDerivAt (fun s : ℝ ↦ seg s 1) (h 1) t := by
      simpa [seg] using ((hasDerivAt_id t).mul_const (h 1)).const_add (x 1)
    have hpd : HasDerivAt (fun s : ℝ ↦ seg s 0 * seg s 1) (h 0 * seg t 1 + seg t 0 * h 1) t :=
      (h0d.mul h1d).congr_deriv (by ring)
    have hqd : HasDerivAt
        (fun s : ℝ ↦ (k / 2) * (seg s 0 * seg s 1 - (1 + k) / k) ^ 2)
        (k * (seg t 0 * seg t 1 - (1 + k) / k) * (h 0 * seg t 1 + seg t 0 * h 1)) t := by
      convert (((hpd.sub_const ((1 + k) / k)).pow 2).const_mul (k / 2)) using 1
      dsimp only [Nat.cast_ofNat]
      ring
    exact ((h0d.add h1d).add hqd).congr_deriv rfl
  have hψ2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ' (ψ'' t) t := by
    intro t _
    have h0d : HasDerivAt (fun s : ℝ ↦ seg s 0) (h 0) t := by
      simpa [seg] using ((hasDerivAt_id t).mul_const (h 0)).const_add (x 0)
    have h1d : HasDerivAt (fun s : ℝ ↦ seg s 1) (h 1) t := by
      simpa [seg] using ((hasDerivAt_id t).mul_const (h 1)).const_add (x 1)
    have hpd : HasDerivAt (fun s : ℝ ↦ seg s 0 * seg s 1) (h 0 * seg t 1 + seg t 0 * h 1) t :=
      (h0d.mul h1d).congr_deriv (by ring)
    have hld : HasDerivAt (fun s : ℝ ↦ h 0 * seg s 1 + seg s 0 * h 1) (2 * h 0 * h 1) t :=
      ((h1d.const_mul (h 0)).add (h0d.mul_const (h 1))).congr_deriv (by ring)
    have hprod := ((hpd.sub_const ((1 + k) / k)).mul hld).const_mul k
    convert ((hasDerivAt_const t (h 0 + h 1)).add hprod) using 1
    · ext s; simp only [Pi.add_apply, Pi.mul_apply, ψ']; ring
    · dsimp only [ψ'']; ring
  have hψ''_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < ψ'' t := by
    intro t ht
    let z₀ := seg t 0
    let z₁ := seg t 1
    have hz₀ : |z₀ - 1| < 1 / (4 * k) := hcoord_bd t ht 0
    have hz₁ : |z₁ - 1| < 1 / (4 * k) := hcoord_bd t ht 1
    have h_rk : 1 / (4 * k) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hz₀_lo : 7 / 8 < z₀ := by linarith [(abs_lt.mp hz₀).1]
    have hz₀_hi : z₀ < 9 / 8 := by linarith [(abs_lt.mp hz₀).2]
    have hz₁_lo : 7 / 8 < z₁ := by linarith [(abs_lt.mp hz₁).1]
    have hz₁_hi : z₁ < 9 / 8 := by linarith [(abs_lt.mp hz₁).2]
    have hprod_bd : |z₀ * z₁ - 1| < 9 / (16 * k) := by
      have hid : z₀ * z₁ - 1 = (z₀ - 1) * z₁ + (z₁ - 1) := by ring
      rw [hid]
      have hz₁_pos : 0 < z₁ := by linarith [hz₁_lo]
      have h1 : |(z₀ - 1) * z₁| < (1 / (4 * k)) * (9 / 8) := by
        rw [abs_mul, abs_of_pos hz₁_pos]
        exact lt_trans (mul_lt_mul_of_pos_right hz₀ hz₁_pos)
          (mul_lt_mul_of_pos_left hz₁_hi (by positivity))
      have h2 : |(z₀ - 1) * z₁ + (z₁ - 1)| ≤ |(z₀ - 1) * z₁| + |z₁ - 1| := abs_add_le _ _
      have h3 : (1 / (4 * k)) * (9 / 8) + 1 / (4 * k) = 17 / (32 * k) := by
        field_simp [hk_pos.ne']; ring
      have h4 : 17 / (32 * k) < 9 / (16 * k) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      linarith
    have hc_hi : 2 * z₀ * z₁ - (1 + k) / k < z₀ * z₁ := by
      have hk_eq : (1 + k) / k = 1 + 1 / k := by field_simp [hk_pos.ne']; ring
      have h2z : 2 * z₀ * z₁ = 2 * (z₀ * z₁) := by ring
      rw [hk_eq, h2z]
      have h_sup : z₀ * z₁ - 1 < 9 / (16 * k) := (abs_lt.mp hprod_bd).2
      have h_gap : 9 / (16 * k) < 1 / k := by
        rw [div_lt_div_iff₀ (by positivity) hk_pos]; linarith
      by_contra! hle
      have hle' : z₀ * z₁ ≤ 2 * (z₀ * z₁) - 1 - 1 / k := by
        calc z₀ * z₁ ≤ 2 * (z₀ * z₁) - (1 + 1 / k) := hle
          _ = 2 * (z₀ * z₁) - 1 - 1 / k := by ring
      linarith [h_sup, h_gap, hle']
    have hc_lo : -(z₀ * z₁) < 2 * z₀ * z₁ - (1 + k) / k := by
      have hk_le : (1 + k) / k ≤ 3 / 2 := by rw [div_le_iff₀ hk_pos]; linarith
      nlinarith
    have hc_abs : |2 * z₀ * z₁ - (1 + k) / k| < z₀ * z₁ := abs_lt.mpr ⟨hc_lo, hc_hi⟩
    have hquad_pos : 0 < (h 0 * z₁ + z₀ * h 1) ^ 2 + 2 * (z₀ * z₁ - (1 + k) / k) * h 0 * h 1 := by
      have hid : (h 0 * z₁ + z₀ * h 1) ^ 2 + 2 * (z₀ * z₁ - (1 + k) / k) * h 0 * h 1 =
          z₀ ^ 2 * h 1 ^ 2 + z₁ ^ 2 * h 0 ^ 2 + 2 * (2 * z₀ * z₁ - (1 + k) / k) * h 0 * h 1 := by
        ring
      rw [hid]
      have hcross : 2 * (2 * z₀ * z₁ - (1 + k) / k) * h 0 * h 1 ≥
          -2 * |2 * z₀ * z₁ - (1 + k) / k| * (|h 0| * |h 1|) := by
        have habs_eq : |2 * (2 * z₀ * z₁ - (1 + k) / k) * h 0 * h 1| =
            2 * |2 * z₀ * z₁ - (1 + k) / k| * (|h 0| * |h 1|) := by
          rw [abs_mul, abs_mul, abs_mul, Nat.abs_ofNat]; ring
        linarith [(abs_le.mp (le_refl |2 * (2 * z₀ * z₁ - (1 + k) / k) * h 0 * h 1|)).1, habs_eq]
      rcases eq_or_ne (h 0 * h 1) 0 with h01 | h01_ne
      · rcases mul_eq_zero.mp h01 with h0z | h1z
        · rw [h0z]
          have h1ne : h 1 ≠ 0 := hd_ne.resolve_left (not_not.mpr h0z)
          have hid0 : z₀ ^ 2 * h 1 ^ 2 + z₁ ^ 2 * (0 : ℝ) ^ 2 +
              2 * (2 * z₀ * z₁ - (1 + k) / k) * (0 : ℝ) * h 1 = z₀ ^ 2 * h 1 ^ 2 := by ring
          rw [hid0]
          exact mul_pos (sq_pos_of_pos (by linarith [hz₀_lo])) (sq_pos_of_ne_zero h1ne)
        · rw [h1z]
          have h0ne : h 0 ≠ 0 := hd_ne.resolve_right (not_not.mpr h1z)
          have hid1 : z₀ ^ 2 * (0 : ℝ) ^ 2 + z₁ ^ 2 * h 0 ^ 2 +
              2 * (2 * z₀ * z₁ - (1 + k) / k) * h 0 * (0 : ℝ) = z₁ ^ 2 * h 0 ^ 2 := by ring
          rw [hid1]
          exact mul_pos (sq_pos_of_pos (by linarith [hz₁_lo])) (sq_pos_of_ne_zero h0ne)
      · have h_abs_prod : 0 < |h 0| * |h 1| := by
          rw [← abs_mul]; exact abs_pos.mpr h01_ne
        have h_diff_pos : 0 < z₀ * z₁ - |2 * z₀ * z₁ - (1 + k) / k| := sub_pos.mpr hc_abs
        nlinarith [sq_nonneg (z₀ * |h 1| - z₁ * |h 0|), sq_abs (h 0), sq_abs (h 1)]
    dsimp only [ψ'']
    exact mul_pos hk_pos hquad_pos
  have hψ'_smono : StrictMonoOn ψ' (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun t ht ↦ (hψ2 t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [(hψ2 t (Ioo_subset_Icc_self ht)).deriv]
        exact hψ''_pos t (Ioo_subset_Icc_self ht))
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope ψ ψ' hb
    (fun t ht ↦ (hψ1 t ⟨ht.1, ht.2.trans (by linarith)⟩).continuousAt.continuousWithinAt)
    (fun t ht ↦ hψ1 t ⟨ht.1.le, ht.2.le.trans (by linarith)⟩)
  have hb_lt1 : b < 1 := by linarith
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope ψ ψ' hb_lt1
    (fun t ht ↦ (hψ1 t ⟨hb.le.trans ht.1, ht.2⟩).continuousAt.continuousWithinAt)
    (fun t ht ↦ hψ1 t ⟨hb.le.trans ht.1.le, ht.2.le⟩)
  have hc_lt : c₁ < c₂ := lt_trans hc₁.2 hc₂.1
  have hψ'_lt : ψ' c₁ < ψ' c₂ :=
    hψ'_smono ⟨hc₁.1.le, hc₁.2.le.trans (by linarith)⟩
      ⟨hc₂.1.le.trans' hb.le, hc₂.2.le⟩ hc_lt
  have hs1 : ψ b - ψ 0 = ψ' c₁ * b := by
    rw [sub_zero] at hslope₁; exact (div_eq_iff hb.ne').mp hslope₁.symm
  have hs2 : ψ 1 - ψ b = ψ' c₂ * (1 - b) :=
    (div_eq_iff (sub_pos.mpr hb_lt1).ne').mp hslope₂.symm
  have hseg0 : seg 0 = x := by ext i; simp [seg]
  have hseg1 : seg 1 = y := by ext i; simp [seg, h]
  have hsegb : seg b = a • x + b • y := by
    have ha_eq : a = 1 - b := by linarith
    ext i; simp only [seg, h, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ha_eq]; ring
  have h_strict : ψ b < a * ψ 0 + b * ψ 1 := by
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq]
    nlinarith [mul_pos hb (sub_pos.mpr hb_lt1)]
  simpa only [ψ, Φ₀, hseg0, hseg1, hsegb, smul_eq_mul] using h_strict

/-- For $k \ge 2$, $(1, 1)$ is an isolated point of convexity of the principal-stretch energy of
`vargaCounterexampleEnergy k`. -/
theorem isIsolatedConvexAt_stretchRep_vargaCounterexampleEnergy_one {k : ℝ} (hk : 2 ≤ k) :
    IsIsolatedConvexAt (stretchRep (vargaCounterexampleEnergy k)) (1 : Fin 2 → ℝ) := by
  have hk_pos : 0 < k := by linarith
  let Φ₀ : (Fin 2 → ℝ) → ℝ := fun μ ↦ μ 0 + μ 1 + (k / 2) * (μ 0 * μ 1 - (1 + k) / k) ^ 2
  have h1_mem : (1 : Fin 2 → ℝ) ∈ posOrthant 2 := mem_posOrthant_iff.mpr fun _ ↦ zero_lt_one
  have heq_fderiv : fderiv ℝ (stretchRep (vargaCounterexampleEnergy k)) 1 = fderiv ℝ Φ₀ 1 :=
    Filter.EventuallyEq.fderiv_eq
      (Filter.eventuallyEq_of_mem ((isOpen_posOrthant 2).mem_nhds h1_mem)
        (stretchRep_vargaCounterexampleEnergy_eqOn k))
  have hΦ₀_1 : Φ₀ 1 = dilatationEnergy (vargaCounterexampleEnergy k) 1 := by
    dsimp only [Φ₀]
    rw [dilatationEnergy_apply, Real.one_rpow, one_smul, vargaCounterexampleEnergy_def,
      norm_sq_finTwo, Matrix.det_one]
    have hsq : ((1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 + (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2 +
        (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 + (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2) +
        2 * 1 = 2 ^ 2 := by
      simp only [Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
        not_false_eq_true]
      norm_num
    rw [hsq, Real.sqrt_sq zero_le_two]
    simp only [Pi.one_apply]
    norm_num
  have hfderiv1_zero : fderiv ℝ Φ₀ 1 = 0 := by
    have hS1 := piolaStress_diagonal_of_isIsotropicEnergy
      (isStoredEnergy_vargaCounterexampleEnergy k)
      (isIsotropicEnergy_vargaCounterexampleEnergy k) h1_mem
    have hdiag1 : Matrix.diagonal (1 : Fin 2 → ℝ) = 1 := by
      ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    rw [hdiag1, piolaStress_vargaCounterexampleEnergy_one hk_pos] at hS1
    ext v
    rw [← heq_fderiv, fderiv_eq_sum_stretchPartial, Fin.sum_univ_two]
    have h0 : stretchPartial (stretchRep (vargaCounterexampleEnergy k)) 1 0 = 0 := by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hS1.symm
    have h1 : stretchPartial (stretchRep (vargaCounterexampleEnergy k)) 1 1 = 0 := by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hS1.symm
    rw [h0, h1]
    simp
  have hr_pos : 0 < 1 / (4 * k) := by positivity
  have hball_sub : ball (1 : Fin 2 → ℝ) (1 / (4 * k)) ⊆ posOrthant 2 := by
    intro μ hμ
    rw [mem_posOrthant_iff]
    intro i
    have hm := mem_ball_iff_norm.mp hμ
    rw [pi_norm_lt_iff hr_pos] at hm
    have h_rk : 1 / (4 * k) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hi : |μ i - 1| < 1 / (4 * k) := by simpa using hm i
    linarith [(abs_lt.mp hi).1]
  refine isIsolatedConvexAt_iff.mpr
    ⟨?_, ball (1 : Fin 2 → ℝ) (1 / (4 * k)), ball_mem_nhds 1 hr_pos, hball_sub, ?_⟩
  · rw [isStretchConvexAt_iff]
    refine ⟨h1_mem, fun μ hμ ↦ ?_⟩
    rw [stretchRep_vargaCounterexampleEnergy_eqOn k hμ,
      stretchRep_vargaCounterexampleEnergy_eqOn k h1_mem, heq_fderiv, hfderiv1_zero,
      zero_apply]
    change Φ₀ μ - Φ₀ 1 ≥ 0
    rw [hΦ₀_1]
    have hprod_pos : 0 < μ 0 * μ 1 :=
      mul_pos (mem_posOrthant_iff.mp hμ 0) (mem_posOrthant_iff.mp hμ 1)
    have hdil_ge := isConvexAt_dilatationEnergy_vargaCounterexampleEnergy_one hk hprod_pos
    rw [deriv_dilatationEnergy_vargaCounterexampleEnergy_one hk_pos, zero_mul, add_zero] at hdil_ge
    have hdil_val : dilatationEnergy (vargaCounterexampleEnergy k) (μ 0 * μ 1) =
        2 * Real.sqrt (μ 0 * μ 1) + (k / 2) * (μ 0 * μ 1 - (1 + k) / k) ^ 2 := by
      rw [dilatationEnergy_apply, vargaCounterexampleEnergy_def, norm_sq_finTwo,
        Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
      dsimp only [Nat.cast_ofNat]
      have hpow : ((μ 0 * μ 1) ^ (1 / (2 : ℝ))) ^ 2 = μ 0 * μ 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_pos.le]; norm_num
      have hsq : (((μ 0 * μ 1) ^ (1 / (2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 ^ 2 +
          ((μ 0 * μ 1) ^ (1 / (2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 ^ 2 +
          ((μ 0 * μ 1) ^ (1 / (2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 0 ^ 2 +
          ((μ 0 * μ 1) ^ (1 / (2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 1 ^ 2) +
          2 * ((μ 0 * μ 1) ^ (1 / (2 : ℝ))) ^ 2 = (2 * Real.sqrt (μ 0 * μ 1)) ^ 2 := by
        simp only [Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
          zero_ne_one, one_ne_zero, not_false_eq_true, smul_eq_mul, mul_one, mul_zero]
        rw [hpow, mul_pow, Real.sq_sqrt hprod_pos.le]
        ring
      rw [hsq, Real.sqrt_sq (by positivity), hpow]
    have ham_gm : 2 * Real.sqrt (μ 0 * μ 1) ≤ μ 0 + μ 1 := by
      have hsq : (Real.sqrt (μ 0) - Real.sqrt (μ 1)) ^ 2 ≥ 0 := sq_nonneg _
      rw [Real.sqrt_mul (mem_posOrthant_iff.mp hμ 0).le]
      nlinarith [Real.sq_sqrt (mem_posOrthant_iff.mp hμ 0).le,
        Real.sq_sqrt (mem_posOrthant_iff.mp hμ 1).le]
    dsimp only [Φ₀]
    linarith
  · exact (vargaStretch_strictConvex_on_ball hk).congr
      (fun μ hμ ↦ (stretchRep_vargaCounterexampleEnergy_eqOn k (hball_sub hμ)).symm)

/-! ### Explicit Radial Counterexample Parameters and Annulus Theorems -/

/-- The explicit parameter value $k_* = \frac{20}{19}\left(5\sqrt{\frac{5}{11}} - 1\right)$
associated with $J_* = 1/20$ in Section 6.4 (`\eqref{root}`). -/
noncomputable def vargaCounterexampleParam : ℝ :=
  (20 / 19) * (5 * Real.sqrt (5 / 11) - 1)

/-- The parameter $k_*$ satisfies $k_* > 2$. -/
theorem two_lt_vargaCounterexampleParam : 2 < vargaCounterexampleParam := by
  dsimp only [vargaCounterexampleParam]
  have hsqrt : (29 / 10 : ℝ) < 5 * Real.sqrt (5 / 11) := by
    have h1 : ((29 / 50 : ℝ)) ^ 2 < 5 / 11 := by norm_num
    have h2 : (29 / 50 : ℝ) < Real.sqrt (5 / 11) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 29 / 50)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
    linarith
  linarith

private lemma vargaRadial_fderiv {J : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) (hrad_pos : 0 < J * ‖x‖ ^ 2 + (1 - J)) :
    let α : ℝ := Real.sqrt (J * ‖x‖ ^ 2 + (1 - J)) / ‖x‖
    HasFDerivAt (vargaRadialDeformation J)
      (α • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
        ((1 - J) / (‖x‖ ^ 3 * Real.sqrt (J * ‖x‖ ^ 2 + (1 - J)))) •
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x).smulRight x)) x := by
  intro α
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsqrt_pos : 0 < Real.sqrt (J * ‖x‖ ^ 2 + (1 - J)) := Real.sqrt_pos.mpr hrad_pos
  have hnsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w‖ ^ 2)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x) x := by
    refine (hasFDerivAt_id x).norm_sq.congr_fderiv ?_
    ext v; simp [nsmul_eq_mul]
  have hnum : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (J * ‖w‖ ^ 2 + (1 - J)))
      ((J / Real.sqrt (J * ‖x‖ ^ 2 + (1 - J))) •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x) x := by
    have hlin := (hnsq.const_mul J).add_const (1 - J)
    have hsq := hlin.sqrt hrad_pos.ne'
    refine hsq.congr_fderiv ?_
    ext v; simp [div_eq_mul_inv]; ring
  have hnorm_fd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w‖)
      (‖x‖⁻¹ • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x) x := by
    have hsq := hnsq.sqrt (sq_pos_of_pos hnorm_pos).ne'
    have heq : (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (‖w‖ ^ 2)) =
        fun w ↦ ‖w‖ := funext fun w ↦ Real.sqrt_sq (norm_nonneg w)
    rw [heq] at hsq
    refine hsq.congr_fderiv ?_
    ext v; simp [Real.sqrt_sq hnorm_pos.le, div_eq_mul_inv]; ring
  have hden : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w‖⁻¹)
      ((-(‖x‖ ^ (2 : ℕ))⁻¹ * ‖x‖⁻¹) •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x) x := by
    refine ((hasDerivAt_inv hnorm_pos.ne').comp_hasFDerivAt x hnorm_fd).congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
    field_simp [hnorm_pos.ne']
  have hscalar : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (J * ‖w‖ ^ 2 + (1 - J)) * ‖w‖⁻¹)
      ((-((1 - J) / (‖x‖ ^ 3 * Real.sqrt (J * ‖x‖ ^ 2 + (1 - J))))) •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x) x := by
    refine (hnum.mul hden).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
    have hsq : Real.sqrt (J * ‖x‖ ^ 2 + (1 - J)) ^ 2 = J * ‖x‖ ^ 2 + (1 - J) :=
      Real.sq_sqrt hrad_pos.le
    field_simp [hnorm_pos.ne', hsqrt_pos.ne']
    rw [hsq]
    ring
  have heq_fn : vargaRadialDeformation J =
      fun w : EuclideanSpace ℝ (Fin 2) ↦
        (Real.sqrt (J * ‖w‖ ^ 2 + (1 - J)) * ‖w‖⁻¹) • w := by
    ext w; simp [vargaRadialDeformation_def, smul_smul]
  rw [heq_fn]
  refine (hscalar.smul (hasFDerivAt_id x)).congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply]
  dsimp only [α]
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, id_eq, smul_eq_mul]
  ring

/-- Uniqueness holds on the outward spherical shell `shellOutwardRegion 0 1 5` (where the origin
Partition Condition holds) for `vargaCounterexampleEnergy vargaCounterexampleParam`: every
classical equilibrium solution of Problem A ($F_0 = I$) or Problem B ($J_0 = 1$) equals the
identity map on $\Omega$. -/
theorem vargaCounterexample_outward_uniqueness :
    let R := shellOutwardRegion (0 : EuclideanSpace ℝ (Fin 2)) 1 5
    let W := vargaCounterexampleEnergy vargaCounterexampleParam
    R.IsAdmissibleMixedRegion ∧ R.IsOriginPartitioned ∧
      (∀ y, SolvesProblemA W R 1 y → ∀ x ∈ R.region, y x = x) ∧
      (∀ y, SolvesProblemB W R 1 y → ∀ x ∈ R.region, y x = x) := by
  intro R W
  have hk2 : 2 ≤ vargaCounterexampleParam := two_lt_vargaCounterexampleParam.le
  have hk_pos : 0 < vargaCounterexampleParam := by linarith
  have hR_adm : R.IsAdmissibleMixedRegion :=
    isAdmissibleMixedRegion_shellOutwardRegion le_rfl 0 zero_lt_one (by norm_num)
  have hR_part : R.IsOriginPartitioned :=
    isOriginPartitioned_shellOutwardRegion zero_lt_one (by norm_num)
  refine ⟨hR_adm, hR_part, ?_, ?_⟩
  · intro y hy
    have hun := uniqueness_of_min_on_orthPos hR_adm (isStoredEnergy_vargaCounterexampleEnergy _)
      hR_part (isStrictRankOneConvexEnergy_vargaCounterexampleEnergy hk_pos).isRankOneConvexEnergy
      (fun Q hQ ↦ ?_)
      (fun F hF ↦ vargaCounterexampleEnergy_strict_min_on_orthPos hk2 hF) hy
    · exact hun
    · have hiso := isIsotropicEnergy_iff.mp
        (isIsotropicEnergy_vargaCounterexampleEnergy vargaCounterexampleParam)
        1 (one_mem_linPos 2) Q hQ 1 (one_mem_orthPos 2)
      simpa using hiso
  · intro y hy
    have hun := uniqueness_problemB hR_adm (isStoredEnergy_vargaCounterexampleEnergy _)
      (isIsotropicEnergy_vargaCounterexampleEnergy _) hR_part
      (isStrictRankOneConvexEnergy_vargaCounterexampleEnergy hk_pos) zero_lt_one
      (fun J hJ ↦ isConvexAt_dilatationEnergy_vargaCounterexampleEnergy_one hk2 hJ) hy
    intro x hx
    simpa using hun x hx

/-- Nonuniqueness counterexample when the Partition Condition is omitted (`\label{63}`): on the
2D annulus `shellInwardRegion 0 1 5` ($\mathcal{D} = \{|x| = 1\}$, $\mathcal{L} = \{|x| = 5\}$),
which satisfies `IsAdmissibleMixedRegion` and violates only `IsOriginPartitioned`, both the
identity deformation $y_0(x) = x$ and the inhomogeneous radial deformation
$y_*(x) = \sqrt{\frac{1}{20}|x|^2 + \frac{19}{20}}\,\frac{x}{|x|}$ solve BOTH Problem A ($F_0 = I$)
and Problem B ($J_0 = 1$) for `vargaCounterexampleEnergy vargaCounterexampleParam`, and
$y_* \ne y_0$ on $\Omega$. -/
theorem vargaCounterexample_inward_nonuniqueness :
    let R := shellInwardRegion (0 : EuclideanSpace ℝ (Fin 2)) 1 5
    let W := vargaCounterexampleEnergy vargaCounterexampleParam
    let y₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let y₁ := vargaRadialDeformation (1 / 20)
    R.IsAdmissibleMixedRegion ∧ ¬ R.IsOriginPartitioned ∧
      SolvesProblemA W R 1 y₀ ∧ SolvesProblemB W R 1 y₀ ∧
      SolvesProblemA W R 1 y₁ ∧ SolvesProblemB W R 1 y₁ ∧
      ∃ x ∈ R.region, y₁ x ≠ y₀ x := by
  intro R W y₀ y₁
  have hk2 : 2 ≤ vargaCounterexampleParam := two_lt_vargaCounterexampleParam.le
  have hk_pos : 0 < vargaCounterexampleParam := by linarith
  have hR_adm : R.IsAdmissibleMixedRegion :=
    isAdmissibleMixedRegion_shellInwardRegion le_rfl 0 zero_lt_one (by norm_num)
  have hR_npart : ¬ R.IsOriginPartitioned :=
    not_isOriginPartitioned_shellInwardRegion (by decide : 1 ≤ 2) zero_lt_one (by norm_num)
  have hy₀_A : SolvesProblemA W R 1 y₀ := by
    have hs := homogeneous_solvesProblemA hR_adm (one_mem_linPos 2) (W := W)
    have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x) = y₀ := by ext x i; simp [y₀]
    rwa [hfun] at hs
  have hy₀_B : SolvesProblemB W R 1 y₀ := by
    convert homogeneous_solvesProblemB hR_adm
      (isStoredEnergy_vargaCounterexampleEnergy vargaCounterexampleParam)
      (isIsotropicEnergy_vargaCounterexampleEnergy vargaCounterexampleParam) zero_lt_one
    ext x; simp [y₀]
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {x | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 6}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hR_sub_U : R.region ⊆ U := fun x hx ↦ by
    rw [shellInwardRegion_region, mem_shellRegionSet_iff, sub_zero] at hx
    exact ⟨by linarith, by linarith⟩
  have hR_unique : UniqueDiffOn ℝ R.region :=
    (MixedBoundaryRegion.isAdmissibleMixedRegion_iff.mp hR_adm).2.2.2.2.2.1
  have hy₁_c2 : ContDiffOn ℝ 2 y₁ U := by
    have heq_fn : y₁ = fun w : EuclideanSpace ℝ (Fin 2) ↦
        (Real.sqrt ((1 / 20 : ℝ) * ‖w‖ ^ 2 + (1 - 1 / 20)) * ‖w‖⁻¹) • w := by
      ext w; simp [y₁, vargaRadialDeformation_def, smul_smul]
    rw [heq_fn]
    have hnsq : ContDiffOn ℝ 2 (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w‖ ^ 2) U :=
      (contDiff_norm_sq ℝ).contDiffOn
    have hrad_ne : ∀ w ∈ U, (1 / 20 : ℝ) * ‖w‖ ^ 2 + (1 - 1 / 20) ≠ 0 := fun w hw ↦ by
      have : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (by linarith [hw.1])
      linarith
    have hsqrt_cd : ContDiffOn ℝ 2
        (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt ((1 / 20 : ℝ) * ‖w‖ ^ 2 + (1 - 1 / 20))) U :=
      ((contDiffOn_const.mul hnsq).add contDiffOn_const).sqrt hrad_ne
    have hnorm_cd : ContDiffOn ℝ 2 (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w‖) U := by
      have hsq_pos : ∀ w ∈ U, ‖w‖ ^ 2 ≠ 0 := fun w hw ↦ (sq_pos_of_pos (by linarith [hw.1])).ne'
      have hcd := hnsq.sqrt hsq_pos
      have heq_n : (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (‖w‖ ^ 2)) = fun w ↦ ‖w‖ :=
        funext fun w ↦ Real.sqrt_sq (norm_nonneg w)
      rwa [heq_n] at hcd
    have hinv_cd : ContDiffOn ℝ 2 (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w‖⁻¹) U :=
      hnorm_cd.inv fun w hw ↦ by linarith [hw.1]
    exact (hsqrt_cd.mul hinv_cd).smul contDiffOn_id
  have hgrad_formula : ∀ x ∈ R.region,
      let r : ℝ := ‖x‖ ^ 2
      let α : ℝ := Real.sqrt ((1 / 20 : ℝ) * r + 19 / 20) / ‖x‖
      let β : ℝ := (19 / 20 : ℝ) / (‖x‖ ^ 3 * Real.sqrt ((1 / 20 : ℝ) * r + 19 / 20))
      deformationGradOn R.region y₁ x =
        α • 1 - β • Matrix.vecMulVec x.ofLp x.ofLp := by
    intro x hx_reg r α β
    have hx := hR_sub_U hx_reg
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by linarith [hx.1])
    have hrad_pos : 0 < (1 / 20 : ℝ) * ‖x‖ ^ 2 + (1 - 1 / 20) := by
      have : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (by linarith [hx.1])
      linarith
    have hfd_w : HasFDerivWithinAt y₁
        ((Real.sqrt ((1 / 20 : ℝ) * ‖x‖ ^ 2 + (1 - 1 / 20)) / ‖x‖) •
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
          ((1 - 1 / 20) / (‖x‖ ^ 3 * Real.sqrt ((1 / 20 : ℝ) * ‖x‖ ^ 2 + (1 - 1 / 20)))) •
            ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x).smulRight x)) R.region x :=
      (vargaRadial_fderiv hx_ne hrad_pos).hasFDerivWithinAt
    have hrad_eq : (1 / 20 : ℝ) * ‖x‖ ^ 2 + (1 - 1 / 20) = (1 / 20 : ℝ) * r + 19 / 20 := by
      dsimp only [r]; ring
    rw [deformationGradOn_def, hfd_w.fderivWithin (hR_unique x hx_reg)]
    apply Matrix.toEuclideanLin.injective
    ext v i
    rw [LinearEquiv.apply_symm_apply]
    change ((Real.sqrt ((1 / 20 : ℝ) * ‖x‖ ^ 2 + (1 - 1 / 20)) / ‖x‖) • v -
        ((1 - 1 / 20) / (‖x‖ ^ 3 * Real.sqrt ((1 / 20 : ℝ) * ‖x‖ ^ 2 + (1 - 1 / 20)))) •
          (⟪x, v⟫_ℝ • x)).ofLp i = _
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    have hone : ((1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v).ofLp i = v.ofLp i := by
      change ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v.ofLp) i = v.ofLp i
      rw [Matrix.one_mulVec]
    have hvec : ((Matrix.vecMulVec x.ofLp x.ofLp).toEuclideanLin v).ofLp i =
        ⟪x, v⟫_ℝ * x.ofLp i := by
      change (Matrix.vecMulVec x.ofLp x.ofLp *ᵥ v.ofLp) i = _
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial]
      calc (∑ j : Fin 2, x.ofLp i * x.ofLp j * v.ofLp j)
          = x.ofLp i * ∑ j : Fin 2, x.ofLp j * v.ofLp j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ j : Fin 2, v.ofLp j * x.ofLp j) * x.ofLp i := by
              rw [mul_comm]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hone, hvec, hrad_eq]
    dsimp only [α, β]
    ring
  have hgrad_props : ∀ x ∈ R.region,
      let F := deformationGradOn R.region y₁ x
      F ∈ linPos 2 ∧ F.det = 1 / 20 ∧ F 0 1 = F 1 0 ∧ 0 < F 0 0 + F 1 1 := by
    intro x hx_reg F
    have hx := hR_sub_U hx_reg
    have hx_pos : 0 < ‖x‖ := by linarith [hx.1]
    have hx_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hrad_pos : 0 < (1 / 20 : ℝ) * ‖x‖ ^ 2 + 19 / 20 := by nlinarith [sq_pos_of_pos hx_pos]
    have hsq_rad : Real.sqrt ((1 / 20 : ℝ) * ‖x‖ ^ 2 + 19 / 20) ^ 2 =
        (1 / 20 : ℝ) * ‖x‖ ^ 2 + 19 / 20 := Real.sq_sqrt hrad_pos.le
    have hsqrt_pos : 0 < Real.sqrt ((1 / 20 : ℝ) * ‖x‖ ^ 2 + 19 / 20) :=
      Real.sqrt_pos.mpr hrad_pos
    have hF_eq := hgrad_formula x hx_reg
    dsimp only at hF_eq
    have hsym : F 0 1 = F 1 0 := by
      change (deformationGradOn R.region y₁ x) 0 1 = (deformationGradOn R.region y₁ x) 1 0
      rw [hF_eq]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne, ne_eq, zero_ne_one,
        one_ne_zero, not_false_eq_true, Matrix.vecMulVec_apply, smul_eq_mul, mul_zero]
      ring
    have hdet_val : F.det = 1 / 20 := by
      change (deformationGradOn R.region y₁ x).det = 1 / 20
      rw [hF_eq, Matrix.det_fin_two]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne,
        ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero, Matrix.vecMulVec_apply, smul_eq_mul,
        mul_one, mul_zero]
      have hrad_norm : (‖x‖ ^ 2 + 19) / 20 = (1 / 20 : ℝ) * ‖x‖ ^ 2 + 19 / 20 := by ring
      field_simp [hx_pos.ne', hsqrt_pos.ne']
      rw [hrad_norm, hsq_rad]
      nlinarith [show ‖x‖ ^ 3 = ‖x‖ * ‖x‖ ^ 2 by ring,
        show ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 by ring,
        show ‖x‖ ^ 6 = (‖x‖ ^ 2) ^ 3 by ring]
    have htr_pos : 0 < F 0 0 + F 1 1 := by
      change 0 < (deformationGradOn R.region y₁ x) 0 0 + (deformationGradOn R.region y₁ x) 1 1
      rw [hF_eq]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.vecMulVec_apply,
        smul_eq_mul, mul_one]
      have hnum_pos : 0 < 2 * Real.sqrt ((1 / 20 : ℝ) * ‖x‖ ^ 2 + 19 / 20) ^ 2 -
          (19 / 20 : ℝ) := by nlinarith [sq_pos_of_pos hx_pos]
      have h_id : Real.sqrt ((1 / 20 : ℝ) * ‖x‖ ^ 2 + 19 / 20) / ‖x‖ -
          (19 / 20 : ℝ) / (‖x‖ ^ 3 * Real.sqrt ((1 / 20 : ℝ) * ‖x‖ ^ 2 + 19 / 20)) *
            (x 0 * x 0) +
          (Real.sqrt ((1 / 20 : ℝ) * ‖x‖ ^ 2 + 19 / 20) / ‖x‖ -
          (19 / 20 : ℝ) / (‖x‖ ^ 3 * Real.sqrt ((1 / 20 : ℝ) * ‖x‖ ^ 2 + 19 / 20)) *
            (x 1 * x 1)) =
          (2 * Real.sqrt ((1 / 20 : ℝ) * ‖x‖ ^ 2 + 19 / 20) ^ 2 - (19 / 20 : ℝ)) /
            (‖x‖ * Real.sqrt ((1 / 20 : ℝ) * ‖x‖ ^ 2 + 19 / 20)) := by
        field_simp [hx_pos.ne', hsqrt_pos.ne']
        nlinarith [show ‖x‖ ^ 3 = ‖x‖ * ‖x‖ ^ 2 by ring]
      rw [h_id]
      exact div_pos hnum_pos (mul_pos hx_pos hsqrt_pos)
    exact ⟨by rw [mem_linPos_iff, hdet_val]; norm_num, hdet_val, hsym, htr_pos⟩
  have hS_formula : ∀ x ∈ R.region,
      piolaStress W (deformationGradOn R.region y₁ x) =
        1 - (1 + (19 / 20 : ℝ) * vargaCounterexampleParam) •
          cofactorMatrix (deformationGradOn R.region y₁ x) := by
    intro x hx_reg
    obtain ⟨hF_lin, hF_det, hF_sym, hF_tr⟩ := hgrad_props x hx_reg
    let F := deformationGradOn R.region y₁ x
    have hLF : vargaLinVec F = EuclideanSpace.single 0 (F 0 0 + F 1 1) := by
      ext r; fin_cases r
      · simp [vargaLinVec]
      · simp [vargaLinVec]; linarith
    have hLF_norm : ‖vargaLinVec F‖ = F 0 0 + F 1 1 := by
      rw [hLF, PiLp.norm_single, Real.norm_of_nonneg hF_tr.le]
    have htr_inv : (F 0 0 + F 1 1) * (F 0 0 + F 1 1)⁻¹ = 1 := mul_inv_cancel₀ hF_tr.ne'
    ext i j
    rw [piolaStress_apply, (hasFDerivAt_vargaCounterexampleEnergy hF_lin).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, vargaLinCLM_apply,
      smul_eq_mul, InnerProductSpace.toDual_apply_apply, fderiv_det_finTwo, Matrix.sub_apply,
      Matrix.smul_apply]
    rw [hLF_norm, hLF, hF_det]
    have hL_s : ⟪EuclideanSpace.single (0 : Fin 2) (F 0 0 + F 1 1),
        vargaLinVec (Matrix.single i j 1)⟫_ℝ = (F 0 0 + F 1 1) * (if i = j then 1 else 0) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
        PiLp.single_apply, vargaLinVec, Matrix.single_apply]
      fin_cases i <;> fin_cases j <;> norm_num
    rw [hL_s]
    have hcoeff : vargaCounterexampleParam *
        (1 / 20 - (1 + vargaCounterexampleParam) / vargaCounterexampleParam) =
        -(1 + (19 / 20 : ℝ) * vargaCounterexampleParam) := by
      field_simp [hk_pos.ne']; ring
    rw [hcoeff]
    rcases eq_or_ne i j with rfl | hij
    · simp only [↓reduceIte, mul_one, Matrix.frobInner_eq_sum, Matrix.single, Matrix.of_apply,
        ite_and, Fin.sum_univ_two, cofactorMatrix_apply, Matrix.one_apply_eq]
      fin_cases i <;> simp <;> linear_combination htr_inv
    · simp only [hij, ↓reduceIte, mul_zero, zero_add, Matrix.frobInner_eq_sum, Matrix.single,
        Matrix.of_apply, ite_and, Fin.sum_univ_two, cofactorMatrix_apply, Matrix.one_apply_ne hij]
      fin_cases i <;> fin_cases j <;> simp <;> ring
  have hy₁_eq : IsClassicalEquilibrium W R.region y₁ := by
    rw [isClassicalEquilibrium_iff]
    refine ⟨hy₁_c2.mono (interior_subset.trans hR_sub_U),
      (hy₁_c2.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).mono hR_sub_U,
      fun x hx ↦ (hgrad_props x hx).1, fun x hx ↦ ?_⟩
    have hp := matrixDiv_cofactorMatrix_deformationGradOn_eq_zero
      (hy₁_c2.mono (interior_subset.trans hR_sub_U)) x hx
    ext i
    rw [matrixDiv_apply, PiLp.zero_apply]
    have hp_i := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u i) hp
    rw [matrixDiv_apply, PiLp.zero_apply] at hp_i
    let c₀ : ℝ := 1 + (19 / 20 : ℝ) * vargaCounterexampleParam
    have hev : ∀ j : Fin 2,
        (fun w ↦ piolaStress W (deformationGradOn R.region y₁ w) i j) =ᶠ[𝓝 x]
          fun w ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j -
            c₀ * cofactorMatrix (deformationGradOn R.region y₁ w) i j := by
      intro j
      filter_upwards [isOpen_interior.mem_nhds hx] with w hw
      rw [hS_formula w (interior_subset hw)]
      simp [c₀]
    have hsum_eq : ∑ j : Fin 2,
        fderiv ℝ (fun w ↦ piolaStress W (deformationGradOn R.region y₁ w) i j) x
          (EuclideanSpace.single j 1) =
        -c₀ * ∑ j : Fin 2,
          fderiv ℝ (fun w ↦ cofactorMatrix (deformationGradOn R.region y₁ w) i j) x
            (EuclideanSpace.single j 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(hev j).fderiv_eq]
      have hdiff_c : DifferentiableAt ℝ
          (fun w ↦ cofactorMatrix (deformationGradOn R.region y₁ w) i j) x := by
        have hgrad_cd : ContDiffOn ℝ 1 (deformationGradOn R.region y₁) (interior R.region) := by
          have heq_g : EqOn (deformationGradOn R.region y₁) (Matrix.deformationMatrix y₁)
              (interior R.region) :=
            fun w hw ↦ deformationGradOn_eq_deformationMatrix_of_mem_interior hw
          have hcd1 : ContDiffOn ℝ 1 (Matrix.deformationMatrix y₁) (interior R.region) := by
            intro w hw
            have hf := ((hy₁_c2.mono (interior_subset.trans hR_sub_U)).contDiffAt
              (isOpen_interior.mem_nhds hw)).fderiv_right (m := 1) (by decide)
            let Ψ : (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) →L[ℝ]
                Matrix (Fin 2) (Fin 2) ℝ :=
              LinearMap.toContinuousLinearMap
                { toFun := fun M ↦ Matrix.toEuclideanLin.symm M.toLinearMap
                  map_add' := fun _ _ ↦ by simp
                  map_smul' := fun _ _ ↦ by simp }
            exact (Ψ.contDiff.contDiffAt.comp w hf).contDiffWithinAt.congr
              (fun z _ ↦ by
                change Matrix.deformationMatrix y₁ z =
                  Matrix.toEuclideanLin.symm (fderiv ℝ y₁ z).toLinearMap
                apply Matrix.toEuclideanLin.injective; ext v
                simp [Matrix.deformationMatrix_mulVec])
              (by
                change Matrix.deformationMatrix y₁ w =
                  Matrix.toEuclideanLin.symm (fderiv ℝ y₁ w).toLinearMap
                apply Matrix.toEuclideanLin.injective; ext v
                simp [Matrix.deformationMatrix_mulVec])
          exact hcd1.congr heq_g
        let E (r s : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
          LinearMap.toContinuousLinearMap
            { toFun := fun M ↦ M r s, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        have h_ent : ∀ r s : Fin 2,
            ContDiffOn ℝ 1 (fun w ↦ deformationGradOn R.region y₁ w r s) (interior R.region) :=
          fun r s ↦ (E r s).contDiff.comp_contDiffOn hgrad_cd
        have hcof_cd : ContDiffOn ℝ 1
            (fun w ↦ cofactorMatrix (deformationGradOn R.region y₁ w) i j) (interior R.region) := by
          have heq_c : (fun w ↦ cofactorMatrix (deformationGradOn R.region y₁ w) i j) =
              fun w ↦ (deformationGradOn R.region y₁ w).adjugate j i :=
            funext fun w ↦ cofactorMatrix_apply _ i j
          rw [heq_c]
          fin_cases i <;> fin_cases j <;>
            simp only [Matrix.adjugate_fin_two, Matrix.of_apply]
          · exact h_ent 1 1
          · exact (h_ent 1 0).neg
          · exact (h_ent 0 1).neg
          · exact h_ent 0 0
        exact (hcof_cd.contDiffAt (isOpen_interior.mem_nhds hx)).differentiableAt one_ne_zero
      have hfd1 : HasFDerivAt
          (fun w ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j -
            c₀ * cofactorMatrix (deformationGradOn R.region y₁ w) i j)
          (-c₀ • fderiv ℝ (fun w ↦ cofactorMatrix (deformationGradOn R.region y₁ w) i j) x) x := by
        refine ((hasFDerivAt_const ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j) x).sub
          (hdiff_c.hasFDerivAt.const_mul c₀)).congr_fderiv ?_
        ext v; simp
      rw [hfd1.fderiv]
      simp
    rw [hsum_eq, hp_i, mul_zero]
  have hy₁_D : ∀ x ∈ R.dirichletPart, y₁ x = x := by
    intro x hx
    rw [shellInwardRegion_dirichletPart, mem_sphere_zero_iff_norm] at hx
    simp only [y₁, vargaRadialDeformation_def, hx]
    norm_num
  have hy₁_S : ∀ x ∈ R.tractionPart,
      (piolaStress W (deformationGradOn R.region y₁ x)).toEuclideanLin (R.outwardNormal x) = 0 := by
    intro x hx
    rw [shellInwardRegion_tractionPart] at hx
    have hx_norm : ‖x‖ = 5 := mem_sphere_zero_iff_norm.mp hx
    have hx_reg : x ∈ R.region := by
      rw [shellInwardRegion_region, mem_shellRegionSet_iff, sub_zero, hx_norm]
      norm_num
    rw [shellInwardRegion_outwardNormal_apply, shellNormal_apply, sub_zero, hx_norm]
    norm_num
    rw [hS_formula x hx_reg]
    have hF_eq := hgrad_formula x hx_reg
    dsimp only at hF_eq
    have hcof_mul : (cofactorMatrix (deformationGradOn R.region y₁ x)).toEuclideanLin x =
        ((1 / 5 : ℝ) * Real.sqrt (11 / 5)) • x := by
      have hF_x : (deformationGradOn R.region y₁ x).toEuclideanLin x =
          (1 / (4 * Real.sqrt (11 / 5))) • x := by
        rw [hF_eq]
        apply PiLp.ext; intro i
        simp only [PiLp.smul_apply, smul_eq_mul]
        change (∑ j : Fin 2, ((Real.sqrt ((1 / 20 : ℝ) * ‖x‖ ^ 2 + 19 / 20) / ‖x‖ *
          (if i = j then (1 : ℝ) else 0)) -
          (19 / 20 : ℝ) / (‖x‖ ^ 3 * Real.sqrt ((1 / 20 : ℝ) * ‖x‖ ^ 2 + 19 / 20)) *
            (x i * x j)) * x j) = _
        have hx_sq : x 0 ^ 2 + x 1 ^ 2 = 25 := by
          have : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
          linarith [show ‖x‖ ^ 2 = 25 by rw [hx_norm]; norm_num]
        have hsqrt_pos : 0 < Real.sqrt (11 / 5) := Real.sqrt_pos.mpr (by norm_num)
        have hsq : Real.sqrt (11 / 5) ^ 2 = 11 / 5 := Real.sq_sqrt (by norm_num)
        have hrad : ((5 : ℝ) ^ 2 + 19) / 20 = 11 / 5 := by norm_num
        have hsq_id : Real.sqrt (11 / 5) * Real.sqrt 5 = Real.sqrt 11 := by
          rw [Real.sqrt_div (by norm_num), div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num))]
        fin_cases i <;> simp [Fin.sum_univ_two, hx_norm] <;>
          field_simp [hsqrt_pos.ne'] <;> rw [hrad, hsq]
        · calc x.ofLp 0 * (20 * 5 ^ 2 * (11 / 5) - 19 * x.ofLp 0 ^ 2 + -(19 * x.ofLp 1 ^ 2)) *
                Real.sqrt 11 * 4
              = 2500 * x.ofLp 0 * Real.sqrt 11 := by
                  have : x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 = 25 := hx_sq
                  linear_combination -76 * Real.sqrt 11 * x.ofLp 0 * this
            _ = 20 * 5 ^ 3 * (Real.sqrt (11 / 5) * Real.sqrt 5) * x.ofLp 0 := by rw [hsq_id]; ring
            _ = 20 * 5 ^ 3 * Real.sqrt (11 / 5) * x.ofLp 0 * Real.sqrt 5 := by ring
        · calc x.ofLp 1 * (-(19 * x.ofLp 0 ^ 2) + (20 * 5 ^ 2 * (11 / 5) - 19 * x.ofLp 1 ^ 2)) *
                Real.sqrt 11 * 4
              = 2500 * x.ofLp 1 * Real.sqrt 11 := by
                  have : x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 = 25 := hx_sq
                  linear_combination -76 * Real.sqrt 11 * x.ofLp 1 * this
            _ = 20 * 5 ^ 3 * (Real.sqrt (11 / 5) * Real.sqrt 5) * x.ofLp 1 := by rw [hsq_id]; ring
            _ = 20 * 5 ^ 3 * Real.sqrt (11 / 5) * x.ofLp 1 * Real.sqrt 5 := by ring
      have hF_det := (hgrad_props x hx_reg).2.1
      have hF_sym : (deformationGradOn R.region y₁ x)ᵀ = deformationGradOn R.region y₁ x := by
        ext r s; fin_cases r <;> fin_cases s <;> simp [(hgrad_props x hx_reg).2.2.1]
      have hcof_eq : cofactorMatrix (deformationGradOn R.region y₁ x) *
          deformationGradOn R.region y₁ x = (1 / 20 : ℝ) • 1 := by
        rw [cofactorMatrix_def, Matrix.adjugate_transpose, hF_sym, Matrix.adjugate_mul, hF_det]
      have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M.toEuclideanLin x) hcof_eq
      have hsqrt_pos : 0 < Real.sqrt (11 / 5) := Real.sqrt_pos.mpr (by norm_num)
      have hcof_x : (cofactorMatrix (deformationGradOn R.region y₁ x)).toEuclideanLin
          ((1 / (4 * Real.sqrt (11 / 5))) • x) = (1 / 20 : ℝ) • x := by
        rw [← hF_x]
        apply PiLp.ext; intro i
        have h1i := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp i) h1
        change ((cofactorMatrix (deformationGradOn R.region y₁ x) *
            deformationGradOn R.region y₁ x) *ᵥ x.ofLp) i =
          (((1 / 20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x.ofLp) i at h1i
        rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h1i
        exact h1i
      calc (cofactorMatrix (deformationGradOn R.region y₁ x)).toEuclideanLin x
          = (4 * Real.sqrt (11 / 5)) •
              ((1 / (4 * Real.sqrt (11 / 5))) •
                (cofactorMatrix (deformationGradOn R.region y₁ x)).toEuclideanLin x) := by
              rw [smul_smul]; field_simp [hsqrt_pos.ne']; simp
        _ = (4 * Real.sqrt (11 / 5)) • ((1 / 20 : ℝ) • x) := by
              rw [← map_smul, hcof_x]
        _ = ((1 / 5 : ℝ) * Real.sqrt (11 / 5)) • x := by rw [smul_smul]; ring_nf
    apply PiLp.ext; intro i
    have hi := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp i) hcof_mul
    simp only [PiLp.smul_apply, smul_eq_mul] at hi
    change (cofactorMatrix (deformationGradOn R.region y₁ x) *ᵥ x.ofLp) i =
      ((1 / 5 : ℝ) * Real.sqrt (11 / 5)) * x.ofLp i at hi
    change ((1 - (1 + (19 / 20 : ℝ) * vargaCounterexampleParam) •
        cofactorMatrix (deformationGradOn R.region y₁ x)) *ᵥ x.ofLp) i = 0
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, hi]
    have hcancel : 1 - (1 + (19 / 20 : ℝ) * vargaCounterexampleParam) *
        ((1 / 5 : ℝ) * Real.sqrt (11 / 5)) = 0 := by
      dsimp only [vargaCounterexampleParam]
      have h11 : Real.sqrt (5 / 11) * Real.sqrt (11 / 5) = 1 := by
        rw [← Real.sqrt_mul (by norm_num)]; norm_num
      have hnum1 : (19 / 20 : ℝ) * (20 / 19) = 1 := by norm_num
      calc 1 - (1 + (19 / 20 : ℝ) * ((20 / 19) * (5 * Real.sqrt (5 / 11) - 1))) *
            ((1 / 5 : ℝ) * Real.sqrt (11 / 5))
          = 1 - (1 + ((19 / 20 : ℝ) * (20 / 19)) * (5 * Real.sqrt (5 / 11) - 1)) *
              ((1 / 5 : ℝ) * Real.sqrt (11 / 5)) := by ring
        _ = 1 - (Real.sqrt (5 / 11) * Real.sqrt (11 / 5)) := by rw [hnum1]; ring
        _ = 0 := by rw [h11]; ring
    calc x.ofLp i - (1 + (19 / 20 : ℝ) * vargaCounterexampleParam) *
          (((1 / 5 : ℝ) * Real.sqrt (11 / 5)) * x.ofLp i)
        = (1 - (1 + (19 / 20 : ℝ) * vargaCounterexampleParam) *
            ((1 / 5 : ℝ) * Real.sqrt (11 / 5))) * x.ofLp i := by ring
      _ = 0 := by rw [hcancel, zero_mul]
  have hy₁_A : SolvesProblemA W R 1 y₁ := by
    rw [solvesProblemA_iff]
    refine ⟨hy₁_eq, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [hy₁_D x hx]; ext i; simp
    · rw [hy₁_S x hx, piolaStress_vargaCounterexampleEnergy_one hk_pos]; simp
  have hy₁_B : SolvesProblemB W R 1 y₁ := by
    rw [solvesProblemB_iff]
    refine ⟨hy₁_eq, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [hy₁_D x hx]; ext i; simp
    · rw [hy₁_S x hx, deriv_dilatationEnergy_vargaCounterexampleEnergy_one hk_pos]; simp
  refine ⟨hR_adm, hR_npart, hy₀_A, hy₀_B, hy₁_A, hy₁_B, EuclideanSpace.single 0 5, ?_, ?_⟩
  · rw [shellInwardRegion_region, mem_shellRegionSet_iff, sub_zero, PiLp.norm_single]
    norm_num
  · intro heq
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) heq
    simp only [y₁, y₀, id_eq, vargaRadialDeformation_def, PiLp.norm_single, Real.norm_of_nonneg
      (by norm_num : (0 : ℝ) ≤ 5), PiLp.smul_apply, PiLp.single_apply, smul_eq_mul] at h0
    norm_num at h0
    rw [← Real.sqrt_div (by norm_num)] at h0
    have hsq : Real.sqrt (11 / 5) ^ 2 = 25 := by rw [h0]; norm_num
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq

end Papers.arxiv_2504_09600
