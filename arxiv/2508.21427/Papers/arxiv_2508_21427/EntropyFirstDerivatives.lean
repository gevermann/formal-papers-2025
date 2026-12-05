module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Thein, Hendrik Ranocha,
   "Computing Radially-Symmetric Solutions of the Ultra-Relativistic Euler Equations with
   Entropy-Stable Discontinuous Galerkin Methods", arXiv:2508.21427,
   https://arxiv.org/abs/2508.21427, DOI: https://doi.org/10.1016/j.jcp.2026.114959. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Papers.arxiv_2508_21427.ConservativeSystem
public import Papers.arxiv_2508_21427.FluxAndEntropy

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# First Derivatives of Primitive Variables and Generating Entropy Potential

Formalization of Appendix A (`lines 1775–1819`: `\eqref{eq:aux-pres-der-1}`,
`\eqref{eq:aux-velo-der-1}`, `\eqref{deriv_eta_p}`, `\eqref{deriv_eta_u}`, and
`\eqref{eq:main_field_pot}`) of Ferdinand Thein and Hendrik Ranocha, *Computing
Radially-Symmetric Solutions of the Ultra-Relativistic Euler Equations with Entropy-Stable
Discontinuous Galerkin Methods* (`arXiv:2508.21427`,
`manuscript_thein_ranocha_rev1.tex`).

## Main declarations

* **Auxiliary derivatives of primitive quantities**: `fderiv_consPressure_apply_prim`,
  `consVelocityFDeriv`, `hasFDerivAt_consVelocity`, `fderiv_consVelocity_castSucc_apply`,
  `fderiv_consVelocity_last_apply`, `fderiv_consVelocity_castSucc_prim`,
  `fderiv_consVelocity_last_prim`, `hasFDerivAt_consVelocity_coord`,
  `fderiv_consVelocity_coord_prim`, `hasFDerivAt_consPressure_rpow`,
  `hasFDerivAt_lorentzFactor_space`.
* **Physical entropy partial derivatives and generating potential**:
  `hasDerivAt_physEntropyPrim_pressure`, `deriv_physEntropyPrim_pressure`,
  `hasFDerivAt_physEntropyPrim_velocity`, `fderiv_physEntropyPrim_velocity_single`,
  `physEntropyPotential`, `physEntropyPotential_eq_prim`, `physEntropyPotential_eq`.

## Source correspondence

* `manuscript_thein_ranocha_rev1.tex`, Appendix A
  (`lines 1775–1819`):
  - `lines 1775–1801` (`\eqref{eq:aux-pres-der-1}`, `\eqref{eq:aux-velo-der-1}`):
    `fderiv_consPressure_apply_prim`, `consVelocityFDeriv`, `hasFDerivAt_consVelocity`,
    `fderiv_consVelocity_castSucc_apply`, `fderiv_consVelocity_last_apply`,
    `fderiv_consVelocity_castSucc_prim`, `fderiv_consVelocity_last_prim`.
  - `lines 1803–1819` (`\eqref{deriv_eta_p}`, `\eqref{deriv_eta_u}`,
    `\eqref{eq:main_field_pot}`): `hasDerivAt_physEntropyPrim_pressure`,
    `hasFDerivAt_physEntropyPrim_velocity`, `physEntropyPotential`,
    `physEntropyPotential_eq_prim`, `physEntropyPotential_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_21427

open scoped BigOperators Matrix Topology

/-! ### Private Helpers -/

private noncomputable def coordProj (d : ℕ) (i : Fin (d + 1)) : (Fin (d + 1) → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) i

private lemma hasFDerivAt_inv_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {g' : E →L[ℝ] ℝ} {x : E} (hg : HasFDerivAt g g' x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun y ↦ (g y)⁻¹) (-((g x) ^ 2)⁻¹ • g') x :=
  (hasDerivAt_inv hg0).comp_hasFDerivAt x hg

private lemma fderiv_apply_eq_sum_coords {d : ℕ} {L : (Fin (d + 1) → ℝ) →L[ℝ] ℝ}
    {v : Fin (d + 1) → ℝ} :
    L v = (∑ j : Fin d, L (Pi.single j.castSucc 1) * v j.castSucc) +
      L (Pi.single (Fin.last d) 1) * v (Fin.last d) := by
  have hv : v = (∑ j : Fin d, v j.castSucc • Pi.single j.castSucc (1 : ℝ)) +
      v (Fin.last d) • Pi.single (Fin.last d) (1 : ℝ) := by
    ext i; refine Fin.lastCases ?_ (fun m ↦ ?_) i <;>
      simp [Fin.castSucc_ne_last, Pi.single_apply, Finset.sum_apply]
  conv_lhs => rw [hv]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  · exact mul_comm _ _

private lemma sum_ite_eq_add_mul {d : ℕ} (a : Fin d) (c₁ c₂ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (v : Fin (d + 1) → ℝ) :
    (∑ b : Fin d, ((if a = b then c₁ else 0) + c₂ * u b) * v b.castSucc) =
      c₁ * v a.castSucc + c₂ * ∑ b : Fin d, u b * v b.castSucc := by
  have hsp : ∀ b : Fin d, ((if a = b then c₁ else 0) + c₂ * u b) * v b.castSucc =
      (if b = a then c₁ * v b.castSucc else 0) + c₂ * (u b * v b.castSucc) := fun b ↦ by
    by_cases hba : a = b
    · subst hba; simp; ring
    · simp [hba, Ne.symm hba]; ring
  simp only [hsp, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    ← Finset.mul_sum]


private lemma energyComp_eq_prim {d : ℕ} {w : Fin (d + 1) → ℝ} (hw : w ∈ consAdmissibleSet d) :
    energyComp w = consPressure w * (3 + 4 * ‖consVelocity w‖ ^ 2) := by
  conv_lhs => rw [← primToCons_consPrim hw, energyComp_primToCons]

private lemma castSucc_eq_prim {d : ℕ} {w : Fin (d + 1) → ℝ} (hw : w ∈ consAdmissibleSet d)
    (j : Fin d) :
    w j.castSucc = 4 * consPressure w * consVelocity w j * lorentzFactor (consVelocity w) := by
  conv_lhs => rw [← primToCons_consPrim hw, primToCons_castSucc]

private lemma rpow_three_quarters_div {p : ℝ} (hp : 0 < p) :
    p ^ (3 / 4 : ℝ) / p = p ^ (-(1 / 4 : ℝ)) := by
  rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hp]; norm_num


/-! ### 1. First Derivatives of Primitive Variables and Entropy Potential -/

/-- Fréchet derivative of `lorentzFactor` on `EuclideanSpace ℝ (Fin d)`. -/
theorem hasFDerivAt_lorentzFactor_space {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (lorentzFactor (d := d)) ((lorentzFactor u)⁻¹ • innerSL ℝ u) u := by
  have hpos : 0 < 1 + ‖u‖ ^ 2 := by positivity
  have hsq : HasFDerivAt (fun u' : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖u'‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ u) u :=
    ((hasFDerivAt_const (1 : ℝ) u).add (hasStrictFDerivAt_norm_sq u).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp)
  refine ((hsq.sqrt hpos.ne').congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u' ↦ (lorentzFactor_apply u').symm)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [lorentzFactor_apply]; ring

/-- Fréchet differentiability of `w ↦ (consPressure w) ^ q` on `consAdmissibleSet d`. -/
theorem hasFDerivAt_consPressure_rpow {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) (q : ℝ) : HasFDerivAt (fun w' ↦ (consPressure w') ^ q)
      ((q * (consPressure w) ^ (q - 1)) • fderiv ℝ (consPressure (d := d)) w) w := by
  have hp_f := hasFDerivAt_consPressure hw
  have h1 := hp_f.rpow_const (p := q) (Or.inl (consPressure_pos_of_mem hw).ne')
  rwa [← hp_f.fderiv] at h1

section FirstDerivatives

/-- Primitive-variable form `\eqref{eq:aux-pres-der-1}` of `fderiv ℝ consPressure` on
`consAdmissibleSet d`. -/
theorem fderiv_consPressure_apply_prim {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) (v : Fin (d + 1) → ℝ) :
    fderiv ℝ (consPressure (d := d)) w v =
      (∑ j : Fin d,
        (-2 * consVelocity w j * lorentzFactor (consVelocity w) /
          (3 + 2 * ‖consVelocity w‖ ^ 2)) * v j.castSucc) +
        ((1 + 2 * ‖consVelocity w‖ ^ 2) / (3 + 2 * ‖consVelocity w‖ ^ 2)) *
          v (Fin.last d) := by
  have hp := consPressure_pos_of_mem hw
  have hE := energyComp_eq_prim hw
  have hden : 3 + 2 * ‖consVelocity w‖ ^ 2 ≠ 0 := by positivity
  have hE3p : energyComp w + 3 * consPressure w =
      2 * consPressure w * (3 + 2 * ‖consVelocity w‖ ^ 2) := by rw [hE]; ring
  rw [(hasFDerivAt_consPressure hw).fderiv]
  simp only [Fin.sum_univ_castSucc, add_apply, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Fin.lastCases_castSucc, Fin.lastCases_last]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [castSucc_eq_prim hw j, hE3p]; field_simp [hp.ne', hden]; ring
  · rw [hE3p, hE]; field_simp [hp.ne', hden]; ring

/-- Fréchet derivative operator `\eqref{eq:aux-velo-der-1}` of `consVelocity` at `w`. -/
noncomputable def consVelocityFDeriv {d : ℕ} (w : Fin (d + 1) → ℝ) :
    (Fin (d + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (Real.sqrt (4 * consPressure w * (energyComp w + consPressure w)))⁻¹ •
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun j ↦
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) j.castSucc)) +
    (∑ j : Fin d,
      ((1 / 2 : ℝ) * (w j.castSucc * (energyComp w + 2 * consPressure w)) /
        (consPressure w * (energyComp w + consPressure w) * (energyComp w + 3 * consPressure w))) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) j.castSucc).smulRight
          (consVelocity w)) -
    ((1 / 2 : ℝ) * ((energyComp w + consPressure w) /
      (consPressure w * (energyComp w + 3 * consPressure w)))) •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)).smulRight
        (consVelocity w)

theorem consVelocityFDeriv_def {d : ℕ} : (consVelocityFDeriv (d := d)) = fun w ↦
    (Real.sqrt (4 * consPressure w * (energyComp w + consPressure w)))⁻¹ •
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun j ↦
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) j.castSucc)) +
      (∑ j : Fin d, ((1 / 2 : ℝ) * (w j.castSucc * (energyComp w + 2 * consPressure w)) /
          (consPressure w * (energyComp w + consPressure w) *
            (energyComp w + 3 * consPressure w))) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) j.castSucc).smulRight
            (consVelocity w)) -
      ((1 / 2 : ℝ) * ((energyComp w + consPressure w) /
        (consPressure w * (energyComp w + 3 * consPressure w)))) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)).smulRight
          (consVelocity w) := rfl

private lemma alg_consVelocity_eval {p E s m vi vL S : ℝ}
    (hp : p ≠ 0) (hEp : E + p ≠ 0) (hE3p : E + 3 * p ≠ 0) (hs0 : s ≠ 0)
    (hs2 : s ^ 2 = 4 * p * (E + p)) :
    s⁻¹ * vi + -(s ^ 2)⁻¹ * (1 / (2 * s) *
      (4 * (E + 2 * p) * (-S / (E + 3 * p) + (E - p) / (E + 3 * p) * vL) + 4 * p * vL)) * m =
      s⁻¹ * vi + 1 / 2 * (E + 2 * p) / (p * (E + p) * (E + 3 * p)) * (s⁻¹ * m) * S -
        1 / 2 * ((E + p) / (p * (E + 3 * p))) * (vL * (s⁻¹ * m)) := by
  set D := E + 3 * p
  field_simp [hp, hEp, hE3p, hs0]; dsimp [D]; ring_nf; simp only [hs2]; ring

private lemma toLp_comp_pi_apply {d : ℕ} (f : Fin d → ℝ) (i : Fin d) :
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap f) i =
      f i := rfl

/-- Fréchet differentiability of `consVelocity` on `consAdmissibleSet d`. -/
theorem hasFDerivAt_consVelocity {d : ℕ} {w : Fin (d + 1) → ℝ} (hw : w ∈ consAdmissibleSet d) :
    HasFDerivAt (consVelocity (d := d)) (consVelocityFDeriv w) w := by
  have hp := consPressure_pos_of_mem hw
  have hEp := energyComp_add_consPressure_pos_of_mem hw
  have hrad_pos : 0 < 4 * consPressure w * (energyComp w + consPressure w) := by positivity
  have hs_pos : 0 < Real.sqrt (4 * consPressure w * (energyComp w + consPressure w)) :=
    Real.sqrt_pos.mpr hrad_pos
  have hE3p : 0 < energyComp w + 3 * consPressure w := by
    have := energyComp_pos_of_mem_consAdmissibleSet hw; positivity
  let hp_f := hasFDerivAt_consPressure hw
  let hE_f : HasFDerivAt (energyComp (d := d)) (coordProj d (Fin.last d)) w :=
    (coordProj d (Fin.last d)).hasFDerivAt
  let hmom_map : (Fin (d + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun j ↦ coordProj d j.castSucc)
  have hmom : HasFDerivAt (momentumVec (d := d)) hmom_map w := by
    have heq : (momentumVec (d := d)) = fun w' ↦ hmom_map w' := by
      ext w' j; exact (momentumVec_apply w' j).symm ▸ rfl
    rw [heq]; exact hmom_map.hasFDerivAt
  have hrad : HasFDerivAt (fun w' ↦ 4 * consPressure w' * (energyComp w' + consPressure w'))
      ((4 * (energyComp w + 2 * consPressure w)) • fderiv ℝ (consPressure (d := d)) w +
        (4 * consPressure w) • coordProj d (Fin.last d)) w := by
    refine ((hp_f.const_mul (4 : ℝ)).mul (hE_f.add hp_f)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [add_apply, smul_apply, smul_eq_mul, hp_f.fderiv, Pi.add_apply]; ring
  have hvel := ((hasFDerivAt_inv_comp (hrad.sqrt hrad_pos.ne') hs_pos.ne').smul
    hmom).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w' ↦ (consVelocity_apply w').symm)
  refine hvel.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  ext i
  simp only [consVelocityFDeriv, sub_apply, add_apply, smul_apply, sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hmom_map, coordProj,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_pi', toLp_comp_pi_apply,
    momentumVec_apply, WithLp.ofLp_sum, Finset.sum_apply]
  rw [hp_f.fderiv]
  simp only [Fin.sum_univ_castSucc, add_apply, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Fin.lastCases_castSucc, Fin.lastCases_last]
  rw [show (∑ j : Fin d, -w j.castSucc / (energyComp w + 3 * consPressure w) * v j.castSucc) =
      -(∑ j : Fin d, w j.castSucc * v j.castSucc) / (energyComp w + 3 * consPressure w) from by
    rw [Finset.sum_congr rfl fun j _ ↦ show -w j.castSucc / (energyComp w + 3 * consPressure w) *
      v j.castSucc = -(w j.castSucc * v j.castSucc) / (energyComp w + 3 * consPressure w) by ring,
      ← Finset.sum_div, Finset.sum_neg_distrib]]
  rw [show (∑ j : Fin d, 1 / 2 * (w j.castSucc * (energyComp w + 2 * consPressure w)) /
      (consPressure w * (energyComp w + consPressure w) * (energyComp w + 3 * consPressure w)) *
      (v j.castSucc * consVelocity w i)) = 1 / 2 * (energyComp w + 2 * consPressure w) /
      (consPressure w * (energyComp w + consPressure w) * (energyComp w + 3 * consPressure w)) *
      consVelocity w i * (∑ j : Fin d, w j.castSucc * v j.castSucc) from by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
  rw [show consVelocity w i = (Real.sqrt (4 * consPressure w *
      (energyComp w + consPressure w)))⁻¹ * w i.castSucc from
    by rw [consVelocity_apply, PiLp.smul_apply, smul_eq_mul, momentumVec_apply]]
  exact alg_consVelocity_eval hp.ne' hEp.ne' hE3p.ne' hs_pos.ne' (Real.sq_sqrt hrad_pos.le)

/-- Spatial conservative partial derivative `\eqref{eq:aux-velo-der-1}` of `consVelocity` on
`consAdmissibleSet d`. -/
theorem fderiv_consVelocity_castSucc_apply {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) (i j : Fin d) :
    fderiv ℝ (consVelocity (d := d)) w (Pi.single j.castSucc 1) i =
      (if i = j then
        (Real.sqrt (4 * consPressure w * (energyComp w + consPressure w)))⁻¹ else 0) +
        (1 / 2 : ℝ) * (consVelocity w i / consPressure w) *
          (w j.castSucc * (energyComp w + 2 * consPressure w) /
            ((energyComp w + consPressure w) * (energyComp w + 3 * consPressure w))) := by
  have hp := consPressure_pos_of_mem hw
  have hEp := energyComp_add_consPressure_pos_of_mem hw
  have hE3p : energyComp w + 3 * consPressure w ≠ 0 := by
    have := energyComp_pos_of_mem_consAdmissibleSet hw; positivity
  rw [(hasFDerivAt_consVelocity hw).fderiv]
  simp only [consVelocityFDeriv, sub_apply, add_apply, smul_apply, sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_pi', toLp_comp_pi_apply, Pi.single_apply, Fin.castSucc_inj,
    (Fin.castSucc_ne_last j).symm, ↓reduceIte, WithLp.ofLp_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte, one_mul, mul_ite, mul_one, mul_zero]
    field_simp [hp.ne', hEp.ne', hE3p]; ring
  · intro m _ hmj; simp [hmj]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Energy conservative partial derivative `\eqref{eq:aux-velo-der-1}` of `consVelocity` on
`consAdmissibleSet d`. -/
theorem fderiv_consVelocity_last_apply {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) (i : Fin d) :
    fderiv ℝ (consVelocity (d := d)) w (Pi.single (Fin.last d) 1) i =
      -(1 / 2 : ℝ) * (consVelocity w i / consPressure w) *
        ((energyComp w + consPressure w) / (energyComp w + 3 * consPressure w)) := by
  have hp := consPressure_pos_of_mem hw
  have hE3p : energyComp w + 3 * consPressure w ≠ 0 := by
    have := energyComp_pos_of_mem_consAdmissibleSet hw; positivity
  rw [(hasFDerivAt_consVelocity hw).fderiv]
  simp only [consVelocityFDeriv, sub_apply, add_apply, smul_apply, sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_pi', toLp_comp_pi_apply, Pi.single_apply, Fin.castSucc_ne_last,
    ↓reduceIte, zero_mul, mul_zero, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_const_zero]
  field_simp [hp.ne', hE3p]; ring

private lemma alg_consVelocity_castSucc_prim {p Γ r ui uj : ℝ}
    (hp : p ≠ 0) (hΓ : Γ ≠ 0) (hD : 3 + 2 * r ≠ 0) (hΓsq : Γ ^ 2 = 1 + r) :
    (1 / 2 : ℝ) * (ui / p) * (4 * p * uj * Γ * (p * (3 + 4 * r) + 2 * p) /
        ((p * (3 + 4 * r) + p) * (p * (3 + 4 * r) + 3 * p))) =
      ui * uj / (4 * p) * ((5 + 4 * r) / (Γ * (3 + 2 * r))) := by
  rw [show p * (3 + 4 * r) + p = 4 * p * Γ ^ 2 by rw [hΓsq]; ring,
    show p * (3 + 4 * r) + 3 * p = 2 * p * (3 + 2 * r) by ring]
  field_simp [hp, hΓ, hD]; ring

/-- Spatial primitive-variable partial derivative `\eqref{eq:aux-velo-der-1}` of `consVelocity`. -/
theorem fderiv_consVelocity_castSucc_prim {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) (i j : Fin d) :
    fderiv ℝ (consVelocity (d := d)) w (Pi.single j.castSucc 1) i =
      (if i = j then (4 * consPressure w * lorentzFactor (consVelocity w))⁻¹ else 0) +
        consVelocity w i * consVelocity w j / (4 * consPressure w) *
          ((5 + 4 * ‖consVelocity w‖ ^ 2) /
            (lorentzFactor (consVelocity w) * (3 + 2 * ‖consVelocity w‖ ^ 2))) := by
  have hp := consPressure_pos_of_mem hw
  have hΓ := lorentzFactor_pos (consVelocity w)
  have hE := energyComp_eq_prim hw
  have hrad : Real.sqrt (4 * consPressure w * (energyComp w + consPressure w)) =
      4 * consPressure w * lorentzFactor (consVelocity w) := by
    rw [hE, show 4 * consPressure w * (consPressure w * (3 + 4 * ‖consVelocity w‖ ^ 2) +
        consPressure w) = (4 * consPressure w) ^ 2 * (1 + ‖consVelocity w‖ ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), ← lorentzFactor_apply]
  have hden : 3 + 2 * ‖consVelocity w‖ ^ 2 ≠ 0 := by positivity
  rw [fderiv_consVelocity_castSucc_apply hw i j, hrad, castSucc_eq_prim hw j, hE,
    alg_consVelocity_castSucc_prim hp.ne' hΓ.ne' hden (lorentzFactor_sq (consVelocity w))]

/-- Energy primitive-variable partial derivative `\eqref{eq:aux-velo-der-1}` of `consVelocity`. -/
theorem fderiv_consVelocity_last_prim {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) (i : Fin d) :
    fderiv ℝ (consVelocity (d := d)) w (Pi.single (Fin.last d) 1) i =
      -(consVelocity w i / consPressure w) *
        ((1 + ‖consVelocity w‖ ^ 2) / (3 + 2 * ‖consVelocity w‖ ^ 2)) := by
  have hp := consPressure_pos_of_mem hw
  have hden : 3 + 2 * ‖consVelocity w‖ ^ 2 ≠ 0 := by positivity
  rw [fderiv_consVelocity_last_apply hw i, energyComp_eq_prim hw]
  field_simp [hp.ne', hden]; ring

/-- Fréchet differentiability of coordinate `w ↦ consVelocity w a` on `consAdmissibleSet d`.
-/
theorem hasFDerivAt_consVelocity_coord {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) (a : Fin d) :
    HasFDerivAt (fun w' ↦ consVelocity w' a)
      ((PiLp.proj 2 (fun _ : Fin d ↦ ℝ) a).comp (consVelocityFDeriv w)) w :=
  ((PiLp.proj 2 (fun _ : Fin d ↦ ℝ) a).hasFDerivAt.comp w
    (hasFDerivAt_consVelocity hw)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Primitive-variable directional derivative formula for `consVelocity w a` on
`consAdmissibleSet d`. -/
theorem fderiv_consVelocity_coord_prim {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) (a : Fin d) (v : Fin (d + 1) → ℝ) :
    ((PiLp.proj 2 (fun _ : Fin d ↦ ℝ) a).comp (consVelocityFDeriv w)) v =
      (4 * consPressure w * lorentzFactor (consVelocity w))⁻¹ * v a.castSucc +
        (consVelocity w a * (5 + 4 * ‖consVelocity w‖ ^ 2) /
          (4 * consPressure w * lorentzFactor (consVelocity w) *
            (3 + 2 * ‖consVelocity w‖ ^ 2))) *
          (∑ b : Fin d, consVelocity w b * v b.castSucc) -
        (consVelocity w a * (1 + ‖consVelocity w‖ ^ 2) /
          (consPressure w * (3 + 2 * ‖consVelocity w‖ ^ 2))) * v (Fin.last d) := by
  have hp := consPressure_pos_of_mem hw
  have hΓ := lorentzFactor_pos (consVelocity w)
  have hD : 3 + 2 * ‖consVelocity w‖ ^ 2 ≠ 0 := by positivity
  have hcomp := (hasFDerivAt_consVelocity_coord hw a).fderiv
  have hvel := (hasFDerivAt_consVelocity hw).fderiv
  have hsingle : ∀ j : Fin (d + 1),
      fderiv ℝ (fun w' ↦ consVelocity w' a) w (Pi.single j 1) =
        fderiv ℝ (consVelocity (d := d)) w (Pi.single j 1) a := fun j ↦ by
    rw [hcomp, hvel]; rfl
  rw [show ((PiLp.proj 2 (fun _ : Fin d ↦ ℝ) a).comp (consVelocityFDeriv w)) v =
      fderiv ℝ (fun w' ↦ consVelocity w' a) w v by rw [hcomp], fderiv_apply_eq_sum_coords]
  simp_rw [hsingle, fderiv_consVelocity_castSucc_prim hw a, fderiv_consVelocity_last_prim hw a]
  rw [show (∑ b : Fin d, ((if a = b then (4 * consPressure w * lorentzFactor (consVelocity w))⁻¹
        else 0) + consVelocity w a * consVelocity w b / (4 * consPressure w) *
        ((5 + 4 * ‖consVelocity w‖ ^ 2) / (lorentzFactor (consVelocity w) *
          (3 + 2 * ‖consVelocity w‖ ^ 2)))) * v b.castSucc) =
      ∑ b : Fin d, ((if a = b then (4 * consPressure w * lorentzFactor (consVelocity w))⁻¹
        else 0) + (consVelocity w a * (5 + 4 * ‖consVelocity w‖ ^ 2) /
          (4 * consPressure w * lorentzFactor (consVelocity w) *
            (3 + 2 * ‖consVelocity w‖ ^ 2))) * consVelocity w b) * v b.castSucc from
    Finset.sum_congr rfl fun b _ ↦ by field_simp [hp.ne', hΓ.ne', hD]]
  rw [sum_ite_eq_add_mul]; field_simp [hp.ne', hΓ.ne', hD]; ring

/-- Pressure derivative `\eqref{deriv_eta_p}` of `physEntropyPrim` for `0 < p`. -/
theorem hasDerivAt_physEntropyPrim_pressure {d : ℕ} {p : ℝ} (hp : 0 < p)
    (u : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun p' ↦ physEntropyPrim p' u)
      ((3 / 4 : ℝ) * p ^ (-(1 / 4 : ℝ)) * lorentzFactor u) p := by
  have hrpow : HasDerivAt (fun p' : ℝ ↦ p' ^ (3 / 4 : ℝ))
      ((3 / 4 : ℝ) * p ^ (-(1 / 4 : ℝ))) p :=
    ((hasDerivAt_id p).rpow_const (p := (3 / 4 : ℝ)) (Or.inl hp.ne')).congr_deriv (by norm_num)
  exact (hrpow.mul_const (lorentzFactor u)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p' ↦ (physEntropyPrim_apply p' u).symm)

/-- Derivative formula `\eqref{deriv_eta_p}`: `∂η/∂p = (3/4) η / p`. -/
theorem deriv_physEntropyPrim_pressure {d : ℕ} {p : ℝ} (hp : 0 < p)
    (u : EuclideanSpace ℝ (Fin d)) :
    deriv (fun p' ↦ physEntropyPrim p' u) p = (3 / 4 : ℝ) * (physEntropyPrim p u / p) := by
  rw [(hasDerivAt_physEntropyPrim_pressure hp u).deriv, physEntropyPrim_apply,
    show (3 / 4 : ℝ) * (p ^ (3 / 4 : ℝ) * lorentzFactor u / p) =
      (3 / 4 : ℝ) * (p ^ (3 / 4 : ℝ) / p) * lorentzFactor u by ring, rpow_three_quarters_div hp]

/-- Velocity Fréchet derivative `\eqref{deriv_eta_u}` of `physEntropyPrim`. -/
theorem hasFDerivAt_physEntropyPrim_velocity {d : ℕ} (p : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun u' ↦ physEntropyPrim p u')
      ((p ^ (3 / 4 : ℝ) / lorentzFactor u) • innerSL ℝ u) u := by
  have hmul := (hasFDerivAt_lorentzFactor_space u).const_mul (p ^ (3 / 4 : ℝ))
  refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u' ↦
    (physEntropyPrim_apply p u').symm)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [smul_apply, smul_eq_mul]; ring

/-- Coordinate form `\eqref{deriv_eta_u}`: `∂η/∂u_i = η u_i / (1 + ‖u‖²)`. -/
theorem fderiv_physEntropyPrim_velocity_single {d : ℕ} (p : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    fderiv ℝ (fun u' ↦ physEntropyPrim p u') u (EuclideanSpace.single i 1) =
      physEntropyPrim p u * (u i / (1 + ‖u‖ ^ 2)) := by
  have hΓ := lorentzFactor_pos u
  rw [(hasFDerivAt_physEntropyPrim_velocity p u).fderiv, smul_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real, smul_eq_mul,
    physEntropyPrim_apply, ← lorentzFactor_sq u]
  field_simp [hΓ.ne']

/-- Entropy potential (generating potential) `\eqref{eq:main_field_pot}`:
`φ(w) = h(w) ⬝ᵥ w - η(w)`. -/
noncomputable def physEntropyPotential {d : ℕ} (w : Fin (d + 1) → ℝ) : ℝ :=
  physEntropyVars w ⬝ᵥ w - physEntropy w
theorem physEntropyPotential_def {d : ℕ} :
    (physEntropyPotential (d := d)) = fun w ↦ physEntropyVars w ⬝ᵥ w - physEntropy w := rfl
@[simp, grind =] theorem physEntropyPotential_apply {d : ℕ} (w : Fin (d + 1) → ℝ) :
    physEntropyPotential w = physEntropyVars w ⬝ᵥ w - physEntropy w := rfl

/-- Derivative form `φ(w) = Dη(w)(w) - η(w)` on `consAdmissibleSet d`. -/
theorem physEntropyPotential_eq_fderiv {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) :
    physEntropyPotential w = fderiv ℝ (physEntropy (d := d)) w w - physEntropy w := by
  rw [physEntropyPotential_apply, fderiv_physEntropy hw w]

/-- Primitive-variable identity `\eqref{eq:main_field_pot}`:
`φ(w(p, u)) = -(1/4) η(p, u)` for `0 < p`. -/
theorem physEntropyPotential_eq_prim {d : ℕ} {p : ℝ} (hp : 0 < p)
    (u : EuclideanSpace ℝ (Fin d)) :
    physEntropyPotential (primToCons p u) = -(1 / 4 : ℝ) * physEntropyPrim p u := by
  have hp34 : p ^ (-(1 / 4 : ℝ)) * p = p ^ (3 / 4 : ℝ) := by
    nth_rw 2 [← Real.rpow_one p]; rw [← Real.rpow_add hp]; norm_num
  rw [physEntropyPotential_apply, physEntropyVars_primToCons hp, physEntropy_primToCons hp,
    dotProduct, Fin.sum_univ_castSucc]
  simp only [physEntropyVarsPrim_castSucc_eq hp, physEntropyVarsPrim_last_eq hp,
    primToCons_castSucc, primToCons_last, physEntropyPrim_apply]
  rw [show (∑ j : Fin d, -(1 / 4 : ℝ) * p ^ (-(1 / 4 : ℝ)) * u j *
        (4 * p * u j * lorentzFactor u)) =
      ∑ j : Fin d, -(p ^ (3 / 4 : ℝ) * lorentzFactor u) * (u j) ^ 2 from
    Finset.sum_congr rfl fun j _ ↦ by
      rw [show -(1 / 4 : ℝ) * p ^ (-(1 / 4 : ℝ)) * u j * (4 * p * u j * lorentzFactor u) =
        -(p ^ (-(1 / 4 : ℝ)) * p * lorentzFactor u) * (u j) ^ 2 by ring, hp34]]
  rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq, show (1 / 4 : ℝ) * p ^ (-(1 / 4 : ℝ)) *
    lorentzFactor u * (p * (3 + 4 * ‖u‖ ^ 2)) = (1 / 4 : ℝ) * (p ^ (-(1 / 4 : ℝ)) * p) *
      lorentzFactor u * (3 + 4 * ‖u‖ ^ 2) by ring, hp34]
  ring

/-- Closed-form entropy potential `\eqref{eq:main_field_pot}` on `consAdmissibleSet d`:
`φ(w) = -(1/4) η(w)`. -/
theorem physEntropyPotential_eq {d : ℕ} {w : Fin (d + 1) → ℝ} (hw : w ∈ consAdmissibleSet d) :
    physEntropyPotential w = -(1 / 4 : ℝ) * physEntropy w := by
  have h1 := physEntropyPotential_eq_prim (consPressure_pos_of_mem hw) (consVelocity w)
  rw [primToCons_consPrim hw] at h1; simpa [physEntropy_apply] using h1

end FirstDerivatives

end Papers.arxiv_2508_21427
