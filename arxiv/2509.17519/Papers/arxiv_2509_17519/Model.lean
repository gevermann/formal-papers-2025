module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruqaya Hussein, Sergey Kryzhevich, Khosro
   Tajbakhsh, "Residual fertility and delay in sterile insect population dynamics",
   arXiv:2509.17519v1, https://arxiv.org/abs/2509.17519. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2509_17519.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Linearization, Continuity, Remainder Bounds, and Taylor Expansions of the SIT Model

Verification of the shifted constant-term identities, exact Fréchet derivatives of the delayed and
non-delayed vector fields `sitField` and `sitOdeField`, continuity on the nonnegative orthant,
superlinear remainder bounds around arbitrary reference states, and the exact fourth-order rational
Taylor expansions from Section 2 and Appendix A of the source paper.

## Main declarations

* **Shifted constant terms**: `Papers.arxiv_2509_17519.coeffA1_eq_sitOdeField_zero`,
  `Papers.arxiv_2509_17519.coeffB8_eq_sitOdeField_one`,
  `Papers.arxiv_2509_17519.coeffC1_eq_sitOdeField_two`.
* **Linearization, continuity & remainder**: `Papers.arxiv_2509_17519.hasFDerivAt_sitField`,
  `Papers.arxiv_2509_17519.hasFDerivAt_sitOdeField`, `Papers.arxiv_2509_17519.sitRem`,
  `Papers.arxiv_2509_17519.sitRem_def`, `Papers.arxiv_2509_17519.sitRem_zero_zero`,
  `Papers.arxiv_2509_17519.sitField_shift_rem`,
  `Papers.arxiv_2509_17519.continuousOn_sitField`,
  `Papers.arxiv_2509_17519.continuousOn_sitField_nonneg`,
  `Papers.arxiv_2509_17519.exists_norm_sitRem_le`.
* **Exact fourth-order rational Taylor expansions**:
  `Papers.arxiv_2509_17519.sitField_zero_shift_w`,
  `Papers.arxiv_2509_17519.sitField_zero_shift_g`,
  `Papers.arxiv_2509_17519.sitField_zero_shift_sDelay`,
  `Papers.arxiv_2509_17519.sitField_one_shift`,
  `Papers.arxiv_2509_17519.sitField_two_shift_w`,
  `Papers.arxiv_2509_17519.sitField_two_shift_g`,
  `Papers.arxiv_2509_17519.sitField_two_shift_wDelay`.

## Source correspondence

References to Ruqaya Hussein, Sergey Kryzhevich, and Khosro Tajbakhsh, *Residual fertility and
delay in sterile insect population dynamics* (arXiv:2509.17519v1):
- Section 2, eq. `\label{2.2}` and Appendix `\label{app1}`: `coeffA1_eq_sitOdeField_zero`,
  `coeffB8_eq_sitOdeField_one`, `coeffC1_eq_sitOdeField_two`, `sitField_zero_shift_w`,
  `sitField_zero_shift_g`, `sitField_zero_shift_sDelay`, `sitField_one_shift`,
  `sitField_two_shift_w`, `sitField_two_shift_g`, `sitField_two_shift_wDelay`.
- Section 2, eq. `\label{2.4}`: `hasFDerivAt_sitField`, `hasFDerivAt_sitOdeField`, `sitRem`,
  `sitField_shift_rem`, `exists_norm_sitRem_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_17519

noncomputable section

section ExpansionIdentities

/-- Constant term `a₁` equals the wild-population component of `sitOdeField p e`. -/
theorem coeffA1_eq_sitOdeField_zero (p : Parameters) (e : Fin 3 → ℝ) :
    coeffA1 p e = sitOdeField p e 0 := by
  rw [coeffA1_def, sitOdeField_zero]
  ring

/-- Constant term `b₈` equals the sterile-population component of `sitOdeField p e`. -/
theorem coeffB8_eq_sitOdeField_one (p : Parameters) (e : Fin 3 → ℝ) :
    coeffB8 p e = sitOdeField p e 1 := by
  rw [coeffB8_def, sitOdeField_one]
  ring

/-- Constant term `c₁` equals the non-sterile-population component of `sitOdeField p e`. -/
theorem coeffC1_eq_sitOdeField_two (p : Parameters) (e : Fin 3 → ℝ) :
    coeffC1 p e = sitOdeField p e 2 := by
  rw [coeffC1_def, sitOdeField_two]
  ring

end ExpansionIdentities

section Linearization

open scoped Matrix

private lemma hasFDerivAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y)
      ((g x)⁻¹ • f' - (f x / g x ^ 2) • g') x := by
  have hinv : HasFDerivAt (fun y ↦ (g y)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(g x ^ 2)⁻¹)).comp g') x :=
    (hasFDerivAt_inv hg0).comp x hg
  have hmul := hf.mul hinv
  convert hmul using 1
  · ext y; exact div_eq_mul_inv (f y) (g y)
  · ext v
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    ring

private lemma hasFDerivAt_proj_fst (i : Fin 3) (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    HasFDerivAt (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ y.1 i)
      ((ContinuousLinearMap.proj (R := ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))) x :=
  ((ContinuousLinearMap.proj (R := ℝ) i).comp
    (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))).hasFDerivAt

private lemma hasFDerivAt_proj_snd (i : Fin 3) (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    HasFDerivAt (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ y.2 i)
      ((ContinuousLinearMap.proj (R := ℝ) i).comp
        (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))) x :=
  ((ContinuousLinearMap.proj (R := ℝ) i).comp
    (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))).hasFDerivAt

private lemma hasFDerivAt_sitField_coord (p : Parameters) (e : Fin 3 → ℝ) (i : Fin 3)
    {f : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ} {f' : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ}
    (hf : HasFDerivAt f f' (e, e))
    (hfeq : ∀ u v, sitField p u v i = f (u, v))
    (hf' : ∀ du dv : Fin 3 → ℝ,
      sitJac0 p e i 0 * du 0 + sitJac0 p e i 1 * du 1 + sitJac0 p e i 2 * du 2 +
        (sitJac1 p e i 0 * dv 0 + sitJac1 p e i 1 * dv 1 + sitJac1 p e i 2 * dv 2) =
      f' (du, dv)) :
    HasFDerivAt (fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ sitField p x.1 x.2 i)
      ((ContinuousLinearMap.proj (R := ℝ) i).comp
        ((sitJac0 p e).mulVecLin.toContinuousLinearMap.comp
            (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)) +
          (sitJac1 p e).mulVecLin.toContinuousLinearMap.comp
            (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)))) (e, e) := by
  have hfun : (fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ sitField p x.1 x.2 i) = f := by
    ext ⟨u, v⟩; exact hfeq u v
  have hderiv :
      (ContinuousLinearMap.proj (R := ℝ) i).comp
        ((sitJac0 p e).mulVecLin.toContinuousLinearMap.comp
            (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)) +
          (sitJac1 p e).mulVecLin.toContinuousLinearMap.comp
            (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))) = f' := by
    apply ContinuousLinearMap.ext
    rintro ⟨du, dv⟩
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hf' du dv
  rw [hfun, hderiv]
  exact hf

private lemma hasFDerivAt_sitField_zero (p : Parameters) {e : Fin 3 → ℝ}
    (hD : 1 + e 0 + e 1 + e 2 ≠ 0) :
    HasFDerivAt (fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ sitField p x.1 x.2 0)
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).comp
        ((sitJac0 p e).mulVecLin.toContinuousLinearMap.comp
            (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)) +
          (sitJac1 p e).mulVecLin.toContinuousLinearMap.comp
            (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)))) (e, e) := by
  have hu0 := hasFDerivAt_proj_fst 0 (e, e)
  have hu1 := hasFDerivAt_proj_fst 1 (e, e)
  have hv2 := hasFDerivAt_proj_snd 2 (e, e)
  have hsum := (hu0.add hu1).add hv2
  have hden := (hasFDerivAt_const (1 : ℝ) (e, e)).add hsum
  have hD' : ((fun _ : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ (1 : ℝ)) +
      ((fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ y.1 0) +
        (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ y.1 1) +
        (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ y.2 2))) (e, e) ≠ 0 := by
    simpa [add_assoc] using hD
  have hfrac := hasFDerivAt_div_real ((hu0.const_mul p.a).add (hv2.const_mul p.r)) hden hD'
  refine hasFDerivAt_sitField_coord p e 0 ((hfrac.sub (hsum.const_mul p.ξ₁)).mul hu0)
    (fun u v ↦ by simp [sitField_zero, add_assoc]) (fun du dv ↦ ?_)
  simp [coeffA2_def, coeffA3_def, coeffA4_def, ← add_assoc]
  field_simp [hD]
  ring

private lemma hasFDerivAt_sitField_one (p : Parameters) {e : Fin 3 → ℝ}
    (hD1 : 1 + e 0 ≠ 0) :
    HasFDerivAt (fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ sitField p x.1 x.2 1)
      ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).comp
        ((sitJac0 p e).mulVecLin.toContinuousLinearMap.comp
            (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)) +
          (sitJac1 p e).mulVecLin.toContinuousLinearMap.comp
            (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)))) (e, e) := by
  have hu0 := hasFDerivAt_proj_fst 0 (e, e)
  have hu1 := hasFDerivAt_proj_fst 1 (e, e)
  have hu2 := hasFDerivAt_proj_fst 2 (e, e)
  have hfrac := hasFDerivAt_div_real (hu0.const_mul p.b)
    ((hasFDerivAt_const (1 : ℝ) (e, e)).add hu0) hD1
  have hsum := (hu0.add hu1).add hu2
  refine hasFDerivAt_sitField_coord p e 1 (hfrac.sub ((hsum.const_mul p.ξ₂).mul hu1))
    (fun u v ↦ by simp [sitField_one]) (fun du dv ↦ ?_)
  simp [coeffB4_def, coeffB6_def, coeffB7_def]
  field_simp [hD1]
  ring

private lemma hasFDerivAt_sitField_two (p : Parameters) {e : Fin 3 → ℝ}
    (hD1 : 1 + e 0 ≠ 0) (hD : 1 + e 0 + e 1 + e 2 ≠ 0) :
    HasFDerivAt (fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ sitField p x.1 x.2 2)
      ((ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).comp
        ((sitJac0 p e).mulVecLin.toContinuousLinearMap.comp
            (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)) +
          (sitJac1 p e).mulVecLin.toContinuousLinearMap.comp
            (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)))) (e, e) := by
  have hu0 := hasFDerivAt_proj_fst 0 (e, e)
  have hu1 := hasFDerivAt_proj_fst 1 (e, e)
  have hu2 := hasFDerivAt_proj_fst 2 (e, e)
  have hv0 := hasFDerivAt_proj_snd 0 (e, e)
  have hfrac1 := hasFDerivAt_div_real (hu0.const_mul p.c)
    ((hasFDerivAt_const (1 : ℝ) (e, e)).add hu0) hD1
  have hsum2 := (hv0.add hu1).add hu2
  have hden2 := (hasFDerivAt_const (1 : ℝ) (e, e)).add hsum2
  have hD' : ((fun _ : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ (1 : ℝ)) +
      ((fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ y.2 0) +
        (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ y.1 1) +
        (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ y.1 2))) (e, e) ≠ 0 := by
    simpa [add_assoc] using hD
  have hfrac2 := hasFDerivAt_div_real ((hu2.const_mul p.r).add (hv0.const_mul p.a)) hden2 hD'
  refine hasFDerivAt_sitField_coord p e 2
    (hfrac1.add ((hfrac2.sub (hsum2.const_mul p.ξ₃)).mul hu2))
    (fun u v ↦ by simp [sitField_two, add_assoc]) (fun du dv ↦ ?_)
  simp [coeffC2_def, coeffC3_def, coeffC4_def, coeffC8_def, ← add_assoc]
  field_simp [hD1, hD]
  ring

/-- Exact Fréchet derivative of the two-argument delayed vector field `(u, v) ↦ sitField p u v`
at `(e, e)` whenever `1 + e 0 ≠ 0` and `1 + e 0 + e 1 + e 2 ≠ 0`. -/
theorem hasFDerivAt_sitField (p : Parameters) {e : Fin 3 → ℝ}
    (hD1 : 1 + e 0 ≠ 0) (hD : 1 + e 0 + e 1 + e 2 ≠ 0) :
    HasFDerivAt (fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ sitField p x.1 x.2)
      ((sitJac0 p e).mulVecLin.toContinuousLinearMap.comp
          (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)) +
        (sitJac1 p e).mulVecLin.toContinuousLinearMap.comp
          (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))) (e, e) := by
  have hpi : HasFDerivAt (fun (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (i : Fin 3) ↦ sitField p x.1 x.2 i)
      (ContinuousLinearMap.pi fun i : Fin 3 ↦
        (ContinuousLinearMap.proj (R := ℝ) i).comp
          ((sitJac0 p e).mulVecLin.toContinuousLinearMap.comp
              (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)) +
            (sitJac1 p e).mulVecLin.toContinuousLinearMap.comp
              (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)))) (e, e) := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact hasFDerivAt_sitField_zero p hD
    · exact hasFDerivAt_sitField_one p hD1
    · exact hasFDerivAt_sitField_two p hD1 hD
  have hderiv :
      (ContinuousLinearMap.pi fun i : Fin 3 ↦
        (ContinuousLinearMap.proj (R := ℝ) i).comp
          ((sitJac0 p e).mulVecLin.toContinuousLinearMap.comp
              (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)) +
            (sitJac1 p e).mulVecLin.toContinuousLinearMap.comp
              (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)))) =
      (sitJac0 p e).mulVecLin.toContinuousLinearMap.comp
          (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)) +
        (sitJac1 p e).mulVecLin.toContinuousLinearMap.comp
          (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)) := by
    apply ContinuousLinearMap.ext
    rintro ⟨du, dv⟩
    ext i
    rfl
  rwa [hderiv] at hpi

/-- Exact Fréchet derivative of the non-delayed ODE vector field `sitOdeField p` at `e` whenever
`1 + e 0 ≠ 0` and `1 + e 0 + e 1 + e 2 ≠ 0`, given by `sitJac0 p e + sitJac1 p e`. -/
theorem hasFDerivAt_sitOdeField (p : Parameters) {e : Fin 3 → ℝ}
    (hD1 : 1 + e 0 ≠ 0) (hD : 1 + e 0 + e 1 + e 2 ≠ 0) :
    HasFDerivAt (sitOdeField p)
      ((sitJac0 p e + sitJac1 p e).mulVecLin.toContinuousLinearMap) e := by
  have hdiag : HasFDerivAt (fun u : Fin 3 → ℝ ↦ (u, u))
      ((ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).prod (ContinuousLinearMap.id ℝ (Fin 3 → ℝ))) e :=
    (hasFDerivAt_id e).prodMk (hasFDerivAt_id e)
  have hcomp := HasFDerivAt.comp (f := fun u : Fin 3 → ℝ ↦ (u, u)) e
    (hasFDerivAt_sitField p hD1 hD) hdiag
  have hderiv :
      ((sitJac0 p e).mulVecLin.toContinuousLinearMap.comp
            (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)) +
          (sitJac1 p e).mulVecLin.toContinuousLinearMap.comp
            (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))).comp
        ((ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).prod (ContinuousLinearMap.id ℝ (Fin 3 → ℝ))) =
      (sitJac0 p e + sitJac1 p e).mulVecLin.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    ext i
    simp
  rw [sitOdeField_def]
  rwa [hderiv] at hcomp

/-- Nonlinear remainder of `sitField p` around the reference point `(e, e)`. -/
def sitRem (p : Parameters) (e du dv : Fin 3 → ℝ) : Fin 3 → ℝ :=
  sitField p (e + du) (e + dv) - sitOdeField p e - sitJac0 p e *ᵥ du - sitJac1 p e *ᵥ dv

lemma sitRem_def (p : Parameters) (e du dv : Fin 3 → ℝ) :
    sitRem p e du dv =
      sitField p (e + du) (e + dv) - sitOdeField p e - sitJac0 p e *ᵥ du - sitJac1 p e *ᵥ dv := by
  rfl

@[simp, grind =]
lemma sitRem_zero_zero (p : Parameters) (e : Fin 3 → ℝ) :
    sitRem p e 0 0 = 0 := by
  simp [sitRem_def, sitOdeField_apply]

/-- Decomposition of `sitField p (e + du) (e + dv)` into its base value, linear part, and
nonlinear remainder `sitRem`. -/
lemma sitField_shift_rem (p : Parameters) (e du dv : Fin 3 → ℝ) :
    sitField p (e + du) (e + dv) =
      sitOdeField p e + sitJac0 p e *ᵥ du + sitJac1 p e *ᵥ dv + sitRem p e du dv := by
  rw [sitRem_def]
  abel

/-- Continuity of `(u, v) ↦ sitField p u v` where all three rational denominators are nonzero. -/
theorem continuousOn_sitField (p : Parameters) :
    ContinuousOn (fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ sitField p x.1 x.2)
      {x | 1 + x.1 0 ≠ 0 ∧ 1 + x.1 0 + x.1 1 + x.2 2 ≠ 0 ∧ 1 + x.2 0 + x.1 1 + x.1 2 ≠ 0} := by
  let S : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
    {x | 1 + x.1 0 ≠ 0 ∧ 1 + x.1 0 + x.1 1 + x.2 2 ≠ 0 ∧ 1 + x.2 0 + x.1 1 + x.1 2 ≠ 0}
  change ContinuousOn (fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ sitField p x.1 x.2) S
  have hu : ∀ i : Fin 3, ContinuousOn (fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ x.1 i) S := fun i ↦
    ((continuous_apply i).comp continuous_fst).continuousOn
  have hv : ∀ i : Fin 3, ContinuousOn (fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ x.2 i) S := fun i ↦
    ((continuous_apply i).comp continuous_snd).continuousOn
  rw [continuousOn_pi]
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, sitField_zero]
    exact ((((continuousOn_const.mul (hu 0)).add (continuousOn_const.mul (hv 2))).div
        (((continuousOn_const.add (hu 0)).add (hu 1)).add (hv 2)) (fun _ hx ↦ hx.2.1)).sub
      (continuousOn_const.mul (((hu 0).add (hu 1)).add (hv 2)))).mul (hu 0)
  · simp only [Fin.mk_one, Fin.isValue, sitField_one]
    exact ((continuousOn_const.mul (hu 0)).div (continuousOn_const.add (hu 0))
        (fun _ hx ↦ hx.1)).sub
      ((continuousOn_const.mul (((hu 0).add (hu 1)).add (hu 2))).mul (hu 1))
  · simp only [Fin.reduceFinMk, Fin.isValue, sitField_two]
    exact ((continuousOn_const.mul (hu 0)).div (continuousOn_const.add (hu 0))
        (fun _ hx ↦ hx.1)).add
      (((((continuousOn_const.mul (hu 2)).add (continuousOn_const.mul (hv 0))).div
          (((continuousOn_const.add (hv 0)).add (hu 1)).add (hu 2)) (fun _ hx ↦ hx.2.2)).sub
        (continuousOn_const.mul (((hv 0).add (hu 1)).add (hu 2)))).mul (hu 2))

/-- Continuity of `(u, v) ↦ sitField p u v` on the nonnegative orthant. -/
theorem continuousOn_sitField_nonneg (p : Parameters) :
    ContinuousOn (fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ sitField p x.1 x.2)
      {x | (∀ i, 0 ≤ x.1 i) ∧ (∀ i, 0 ≤ x.2 i)} := by
  refine (continuousOn_sitField p).mono ?_
  rintro ⟨u, v⟩ ⟨hu, hv⟩
  have h1 : 0 < 1 + u 0 := add_pos_of_pos_of_nonneg zero_lt_one (hu 0)
  have h2 : 0 < 1 + u 0 + u 1 + v 2 :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg h1 (hu 1)) (hv 2)
  have h3 : 0 < 1 + v 0 + u 1 + u 2 :=
    add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg zero_lt_one (hv 0)) (hu 1)) (hu 2)
  exact ⟨h1.ne', h2.ne', h3.ne'⟩

/-- Superlinear origin-tangency bound on `sitRem p e du dv` near `(0, 0)`. -/
theorem exists_norm_sitRem_le (p : Parameters) {e : Fin 3 → ℝ}
    (hD1 : 1 + e 0 ≠ 0) (hD : 1 + e 0 + e 1 + e 2 ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ du dv : Fin 3 → ℝ, max ‖du‖ ‖dv‖ ≤ r →
      ‖sitRem p e du dv‖ ≤ ε * max ‖du‖ ‖dv‖ := by
  have hbound := (hasFDerivAt_sitField p hD1 hD).isLittleO.bound hε
  rw [Metric.eventually_nhds_iff] at hbound
  obtain ⟨δ, hδ, hδ_bound⟩ := hbound
  refine ⟨δ / 2, half_pos hδ, fun du dv hle ↦ ?_⟩
  have hsub : (e + du, e + dv) - (e, e) = (du, dv) := by ext <;> simp
  have hdist : dist (e + du, e + dv) (e, e) < δ := by
    rw [dist_eq_norm, hsub, Prod.norm_def]
    exact lt_of_le_of_lt hle (half_lt_self hδ)
  have h := hδ_bound hdist
  rw [hsub, Prod.norm_def] at h
  have hrem : sitField p (e + du) (e + dv) - sitField p e e -
      ((sitJac0 p e).mulVecLin.toContinuousLinearMap.comp
          (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)) +
        (sitJac1 p e).mulVecLin.toContinuousLinearMap.comp
          (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))) (du, dv) =
      sitRem p e du dv := by
    rw [sitRem_def, sitOdeField_apply]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]
    abel
  rwa [hrem] at h

end Linearization

section TaylorExpansions

/-- Exact fourth-order rational Taylor expansion of the wild-population component of `sitField`
along a perturbation `W` of the current wild coordinate `u 0 = e 0 + W`. -/
theorem sitField_zero_shift_w (p : Parameters) (e : Fin 3 → ℝ) (W : ℝ)
    (hD : 1 + e 0 + e 1 + e 2 ≠ 0) (hDW : 1 + e 0 + e 1 + e 2 + W ≠ 0) :
    sitField p (Function.update e 0 (e 0 + W)) e 0 =
      coeffA1 p e + coeffA2 p e * W + coeffA5 p e * W ^ 2 +
        coeffA6 p e * W ^ 3 + coeffA7 p e * W ^ 4 -
        coeffA7 p e * W ^ 5 / (1 + e 0 + e 1 + e 2 + W) := by
  simp only [sitField_zero, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
    coeffA1_def, coeffA2_def, coeffA5_def, coeffA6_def, coeffA7_def]
  have hden : 1 + (e 0 + W) + e 1 + e 2 ≠ 0 := by
    convert hDW using 1; ring
  field_simp [hD, hDW, hden]
  ring

/-- Exact fourth-order rational Taylor expansion of the wild-population component of `sitField`
along a perturbation `G` of the current sterile coordinate `u 1 = e 1 + G`. -/
theorem sitField_zero_shift_g (p : Parameters) (e : Fin 3 → ℝ) (G : ℝ)
    (hD : 1 + e 0 + e 1 + e 2 ≠ 0) (hDG : 1 + e 0 + e 1 + e 2 + G ≠ 0) :
    sitField p (Function.update e 1 (e 1 + G)) e 0 =
      coeffA1 p e + coeffA3 p e * G + coeffA8 p e * G ^ 2 +
        coeffA9 p e * G ^ 3 + coeffA10 p e * G ^ 4 -
        coeffA10 p e * G ^ 5 / (1 + e 0 + e 1 + e 2 + G) := by
  simp only [sitField_zero, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
    coeffA1_def, coeffA3_def, coeffA8_def, coeffA9_def, coeffA10_def]
  have hden : 1 + e 0 + (e 1 + G) + e 2 ≠ 0 := by
    convert hDG using 1; ring
  field_simp [hD, hDG, hden]
  ring

/-- Exact third-order rational Taylor expansion of the wild-population component of `sitField`
along a perturbation `Sτ` of the delayed non-sterile coordinate `v 2 = e 2 + Sτ`. -/
theorem sitField_zero_shift_sDelay (p : Parameters) (e : Fin 3 → ℝ) (Sτ : ℝ)
    (hD : 1 + e 0 + e 1 + e 2 ≠ 0) (hDS : 1 + e 0 + e 1 + e 2 + Sτ ≠ 0) :
    sitField p e (Function.update e 2 (e 2 + Sτ)) 0 =
      coeffA1 p e + coeffA4 p e * Sτ + coeffA11 p e * Sτ ^ 2 +
        coeffA12 p e * Sτ ^ 3 -
        coeffA12 p e * Sτ ^ 4 / (1 + e 0 + e 1 + e 2 + Sτ) := by
  simp only [sitField_zero, Function.update_self,
    coeffA1_def, coeffA4_def, coeffA11_def, coeffA12_def]
  have hden : 1 + e 0 + e 1 + (e 2 + Sτ) ≠ 0 := by
    convert hDS using 1; ring
  field_simp [hD, hDS, hden]
  ring

/-- Exact full three-variable fourth-order rational Taylor expansion of the sterile-population
component of `sitField` under arbitrary perturbations `(W, G, S)` around `e`. -/
theorem sitField_one_shift (p : Parameters) (e v : Fin 3 → ℝ) (W G S : ℝ)
    (hD1 : 1 + e 0 ≠ 0) (hD1W : 1 + e 0 + W ≠ 0) :
    sitField p (fun i ↦ match i with | 0 => e 0 + W | 1 => e 1 + G | 2 => e 2 + S) v 1 =
      coeffB1 p e * W ^ 4 + coeffB2 p e * W ^ 3 + coeffB3 p e * W ^ 2 + coeffB4 p e * W +
        coeffB5 p e * G ^ 2 + coeffB5 p e * G * W + coeffB5 p e * G * S +
        coeffB6 p e * S + coeffB7 p e * G + coeffB8 p e -
        coeffB1 p e * W ^ 5 / (1 + e 0 + W) := by
  simp only [sitField_one, coeffB1_def, coeffB2_def, coeffB3_def, coeffB4_def,
    coeffB5_def, coeffB6_def, coeffB7_def, coeffB8_def]
  have hden : 1 + (e 0 + W) ≠ 0 := by
    convert hD1W using 1; ring
  field_simp [hD1, hD1W, hden]
  ring

/-- Exact fourth-order rational Taylor expansion of the non-sterile-population component of
`sitField` along a perturbation `W` of the current wild coordinate `u 0 = e 0 + W`. -/
theorem sitField_two_shift_w (p : Parameters) (e : Fin 3 → ℝ) (W : ℝ)
    (hD1 : 1 + e 0 ≠ 0) (hD1W : 1 + e 0 + W ≠ 0) :
    sitField p (Function.update e 0 (e 0 + W)) e 2 =
      coeffC1 p e + coeffC8 p e * W + coeffC9 p e * W ^ 2 +
        coeffC10 p e * W ^ 3 + coeffC11 p e * W ^ 4 -
        coeffC11 p e * W ^ 5 / (1 + e 0 + W) := by
  simp only [sitField_two, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
    coeffC1_def, coeffC8_def, coeffC9_def, coeffC10_def, coeffC11_def]
  have hden : 1 + (e 0 + W) ≠ 0 := by
    convert hD1W using 1; ring
  have hsplit : (p.r * e 2 + p.a * e 0) / (1 + e 0 + e 1 + e 2) * e 2 =
      p.a * e 0 * e 2 / (1 + e 0 + e 1 + e 2) + e 2 ^ 2 * p.r / (1 + e 0 + e 1 + e 2) := by
    ring
  rw [sub_mul, hsplit]
  have hrat : p.c * (e 0 + W) / (1 + (e 0 + W)) =
      e 0 * p.c / (1 + e 0) + (p.c / (1 + e 0) - e 0 * p.c / (1 + e 0) ^ 2) * W +
        (e 0 * p.c / (1 + e 0) ^ 3 - p.c / (1 + e 0) ^ 2) * W ^ 2 +
        (p.c / (1 + e 0) ^ 3 - e 0 * p.c / (1 + e 0) ^ 4) * W ^ 3 +
        (e 0 * p.c / (1 + e 0) ^ 5 - p.c / (1 + e 0) ^ 4) * W ^ 4 -
        (e 0 * p.c / (1 + e 0) ^ 5 - p.c / (1 + e 0) ^ 4) * W ^ 5 / (1 + e 0 + W) := by
    field_simp [hD1, hD1W, hden]
    ring
  rw [hrat]
  ring

/-- Exact second-order rational Taylor expansion of the non-sterile-population component of
`sitField` along a perturbation `G` of the current sterile coordinate `u 1 = e 1 + G`. -/
theorem sitField_two_shift_g (p : Parameters) (e : Fin 3 → ℝ) (G : ℝ)
    (hD : 1 + e 0 + e 1 + e 2 ≠ 0) (hDG : 1 + e 0 + e 1 + e 2 + G ≠ 0) :
    sitField p (Function.update e 1 (e 1 + G)) e 2 =
      coeffC1 p e + coeffC2 p e * G + coeffC12 p e * G ^ 2 -
        coeffC12 p e * G ^ 3 / (1 + e 0 + e 1 + e 2 + G) := by
  simp only [sitField_two, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
    Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1),
    coeffC1_def, coeffC2_def, coeffC12_def]
  have hden : 1 + e 0 + (e 1 + G) + e 2 ≠ 0 := by
    convert hDG using 1; ring
  have hrat : (p.r * e 2 + p.a * e 0) / (1 + e 0 + (e 1 + G) + e 2) * e 2 =
      p.a * e 0 * e 2 / (1 + e 0 + e 1 + e 2) + e 2 ^ 2 * p.r / (1 + e 0 + e 1 + e 2) +
        (-(p.a * e 0 * e 2 / (1 + e 0 + e 1 + e 2) ^ 2) -
          e 2 ^ 2 * p.r / (1 + e 0 + e 1 + e 2) ^ 2) * G +
        (p.a * e 0 * e 2 / (1 + e 0 + e 1 + e 2) ^ 3 +
          e 2 ^ 2 * p.r / (1 + e 0 + e 1 + e 2) ^ 3) * G ^ 2 -
        (p.a * e 0 * e 2 / (1 + e 0 + e 1 + e 2) ^ 3 +
          e 2 ^ 2 * p.r / (1 + e 0 + e 1 + e 2) ^ 3) * G ^ 3 / (1 + e 0 + e 1 + e 2 + G) := by
    field_simp [hD, hDG, hden]
    ring
  rw [sub_mul, hrat]
  ring

/-- Exact fourth-order rational Taylor expansion of the non-sterile-population component of
`sitField` along a perturbation `Wτ` of the delayed wild coordinate `v 0 = e 0 + Wτ`. -/
theorem sitField_two_shift_wDelay (p : Parameters) (e : Fin 3 → ℝ) (Wτ : ℝ)
    (hD : 1 + e 0 + e 1 + e 2 ≠ 0) (hDW : 1 + e 0 + e 1 + e 2 + Wτ ≠ 0) :
    sitField p e (Function.update e 0 (e 0 + Wτ)) 2 =
      coeffC1 p e + coeffC4 p e * Wτ + coeffC5 p e * Wτ ^ 2 +
        coeffC6 p e * Wτ ^ 3 + coeffC7 p e * Wτ ^ 4 -
        coeffC7 p e * Wτ ^ 5 / (1 + e 0 + e 1 + e 2 + Wτ) := by
  simp only [sitField_two, Function.update_self,
    coeffC1_def, coeffC4_def, coeffC5_def, coeffC6_def, coeffC7_def]
  have hden : 1 + (e 0 + Wτ) + e 1 + e 2 ≠ 0 := by
    convert hDW using 1; ring
  have hrat : (p.r * e 2 + p.a * (e 0 + Wτ)) / (1 + (e 0 + Wτ) + e 1 + e 2) * e 2 =
      p.a * e 0 * e 2 / (1 + e 0 + e 1 + e 2) + e 2 ^ 2 * p.r / (1 + e 0 + e 1 + e 2) +
        (p.a * e 2 / (1 + e 0 + e 1 + e 2) - p.a * e 0 * e 2 / (1 + e 0 + e 1 + e 2) ^ 2 -
          e 2 ^ 2 * p.r / (1 + e 0 + e 1 + e 2) ^ 2) * Wτ +
        (-(p.a * e 2 / (1 + e 0 + e 1 + e 2) ^ 2) + p.a * e 0 * e 2 / (1 + e 0 + e 1 + e 2) ^ 3 +
          e 2 ^ 2 * p.r / (1 + e 0 + e 1 + e 2) ^ 3) * Wτ ^ 2 +
        (p.a * e 2 / (1 + e 0 + e 1 + e 2) ^ 3 - p.a * e 0 * e 2 / (1 + e 0 + e 1 + e 2) ^ 4 -
          e 2 ^ 2 * p.r / (1 + e 0 + e 1 + e 2) ^ 4) * Wτ ^ 3 +
        (-(p.a * e 2 / (1 + e 0 + e 1 + e 2) ^ 4) + p.a * e 0 * e 2 / (1 + e 0 + e 1 + e 2) ^ 5 +
          e 2 ^ 2 * p.r / (1 + e 0 + e 1 + e 2) ^ 5) * Wτ ^ 4 -
        (-(p.a * e 2 / (1 + e 0 + e 1 + e 2) ^ 4) + p.a * e 0 * e 2 / (1 + e 0 + e 1 + e 2) ^ 5 +
          e 2 ^ 2 * p.r / (1 + e 0 + e 1 + e 2) ^ 5) * Wτ ^ 5 / (1 + e 0 + e 1 + e 2 + Wτ) := by
    field_simp [hD, hDW, hden]
    ring
  rw [sub_mul, hrat]
  ring

end TaylorExpansions

end

end Papers.arxiv_2509_17519
