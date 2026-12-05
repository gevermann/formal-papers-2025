module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Kubů, Piergiulio Tempesta,
   "Stäckel and Eisenhart lifts, Haantjes geometry and Gravitation", arXiv:2509.19950,
   https://arxiv.org/abs/2509.19950, DOI: https://doi.org/10.1098/rspa.2025.1103. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Papers.arxiv_2509_19950.CylindricalMagnetic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

/-!
# Cylindrical Separable Magnetic Systems: Cases 2 and 3, Erratum Disproof, and Repair

This module completes the formalization of Section 8 of Kubů and Tempesta (`arXiv:2509.19950v4`),
building on `CylindricalMagnetic` to establish Case 2 (one cyclic coordinate `φ`, including a
disproof of the `p_z`-shift ansatz in the source paper and its sharp repair) and Case 3 (one
cyclic coordinate `z`, including the dynamical trajectory equivalence on `H₃` level sets) under
standard Lean axioms.

## Main declarations

* `cylHamiltonians₂`, `erratum_case2_not_quadratic_in_momenta`, `cylTildeHamiltonians₂`,
  `cylHamiltonians₂_comp_cylGaugeEquiv`, `cylTildeHamiltonians₂_zero_repaired_quad`: Case 2
  Hamiltonians, Case 2 gauge-shift disproofs, and sharp repair (`S₂₄ = 0`).
* `cylHamiltonians₃`, `cylTildeHamiltonians₃`, `cylTildeHamiltonians₃_integralCurve_reduction`:
  Case 3 Hamiltonians, modified basis `H̃₁ = H₁ + H₃²`, involution, and trajectory equivalence.

## Source correspondence

* Kubů and Tempesta, *Stäckel and Eisenhart lifts, Haantjes geometry and Gravitation*
  (`arXiv:2509.19950v4`, `Haantjes_and_Eisenhart_final_resubmission_arxiv_6_August_2026.tex`):
  Section `\ref{sec:8}`, Cases 2 and 3.

## Formalization notes

* In Case 2 (`arXiv:2509.19950v4`, Section 8), a shift in `p_z` does not remove `S₃₄(z)` from `H₃`,
  whereas v4 already explicitly notes the `τ₂(φ) = 0` condition for `H̃₁ = H₁ + r⁻² H₂²` to
  remain quadratic (and quartic for `τ₂(φ) ≠ 0`). The sharp repair eliminates `S₂₄(φ)` by
  `cylGaugeEquiv` and takes `S₁₄(r, p_r)`, `S₃₄(z, p_z)` affine in momenta while preserving
  `S₂₄ = 0`.
-/

public section

noncomputable section

open scoped Manifold ContDiff InnerProductSpace Gradient Matrix

namespace Papers.arxiv_2509_19950

/-! ### 0. Internal calculus, Poisson-bracket, and vector-field helpers -/

private def qProjCLM {n : ℕ} (i : Fin n) : PhaseSpace n →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.fst ℝ _ _)

private def pProjCLM {n : ℕ} (i : Fin n) : PhaseSpace n →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.snd ℝ _ _)

private theorem differentiableAt_qCoord {n : ℕ} (i : Fin n) (x : PhaseSpace n) :
    DifferentiableAt ℝ (fun y : PhaseSpace n ↦ y.1 i) x := (qProjCLM i).differentiableAt

private theorem differentiableAt_pCoord {n : ℕ} (i : Fin n) (x : PhaseSpace n) :
    DifferentiableAt ℝ (fun y : PhaseSpace n ↦ y.2 i) x := (pProjCLM i).differentiableAt

private theorem pderiv_along_eq_deriv {n : ℕ} {F : PhaseSpace n → ℝ} {x v : PhaseSpace n}
    (hF : DifferentiableAt ℝ F x) :
    fderiv ℝ F x v = deriv (fun t : ℝ ↦ F (x + t • v)) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h0 : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • v) := by simpa using hF.hasFDerivAt
  exact (h0.comp_hasDerivAt 0 hline).deriv.symm

private theorem poissonBracket_stdOmega_add_left {n : ℕ} {F₁ F₂ G : PhaseSpace n → ℝ}
    {x : PhaseSpace n} (hF₁ : DifferentiableAt ℝ F₁ x) (hF₂ : DifferentiableAt ℝ F₂ x)
    (hG : DifferentiableAt ℝ G x) :
    (stdOmega n).poissonBracket (fun y ↦ F₁ y + F₂ y) G x =
      (stdOmega n).poissonBracket F₁ G x + (stdOmega n).poissonBracket F₂ G x := by
  rw [poissonBracket_stdOmega_eq_sum (hF₁.fun_add hF₂) hG,
    poissonBracket_stdOmega_eq_sum hF₁ hG, poissonBracket_stdOmega_eq_sum hF₂ hG,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [pderivQ_add i hF₁ hF₂, pderivP_add i hF₁ hF₂]; ring

private theorem poissonBracket_stdOmega_mul_left {n : ℕ} {F₁ F₂ G : PhaseSpace n → ℝ}
    {x : PhaseSpace n} (hF₁ : DifferentiableAt ℝ F₁ x) (hF₂ : DifferentiableAt ℝ F₂ x)
    (hG : DifferentiableAt ℝ G x) :
    (stdOmega n).poissonBracket (fun y ↦ F₁ y * F₂ y) G x =
      F₂ x * (stdOmega n).poissonBracket F₁ G x + F₁ x * (stdOmega n).poissonBracket F₂ G x := by
  rw [poissonBracket_stdOmega_eq_sum (hF₁.fun_mul hF₂) hG,
    poissonBracket_stdOmega_eq_sum hF₁ hG, poissonBracket_stdOmega_eq_sum hF₂ hG,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [pderivQ_mul i hF₁ hF₂, pderivP_mul i hF₁ hF₂]; ring

private theorem poissonBracket_stdOmega_sq_left {n : ℕ} {F G : PhaseSpace n → ℝ}
    {x : PhaseSpace n} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    (stdOmega n).poissonBracket (fun y ↦ (F y) ^ 2) G x =
      2 * F x * (stdOmega n).poissonBracket F G x := by
  have heq : (fun y ↦ (F y) ^ 2) = fun y ↦ F y * F y := funext fun y ↦ sq (F y)
  rw [heq, poissonBracket_stdOmega_mul_left hF hF hG]; ring

private theorem poissonBracket_stdOmega_q0_fn_left {n : ℕ} (hn : 0 < n) (g : ℝ → ℝ)
    {F : PhaseSpace n → ℝ} {x : PhaseSpace n} (hg : DifferentiableAt ℝ g (x.1 ⟨0, hn⟩))
    (hF : DifferentiableAt ℝ F x) (hF_p0 : pderivP ⟨0, hn⟩ F x = 0) :
    (stdOmega n).poissonBracket (fun y ↦ g (y.1 ⟨0, hn⟩)) F x = 0 := by
  have hg' : DifferentiableAt ℝ (fun y : PhaseSpace n ↦ g (y.1 ⟨0, hn⟩)) x :=
    hg.comp x (differentiableAt_qCoord ⟨0, hn⟩ x)
  rw [poissonBracket_stdOmega_eq_sum hg' hF]
  refine Finset.sum_eq_zero fun μ _ ↦ ?_
  have hp0 : pderivP μ (fun y : PhaseSpace n ↦ g (y.1 ⟨0, hn⟩)) x = 0 :=
    pderivP_eq_zero_of_const_along fun t ↦ by simp [pBasisVec_def]
  rw [hp0, zero_mul, sub_zero]
  by_cases hμ : μ = ⟨0, hn⟩
  · subst hμ; rw [hF_p0, mul_zero]
  · have hq0 : pderivQ μ (fun y : PhaseSpace n ↦ g (y.1 ⟨0, hn⟩)) x = 0 :=
      pderivQ_eq_zero_of_const_along fun t ↦ by simp [qBasisVec_def, Ne.symm hμ]
    rw [hq0, zero_mul]

private theorem diffAt_inv_rSq (x : PhaseSpace 4) (hr : x.1 0 ≠ 0) :
    DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ ((y.1 0) ^ 2)⁻¹) x :=
  ((differentiableAt_qCoord 0 x).fun_pow 2).inv (pow_ne_zero 2 hr)

private theorem poissonBracket_stdOmega_inv_rSq_left {F : PhaseSpace 4 → ℝ} {x : PhaseSpace 4}
    (hx : x.1 0 ≠ 0) (hF : DifferentiableAt ℝ F x) :
    (stdOmega 4).poissonBracket (fun y ↦ ((y.1 0) ^ 2)⁻¹) F x =
      -2 * (x.1 0)⁻¹ ^ 3 * pderivP 0 F x := by
  let R : PhaseSpace 4 → ℝ := fun y ↦ ((y.1 0) ^ 2)⁻¹
  have hR : DifferentiableAt ℝ R x := diffAt_inv_rSq x hx
  rw [poissonBracket_stdOmega_eq_sum hR hF]
  have hq_rest : ∀ μ : Fin 4, μ ≠ 0 → pderivQ μ R x = 0 := fun μ hμ ↦
    pderivQ_eq_zero_of_const_along fun t ↦ by simp [R, qBasisVec_def, Ne.symm hμ]
  have hp_all : ∀ μ : Fin 4, pderivP μ R x = 0 := fun μ ↦
    pderivP_eq_zero_of_const_along fun t ↦ by simp [R, pBasisVec_def]
  have hq0 : pderivQ 0 R x = -2 * (x.1 0)⁻¹ ^ 3 := by
    have hd : HasDerivAt (fun r : ℝ ↦ (r ^ 2)⁻¹) (-2 * (x.1 0)⁻¹ ^ 3) (x.1 0) := by
      convert HasDerivAt.inv (hasDerivAt_pow 2 (x.1 0)) (pow_ne_zero 2 hx) using 1
      field_simp [hx]; ring
    have h0 : HasDerivAt (fun r : ℝ ↦ (r ^ 2)⁻¹) (-2 * (x.1 0)⁻¹ ^ 3) (x.1 0 + 0) := by
      simpa using hd
    have hc : HasDerivAt (fun t : ℝ ↦ ((x.1 0 + t) ^ 2)⁻¹) ((-2 * (x.1 0)⁻¹ ^ 3) * 1) 0 :=
      h0.comp (0 : ℝ) (by simpa using (hasDerivAt_id (0 : ℝ)).const_add (x.1 0))
    rw [pderivQ_def, pderiv_along_eq_deriv hR, show (fun t : ℝ ↦ R (x + t • qBasisVec 0)) =
      fun t ↦ ((x.1 0 + t) ^ 2)⁻¹ from funext fun t ↦ by simp [R, qBasisVec_def]]
    simpa using hc.deriv
  rw [Fin.sum_univ_four, hq0, hq_rest 1 (by decide), hq_rest 2 (by decide), hq_rest 3 (by decide),
    hp_all 0, hp_all 1, hp_all 2, hp_all 3]; ring

private theorem poissonBracket_stdOmega_add_inv_rSq_sq {H : Fin 4 → PhaseSpace 4 → ℝ}
    {x : PhaseSpace 4} (hx : x.1 0 ≠ 0) (hH : ∀ k, DifferentiableAt ℝ (H k) x)
    {G : PhaseSpace 4 → ℝ} (hG : DifferentiableAt ℝ G x)
    (hR_pb : (stdOmega 4).poissonBracket (fun y ↦ ((y.1 0) ^ 2)⁻¹) G x = 0)
    (hpb0 : (stdOmega 4).poissonBracket (H 0) G x = 0)
    (hpb1 : (stdOmega 4).poissonBracket (H 1) G x = 0) :
    (stdOmega 4).poissonBracket (fun y ↦ H 0 y + ((y.1 0) ^ 2)⁻¹ * (H 1 y) ^ 2) G x = 0 := by
  have hR : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ ((y.1 0) ^ 2)⁻¹) x := diffAt_inv_rSq x hx
  rw [poissonBracket_stdOmega_add_left (hH 0) (hR.fun_mul ((hH 1).fun_pow 2)) hG,
    poissonBracket_stdOmega_mul_left hR ((hH 1).fun_pow 2) hG,
    poissonBracket_stdOmega_sq_left (hH 1) hG, hpb0, hR_pb, hpb1]; ring

private theorem poissonBracket_stdOmega_fin4_modified {F : PhaseSpace 4 → Fin 4 → ℝ}
    {H₀' : PhaseSpace 4 → ℝ} {H : Fin 4 → PhaseSpace 4 → ℝ} {x : PhaseSpace 4}
    (hF0 : (fun y ↦ F y 0) = H₀') (hFk : ∀ k : Fin 3, (fun y ↦ F y k.succ) = H k.succ)
    (h0k : ∀ k : Fin 3, (stdOmega 4).poissonBracket H₀' (H k.succ) x = 0)
    (hpb : ∀ i j, (stdOmega 4).poissonBracket (H i) (H j) x = 0) (a b : Fin 4) :
    (stdOmega 4).poissonBracket (fun y ↦ F y a) (fun y ↦ F y b) x = 0 := by
  cases a using Fin.cases with
  | zero => cases b using Fin.cases with
    | zero => rw [hF0]; exact (stdOmega 4).poissonBracket_self _ x
    | succ b' => rw [hF0, hFk b']; exact h0k b'
  | succ a' => cases b using Fin.cases with
    | zero => rw [hFk a', hF0, ← TauCeti.SmoothTwoForm.neg_poissonBracket, h0k a', neg_zero]
    | succ b' => rw [hFk a', hFk b']; exact hpb _ _

private theorem hamiltonianVectorField_stdOmega_apply {m : ℕ} {F : PhaseSpace m → ℝ}
    {x : PhaseSpace m} (hF : DifferentiableAt ℝ F x) :
    (stdOmega m).hamiltonianVectorField F x =
      (WithLp.toLp 2 fun μ : Fin m ↦ pderivP μ F x,
        -WithLp.toLp 2 fun μ : Fin m ↦ pderivQ μ F x) := by
  have hcop : HasFDerivAt F
      ((innerSL ℝ (WithLp.toLp 2 fun μ : Fin m ↦ pderivQ μ F x)).coprod
        (innerSL ℝ (WithLp.toLp 2 fun μ : Fin m ↦ pderivP μ F x))) x := by
    convert hF.hasFDerivAt using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    conv_rhs => rw [phaseSpace_eq_sum_basis v]
    simp only [map_sum, ContinuousLinearMap.coprod_apply, innerSL_apply_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, map_add, map_smul, smul_eq_mul, Finset.sum_add_distrib,
      pderivQ_def, pderivP_def]
  rw [stdOmega_def, TauCeti.SymplecticForm.hamiltonianVectorField_constSmooth]
  exact TauCeti.stdSymplecticForm_hamiltonianVectorField hcop

private theorem differentiableAt_cylLiftCol (S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ) {x : PhaseSpace 4}
    (h14 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₁₄ (y.1 0) (y.2 0)) x)
    (h24 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₂₄ (y.1 1) (y.2 1)) x)
    (h34 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₃₄ (y.1 2) (y.2 2)) x) (i : Fin 3) :
    DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦
      cylLiftCol S₁₄ S₂₄ S₃₄ i (y.1 i.castSucc) (y.2 i.castSucc)) x := by
  fin_cases i
  · change DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ cylLiftCol S₁₄ S₂₄ S₃₄ 0 (y.1 0) (y.2 0)) x
    simpa only [cylLiftCol_zero] using h14.fun_neg
  · change DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ cylLiftCol S₁₄ S₂₄ S₃₄ 1 (y.1 1) (y.2 1)) x
    simpa only [cylLiftCol_one] using h24.fun_neg
  · change DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ cylLiftCol S₁₄ S₂₄ S₃₄ 2 (y.1 2) (y.2 2)) x
    simpa only [cylLiftCol_two] using h34.fun_neg

private theorem cyl_lift_castSucc (B : PhaseSpace 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ) (v : PhaseSpace 4 → Fin 4 → ℝ) (x : PhaseSpace 4)
    (hB : (B (dropLastPhase x)).det ≠ 0) (j : Fin 3) :
    stackelHamiltonians (stackelLiftMatrix B (cylLiftCol S₁₄ S₂₄ S₃₄) (fun _ _ ↦ 1)) v x
        j.castSucc =
      (B (dropLastPhase x))⁻¹ j 0 * v x 0 + (B (dropLastPhase x))⁻¹ j 1 * v x 1 +
        (B (dropLastPhase x))⁻¹ j 2 * v x 2 +
        ((B (dropLastPhase x))⁻¹ j 0 * S₁₄ (x.1 0) (x.2 0) +
          (B (dropLastPhase x))⁻¹ j 1 * S₂₄ (x.1 1) (x.2 1) +
          (B (dropLastPhase x))⁻¹ j 2 * S₃₄ (x.1 2) (x.2 2)) * v x 3 := by
  rw [stackelLiftHamiltonians_castSucc B _ _ v x hB one_ne_zero j,
    Fin.sum_univ_three, Fin.sum_univ_three,
    cylLiftCol_zero, cylLiftCol_one, cylLiftCol_two]
  have h3 : v x (Fin.last 3) = v x 3 := rfl
  simp only [inv_one, one_mul]
  rw [show (0 : Fin 3).castSucc = 0 from rfl, show (1 : Fin 3).castSucc = 1 from rfl,
    show (2 : Fin 3).castSucc = 2 from rfl, h3]; ring

/-! ### 4. Case 2: Erratum disproofs and sharp repair (`L1188-1204`) -/

/-- Case 2 separated Stäckel vector `(p_r², p_φ, p_z², p_u)`. -/
def cylVec₂ (x : PhaseSpace 4) : Fin 4 → ℝ := ![(x.2 0) ^ 2, x.2 1, (x.2 2) ^ 2, x.2 3]

/-- Unfolding lemma for `cylVec₂`. -/
theorem cylVec₂_def (x : PhaseSpace 4) :
    cylVec₂ x = ![(x.2 0) ^ 2, x.2 1, (x.2 2) ^ 2, x.2 3] := by rfl

/-- `cylVec₂` is a separated Stäckel vector. -/
theorem isSeparatedVec_cylVec₂ : IsSeparatedVec cylVec₂ := by
  rw [isSeparatedVec_iff]; intro i x y _ hp; fin_cases i <;> simp_all [cylVec₂_def]

/-- Case 2 lifted Hamiltonians `(H₁, H₂, H₃, H₄)` (swapping indices `1 ↔ 2` per Footnote 4). -/
def cylHamiltonians₂ (V₁ V₃ : ℝ → ℝ) (S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ) (x : PhaseSpace 4) :
    Fin 4 → ℝ :=
  let raw := stackelHamiltonians (cylLiftMatrix₂ V₁ V₃ S₁₄ S₂₄ S₃₄) cylVec₂ x
  ![raw 0, raw 2, raw 1, raw 3]

/-- Explicit formula for `H₁` in Case 2 on `cylDomain` (`r ≠ 0`). -/
theorem cylHamiltonians₂_zero {V₁ V₃ : ℝ → ℝ} (S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ)
    {x : PhaseSpace 4} (hr : x.1 0 ≠ 0) :
    cylHamiltonians₂ V₁ V₃ S₁₄ S₂₄ S₃₄ x 0 =
      (x.2 0) ^ 2 + ((V₃ (x.1 2) * (x.1 0) ^ 2 + V₁ (x.1 0)) * x.2 1) / (x.1 0) ^ 2 +
        (x.2 2) ^ 2 +
        ((V₃ (x.1 2) * (x.1 0) ^ 2 + V₁ (x.1 0)) * S₂₄ (x.1 1) (x.2 1) +
          (x.1 0) ^ 2 * (S₁₄ (x.1 0) (x.2 0) + S₃₄ (x.1 2) (x.2 2))) * x.2 3 / (x.1 0) ^ 2 := by
  change stackelHamiltonians _ cylVec₂ x (0 : Fin 3).castSucc = _
  rw [cylLiftMatrix₂_def, cyl_lift_castSucc (cylBase₂ V₁ V₃) _ _ _ _ x (by simp) 0]
  simp only [cylVec₂_def, inv_cylBase₂, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    Matrix.cons_val_three, dropLastPhase_fst_apply, Fin.castSucc_zero,
    show (2 : Fin 3).castSucc = 2 from rfl]
  field_simp [hr]; ring

/-- Explicit formula for `H₂` in Case 2. -/
@[simp] theorem cylHamiltonians₂_one (V₁ V₃ : ℝ → ℝ) (S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ)
    (x : PhaseSpace 4) :
    cylHamiltonians₂ V₁ V₃ S₁₄ S₂₄ S₃₄ x 1 = x.2 1 + S₂₄ (x.1 1) (x.2 1) * x.2 3 := by
  change stackelHamiltonians _ cylVec₂ x (2 : Fin 3).castSucc = _
  rw [cylLiftMatrix₂_def, cyl_lift_castSucc (cylBase₂ V₁ V₃) _ _ _ _ x (by simp) 2]
  simp only [cylVec₂_def, inv_cylBase₂, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
    Matrix.head_cons, dropLastPhase_fst_apply]; ring

/-- Explicit formula for `H₃` in Case 2. -/
@[simp] theorem cylHamiltonians₂_two (V₁ V₃ : ℝ → ℝ) (S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ)
    (x : PhaseSpace 4) :
    cylHamiltonians₂ V₁ V₃ S₁₄ S₂₄ S₃₄ x 2 =
      (x.2 2) ^ 2 + V₃ (x.1 2) * x.2 1 +
        (V₃ (x.1 2) * S₂₄ (x.1 1) (x.2 1) + S₃₄ (x.1 2) (x.2 2)) * x.2 3 := by
  change stackelHamiltonians _ cylVec₂ x (1 : Fin 3).castSucc = _
  rw [cylLiftMatrix₂_def, cyl_lift_castSucc (cylBase₂ V₁ V₃) _ _ _ _ x (by simp) 1]
  simp only [cylVec₂_def, inv_cylBase₂, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
    Matrix.head_cons, dropLastPhase_fst_apply, show (2 : Fin 3).castSucc = 2 from rfl]; ring

/-- Explicit formula for `H₄ = p_u` in Case 2. -/
@[simp] theorem cylHamiltonians₂_three (V₁ V₃ : ℝ → ℝ) (S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ)
    (x : PhaseSpace 4) :
    cylHamiltonians₂ V₁ V₃ S₁₄ S₂₄ S₃₄ x 3 = x.2 3 := by
  change stackelHamiltonians _ cylVec₂ x (Fin.last 3) = _
  rw [cylLiftMatrix₂_def, stackelLiftHamiltonians_last (cylBase₂ V₁ V₃) _ _ _ x (by simp)
    one_ne_zero]; simp [cylVec₂_def]

private theorem differentiableAt_cylBase₂ {V₁ V₃ : ℝ → ℝ} {y : PhaseSpace 3} (hr : y.1 0 ≠ 0)
    (hV₁ : DifferentiableAt ℝ V₁ (y.1 0)) (hV₃ : DifferentiableAt ℝ V₃ (y.1 2)) (i j : Fin 3) :
    DifferentiableAt ℝ (fun z ↦ cylBase₂ V₁ V₃ z i j) y := by
  simp only [cylBase₂_def]
  fin_cases i <;> fin_cases j <;> try exact differentiableAt_const _
  · change DifferentiableAt ℝ (fun z : PhaseSpace 3 ↦ -V₁ (z.1 0) / (z.1 0) ^ 2) y
    exact ((DifferentiableAt.neg hV₁).div ((differentiableAt_id (x := y.1 0)).pow 2)
      (pow_ne_zero 2 hr)).comp y (differentiableAt_qCoord 0 y)
  · change DifferentiableAt ℝ (fun z : PhaseSpace 3 ↦ -V₃ (z.1 2)) y
    exact (hV₃.comp y (differentiableAt_qCoord 2 y)).fun_neg

private theorem differentiableAt_cylVec₂ (x : PhaseSpace 4) (i : Fin 4) :
    DifferentiableAt ℝ (fun y ↦ cylVec₂ y i) x := by
  fin_cases i <;>
    [exact (differentiableAt_pCoord 0 x).fun_pow 2; exact differentiableAt_pCoord 1 x;
      exact (differentiableAt_pCoord 2 x).fun_pow 2; exact differentiableAt_pCoord 3 x]

private theorem differentiableAt_cylHamiltonians₂ {V₁ V₃ : ℝ → ℝ} {S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ}
    {x : PhaseSpace 4} (hr : x.1 0 ≠ 0)
    (hV₁ : DifferentiableAt ℝ V₁ (x.1 0)) (hV₃ : DifferentiableAt ℝ V₃ (x.1 2))
    (h14 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₁₄ (y.1 0) (y.2 0)) x)
    (h24 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₂₄ (y.1 1) (y.2 1)) x)
    (h34 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₃₄ (y.1 2) (y.2 2)) x) (k : Fin 4) :
    DifferentiableAt ℝ (fun y ↦ cylHamiltonians₂ V₁ V₃ S₁₄ S₂₄ S₃₄ y k) x := by
  have hd : ∀ j : Fin 4, DifferentiableAt ℝ
      (fun y ↦ stackelHamiltonians (cylLiftMatrix₂ V₁ V₃ S₁₄ S₂₄ S₃₄) cylVec₂ y j) x := by
    intro j; rw [cylLiftMatrix₂_def]
    exact differentiableAt_stackelHamiltonians (differentiableAt_stackelLiftMatrix
      (differentiableAt_cylBase₂ (by simpa using hr) (by simpa using hV₁) (by simpa using hV₃))
      (differentiableAt_cylLiftCol S₁₄ S₂₄ S₃₄ h14 h24 h34)
      (differentiableAt_const (1 : ℝ))) (differentiableAt_cylVec₂ x)
      (by rw [det_stackelLiftMatrix, det_cylBase₂]; norm_num) j
  fin_cases k <;> [exact hd 0; exact hd 2; exact hd 1; exact hd 3]

/-- Mutual involution of Case 2 Hamiltonians `(H₁, H₂, H₃, H₄)` on `cylDomain`. -/
theorem poissonBracket_cylHamiltonians₂_eq_zero {V₁ V₃ : ℝ → ℝ} {S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ}
    {x : PhaseSpace 4} (hx : x ∈ cylDomain)
    (hV₁ : DifferentiableAt ℝ V₁ (x.1 0)) (hV₃ : DifferentiableAt ℝ V₃ (x.1 2))
    (h14 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₁₄ (y.1 0) (y.2 0)) x)
    (h24 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₂₄ (y.1 1) (y.2 1)) x)
    (h34 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₃₄ (y.1 2) (y.2 2)) x) (a b : Fin 4) :
    (stdOmega 4).poissonBracket
        (fun y ↦ cylHamiltonians₂ V₁ V₃ S₁₄ S₂₄ S₃₄ y a)
        (fun y ↦ cylHamiltonians₂ V₁ V₃ S₁₄ S₂₄ S₃₄ y b) x = 0 ∧
      (paperOmega 4).poissonBracket
        (fun y ↦ cylHamiltonians₂ V₁ V₃ S₁₄ S₂₄ S₃₄ y a)
        (fun y ↦ cylHamiltonians₂ V₁ V₃ S₁₄ S₂₄ S₃₄ y b) x = 0 := by
  have hr : x.1 0 ≠ 0 := (mem_cylDomain_iff x).mp hx
  let perm : Fin 4 → Fin 4 := ![0, 2, 1, 3]
  have heq : ∀ k, (fun y ↦ cylHamiltonians₂ V₁ V₃ S₁₄ S₂₄ S₃₄ y k) =
      fun y ↦ stackelHamiltonians (cylLiftMatrix₂ V₁ V₃ S₁₄ S₂₄ S₃₄) cylVec₂ y (perm k) :=
    fun k ↦ by funext y; fin_cases k <;> rfl
  have hstd : (stdOmega 4).poissonBracket
      (fun y ↦ cylHamiltonians₂ V₁ V₃ S₁₄ S₂₄ S₃₄ y a)
      (fun y ↦ cylHamiltonians₂ V₁ V₃ S₁₄ S₂₄ S₃₄ y b) x = 0 := by
    rw [heq a, heq b, cylLiftMatrix₂_def]
    exact poissonBracket_stackelLiftHamiltonians_eq_zero (bottom := fun _ _ ↦ 1)
      (isConfigRowSeparated_cylBase₂ V₁ V₃).isRowSeparated isSeparatedVec_cylVec₂
      (differentiableAt_cylBase₂ (by simpa using hr) (by simpa using hV₁) (by simpa using hV₃))
      (differentiableAt_cylLiftCol S₁₄ S₂₄ S₃₄ h14 h24 h34)
      (differentiableAt_const (1 : ℝ)) (differentiableAt_cylVec₂ x) (by simp) one_ne_zero
      (perm a) (perm b)
  exact ⟨hstd, (poissonBracket_paperOmega_eq_zero_iff _ _ x).mpr hstd⟩

/-- **Case 2 gauge-shift disproof (part 1)**: no momentum shift `p_z ↦ p_z + c(z) p_u`
eliminates `S₃₄(z)` from `H₃ = p_z² + V₃(z) p_φ + (V₃(z) S₂₄ + S₃₄(z)) p_u` when `S₃₄(z) ≠ 0`.
-/
theorem erratum_case2_shift_pz_does_not_eliminate_S34 (V₃ s₂ s₃ c : ℝ → ℝ) (φ z : ℝ)
    (hs₃ : s₃ z ≠ 0) :
    ¬ ∀ pφ pz pu : ℝ,
      (pz + c z * pu) ^ 2 + V₃ z * pφ + (V₃ z * s₂ φ + s₃ z) * pu =
        pz ^ 2 + V₃ z * pφ + V₃ z * s₂ φ * pu := by
  intro h
  have h1 := h 0 1 1; have hm1 := h 0 (-1) 1; have h0 := h 0 0 1
  have hc : c z = 0 := by linarith
  rw [hc] at h0; ring_nf at h0; exact hs₃ (by linarith)

/-- Case 2 modified Hamiltonian `H̃₁ = H₁ + r⁻² H₂²`. -/
def cylTildeHamiltonians₂ (V₁ V₃ : ℝ → ℝ) (S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ)
    (x : PhaseSpace 4) : Fin 4 → ℝ :=
  let H := cylHamiltonians₂ V₁ V₃ S₁₄ S₂₄ S₃₄ x
  ![H 0 + ((x.1 0) ^ 2)⁻¹ * (H 1) ^ 2, H 1, H 2, H 3]

/-- **Case 2 quartic-term expansion (part 2)**: expanding `H̃₁ = H₁ + r⁻² H₂²` under
`S₂₄(φ, p_φ) = τ₁(φ) + τ₂(φ) p_φ` exhibits explicit cubic `2 r⁻² τ₂ p_φ² p_u` and quartic
`r⁻² τ₂² p_φ² p_u²` momentum terms whenever `τ₂ ≠ 0`. -/
theorem erratum_case2_ansatz_expansion (V₁ V₃ σ₁ σ₂ τ₁ τ₂ : ℝ → ℝ) {x : PhaseSpace 4}
    (hr : x.1 0 ≠ 0) :
    cylTildeHamiltonians₂ V₁ V₃ (fun r p ↦ σ₁ r + σ₂ r * p) (fun φ p ↦ τ₁ φ + τ₂ φ * p)
        (fun _ _ ↦ 0) x 0 =
      (x.2 0) ^ 2 + ((x.1 0) ^ 2)⁻¹ * (x.2 1) ^ 2 + (x.2 2) ^ 2 +
        σ₂ (x.1 0) * x.2 0 * x.2 3 +
        ((V₃ (x.1 2) * (x.1 0) ^ 2 + V₁ (x.1 0)) * τ₂ (x.1 1) + 2 * τ₁ (x.1 1)) *
          ((x.1 0) ^ 2)⁻¹ * x.2 1 * x.2 3 +
        ((V₃ (x.1 2) * (x.1 0) ^ 2 + V₁ (x.1 0)) / (x.1 0) ^ 2) * x.2 1 +
        (σ₁ (x.1 0) + (V₃ (x.1 2) * (x.1 0) ^ 2 + V₁ (x.1 0)) * τ₁ (x.1 1) / (x.1 0) ^ 2) *
          x.2 3 +
        ((x.1 0) ^ 2)⁻¹ * (τ₁ (x.1 1)) ^ 2 * (x.2 3) ^ 2 +
        2 * ((x.1 0) ^ 2)⁻¹ * τ₂ (x.1 1) * (x.2 1) ^ 2 * x.2 3 +
        2 * ((x.1 0) ^ 2)⁻¹ * τ₁ (x.1 1) * τ₂ (x.1 1) * x.2 1 * (x.2 3) ^ 2 +
        ((x.1 0) ^ 2)⁻¹ * (τ₂ (x.1 1)) ^ 2 * (x.2 1) ^ 2 * (x.2 3) ^ 2 := by
  change cylHamiltonians₂ _ _ _ _ _ x 0 +
      ((x.1 0) ^ 2)⁻¹ * (cylHamiltonians₂ _ _ _ _ _ x 1) ^ 2 = _
  rw [cylHamiltonians₂_zero _ _ _ hr, cylHamiltonians₂_one]; field_simp [hr]; ring

/-- **Case 2 non-quadraticity witness (`τ₂ ≠ 0`)**: for `V₁ = V₃ = 0, S₁₄ = S₃₄ = 0`,
and `S₂₄(φ, p_φ) = p_φ` (`τ₁ = 0, τ₂ = 1`), `H̃₁ = H₁ + r⁻² H₂²` is NOT a quadratic polynomial in
the momenta at `q₀ = (1, 0, 0, 0) ∈ cylDomain`. -/
theorem erratum_case2_not_quadratic_in_momenta :
    let q₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 0, 0, 0]
    (q₀, (0 : EuclideanSpace ℝ (Fin 4))) ∈ cylDomain ∧
    ¬ ∃ (gInv : Matrix (Fin 4) (Fin 4) ℝ) (A : Fin 4 → ℝ) (U : ℝ),
      ∀ p : EuclideanSpace ℝ (Fin 4),
        cylTildeHamiltonians₂ (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ pφ ↦ pφ)
            (fun _ _ ↦ 0) (q₀, p) 0 =
          (∑ μ : Fin 4, ∑ ν : Fin 4, gInv μ ν * p μ * p ν) + (∑ μ : Fin 4, A μ * p μ) + U := by
  intro q₀
  refine ⟨by simp [q₀], fun ⟨gInv, A, U, hquad⟩ ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 1, 0, 1]
  have hval : ∀ t : ℝ, cylTildeHamiltonians₂ (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0)
      (fun _ pφ ↦ pφ) (fun _ _ ↦ 0) (q₀, t • v) 0 = t ^ 2 + 2 * t ^ 3 + t ^ 4 := fun t ↦ by
    change cylHamiltonians₂ _ _ _ _ _ (q₀, t • v) 0 +
        ((q₀ 0) ^ 2)⁻¹ * (cylHamiltonians₂ _ _ _ _ _ (q₀, t • v) 1) ^ 2 = _
    rw [cylHamiltonians₂_zero _ _ _ (by simp [q₀]), cylHamiltonians₂_one]
    simp [q₀, v]; ring
  let α : ℝ := ∑ μ : Fin 4, ∑ ν : Fin 4, gInv μ ν * v μ * v ν
  let β : ℝ := ∑ μ : Fin 4, A μ * v μ
  have hpoly : ∀ t : ℝ, t ^ 2 + 2 * t ^ 3 + t ^ 4 = α * t ^ 2 + β * t + U := fun t ↦ by
    have ht := (hval t).symm.trans (hquad (t • v))
    have hq : (∑ μ : Fin 4, ∑ ν : Fin 4, gInv μ ν * (t • v) μ * (t • v) ν) = α * t ^ 2 := by
      simp only [PiLp.smul_apply, smul_eq_mul, α, Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by ring
    have hl : (∑ μ : Fin 4, A μ * (t • v) μ) = β * t := by
      simp only [PiLp.smul_apply, smul_eq_mul, β, Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ ↦ by ring
    rw [hq, hl] at ht; exact ht
  have e0 := hpoly 0; have e1 := hpoly 1; have em1 := hpoly (-1); have e2 := hpoly 2
  linarith

/-- **Sharp Repair for Case 2 (Gauge elimination)**: `cylGaugeEquiv Φ₂ 0` eliminates `S₂₄(φ)`. -/
theorem cylHamiltonians₂_comp_cylGaugeEquiv {V₁ V₃ : ℝ → ℝ} {S₁₄ S₃₄ : ℝ → ℝ → ℝ}
    {s₂ : ℝ → ℝ} (Φ₂ : ℝ → ℝ) (hΦ₂ : ContDiff ℝ ∞ Φ₂) (hs₂ : deriv Φ₂ = s₂)
    {x : PhaseSpace 4} (hx : x ∈ cylDomain) (j : Fin 4) :
    cylHamiltonians₂ V₁ V₃ S₁₄ (fun _ _ ↦ 0) S₃₄
        (cylGaugeEquiv Φ₂ (fun _ ↦ 0) hΦ₂ contDiff_const hs₂
          (by funext _; simp : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0) x) j =
      cylHamiltonians₂ V₁ V₃ S₁₄ (fun φ _ ↦ s₂ φ) S₃₄ x j := by
  have hr : x.1 0 ≠ 0 := (mem_cylDomain_iff x).mp hx
  have hx' : (cylGaugeEquiv Φ₂ (fun _ ↦ 0) hΦ₂ contDiff_const hs₂
      (by funext _; simp : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0) x).1 0 ≠ 0 := by
    rw [cylGaugeEquiv_apply, cylGaugeMap_def]; simpa using hr
  fin_cases j
  · change cylHamiltonians₂ _ _ _ _ _ _ 0 = cylHamiltonians₂ _ _ _ _ _ _ 0
    rw [cylHamiltonians₂_zero _ _ _ hx', cylHamiltonians₂_zero _ _ _ hr,
      cylGaugeEquiv_apply, cylGaugeMap_def]; simp; ring
  · rw [cylGaugeEquiv_apply, cylGaugeMap_def]; simp
  · rw [cylGaugeEquiv_apply, cylGaugeMap_def]; simp; ring
  · rw [cylGaugeEquiv_apply, cylGaugeMap_def]; simp

/-- **Sharp Repair for Case 2 (Quadratic Hamiltonian)**: keeping `S₂₄ = 0` and setting
`S₁₄(r, p_r) = σ₁(r) + σ₂(r) p_r`, `S₃₄(z, p_z) = κ₁(z) + κ₂(z) p_z` yields a purely quadratic
`H̃₁ = H₁ + r⁻² H₂²` with `g^{ru} = σ₂(r)/2`, `g^{zu} = κ₂(z)/2`, and `A_u = σ₁(r) + κ₁(z)`. -/
theorem cylTildeHamiltonians₂_zero_repaired_quad (V₁ V₃ σ₁ σ₂ κ₁ κ₂ : ℝ → ℝ)
    {x : PhaseSpace 4} (hr : x.1 0 ≠ 0) :
    cylTildeHamiltonians₂ V₁ V₃ (fun r p ↦ σ₁ r + σ₂ r * p) (fun _ _ ↦ 0)
        (fun z p ↦ κ₁ z + κ₂ z * p) x 0 =
      (x.2 0) ^ 2 + ((x.1 0) ^ 2)⁻¹ * (x.2 1) ^ 2 + (x.2 2) ^ 2 +
        σ₂ (x.1 0) * x.2 0 * x.2 3 + κ₂ (x.1 2) * x.2 2 * x.2 3 +
        ((V₃ (x.1 2) * (x.1 0) ^ 2 + V₁ (x.1 0)) / (x.1 0) ^ 2) * x.2 1 +
        (σ₁ (x.1 0) + κ₁ (x.1 2)) * x.2 3 := by
  change cylHamiltonians₂ _ _ _ _ _ x 0 +
      ((x.1 0) ^ 2)⁻¹ * (cylHamiltonians₂ _ _ _ _ _ x 1) ^ 2 = _
  rw [cylHamiltonians₂_zero _ _ _ hr, cylHamiltonians₂_one]; field_simp [hr]; ring

/-- Mutual involution of the Case 2 modified basis `(H̃₁, H₂, H₃, H₄)` on `cylDomain`. -/
theorem poissonBracket_cylTildeHamiltonians₂_eq_zero {V₁ V₃ : ℝ → ℝ} {S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ}
    {x : PhaseSpace 4} (hx : x ∈ cylDomain)
    (hV₁ : DifferentiableAt ℝ V₁ (x.1 0)) (hV₃ : DifferentiableAt ℝ V₃ (x.1 2))
    (h14 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₁₄ (y.1 0) (y.2 0)) x)
    (h24 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₂₄ (y.1 1) (y.2 1)) x)
    (h34 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₃₄ (y.1 2) (y.2 2)) x) (a b : Fin 4) :
    (stdOmega 4).poissonBracket
        (fun y ↦ cylTildeHamiltonians₂ V₁ V₃ S₁₄ S₂₄ S₃₄ y a)
        (fun y ↦ cylTildeHamiltonians₂ V₁ V₃ S₁₄ S₂₄ S₃₄ y b) x = 0 ∧
      (paperOmega 4).poissonBracket
        (fun y ↦ cylTildeHamiltonians₂ V₁ V₃ S₁₄ S₂₄ S₃₄ y a)
        (fun y ↦ cylTildeHamiltonians₂ V₁ V₃ S₁₄ S₂₄ S₃₄ y b) x = 0 := by
  have hr : x.1 0 ≠ 0 := (mem_cylDomain_iff x).mp hx
  let H : Fin 4 → PhaseSpace 4 → ℝ := fun k y ↦ cylHamiltonians₂ V₁ V₃ S₁₄ S₂₄ S₃₄ y k
  have hH : ∀ k, DifferentiableAt ℝ (H k) x :=
    differentiableAt_cylHamiltonians₂ hr hV₁ hV₃ h14 h24 h34
  have hpb : ∀ i j, (stdOmega 4).poissonBracket (H i) (H j) x = 0 := fun i j ↦
    (poissonBracket_cylHamiltonians₂_eq_zero hx hV₁ hV₃ h14 h24 h34 i j).1
  have hR_pb : ∀ k : Fin 3,
      (stdOmega 4).poissonBracket (fun y : PhaseSpace 4 ↦ ((y.1 0) ^ 2)⁻¹) (H k.succ) x = 0 :=
    fun k ↦ poissonBracket_stdOmega_q0_fn_left (by decide) (fun r : ℝ ↦ (r ^ 2)⁻¹)
      (((differentiableAt_id (x := x.1 0)).pow 2).inv (pow_ne_zero 2 hr)) (hH k.succ)
      (pderivP_eq_zero_of_const_along fun t ↦ by fin_cases k <;> simp [H, pBasisVec_def])
  have h0k : ∀ k : Fin 3,
      (stdOmega 4).poissonBracket
        (fun y ↦ cylTildeHamiltonians₂ V₁ V₃ S₁₄ S₂₄ S₃₄ y 0) (H k.succ) x = 0 := fun k ↦
    poissonBracket_stdOmega_add_inv_rSq_sq hr hH (hH k.succ) (hR_pb k) (hpb 0 _) (hpb 1 _)
  have hstd := poissonBracket_stdOmega_fin4_modified
    (F := cylTildeHamiltonians₂ V₁ V₃ S₁₄ S₂₄ S₃₄) rfl
    (fun k ↦ by fin_cases k <;> rfl) h0k hpb a b
  exact ⟨hstd, (poissonBracket_paperOmega_eq_zero_iff _ _ x).mpr hstd⟩

/-- Non-preservation of original `H₁` dynamics in repaired Case 2 (`{H̃₁, H₁} ≠ 0`). -/
theorem cylTildeHamiltonians₂_not_preserve_H₁ (V₁ V₃ σ₁ σ₂ κ₁ κ₂ : ℝ → ℝ)
    (hV₁ : DifferentiableAt ℝ V₁ 1) (hV₃ : DifferentiableAt ℝ V₃ 0)
    (hσ₁ : DifferentiableAt ℝ σ₁ 1) (hσ₂ : DifferentiableAt ℝ σ₂ 1)
    (hκ₁ : DifferentiableAt ℝ κ₁ 0) (hκ₂ : DifferentiableAt ℝ κ₂ 0) :
    let x₀ : PhaseSpace 4 := (WithLp.toLp 2 ![1, 0, 0, 0], WithLp.toLp 2 ![1, 1, 0, 0])
    x₀ ∈ cylDomain ∧
      (stdOmega 4).poissonBracket
          (fun y ↦ cylTildeHamiltonians₂ V₁ V₃ (fun r p ↦ σ₁ r + σ₂ r * p) (fun _ _ ↦ 0)
            (fun z p ↦ κ₁ z + κ₂ z * p) y 0)
          (fun y ↦ cylHamiltonians₂ V₁ V₃ (fun r p ↦ σ₁ r + σ₂ r * p) (fun _ _ ↦ 0)
            (fun z p ↦ κ₁ z + κ₂ z * p) y 0) x₀ = -4 := by
  intro x₀
  have hx₀ : x₀ ∈ cylDomain := by simp [x₀]
  have hx₀' : x₀.1 0 ≠ 0 := (mem_cylDomain_iff x₀).mp hx₀
  refine ⟨hx₀, ?_⟩
  let S₁₄ := fun r p ↦ σ₁ r + σ₂ r * p
  let S₃₄ := fun z p ↦ κ₁ z + κ₂ z * p
  let H := fun k y ↦ cylHamiltonians₂ V₁ V₃ S₁₄ (fun _ _ ↦ 0) S₃₄ y k
  have h14 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₁₄ (y.1 0) (y.2 0)) x₀ :=
    (hσ₁.comp x₀ (differentiableAt_qCoord 0 x₀)).fun_add
      ((hσ₂.comp x₀ (differentiableAt_qCoord 0 x₀)).fun_mul (differentiableAt_pCoord 0 x₀))
  have h34 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₃₄ (y.1 2) (y.2 2)) x₀ :=
    (hκ₁.comp x₀ (differentiableAt_qCoord 2 x₀)).fun_add
      ((hκ₂.comp x₀ (differentiableAt_qCoord 2 x₀)).fun_mul (differentiableAt_pCoord 2 x₀))
  have hH : ∀ k, DifferentiableAt ℝ (H k) x₀ :=
    differentiableAt_cylHamiltonians₂ hx₀' hV₁ hV₃ h14 (differentiableAt_const 0) h34
  have hpb10 : (stdOmega 4).poissonBracket (H 1) (H 0) x₀ = 0 :=
    (poissonBracket_cylHamiltonians₂_eq_zero hx₀ hV₁ hV₃ h14 (differentiableAt_const 0) h34 1 0).1
  have hpH0 : pderivP 0 (H 0) x₀ = 2 := by
    rw [pderivP_def, pderiv_along_eq_deriv (hH 0)]
    have hray : (fun t : ℝ ↦ H 0 (x₀ + t • pBasisVec 0)) = fun t ↦ H 0 x₀ + 2 * t + t ^ 2 := by
      funext t
      have hr : (x₀ + t • pBasisVec 0).1 0 ≠ 0 := by simp [x₀, pBasisVec_def]
      simp only [H]; rw [cylHamiltonians₂_zero _ _ _ hr, cylHamiltonians₂_zero _ _ _ hx₀']
      simp [x₀, pBasisVec_def, S₁₄, S₃₄]; ring
    rw [hray]
    have hd := (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (H 0 x₀)).fun_add
      (hasDerivAt_pow 2 (0 : ℝ))
    simpa using hd.deriv
  have hR : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ ((y.1 0) ^ 2)⁻¹) x₀ :=
    diffAt_inv_rSq x₀ hx₀'
  change (stdOmega 4).poissonBracket (fun y ↦ H 0 y + ((y.1 0) ^ 2)⁻¹ * (H 1 y) ^ 2) (H 0) x₀ = -4
  rw [poissonBracket_stdOmega_add_left (hH 0) (hR.fun_mul ((hH 1).fun_pow 2)) (hH 0),
    poissonBracket_stdOmega_mul_left hR ((hH 1).fun_pow 2) (hH 0),
    poissonBracket_stdOmega_sq_left (hH 1) (hH 0), (stdOmega 4).poissonBracket_self _ x₀, hpb10,
    poissonBracket_stdOmega_inv_rSq_left hx₀' (hH 0), hpH0,
    show H 1 x₀ = 1 by simp [H, x₀], show x₀.1 0 = 1 by simp [x₀]]
  norm_num

/-! ### 5. Case 3: One cyclic coordinate `z` and trajectory-level equivalence (`L1207-1222`) -/

/-- Case 3 separated Stäckel vector `(p_r², p_φ², p_z, p_u)`. -/
def cylVec₃ (x : PhaseSpace 4) : Fin 4 → ℝ := ![(x.2 0) ^ 2, (x.2 1) ^ 2, x.2 2, x.2 3]

/-- Unfolding lemma for `cylVec₃`. -/
theorem cylVec₃_def (x : PhaseSpace 4) :
    cylVec₃ x = ![(x.2 0) ^ 2, (x.2 1) ^ 2, x.2 2, x.2 3] := by rfl

/-- `cylVec₃` is a separated Stäckel vector. -/
theorem isSeparatedVec_cylVec₃ : IsSeparatedVec cylVec₃ := by
  rw [isSeparatedVec_iff]; intro i x y _ hp; fin_cases i <;> simp_all [cylVec₃_def]

/-- Case 3 lifted Hamiltonians `(H₁, H₂, H₃, H₄)`. -/
def cylHamiltonians₃ (V₁ V₂ : ℝ → ℝ) (S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ) (x : PhaseSpace 4) :
    Fin 4 → ℝ :=
  stackelHamiltonians (cylLiftMatrix₃ V₁ V₂ S₁₄ S₂₄ S₃₄) cylVec₃ x

/-- Explicit formula for `H₁` in Case 3 on `cylDomain` (`r ≠ 0`). -/
theorem cylHamiltonians₃_zero {V₁ V₂ : ℝ → ℝ} (S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ)
    {x : PhaseSpace 4} (hr : x.1 0 ≠ 0) :
    cylHamiltonians₃ V₁ V₂ S₁₄ S₂₄ S₃₄ x 0 =
      (x.2 0) ^ 2 + (x.2 1) ^ 2 / (x.1 0) ^ 2 +
        ((V₁ (x.1 0) * (x.1 0) ^ 2 + V₂ (x.1 1)) * x.2 2) / (x.1 0) ^ 2 +
        ((V₁ (x.1 0) * (x.1 0) ^ 2 + V₂ (x.1 1)) * S₃₄ (x.1 2) (x.2 2) +
          S₁₄ (x.1 0) (x.2 0) * (x.1 0) ^ 2 + S₂₄ (x.1 1) (x.2 1)) * x.2 3 / (x.1 0) ^ 2 := by
  change stackelHamiltonians (cylLiftMatrix₃ V₁ V₂ S₁₄ S₂₄ S₃₄) cylVec₃ x (0 : Fin 3).castSucc = _
  rw [cylLiftMatrix₃_def, cyl_lift_castSucc (cylBase₃ V₁ V₂) _ _ _ _ x (by simp) 0]
  simp only [cylVec₃_def, inv_cylBase₃, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
    Matrix.head_cons, dropLastPhase_fst_apply, Fin.castSucc_zero, Fin.castSucc_one]
  field_simp [hr]; ring

/-- Explicit formula for `H₂` in Case 3. -/
@[simp] theorem cylHamiltonians₃_one (V₁ V₂ : ℝ → ℝ) (S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ)
    (x : PhaseSpace 4) :
    cylHamiltonians₃ V₁ V₂ S₁₄ S₂₄ S₃₄ x 1 =
      (x.2 1) ^ 2 + V₂ (x.1 1) * x.2 2 +
        (V₂ (x.1 1) * S₃₄ (x.1 2) (x.2 2) + S₂₄ (x.1 1) (x.2 1)) * x.2 3 := by
  change stackelHamiltonians (cylLiftMatrix₃ V₁ V₂ S₁₄ S₂₄ S₃₄) cylVec₃ x (1 : Fin 3).castSucc = _
  rw [cylLiftMatrix₃_def, cyl_lift_castSucc (cylBase₃ V₁ V₂) _ _ _ _ x (by simp) 1]
  simp only [cylVec₃_def, inv_cylBase₃, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
    Matrix.head_cons, dropLastPhase_fst_apply, Fin.castSucc_one]; ring

/-- Explicit formula for `H₃` in Case 3. -/
@[simp] theorem cylHamiltonians₃_two (V₁ V₂ : ℝ → ℝ) (S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ)
    (x : PhaseSpace 4) :
    cylHamiltonians₃ V₁ V₂ S₁₄ S₂₄ S₃₄ x 2 = x.2 2 + S₃₄ (x.1 2) (x.2 2) * x.2 3 := by
  change stackelHamiltonians (cylLiftMatrix₃ V₁ V₂ S₁₄ S₂₄ S₃₄) cylVec₃ x (2 : Fin 3).castSucc = _
  rw [cylLiftMatrix₃_def, cyl_lift_castSucc (cylBase₃ V₁ V₂) _ _ _ _ x (by simp) 2]
  simp only [cylVec₃_def, inv_cylBase₃, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
    Matrix.head_cons, dropLastPhase_fst_apply]; ring

/-- Explicit formula for `H₄ = p_u` in Case 3. -/
@[simp] theorem cylHamiltonians₃_three (V₁ V₂ : ℝ → ℝ) (S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ)
    (x : PhaseSpace 4) :
    cylHamiltonians₃ V₁ V₂ S₁₄ S₂₄ S₃₄ x 3 = x.2 3 := by
  change stackelHamiltonians (cylLiftMatrix₃ V₁ V₂ S₁₄ S₂₄ S₃₄) cylVec₃ x (Fin.last 3) = _
  rw [cylLiftMatrix₃_def, stackelLiftHamiltonians_last (cylBase₃ V₁ V₂) _ _ _ x (by simp)
    one_ne_zero]; simp [cylVec₃_def]

private theorem differentiableAt_cylBase₃ {V₁ V₂ : ℝ → ℝ} {y : PhaseSpace 3} (hr : y.1 0 ≠ 0)
    (hV₁ : DifferentiableAt ℝ V₁ (y.1 0)) (hV₂ : DifferentiableAt ℝ V₂ (y.1 1)) (i j : Fin 3) :
    DifferentiableAt ℝ (fun z ↦ cylBase₃ V₁ V₂ z i j) y := by
  simp only [cylBase₃_def]
  fin_cases i <;> fin_cases j <;> try exact differentiableAt_const _
  · change DifferentiableAt ℝ (fun z : PhaseSpace 3 ↦ -(1 / (z.1 0) ^ 2)) y
    exact (((differentiableAt_const (1 : ℝ)).div ((differentiableAt_id (x := y.1 0)).pow 2)
      (pow_ne_zero 2 hr)).comp y (differentiableAt_qCoord 0 y)).fun_neg
  · change DifferentiableAt ℝ (fun z : PhaseSpace 3 ↦ -V₁ (z.1 0)) y
    exact (hV₁.comp y (differentiableAt_qCoord 0 y)).fun_neg
  · change DifferentiableAt ℝ (fun z : PhaseSpace 3 ↦ -V₂ (z.1 1)) y
    exact (hV₂.comp y (differentiableAt_qCoord 1 y)).fun_neg

private theorem differentiableAt_cylVec₃ (x : PhaseSpace 4) (i : Fin 4) :
    DifferentiableAt ℝ (fun y ↦ cylVec₃ y i) x := by
  fin_cases i <;>
    [exact (differentiableAt_pCoord 0 x).fun_pow 2; exact (differentiableAt_pCoord 1 x).fun_pow 2;
      exact differentiableAt_pCoord 2 x; exact differentiableAt_pCoord 3 x]

private theorem differentiableAt_cylHamiltonians₃ {V₁ V₂ : ℝ → ℝ} {S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ}
    {x : PhaseSpace 4} (hr : x.1 0 ≠ 0)
    (hV₁ : DifferentiableAt ℝ V₁ (x.1 0)) (hV₂ : DifferentiableAt ℝ V₂ (x.1 1))
    (h14 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₁₄ (y.1 0) (y.2 0)) x)
    (h24 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₂₄ (y.1 1) (y.2 1)) x)
    (h34 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₃₄ (y.1 2) (y.2 2)) x) (k : Fin 4) :
    DifferentiableAt ℝ (fun y ↦ cylHamiltonians₃ V₁ V₂ S₁₄ S₂₄ S₃₄ y k) x := by
  change DifferentiableAt ℝ (fun y ↦ stackelHamiltonians
    (cylLiftMatrix₃ V₁ V₂ S₁₄ S₂₄ S₃₄) cylVec₃ y k) x
  rw [cylLiftMatrix₃_def]
  exact differentiableAt_stackelHamiltonians (differentiableAt_stackelLiftMatrix
    (differentiableAt_cylBase₃ (by simpa using hr) (by simpa using hV₁) (by simpa using hV₂))
    (differentiableAt_cylLiftCol S₁₄ S₂₄ S₃₄ h14 h24 h34)
    (differentiableAt_const (1 : ℝ))) (differentiableAt_cylVec₃ x)
    (by rw [det_stackelLiftMatrix, det_cylBase₃]; norm_num) k

/-- Mutual involution of Case 3 Hamiltonians `(H₁, H₂, H₃, H₄)` on `cylDomain`. -/
theorem poissonBracket_cylHamiltonians₃_eq_zero {V₁ V₂ : ℝ → ℝ} {S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ}
    {x : PhaseSpace 4} (hx : x ∈ cylDomain)
    (hV₁ : DifferentiableAt ℝ V₁ (x.1 0)) (hV₂ : DifferentiableAt ℝ V₂ (x.1 1))
    (h14 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₁₄ (y.1 0) (y.2 0)) x)
    (h24 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₂₄ (y.1 1) (y.2 1)) x)
    (h34 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₃₄ (y.1 2) (y.2 2)) x) (a b : Fin 4) :
    (stdOmega 4).poissonBracket
        (fun y ↦ cylHamiltonians₃ V₁ V₂ S₁₄ S₂₄ S₃₄ y a)
        (fun y ↦ cylHamiltonians₃ V₁ V₂ S₁₄ S₂₄ S₃₄ y b) x = 0 ∧
      (paperOmega 4).poissonBracket
        (fun y ↦ cylHamiltonians₃ V₁ V₂ S₁₄ S₂₄ S₃₄ y a)
        (fun y ↦ cylHamiltonians₃ V₁ V₂ S₁₄ S₂₄ S₃₄ y b) x = 0 := by
  have hr : x.1 0 ≠ 0 := (mem_cylDomain_iff x).mp hx
  have hstd : (stdOmega 4).poissonBracket
      (fun y ↦ cylHamiltonians₃ V₁ V₂ S₁₄ S₂₄ S₃₄ y a)
      (fun y ↦ cylHamiltonians₃ V₁ V₂ S₁₄ S₂₄ S₃₄ y b) x = 0 := by
    change (stdOmega 4).poissonBracket
      (fun y ↦ stackelHamiltonians (cylLiftMatrix₃ V₁ V₂ S₁₄ S₂₄ S₃₄) cylVec₃ y a)
      (fun y ↦ stackelHamiltonians (cylLiftMatrix₃ V₁ V₂ S₁₄ S₂₄ S₃₄) cylVec₃ y b) x = 0
    rw [cylLiftMatrix₃_def]
    exact poissonBracket_stackelLiftHamiltonians_eq_zero (bottom := fun _ _ ↦ 1)
      (isConfigRowSeparated_cylBase₃ V₁ V₂).isRowSeparated isSeparatedVec_cylVec₃
      (differentiableAt_cylBase₃ (by simpa using hr) (by simpa using hV₁) (by simpa using hV₂))
      (differentiableAt_cylLiftCol S₁₄ S₂₄ S₃₄ h14 h24 h34)
      (differentiableAt_const (1 : ℝ)) (differentiableAt_cylVec₃ x) (by simp) one_ne_zero a b
  exact ⟨hstd, (poissonBracket_paperOmega_eq_zero_iff _ _ x).mpr hstd⟩

/-- Gauge elimination of `S₃₄(z)` in Case 3 via `cylGaugeEquiv 0 Φ₃`. -/
theorem cylHamiltonians₃_comp_cylGaugeEquiv {V₁ V₂ : ℝ → ℝ} {S₁₄ S₂₄ : ℝ → ℝ → ℝ}
    {s₃ : ℝ → ℝ} (Φ₃ : ℝ → ℝ) (hΦ₃ : ContDiff ℝ ∞ Φ₃) (hs₃ : deriv Φ₃ = s₃)
    {x : PhaseSpace 4} (hx : x ∈ cylDomain) (j : Fin 4) :
    cylHamiltonians₃ V₁ V₂ S₁₄ S₂₄ (fun _ _ ↦ 0)
        (cylGaugeEquiv (fun _ ↦ 0) Φ₃ contDiff_const hΦ₃
          (by funext _; simp : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0) hs₃ x) j =
      cylHamiltonians₃ V₁ V₂ S₁₄ S₂₄ (fun z _ ↦ s₃ z) x j := by
  have hr : x.1 0 ≠ 0 := (mem_cylDomain_iff x).mp hx
  have hx' : (cylGaugeEquiv (fun _ ↦ 0) Φ₃ contDiff_const hΦ₃
      (by funext _; simp : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0) hs₃ x).1 0 ≠ 0 := by
    rw [cylGaugeEquiv_apply, cylGaugeMap_def]; simpa using hr
  fin_cases j
  · change cylHamiltonians₃ _ _ _ _ _ _ 0 = cylHamiltonians₃ _ _ _ _ _ _ 0
    rw [cylHamiltonians₃_zero _ _ _ hx', cylHamiltonians₃_zero _ _ _ hr,
      cylGaugeEquiv_apply, cylGaugeMap_def]; simp; ring
  · rw [cylGaugeEquiv_apply, cylGaugeMap_def]; simp; ring
  all_goals rw [cylGaugeEquiv_apply, cylGaugeMap_def]; simp

/-- Case 3 modified Stäckel basis `(H̃₁ = H₁ + H₃², H₂, H₃, H₄)`. -/
def cylTildeHamiltonians₃ (V₁ V₂ : ℝ → ℝ) (S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ)
    (x : PhaseSpace 4) : Fin 4 → ℝ :=
  let H := cylHamiltonians₃ V₁ V₂ S₁₄ S₂₄ S₃₄ x
  ![H 0 + (H 2) ^ 2, H 1, H 2, H 3]

/-- Quadratic specialization of Case 3 modified Hamiltonian `H̃₁` (`S₃₄ = 0`,
`S₁₄(r, p_r) = σ₁(r) + σ₂(r) p_r`, `S₂₄(φ, p_φ) = τ₁(φ) + τ₂(φ) p_φ`), exhibiting
`A_u = (σ₁(r) r² + τ₁(φ))/r²`, `g^{ru} = σ₂(r)/2`, and `g^{φu} = τ₂(φ)/(2 r²)`. -/
theorem cylTildeHamiltonians₃_zero_quad (V₁ V₂ σ₁ σ₂ τ₁ τ₂ : ℝ → ℝ)
    {x : PhaseSpace 4} (hr : x.1 0 ≠ 0) :
    cylTildeHamiltonians₃ V₁ V₂ (fun r p ↦ σ₁ r + σ₂ r * p) (fun φ p ↦ τ₁ φ + τ₂ φ * p)
        (fun _ _ ↦ 0) x 0 =
      (x.2 0) ^ 2 + ((x.1 0) ^ 2)⁻¹ * (x.2 1) ^ 2 + (x.2 2) ^ 2 +
        σ₂ (x.1 0) * x.2 0 * x.2 3 + (τ₂ (x.1 1) / (x.1 0) ^ 2) * x.2 1 * x.2 3 +
        ((V₁ (x.1 0) * (x.1 0) ^ 2 + V₂ (x.1 1)) / (x.1 0) ^ 2) * x.2 2 +
        ((σ₁ (x.1 0) * (x.1 0) ^ 2 + τ₁ (x.1 1)) / (x.1 0) ^ 2) * x.2 3 := by
  change cylHamiltonians₃ _ _ _ _ _ x 0 + (cylHamiltonians₃ _ _ _ _ _ x 2) ^ 2 = _
  rw [cylHamiltonians₃_zero _ _ _ hr, cylHamiltonians₃_two]; field_simp [hr]; ring

/-- Mutual involution of the Case 3 modified Stäckel basis `(H̃₁, H₂, H₃, H₄)` AND
`{H̃₁, H₁} = 0` on `cylDomain`. -/
theorem poissonBracket_cylTildeHamiltonians₃_eq_zero {V₁ V₂ : ℝ → ℝ} {S₁₄ S₂₄ S₃₄ : ℝ → ℝ → ℝ}
    {x : PhaseSpace 4} (hx : x ∈ cylDomain)
    (hV₁ : DifferentiableAt ℝ V₁ (x.1 0)) (hV₂ : DifferentiableAt ℝ V₂ (x.1 1))
    (h14 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₁₄ (y.1 0) (y.2 0)) x)
    (h24 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₂₄ (y.1 1) (y.2 1)) x)
    (h34 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₃₄ (y.1 2) (y.2 2)) x) (a b : Fin 4) :
    (stdOmega 4).poissonBracket
        (fun y ↦ cylTildeHamiltonians₃ V₁ V₂ S₁₄ S₂₄ S₃₄ y a)
        (fun y ↦ cylTildeHamiltonians₃ V₁ V₂ S₁₄ S₂₄ S₃₄ y b) x = 0 ∧
      (paperOmega 4).poissonBracket
        (fun y ↦ cylTildeHamiltonians₃ V₁ V₂ S₁₄ S₂₄ S₃₄ y a)
        (fun y ↦ cylTildeHamiltonians₃ V₁ V₂ S₁₄ S₂₄ S₃₄ y b) x = 0 ∧
      (stdOmega 4).poissonBracket
        (fun y ↦ cylTildeHamiltonians₃ V₁ V₂ S₁₄ S₂₄ S₃₄ y 0)
        (fun y ↦ cylHamiltonians₃ V₁ V₂ S₁₄ S₂₄ S₃₄ y 0) x = 0 := by
  have hr : x.1 0 ≠ 0 := (mem_cylDomain_iff x).mp hx
  let H : Fin 4 → PhaseSpace 4 → ℝ := fun k y ↦ cylHamiltonians₃ V₁ V₂ S₁₄ S₂₄ S₃₄ y k
  have hH : ∀ k, DifferentiableAt ℝ (H k) x :=
    differentiableAt_cylHamiltonians₃ hr hV₁ hV₂ h14 h24 h34
  have hpb : ∀ i j, (stdOmega 4).poissonBracket (H i) (H j) x = 0 := fun i j ↦
    (poissonBracket_cylHamiltonians₃_eq_zero hx hV₁ hV₂ h14 h24 h34 i j).1
  have h0k : ∀ k : Fin 4,
      (stdOmega 4).poissonBracket
        (fun y ↦ cylTildeHamiltonians₃ V₁ V₂ S₁₄ S₂₄ S₃₄ y 0) (H k) x = 0 := fun k ↦ by
    change (stdOmega 4).poissonBracket (fun y ↦ H 0 y + (H 2 y) ^ 2) (H k) x = 0
    rw [poissonBracket_stdOmega_add_left (hH 0) ((hH 2).fun_pow 2) (hH k),
      poissonBracket_stdOmega_sq_left (hH 2) (hH k), hpb 0 k, hpb 2 k]; ring
  have hstd := poissonBracket_stdOmega_fin4_modified
    (F := cylTildeHamiltonians₃ V₁ V₂ S₁₄ S₂₄ S₃₄) rfl (fun k ↦ by fin_cases k <;> rfl)
    (fun k ↦ h0k k.succ) hpb a b
  exact ⟨hstd, (poissonBracket_paperOmega_eq_zero_iff _ _ x).mpr hstd, h0k 0⟩

/-- In Case 3 (`S₃₄ = 0`), `X_{H̃₁} = X_{H₁} + (2 p_z) ∂/∂z`. -/
theorem hamiltonianVectorField_cylTildeHamiltonians₃_zero {V₁ V₂ : ℝ → ℝ}
    {S₁₄ S₂₄ : ℝ → ℝ → ℝ} {x : PhaseSpace 4} (hx : x ∈ cylDomain)
    (hV₁ : DifferentiableAt ℝ V₁ (x.1 0)) (hV₂ : DifferentiableAt ℝ V₂ (x.1 1))
    (h14 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₁₄ (y.1 0) (y.2 0)) x)
    (h24 : DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₂₄ (y.1 1) (y.2 1)) x) :
    (stdOmega 4).hamiltonianVectorField
        (fun y ↦ cylTildeHamiltonians₃ V₁ V₂ S₁₄ S₂₄ (fun _ _ ↦ 0) y 0) x =
      (stdOmega 4).hamiltonianVectorField
        (fun y ↦ cylHamiltonians₃ V₁ V₂ S₁₄ S₂₄ (fun _ _ ↦ 0) y 0) x +
        (2 * x.2 2) • (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (qBasisVec 2) := by
  have hr : x.1 0 ≠ 0 := (mem_cylDomain_iff x).mp hx
  let H₁ := fun y ↦ cylHamiltonians₃ V₁ V₂ S₁₄ S₂₄ (fun _ _ ↦ 0) y 0
  have hH₁ : DifferentiableAt ℝ H₁ x :=
    differentiableAt_cylHamiltonians₃ hr hV₁ hV₂ h14 h24 (differentiableAt_const 0) 0
  have hp2 : DifferentiableAt ℝ (pCoord 2) x := by
    rw [pCoord_def]; exact differentiableAt_pCoord 2 x
  have hHt : DifferentiableAt ℝ (fun y ↦ H₁ y + (pCoord 2 y) ^ 2) x := hH₁.fun_add (hp2.fun_pow 2)
  have heq : (fun y ↦ cylTildeHamiltonians₃ V₁ V₂ S₁₄ S₂₄ (fun _ _ ↦ 0) y 0) =
      fun y ↦ H₁ y + (pCoord 2 y) ^ 2 := funext fun y ↦ by simp [H₁, cylTildeHamiltonians₃]
  rw [heq]
  let v₁ : PhaseSpace 4 := (stdOmega 4).hamiltonianVectorField H₁ x
  let v₂ : PhaseSpace 4 :=
    (stdOmega 4).hamiltonianVectorField (fun y ↦ H₁ y + (pCoord 2 y) ^ 2) x
  have hmain : v₂ = v₁ + (2 * x.2 2) • qBasisVec 2 := by
    rw [show v₂ = (WithLp.toLp 2 fun μ : Fin 4 ↦ pderivP μ (fun y ↦ H₁ y + (pCoord 2 y) ^ 2) x,
        -WithLp.toLp 2 fun μ : Fin 4 ↦ pderivQ μ (fun y ↦ H₁ y + (pCoord 2 y) ^ 2) x) from
          hamiltonianVectorField_stdOmega_apply hHt,
      show v₁ = (WithLp.toLp 2 fun μ : Fin 4 ↦ pderivP μ H₁ x,
        -WithLp.toLp 2 fun μ : Fin 4 ↦ pderivQ μ H₁ x) from
          hamiltonianVectorField_stdOmega_apply hH₁]
    have hsq : (fun y : PhaseSpace 4 ↦ (pCoord 2 y) ^ 2) = fun y ↦ pCoord 2 y * pCoord 2 y :=
      funext fun y ↦ sq (pCoord 2 y)
    ext i
    · change pderivP i (fun y ↦ H₁ y + (pCoord 2 y) ^ 2) x = _
      rw [pderivP_add i hH₁ (hp2.fun_pow 2), hsq, pderivP_mul i hp2 hp2, pderivP_pCoord]
      simp only [Fin.isValue, pCoord_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
        mul_zero, Prod.fst_add, Prod.smul_fst, qBasisVec_fst, PiLp.add_apply, PiLp.smul_apply,
        PiLp.single_apply, smul_eq_mul, add_right_inj]
      by_cases hi : i = 2 <;> [(subst hi; simp; ring); simp [hi, Ne.symm hi]]
    · change -pderivQ i (fun y ↦ H₁ y + (pCoord 2 y) ^ 2) x = _
      rw [pderivQ_add i hH₁ (hp2.fun_pow 2), hsq, pderivQ_mul i hp2 hp2]
      simp [qBasisVec_snd]
  exact hmain

/-- **Case 3 Trajectory Equivalence on `H₃ = c₃` Level Sets**: along any integral curve `γ` in
`cylDomain` of `H̃₁ = H₁ + H₃²` (`S₃₄ = 0`), `p_z(s) = c₃` is conserved and
`γ₁(s) := γ(s) - (2 c₃ s) ∂/∂z` is an exact integral curve of `H₁` sharing all remaining
phase-space coordinates. -/
theorem cylTildeHamiltonians₃_integralCurve_reduction {V₁ V₂ : ℝ → ℝ}
    {S₁₄ S₂₄ : ℝ → ℝ → ℝ} {γ : ℝ → PhaseSpace 4}
    (hγ_dom : ∀ s, γ s ∈ cylDomain)
    (hγ : IsMIntegralCurve γ
      ((stdOmega 4).hamiltonianVectorField
        (fun y ↦ cylTildeHamiltonians₃ V₁ V₂ S₁₄ S₂₄ (fun _ _ ↦ 0) y 0)))
    (hV₁ : ∀ s, DifferentiableAt ℝ V₁ ((γ s).1 0))
    (hV₂ : ∀ s, DifferentiableAt ℝ V₂ ((γ s).1 1))
    (h14 : ∀ s, DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₁₄ (y.1 0) (y.2 0)) (γ s))
    (h24 : ∀ s, DifferentiableAt ℝ (fun y : PhaseSpace 4 ↦ S₂₄ (y.1 1) (y.2 1)) (γ s)) :
    let c₃ := (γ 0).2 2
    let γ₁ : ℝ → PhaseSpace 4 := fun s ↦ γ s - (2 * c₃ * s) • qBasisVec 2
    (∀ s, (γ s).2 2 = c₃) ∧
      IsMIntegralCurve γ₁
        ((stdOmega 4).hamiltonianVectorField
          (fun y ↦ cylHamiltonians₃ V₁ V₂ S₁₄ S₂₄ (fun _ _ ↦ 0) y 0)) := by
  intro c₃ γ₁
  let H₁ := fun y ↦ cylHamiltonians₃ V₁ V₂ S₁₄ S₂₄ (fun _ _ ↦ 0) y 0
  have hγ0 : ∀ s, (γ s).1 0 ≠ 0 := fun s ↦ (mem_cylDomain_iff (γ s)).mp (hγ_dom s)
  have hode : ∀ s, HasDerivAt γ
      ((stdOmega 4).hamiltonianVectorField
        (fun y ↦ cylTildeHamiltonians₃ V₁ V₂ S₁₄ S₂₄ (fun _ _ ↦ 0) y 0) (γ s)) s := fun s ↦
    hasDerivWithinAt_univ.mp
      ((TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn.mp
        (hγ.isMIntegralCurveOn Set.univ)) s (Set.mem_univ s))
  have hpz_const : ∀ s, (γ s).2 2 = c₃ := by
    have hd0 : ∀ s, HasDerivAt (fun τ ↦ (γ τ).2 2) 0 s := fun s ↦ by
      have hd := (pProjCLM 2).hasFDerivAt.comp_hasDerivAt s (hode s)
      rw [hamiltonianVectorField_cylTildeHamiltonians₃_zero (hγ_dom s) (hV₁ s) (hV₂ s) (h14 s)
        (h24 s)] at hd
      have hH₁ : DifferentiableAt ℝ H₁ (γ s) := differentiableAt_cylHamiltonians₃ (hγ0 s)
        (hV₁ s) (hV₂ s) (h14 s) (h24 s) (differentiableAt_const 0) 0
      let vf : PhaseSpace 4 := (stdOmega 4).hamiltonianVectorField H₁ (γ s)
      have hd' : HasDerivAt (fun τ ↦ (γ τ).2 2)
          (pProjCLM 2 (vf + (2 * (γ s).2 2) • qBasisVec 2)) s := hd
      rw [show vf = (WithLp.toLp 2 fun μ : Fin 4 ↦ pderivP μ H₁ (γ s),
        -WithLp.toLp 2 fun μ : Fin 4 ↦ pderivQ μ H₁ (γ s)) from
          hamiltonianVectorField_stdOmega_apply hH₁] at hd'
      have hq2 : pderivQ 2 H₁ (γ s) = 0 := pderivQ_eq_zero_of_const_along fun t ↦ by
        have hr' : (γ s + t • qBasisVec 2).1 0 ≠ 0 := by simpa [qBasisVec_def] using hγ0 s
        simp only [H₁]; rw [cylHamiltonians₃_zero _ _ _ hr', cylHamiltonians₃_zero _ _ _ (hγ0 s)]
        simp [qBasisVec_def]
      simpa [pProjCLM, qBasisVec_snd, hq2] using hd'
    exact fun s ↦ is_const_of_deriv_eq_zero (fun τ ↦ (hd0 τ).differentiableAt)
      (fun τ ↦ (hd0 τ).deriv) s 0
  refine ⟨hpz_const, ?_⟩
  rw [isMIntegralCurve_iff_isMIntegralCurveOn, TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn]
  intro s _; apply hasDerivWithinAt_univ.mpr
  have hc : HasDerivAt (fun τ : ℝ ↦ 2 * c₃ * τ) (2 * c₃) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * c₃)
  let vf : PhaseSpace 4 := (stdOmega 4).hamiltonianVectorField H₁ (γ s)
  have hode_s : HasDerivAt γ (vf + (2 * c₃) • qBasisVec 2) s := by
    have h0 := hode s
    rw [hamiltonianVectorField_cylTildeHamiltonians₃_zero (hγ_dom s) (hV₁ s) (hV₂ s) (h14 s)
      (h24 s), hpz_const s] at h0; exact h0
  have hd_sub := hode_s.sub (hc.smul_const (qBasisVec 2))
  rw [add_sub_cancel_right] at hd_sub
  let vf' : PhaseSpace 4 := (stdOmega 4).hamiltonianVectorField H₁ (γ₁ s)
  have hshift_eq : vf' = vf := by
    let T_inv : PhaseSpace 4 → PhaseSpace 4 := fun z ↦ z + (2 * c₃ * s) • qBasisVec 2
    have hfun : H₁ ∘ T_inv = H₁ := funext fun z ↦ by
      have hbase : cylBase₃ V₁ V₂ (dropLastPhase (T_inv z)) =
          cylBase₃ V₁ V₂ (dropLastPhase z) := by
        simp [cylBase₃_def, dropLastPhase_fst_apply, T_inv, qBasisVec_fst]
      have hmat : cylLiftMatrix₃ V₁ V₂ S₁₄ S₂₄ (fun _ _ ↦ 0) (T_inv z) =
          cylLiftMatrix₃ V₁ V₂ S₁₄ S₂₄ (fun _ _ ↦ 0) z := by
        rw [cylLiftMatrix₃_def]; ext i j
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · rw [stackelLiftMatrix_last_last, stackelLiftMatrix_last_last]
        · rw [stackelLiftMatrix_last_castSucc, stackelLiftMatrix_last_castSucc]
        · rw [stackelLiftMatrix_castSucc_last, stackelLiftMatrix_castSucc_last]
          fin_cases i' <;> simp [T_inv, qBasisVec_def]
        · rw [stackelLiftMatrix_castSucc_castSucc, stackelLiftMatrix_castSucc_castSucc, hbase]
      have hvec : cylVec₃ (T_inv z) = cylVec₃ z := by
        ext i; fin_cases i <;> simp [cylVec₃_def, T_inv, qBasisVec_def]
      simp only [Function.comp_apply, H₁, cylHamiltonians₃, stackelHamiltonians_def, hmat, hvec]
    have hT_fd : HasFDerivAt T_inv (ContinuousLinearMap.id ℝ (PhaseSpace 4)) (γ₁ s) := by
      simpa [T_inv] using (hasFDerivAt_id (γ₁ s)).add_const ((2 * c₃ * s) • qBasisVec 2)
    have hH₁_γ : DifferentiableAt ℝ H₁ (γ s) := differentiableAt_cylHamiltonians₃ (hγ0 s)
      (hV₁ s) (hV₂ s) (h14 s) (h24 s) (differentiableAt_const 0) 0
    have hT_eq : T_inv (γ₁ s) = γ s := by simp [T_inv, γ₁]
    have hcomp : HasFDerivAt H₁ (fderiv ℝ H₁ (γ s)) (γ₁ s) := by
      have hd := HasFDerivAt.comp (γ₁ s) (by rw [hT_eq]; exact hH₁_γ.hasFDerivAt) hT_fd
      rwa [ContinuousLinearMap.comp_id, hfun] at hd
    dsimp only [vf', vf]
    rw [hamiltonianVectorField_stdOmega_apply hcomp.differentiableAt,
      hamiltonianVectorField_stdOmega_apply hH₁_γ]
    ext i <;> simp [pderivP_def, pderivQ_def, hcomp.fderiv]
  exact (by rwa [hshift_eq] : HasDerivAt γ₁ vf' s)

end Papers.arxiv_2509_19950
