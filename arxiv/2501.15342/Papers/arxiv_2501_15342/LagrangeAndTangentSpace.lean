module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinh Nguyen, Keith Promislow, Brian Wetton,
   "Quasisteady patterns in interfaces: Folding and Faceting", arXiv:2501.15342v1,
   https://arxiv.org/abs/2501.15342v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15342.ConstraintVariations

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Lagrange Multipliers, Adjoint Kernel, and Tangent-Space Characterization

Kernel characterization $\ker(\mathcal{M}^\dagger) = \mathrm{span}\{\Psi_1, \Psi_2, \Psi_3\}$,
Lagrange-multiplier stationarity and constrained second-variation optimality, and the
extrinsic-velocity characterization of the admissible tangent space $\mathcal{A}'(\kappa, g)$ in
Sections 3.1–3.3 and Proposition 3 of `arXiv:2501.15342v1` (*Quasisteady patterns in interfaces:
Folding and Faceting* by Vinh Nguyen, Keith Promislow, and Brian Wetton), formalized under standard
Lean axioms.

## Main declarations

- `extrinsicToIntrinsicAdj_constraintGrad₃`, `extrinsicToIntrinsicAdj_constraintGradVec`,
  `linearIndependent_constraintGrad`, `extrinsicToIntrinsicAdj_eq_zero_iff_mem_span`: linear
  independence of $\Psi_1, \Psi_2, \Psi_3$ and exact kernel $\ker(\mathcal{M}^\dagger) =
  \mathrm{span}\{\Psi_1, \Psi_2, \Psi_3\}$.
- `lagrangeLinearComb`, `lagrangeEnergy`, `lagrangeHessianOp`,
  `forall_admissibleTangentSpace_ortho_iff_exists_lagrangeMultiplier`,
  `surfacePairInner_lagrangeLinearComb_elim`: Lagrange-multiplier critical-point characterization
  and elimination of the second-order correction $U_2$.
- `hasDerivAt_lagrangeEnergy`, `hasDerivAt_lagrangeEnergy_eq_zero`,
  `hasDerivAt_deriv_lagrangeEnergy`, `closureConstraint_eq_zero_variations`,
  `nonneg_lagrangeHessianOp_of_isLocalMin_of_constraint_eq`,
  `nonneg_lagrangeHessianOp_of_isLocalMin`: first and second variations of $\mathcal{E}_\Lambda$ and
  constrained second-variation non-negativity $\langle \mathcal{L}_\Lambda U_1, U_1 \rangle \ge 0$.
- `admissibleTangentSpace_eq_range_extrinsicToIntrinsic`, `admissibleTangentSpace_smooth_eq`,
  `range_extrinsicToIntrinsic_sobolevFour_ne_admissibleTangentSpace`: sharp Sobolev and smooth
  extrinsic-velocity characterizations of $\mathcal{A}'(\kappa, g)$ and $H^4(\mathbb{S})^2$
  counterexample on `unitPerimeterCircle`.

## Source correspondence

Sections 3.1–3.3 of `arXiv:2501.15342v1` (`IA.tex:342-368, 529-541, 617-619`): `\eqref{e:Abs-CP}`,
`\eqref{e:Abs-2ndVar1}`, `\eqref{e:Bilinear}`, `\eqref{e:Cons_2ndVar}`, `\eqref{e:LME}`, and
Proposition 3 (`\eqref{e:cA'-def}`).

## Formalization Notes

In Proposition 3 of `arXiv:2501.15342v1` (`IA.tex:530-536`, `\eqref{e:cA'-def}`), requiring
$\mathbb{V} \in H^4(\mathbb{S})^2$ forces $[\mathcal{M}(U)\mathbb{V}]_2 \in H^3(\mathbb{S})
\subsetneq H^2(\mathbb{S})$, so $\{\mathcal{M}(2\pi, 1)\mathbb{V} \mid \mathbb{V} \in
H^4(\mathbb{S})^2\} \ne \mathcal{A}'(2\pi, 1)$
(`range_extrinsicToIntrinsic_sobolevFour_ne_admissibleTangentSpace`); the sharp Sobolev and smooth
characterizations are given in `admissibleTangentSpace_eq_range_extrinsicToIntrinsic` and
`admissibleTangentSpace_smooth_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2501_15342

open ComplexConjugate EuclideanGeometry Filter Function MeasureTheory Set TauCeti
  TauCeti.CircleSobolev
open scoped ContDiff RealInnerProductSpace Topology

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "PairFn" => (ℝ → ℝ) × (ℝ → ℝ)
local notation "rAng" => reconstructedAngle
local notation "sAnti" => surfaceAntideriv (E := ℝ)
local notation "sAdj" => surfaceAntiderivAdj (E := ℝ)
local notation "pIn" => surfacePairInner
local notation "Sob" => MemCircleSobolevPos
local notation "sGrad" => surfaceGrad
local notation "sLap" => surfaceLaplacian
local notation "sHelm" => surfaceHelmholtz
local notation "angT" => angleTangent
local notation "angN" => angleNormal
local notation "π" => Real.pi
local notation "iCongr" => intervalIntegral.integral_congr
local notation "iAdd" => intervalIntegral.integral_add
local notation "iSub" => intervalIntegral.integral_sub
local notation "iCMul" => intervalIntegral.integral_const_mul
local notation "iFTC" => intervalIntegral.integral_eq_sub_of_hasDerivAt
local notation "iNN" => intervalIntegral.integral_nonneg (μ := volume)
local notation "hDA_θ" => hasDerivAt_reconstructedAngle
local notation "hDA_D" => hasDerivAt_surfaceAntideriv (E := ℝ)
local notation "hDA_Da" => hasDerivAt_surfaceAntiderivAdj (E := ℝ)
local notation "pIn_comm" => surfacePairInner_comm
local notation "cGV" => constraintGradVec
local notation "cG₁" => constraintGrad₁
local notation "cG₂" => constraintGrad₂
local notation "cG₃" => constraintGrad₃
local notation "aTS" => admissibleTangentSpace
local notation "a3" => MemCircleSobolevPos.antideriv_three
local notation "qP" => quadPerturb
local notation "cHV" => constraintHessianVec
local notation "cH₃" => constraintHessian₃
local notation "cCon" => closureConstraint
local notation "e2i" => extrinsicToIntrinsic
local notation "e2iA" => extrinsicToIntrinsicAdj

private abbrev CPair (U : PairFn) : Prop := Continuous U.1 ∧ Continuous U.2
private noncomputable abbrev proj2 (j : Fin 2) : E2 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ ↦ ℝ) j
private noncomputable abbrev dτ (θ : ℝ) (j : Fin 2) : ℝ := deriv angT θ j
private noncomputable abbrev τc (θ : ℝ) (j : Fin 2) : ℝ := angT θ j
private noncomputable abbrev κ₀ : ℝ → ℝ := fun _ ↦ 2 * π
private abbrev g₀ : ℝ → ℝ := fun _ ↦ 1
private lemma iint {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) : IntervalIntegrable f volume a b :=
  hf.intervalIntegrable a b
private lemma ext_fin2 {u v : E2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i; exacts [h0, h1]
private lemma inner_fin2 (u v : E2) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_two, mul_comm]
private lemma diff1 {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) : Differentiable ℝ f :=
  hf.differentiable one_ne_zero
private lemma hdτ0 (θ : ℝ) (j : Fin 2) : HasDerivAt (τc · j) (dτ θ j) θ := by
  rw [dτ, deriv_angleTangent]
  exact (proj2 j).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_angleTangent θ)
private lemma hddτ0 (θ : ℝ) (j : Fin 2) : HasDerivAt (dτ · j) (-τc θ j) θ := by
  rw [show (dτ · j) = fun x ↦ -angN x j from funext fun _ ↦ by rw [dτ, deriv_angleTangent]; rfl]
  exact ((proj2 j).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_angleNormal θ)).neg
private lemma hdτc {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (j : Fin 2) :
    HasDerivAt (fun t ↦ τc (f t) j) (dτ (f x) j * f') x := (hdτ0 (f x) j).comp x hf
private lemma hddτc {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (j : Fin 2) :
    HasDerivAt (fun t ↦ dτ (f t) j) (-τc (f x) j * f') x := (hddτ0 (f x) j).comp x hf
private lemma cont_dτ_comp {f : ℝ → ℝ} (hf : Continuous f) (j : Fin 2) :
    Continuous (fun x ↦ (deriv angT (f x) j : ℝ)) :=
  (continuous_iff_continuousAt.mpr fun θ ↦ (hddτ0 θ j).continuousAt).comp hf
private lemma cont_θ {κ g : ℝ → ℝ} (hκ : Continuous κ) (hg : Continuous g) :
    Continuous (rAng κ g) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hDA_θ hκ hg s).continuousAt
private lemma cd1_sob2 {f : ℝ → ℝ} (hf : Sob 2 f) : ContDiff ℝ 1 f :=
  MemCircleSobolevPos.contDiff_of_nat (s := 1) (by norm_num) 1 (by norm_num; exact hf)
private lemma cd2_sob3 {f : ℝ → ℝ} (hf : Sob 3 f) : ContDiff ℝ 2 f :=
  MemCircleSobolevPos.contDiff_of_nat (s := 1) (by norm_num) 2 (by norm_num; exact hf)
private lemma sob2_of_3 {f : ℝ → ℝ} (hf : Sob 3 f) : Sob 2 f :=
  hf.mono (s := 2) (by norm_num) (by norm_num)
private lemma sob_add1 (s : ℝ) {f : ℝ → ℝ} (hs : 1 / 2 < s) :
    Sob (s + 1) f ↔ Differentiable ℝ f ∧ Sob s f ∧ Sob s (deriv f) :=
  memCircleSobolevPos_add_one_iff hs
private lemma cd_top {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) (hp : Periodic f 1) (s : ℝ)
    (hs : 1 / 2 < s) : Sob s f := MemCircleSobolevPos.of_contDiff_top hf hp hs
private lemma pIn_sub {g : ℝ → ℝ} (hg : Continuous g) {A B U : PairFn} (hA : CPair A)
    (hB : CPair B) (hU : CPair U) : pIn g (A - B) U = pIn g A U - pIn g B U := by
  obtain ⟨_, _⟩ := hA; obtain ⟨_, _⟩ := hB; obtain ⟨_, _⟩ := hU
  simp only [surfacePairInner_def, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
  rw [← iSub (iint (by fun_prop) 0 1) (iint (by fun_prop) 0 1)]; exact iCongr fun _ _ ↦ by ring
private lemma pIn_lin3 {g : ℝ → ℝ} (hg : Continuous g) (a b c : ℝ) {A B C U : PairFn}
    (hA : CPair A) (hB : CPair B) (hC : CPair C) (hU : CPair U) :
    pIn g (a • A + b • B + c • C) U = a * pIn g A U + b * pIn g B U + c * pIn g C U := by
  obtain ⟨_, _⟩ := hA; obtain ⟨_, _⟩ := hB; obtain ⟨_, _⟩ := hC; obtain ⟨_, _⟩ := hU
  simp only [surfacePairInner_def]; rw [iCongr fun s _ ↦ show
    ((a • A + b • B + c • C).1 s * U.1 s + (a • A + b • B + c • C).2 s * U.2 s) * g s =
      a * ((A.1 s * U.1 s + A.2 s * U.2 s) * g s) + b * ((B.1 s * U.1 s + B.2 s * U.2 s) * g s) +
      c * ((C.1 s * U.1 s + C.2 s * U.2 s) * g s) by
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]; ring,
    iAdd (iint (by fun_prop) 0 1) (iint (by fun_prop) 0 1),
    iAdd (iint (by fun_prop) 0 1) (iint (by fun_prop) 0 1), iCMul, iCMul, iCMul]

/-! ### 1. Kernel of $\mathcal{M}^\dagger$, linear independence, and Lagrange multipliers -/

/-- $\Psi_3(\kappa, g)$ belongs to $\ker(\mathcal{M}^\dagger)$. -/
theorem extrinsicToIntrinsicAdj_constraintGrad₃ {κ g : ℝ → ℝ} (hg_ne : ∀ s, g s ≠ 0) :
    e2iA κ g (cG₃ κ g) = 0 := by
  have hgk : (fun u ↦ g u * (cG₃ κ g).2 u) = κ :=
    funext fun u ↦ by simp [mul_div_cancel₀ _ (hg_ne u)]
  ext s
  · rw [extrinsicToIntrinsicAdj_fst_apply]; change sHelm κ g (fun _ ↦ 1) s + _ = 0
    rw [surfaceHelmholtz_def, surfaceLaplacian_def, funext (surfaceGrad_const g (1 : ℝ)),
      surfaceGrad_const, constraintGrad₃_snd_apply]; field_simp [hg_ne s]; ring
  · rw [extrinsicToIntrinsicAdj_snd_apply, hgk]; simp

/-- Lagrange-multiplier combination $\lambda_1 \Psi_1 + \lambda_2 \Psi_2 + \lambda_3 \Psi_3$. -/
noncomputable def lagrangeLinearComb (κ g : ℝ → ℝ) (Λ : E2 × ℝ) : PairFn :=
  Λ.1 0 • cG₁ κ g + Λ.1 1 • cG₂ κ g + Λ.2 • cG₃ κ g
@[simp, grind =] lemma lagrangeLinearComb_fst_apply (κ g : ℝ → ℝ) (Λ : E2 × ℝ) (s : ℝ) :
    (lagrangeLinearComb κ g Λ).1 s =
      Λ.1 0 * (cG₁ κ g).1 s + Λ.1 1 * (cG₂ κ g).1 s + Λ.2 * (cG₃ κ g).1 s := rfl
@[simp, grind =] lemma lagrangeLinearComb_snd_apply (κ g : ℝ → ℝ) (Λ : E2 × ℝ) (s : ℝ) :
    (lagrangeLinearComb κ g Λ).2 s =
      Λ.1 0 * (cG₁ κ g).2 s + Λ.1 1 * (cG₂ κ g).2 s + Λ.2 * (cG₃ κ g).2 s := rfl
/-- Augmented Lagrange-multiplier energy
$\mathcal{E}_\Lambda = \mathcal{E} - \Lambda \cdot \mathcal{C}$. -/
noncomputable def lagrangeEnergy (E : (ℝ → ℝ) → (ℝ → ℝ) → ℝ) (Λ : E2 × ℝ) (κ g : ℝ → ℝ) : ℝ :=
  E κ g - ⟪Λ.1, (cCon κ g).1⟫ - Λ.2 * (cCon κ g).2
lemma lagrangeEnergy_def (E : (ℝ → ℝ) → (ℝ → ℝ) → ℝ) (Λ : E2 × ℝ) (κ g : ℝ → ℝ) :
    lagrangeEnergy E Λ κ g = E κ g - ⟪Λ.1, (cCon κ g).1⟫ - Λ.2 * (cCon κ g).2 := rfl
/-- Constrained second-variation operator
$\mathcal{L}_\Lambda = \nabla_{\mathrm{I}}^2 \mathcal{E} - \Lambda \cdot \nabla_{\mathrm{I}}^2
\mathcal{C}$. -/
noncomputable def lagrangeHessianOp (κ g : ℝ → ℝ) (hessE : PairFn → PairFn) (Λ : E2 × ℝ)
    (U₁ : PairFn) : PairFn :=
  hessE U₁ - (Λ.1 0 • cHV κ g 0 U₁ + Λ.1 1 • cHV κ g 1 U₁ + Λ.2 • cH₃ g U₁)
lemma lagrangeHessianOp_def (κ g : ℝ → ℝ) (hessE : PairFn → PairFn) (Λ : E2 × ℝ) (U₁ : PairFn) :
    lagrangeHessianOp κ g hessE Λ U₁ =
      hessE U₁ - (Λ.1 0 • cHV κ g 0 U₁ + Λ.1 1 • cHV κ g 1 U₁ + Λ.2 • cH₃ g U₁) := rfl
@[simp, grind =] lemma lagrangeHessianOp_fst_apply (κ g : ℝ → ℝ) (hessE : PairFn → PairFn)
    (Λ : E2 × ℝ) (U₁ : PairFn) (s : ℝ) :
    (lagrangeHessianOp κ g hessE Λ U₁).1 s = (hessE U₁).1 s -
      (Λ.1 0 * (cHV κ g 0 U₁).1 s + Λ.1 1 * (cHV κ g 1 U₁).1 s + Λ.2 * (cH₃ g U₁).1 s) := rfl
@[simp, grind =] lemma lagrangeHessianOp_snd_apply (κ g : ℝ → ℝ) (hessE : PairFn → PairFn)
    (Λ : E2 × ℝ) (U₁ : PairFn) (s : ℝ) :
    (lagrangeHessianOp κ g hessE Λ U₁).2 s = (hessE U₁).2 s -
      (Λ.1 0 * (cHV κ g 0 U₁).2 s + Λ.1 1 * (cHV κ g 1 U₁).2 s + Λ.2 * (cH₃ g U₁).2 s) := rfl
local notation "lLC" => lagrangeLinearComb

private noncomputable def sC (κ g : ℝ → ℝ) (a b c : ℝ) : PairFn :=
  a • cG₁ κ g + b • cG₂ κ g + c • cG₃ κ g
private lemma sCr {κ g : ℝ → ℝ} (hκ : Continuous κ) (hg : Continuous g)
    (hg_ne : ∀ s, g s ≠ 0) (a b c : ℝ) :
    (∀ s, HasDerivAt (sC κ g a b c).1
      (-(g s * (a * dτ (rAng κ g s) 0 + b * dτ (rAng κ g s) 1))) s) ∧
    sGrad g (sC κ g a b c).1 = (fun s ↦ -(a * dτ (rAng κ g s) 0 + b * dτ (rAng κ g s) 1)) ∧
    (fun s ↦ g s * (sC κ g a b c).2 s) = fun s ↦ κ s * (sC κ g a b c).1 s +
      (a * τc (rAng κ g s) 0 + b * τc (rAng κ g s) 1) := by
  have hd (s : ℝ) : HasDerivAt (sC κ g a b c).1
      (-(g s * (a * dτ (rAng κ g s) 0 + b * dτ (rAng κ g s) 1))) s := by
    have d0 := (hDA_Da hg (cont_dτ_comp (cont_θ hκ hg) 0) s).const_mul a
    have d1 := (hDA_Da hg (cont_dτ_comp (cont_θ hκ hg) 1) s).const_mul b
    have hsum := (d0.add d1).add (hasDerivAt_const s c)
    rw [show ((fun x ↦ a * sAdj g (fun r ↦ dτ (rAng κ g r) 0) x) +
      (fun x ↦ b * sAdj g (fun r ↦ dτ (rAng κ g r) 1) x) + fun _ ↦ c) = (sC κ g a b c).1 from
        funext fun _ ↦ by simp [sC, dτ]] at hsum
    exact hsum.congr_deriv (by simp only [dτ, smul_eq_mul]; ring)
  refine ⟨hd, funext fun s ↦ by rw [surfaceGrad_real_apply, (hd s).deriv]; field_simp [hg_ne s],
    funext fun s ↦ ?_⟩
  simp only [sC, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, constraintGradVec_fst_apply, constraintGradVec_snd_apply,
    constraintGrad₃_fst_apply, constraintGrad₃_snd_apply]; field_simp [hg_ne s]; ring

private lemma aSC {κ g : ℝ → ℝ} (hκ : ContDiff ℝ 1 κ) (hg : Continuous g)
    (hg_ne : ∀ s, g s ≠ 0) (a b c : ℝ) : e2iA κ g (sC κ g a b c) = 0 := by
  let θ := rAng κ g; obtain ⟨hU1_d, hgU1, hgU2⟩ := sCr hκ.continuous hg hg_ne a b c
  have hdθ := hDA_θ hκ.continuous hg
  ext s
  · change sHelm κ g (sC κ g a b c).1 s + g s * κ s * (sC κ g a b c).2 s = 0
    have hd_gU1 : HasDerivAt (sGrad g (sC κ g a b c).1)
        ((a * τc (θ s) 0 + b * τc (θ s) 1) * (κ s * g s)) s := by
      rw [hgU1]; exact (((hddτc (hdθ s) 0).const_mul a).add
        ((hddτc (hdθ s) 1).const_mul b)).neg.congr_deriv (by ring)
    rw [surfaceHelmholtz_def, surfaceLaplacian_def, surfaceGrad_real_apply, hd_gU1.deriv,
      show g s * κ s * (sC κ g a b c).2 s = κ s * (g s * (sC κ g a b c).2 s) by ring,
      congrFun hgU2 s]; field_simp [hg_ne s]; ring
  · change sGrad g κ s * (sC κ g a b c).1 s - sGrad g (fun u ↦ g u * (sC κ g a b c).2 u) s = 0
    have hdq : HasDerivAt (fun u ↦ a * τc (θ u) 0 + b * τc (θ u) 1)
        ((a * dτ (θ s) 0 + b * dτ (θ s) 1) * (κ s * g s)) s :=
      (((hdτc (hdθ s) 0).const_mul a).add ((hdτc (hdθ s) 1).const_mul b)).congr_deriv (by ring)
    have hdκ := diff1 hκ s; have hdU := (hU1_d s).differentiableAt
    rw [hgU2, surfaceGrad_add (hdκ.fun_mul hdU) hdq.differentiableAt g, surfaceGrad_mul hdκ hdU g,
      congrFun hgU1 s, surfaceGrad_real_apply g (fun u ↦ a * τc (θ u) 0 + b * τc (θ u) 1) s,
      hdq.deriv]; field_simp [hg_ne s]; ring

/-- $\Psi_{j+1}(\kappa, g)$ ($j \in \{0, 1\}$) belongs to $\ker(\mathcal{M}^\dagger)$. -/
theorem extrinsicToIntrinsicAdj_constraintGradVec {κ g : ℝ → ℝ} (hκ : ContDiff ℝ 1 κ)
    (hg : Continuous g) (hg_ne : ∀ s, g s ≠ 0) (j : Fin 2) : e2iA κ g (cGV κ g j) = 0 := by
  fin_cases j; exacts [by simpa [sC] using aSC hκ hg hg_ne 1 0 0,
    by simpa [sC] using aSC hκ hg hg_ne 0 1 0]

/-- Linear independence of $\Psi_1(\kappa, g), \Psi_2(\kappa, g), \Psi_3(\kappa, g)$. -/
theorem linearIndependent_constraintGrad {κ g : ℝ → ℝ} (hκ : Continuous κ) (hg : Continuous g)
    (hg_ne : ∀ s, g s ≠ 0) : LinearIndependent ℝ ![cG₁ κ g, cG₂ κ g, cG₃ κ g] := by
  refine Fintype.linearIndependent_iff.mpr fun a ha ↦ ?_; rw [Fin.sum_univ_three] at ha
  have hU0 : sC κ g (a 0) (a 1) (a 2) = 0 := ha
  obtain ⟨hU1_d, -, hgU2⟩ := sCr hκ hg hg_ne (a 0) (a 1) (a 2)
  have ha2 : a 2 = 0 := by
    have h1 := congrFun (congrArg Prod.fst hU0) 1
    simp only [sC, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      constraintGradVec_fst_apply, constraintGrad₃_fst_apply, surfaceAntiderivAdj_one, mul_zero,
      mul_one, Prod.fst_zero, Pi.zero_apply] at h1; linarith
  have ha0 : a 0 = 0 := by
    have h0 := congrFun hgU2 0; rw [hU0] at h0
    simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, mul_zero, τc, reconstructedAngle_zero,
      angleTangent_apply_zero, angleTangent_apply_one, Real.cos_zero, Real.sin_zero] at h0; linarith
  have ha1 : a 1 = 0 := by
    have hd := (hU1_d 0).deriv; rw [hU0, ha0] at hd
    simp only [Prod.fst_zero, deriv_zero, Pi.zero_apply, zero_mul, zero_add, dτ,
      reconstructedAngle_zero, deriv_angleTangent, PiLp.neg_apply, angleNormal_apply_one,
      Real.cos_zero] at hd
    exact (mul_eq_zero.mp (show g 0 * a 1 = 0 by linarith)).resolve_left (hg_ne 0)
  intro i; fin_cases i; exacts [ha0, ha1, ha2]

/-- Exact kernel characterization $\ker(\mathcal{M}^\dagger) =
\mathrm{span}\{\Psi_1, \Psi_2, \Psi_3\}$. -/
theorem extrinsicToIntrinsicAdj_eq_zero_iff_mem_span {κ g : ℝ → ℝ}
    (hκ : ContDiff ℝ 1 κ) (hg : ContDiff ℝ 1 g) (hg_ne : ∀ s, g s ≠ 0)
    {W : PairFn} (hW1 : ContDiff ℝ 2 W.1) (hW2 : ContDiff ℝ 1 W.2) :
    e2iA κ g W = 0 ↔ W ∈ Submodule.span ℝ {cG₁ κ g, cG₂ κ g, cG₃ κ g} := by
  let θ := rAng κ g; have hdθ := hDA_θ hκ.continuous hg.continuous
  constructor
  · intro hW0; let p := sGrad g W.1; let q s := g s * W.2 s - κ s * W.1 s
    let Z s : E2 := p s • angN (θ s) + q s • angT (θ s)
    have hp_cd : ContDiff ℝ 1 p := contDiff_surfaceGrad hg hg_ne (by norm_num; exact hW1)
    have hW1_1 : ContDiff ℝ 1 W.1 := hW1.of_le (by norm_num)
    have hq_cd : ContDiff ℝ 1 q := (hg.mul hW2).sub (hκ.mul hW1_1)
    have hdZ (s : ℝ) : HasDerivAt Z 0 s := by
      have hp_eq : deriv p s = g s * (κ s * q s) := by
        have h1 : -(deriv p s / g s) - κ s ^ 2 * W.1 s + g s * κ s * W.2 s = 0 := by
          simpa [extrinsicToIntrinsicAdj_fst_apply, surfaceHelmholtz_def, surfaceLaplacian_def,
            surfaceGrad_real_apply] using congrFun (congrArg Prod.fst hW0) s
        simp only [q]; field_simp [hg_ne s] at h1; linarith
      have hq_eq : deriv q s = g s * (-κ s * p s) := by
        have h2 : sGrad g κ s * W.1 s - sGrad g (fun u ↦ g u * W.2 u) s = 0 := by
          simpa [extrinsicToIntrinsicAdj_snd_apply] using congrFun (congrArg Prod.snd hW0) s
        have hgq := (surfaceGrad_sub (diff1 (hg.mul hW2) s) (diff1 (hκ.mul hW1_1) s) g).trans
          (by rw [surfaceGrad_mul (diff1 hκ s) (diff1 hW1_1 s) g])
        rw [surfaceGrad_real_apply] at hgq
        have hq' : deriv q s / g s = -κ s * p s := by linarith
        field_simp [hg_ne s] at hq'; linarith
      refine (((hp_eq ▸ (diff1 hp_cd s).hasDerivAt).smul (hasDerivAt_angleNormal_comp (hdθ s))).add
        ((hq_eq ▸ (diff1 hq_cd s).hasDerivAt).smul
          (hasDerivAt_angleTangent_comp (hdθ s)))).congr_deriv (ext_fin2 ?_ ?_) <;> simp <;> ring
    have hZ_c (s : ℝ) : Z s = Z 0 :=
      is_const_of_deriv_eq_zero (fun u ↦ (hdZ u).differentiableAt) (fun u ↦ (hdZ u).deriv) s 0
    let c := Z 0
    obtain ⟨hU1_d, -, hgU2⟩ := sCr hκ.continuous hg.continuous hg_ne (c 0) (c 1) (W.1 1)
    have hp_s (s : ℝ) : p s = -(c 0 * dτ (θ s) 0 + c 1 * dτ (θ s) 1) := by
      have hin := congrArg (⟪·, angN (θ s)⟫) (hZ_c s)
      simp only [Z, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        norm_angleNormal, inner_angleTangent_angleNormal, one_pow, mul_one, mul_zero, add_zero]
        at hin
      simp only [hin, c, Z, inner_fin2, dτ, deriv_angleTangent, PiLp.add_apply, PiLp.smul_apply,
        PiLp.neg_apply, smul_eq_mul]; ring
    have hq_s (s : ℝ) : q s = c 0 * τc (θ s) 0 + c 1 * τc (θ s) 1 := by
      have hin := congrArg (⟪·, angT (θ s)⟫) (hZ_c s)
      simp only [Z, inner_add_left, real_inner_smul_left, inner_angleNormal_angleTangent,
        real_inner_self_eq_norm_sq, norm_angleTangent, one_pow, mul_zero, mul_one, zero_add] at hin
      simp only [hin, c, Z, τc, inner_fin2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hd_diff (s : ℝ) : HasDerivAt (fun u ↦ W.1 u - (sC κ g (c 0) (c 1) (W.1 1)).1 u) 0 s :=
      ((diff1 hW1_1 s).hasDerivAt.sub (hU1_d s)).congr_deriv (by
        have hp_d := surfaceGrad_real_apply g W.1 s; have hps := hp_s s; dsimp [p, θ] at hps
        field_simp [hg_ne s] at hp_d; rw [← hp_d, hps]; ring)
    have hW1_eq (s : ℝ) : W.1 s = (sC κ g (c 0) (c 1) (W.1 1)).1 s := sub_eq_zero.mp <|
      (is_const_of_deriv_eq_zero (fun u ↦ (hd_diff u).differentiableAt)
        (fun u ↦ (hd_diff u).deriv) s 1).trans (by simp [sC])
    have hW_eq : W = sC κ g (c 0) (c 1) (W.1 1) := Prod.ext (funext hW1_eq) (funext fun s ↦ by
      refine mul_left_cancel₀ (hg_ne s) ?_; have hqs : g s * W.2 s - κ s * W.1 s = _ := hq_s s
      have hu2 := congrFun hgU2 s; dsimp only at hu2; rw [← hW1_eq s] at hu2; linarith)
    rw [hW_eq, sC]; refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_)
      (Submodule.smul_mem _ _ ?_)) (Submodule.smul_mem _ _ ?_) <;>
      (apply Submodule.subset_span; simp)
  · simp only [Submodule.mem_span_insert, Submodule.mem_span_singleton]
    rintro ⟨a, -, ⟨b, -, ⟨c, rfl⟩, rfl⟩, rfl⟩; rw [← add_assoc]
    exact aSC hκ hg.continuous hg_ne a b c

private lemma pIn_lag {κ g : ℝ → ℝ} (hκ : Continuous κ) (hg : Continuous g) (hg_ne : ∀ s, g s ≠ 0)
    {U : PairFn} (hU : CPair U) (Λ : E2 × ℝ) : pIn g (lLC κ g Λ) U =
      Λ.1 0 * pIn g (cG₁ κ g) U + Λ.1 1 * pIn g (cG₂ κ g) U + Λ.2 * pIn g (cG₃ κ g) U :=
  pIn_lin3 hg (Λ.1 0) (Λ.1 1) Λ.2 (continuous_constraintGradVec hκ hg hg_ne 0)
    (continuous_constraintGradVec hκ hg hg_ne 1) ⟨continuous_const, hκ.div hg hg_ne⟩ hU
private lemma eq0_pIn {g : ℝ → ℝ} (hg : Sob 2 g) (hg_pos : ∀ s, 0 < g s) {U : PairFn}
    (hU : Sob 2 U.1 ∧ Sob 2 U.2) (h0 : pIn g U U = 0) : U = 0 := by
  let f s := (U.1 s ^ 2 + U.2 s ^ 2) * g s
  have hfc : Continuous f := by
    have := hU.1.continuous; have := hU.2.continuous; have := hg.continuous; fun_prop
  have hfp : Periodic f 1 := fun s ↦ by
    dsimp [f]; rw [hU.1.periodic s, hU.2.periodic s, hg.periodic s]
  have hnn (u : ℝ) : 0 ≤ f u := mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (hg_pos u).le
  have hf0 (s : ℝ) : f s = 0 := by
    have ha := (hfp.intervalIntegral_add_eq (s - 1 / 2) 0).trans
      (by simpa [surfacePairInner_def, f, sq] using h0)
    have hev : (fun x ↦ ∫ u in (s - 1 / 2)..x, f u) =ᶠ[𝓝 s] fun _ ↦ 0 := by
      filter_upwards [Ioo_mem_nhds (by linarith : s - 1 / 2 < s)
        (by linarith : s < s - 1 / 2 + 1)] with x hx
      linarith [ha, intervalIntegral.integral_add_adjacent_intervals
        (iint hfc (s - 1 / 2) x) (iint hfc x (s - 1 / 2 + 1)),
        iNN hx.1.le fun u _ ↦ hnn u, iNN hx.2.le fun u _ ↦ hnn u]
    exact (hfc.integral_hasStrictDerivAt _ s).hasDerivAt.unique
      (hev.hasDerivAt_iff.mpr (hasDerivAt_const s 0))
  have hsq (s : ℝ) := (mul_eq_zero.mp (hf0 s)).resolve_right (hg_pos s).ne'
  refine Prod.ext (funext fun s ↦ ?_) (funext fun s ↦ ?_) <;>
    (simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]
     nlinarith [hsq s, sq_nonneg (U.1 s), sq_nonneg (U.2 s)])
private lemma cp_sob2 {U : PairFn} (hU : Sob 2 U.1 ∧ Sob 2 U.2) : CPair U :=
  ⟨hU.1.continuous, hU.2.continuous⟩

/-- Lagrange-multiplier characterization of critical gradients on $\mathcal{A}'(\kappa, g)$. -/
theorem forall_admissibleTangentSpace_ortho_iff_exists_lagrangeMultiplier {κ g : ℝ → ℝ}
    (h : AdmissibleClosedPair κ g) {G : PairFn} (hG1 : Sob 2 G.1) (hG2 : Sob 2 G.2) :
    (∀ U₁ ∈ aTS κ g, pIn g G U₁ = 0) ↔
      ∃ Λ : E2 × ℝ, ∀ s, G.1 s = (lLC κ g Λ).1 s ∧ G.2 s = (lLC κ g Λ).2 s := by
  obtain ⟨hPV, hP3⟩ := memCircleSobolevPos_constraintGrad h
  have hP0 := hPV 0; have hP1 := hPV 1; obtain ⟨hκ, hg, hg_pos, -⟩ := h
  have hg_ne : ∀ s, g s ≠ 0 := fun s ↦ (hg_pos s).ne'
  let Ψ : Fin 3 → PairFn := ![cG₁ κ g, cG₂ κ g, cG₃ κ g]
  let mkΛ (c : Fin 3 → ℝ) : E2 × ℝ := (WithLp.toLp 2 ![c 0, c 1], c 2)
  have hΨ (i : Fin 3) : Sob 2 (Ψ i).1 ∧ Sob 2 (Ψ i).2 := by fin_cases i; exacts [hP0.2, hP1.2, hP3]
  have hLC_s (c : Fin 3 → ℝ) : Sob 2 (lLC κ g (mkΛ c)).1 ∧ Sob 2 (lLC κ g (mkΛ c)).2 :=
    ⟨((hP0.2.1.smul (c 0)).add (hP1.2.1.smul (c 1))).add (hP3.1.smul (c 2)),
     ((hP0.2.2.smul (c 0)).add (hP1.2.2.smul (c 1))).add (hP3.2.smul (c 2))⟩
  have hLC_i (c : Fin 3 → ℝ) {U : PairFn} (hU : Sob 2 U.1 ∧ Sob 2 U.2) :
      pIn g (lLC κ g (mkΛ c)) U = ∑ j : Fin 3, c j * pIn g (Ψ j) U := by
    rw [pIn_lag hκ.continuous hg.continuous hg_ne (cp_sob2 hU) (mkΛ c), Fin.sum_univ_three]; rfl
  constructor
  · intro ho
    let L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
      { toFun c i := ∑ j : Fin 3, c j * pIn g (Ψ j) (Ψ i)
        map_add' a b := by ext i; simp [add_mul, Finset.sum_add_distrib]
        map_smul' r a := by ext i; simp [mul_assoc, Finset.mul_sum] }
    have hinj : Function.Injective L := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro c hc
      let W := lLC κ g (mkΛ c); have hWs := hLC_s c
      have hi (i : Fin 3) : pIn g (Ψ i) W = 0 := by
        rw [pIn_comm, hLC_i c (hΨ i)]; exact congrFun hc i
      have hWW : pIn g W W = 0 := by rw [hLC_i c hWs, Fin.sum_univ_three, hi 0, hi 1, hi 2]; ring
      exact funext <| Fintype.linearIndependent_iff.mp
        (linearIndependent_constraintGrad hκ.continuous hg.continuous hg_ne) c
        (by rw [Fin.sum_univ_three]; exact eq0_pIn hg hg_pos hWs hWW)
    obtain ⟨c, hc⟩ := LinearMap.injective_iff_surjective.mp hinj fun i ↦ pIn g G (Ψ i)
    let P := lLC κ g (mkΛ c); have hPs := hLC_s c
    let U₁ : PairFn := G - P; have hUs : Sob 2 U₁.1 ∧ Sob 2 U₁.2 := ⟨hG1.sub hPs.1, hG2.sub hPs.2⟩
    have hGP (i : Fin 3) : pIn g U₁ (Ψ i) = 0 := by
      rw [pIn_sub hg.continuous (cp_sob2 ⟨hG1, hG2⟩) (cp_sob2 hPs) (cp_sob2 (hΨ i)),
        hLC_i c (hΨ i)]; exact sub_eq_zero.mpr (congrFun hc i).symm
    have hPU1 : pIn g P U₁ = 0 := by rw [hLC_i c hUs]; simp_rw [pIn_comm g (Ψ _) U₁, hGP]; simp
    have hU0 := eq0_pIn hg hg_pos hUs <| by
      rw [pIn_sub hg.continuous (cp_sob2 ⟨hG1, hG2⟩) (cp_sob2 hPs) (cp_sob2 hUs),
        ho U₁ ⟨hUs.1, hUs.2, hGP 0, hGP 1, hGP 2⟩, hPU1, sub_self]
    exact ⟨mkΛ c, fun s ↦ ⟨sub_eq_zero.mp (congrFun (congrArg Prod.fst hU0) s),
      sub_eq_zero.mp (congrFun (congrArg Prod.snd hU0) s)⟩⟩
  · rintro ⟨Λ, hΛ⟩ U₁ ⟨hU1_1, hU1_2, ho1, ho2, ho3⟩
    have hG_eq : G = lLC κ g Λ := by ext s; exacts [(hΛ s).1, (hΛ s).2]
    rw [hG_eq, pIn_lag hκ.continuous hg.continuous hg_ne ⟨hU1_1.continuous, hU1_2.continuous⟩ Λ,
      pIn_comm g _ U₁, pIn_comm g (cG₂ κ g) U₁, pIn_comm g (cG₃ κ g) U₁, ho1, ho2, ho3]; simp

private lemma pIn_lagHess {κ g : ℝ → ℝ} (hκ : Continuous κ) (hg : Continuous g)
    (hg_ne : ∀ s, g s ≠ 0) {U₁ : PairFn} {hessE : PairFn → PairFn} (Λ : E2 × ℝ)
    (hU : CPair U₁) (hH : CPair (hessE U₁)) :
    pIn g (lagrangeHessianOp κ g hessE Λ U₁) U₁ = pIn g (hessE U₁) U₁ -
      (Λ.1 0 * pIn g (cHV κ g 0 U₁) U₁ + Λ.1 1 * pIn g (cHV κ g 1 U₁) U₁ +
        Λ.2 * pIn g (cH₃ g U₁) U₁) := by
  have ⟨hU1, hU2⟩ := hU
  have c0 := continuous_constraintHessianVec hκ hg hg_ne hU1 hU2 0
  have c1 := continuous_constraintHessianVec hκ hg hg_ne hU1 hU2 1
  have ⟨_, _⟩ := c0; have ⟨_, _⟩ := c1
  rw [lagrangeHessianOp_def, pIn_sub hg hH
    ⟨by change Continuous fun s ↦ Λ.1 0 * _ + Λ.1 1 * _ + Λ.2 * (U₁.2 s / g s)
        fun_prop (disch := intro s; exact hg_ne s),
     by change Continuous fun s ↦ Λ.1 0 * _ + Λ.1 1 * _ + Λ.2 * (U₁.1 s / g s)
        fun_prop (disch := intro s; exact hg_ne s)⟩ hU,
    pIn_lin3 hg (Λ.1 0) (Λ.1 1) Λ.2 c0 c1 ⟨hU2.div hg hg_ne, hU1.div hg hg_ne⟩ hU]

/-- Elimination of the second-order correction $U_2$ at a critical point. -/
theorem surfacePairInner_lagrangeLinearComb_elim {κ g : ℝ → ℝ} (hκ : Continuous κ)
    (hg : Continuous g) (hg_ne : ∀ s, g s ≠ 0) {G U₁ U₂ : PairFn} (Λ : E2 × ℝ)
    {hessE : PairFn → PairFn} (hG : G = lLC κ g Λ)
    (hU1_1 : Continuous U₁.1) (hU1_2 : Continuous U₁.2)
    (hU2_1 : Continuous U₂.1) (hU2_2 : Continuous U₂.2)
    (hH_E1 : Continuous (hessE U₁).1) (hH_E2 : Continuous (hessE U₁).2)
    (hC1 : pIn g U₂ (cG₁ κ g) = -pIn g (cHV κ g 0 U₁) U₁)
    (hC2 : pIn g U₂ (cG₂ κ g) = -pIn g (cHV κ g 1 U₁) U₁)
    (hC3 : pIn g U₂ (cG₃ κ g) = -pIn g (cH₃ g U₁) U₁) :
    pIn g G U₂ = -(Λ.1 0 * pIn g (cHV κ g 0 U₁) U₁ + Λ.1 1 * pIn g (cHV κ g 1 U₁) U₁ +
        Λ.2 * pIn g (cH₃ g U₁) U₁) ∧
      pIn g (hessE U₁) U₁ + pIn g G U₂ = pIn g (lagrangeHessianOp κ g hessE Λ U₁) U₁ := by
  have he : pIn g G U₂ = -(Λ.1 0 * pIn g (cHV κ g 0 U₁) U₁ + Λ.1 1 * pIn g (cHV κ g 1 U₁) U₁ +
      Λ.2 * pIn g (cH₃ g U₁) U₁) := by
    rw [hG, pIn_lag hκ hg hg_ne ⟨hU2_1, hU2_2⟩ Λ, pIn_comm g _ U₂, pIn_comm g (cG₂ κ g) U₂,
      pIn_comm g (cG₃ κ g) U₂, hC1, hC2, hC3]; ring
  exact ⟨he, by rw [he, pIn_lagHess hκ hg hg_ne Λ ⟨hU1_1, hU1_2⟩ ⟨hH_E1, hH_E2⟩]; ring⟩

private lemma cont_lLC {κ g : ℝ → ℝ} (hκ : Continuous κ) (hg : Continuous g) (hg_ne : ∀ s, g s ≠ 0)
    (Λ : E2 × ℝ) : CPair (lLC κ g Λ) := by
  obtain ⟨_, _⟩ := continuous_constraintGradVec hκ hg hg_ne 0
  obtain ⟨_, _⟩ := continuous_constraintGradVec hκ hg hg_ne 1
  exact ⟨by change Continuous fun s ↦ Λ.1 0 * _ + Λ.1 1 * _ + Λ.2 * 1; fun_prop,
    by change Continuous fun s ↦ Λ.1 0 * _ + Λ.1 1 * _ + Λ.2 * (κ s / g s)
       fun_prop (disch := intro s; exact hg_ne s)⟩

/-- First variation of the augmented Lagrange energy `lagrangeEnergy` along `quadPerturb`. -/
theorem hasDerivAt_lagrangeEnergy {E : (ℝ → ℝ) → (ℝ → ℝ) → ℝ} {κ g : ℝ → ℝ}
    (hκ : Continuous κ) (hg : Continuous g) (hg_ne : ∀ s, g s ≠ 0) {G U₁ U₂ : PairFn}
    (Λ : E2 × ℝ) (hG1 : Continuous G.1) (hG2 : Continuous G.2)
    (hU1_1 : Continuous U₁.1) (hU1_2 : Continuous U₁.2)
    (hU2_1 : Continuous U₂.1) (hU2_2 : Continuous U₂.2)
    (hE : HasDerivAt (fun δ ↦ E (qP κ U₁.1 U₂.1 δ) (qP g U₁.2 U₂.2 δ)) (pIn g G U₁) 0) :
    HasDerivAt (fun δ ↦ lagrangeEnergy E Λ (qP κ U₁.1 U₂.1 δ) (qP g U₁.2 U₂.2 δ))
      (pIn g (G - lLC κ g Λ) U₁) 0 := by
  have hc1 (j : Fin 2) := hasDerivAt_closureConstraint_fst hκ hg hU1_1 hU1_2 hU2_1 hU2_2 hg_ne j
  have hc2 := hasDerivAt_closureConstraint_snd hκ hg hU1_1 hU1_2 hU2_1 hU2_2 hg_ne
  rw [show (fun δ ↦ lagrangeEnergy E Λ (qP κ U₁.1 U₂.1 δ) (qP g U₁.2 U₂.2 δ)) = fun δ ↦
      E (qP κ U₁.1 U₂.1 δ) (qP g U₁.2 U₂.2 δ) -
        (Λ.1 0 * ((cCon (qP κ U₁.1 U₂.1 δ) (qP g U₁.2 U₂.2 δ)).1 0) +
          Λ.1 1 * ((cCon (qP κ U₁.1 U₂.1 δ) (qP g U₁.2 U₂.2 δ)).1 1)) -
        Λ.2 * (cCon (qP κ U₁.1 U₂.1 δ) (qP g U₁.2 U₂.2 δ)).2 from
    funext fun _ ↦ by simp only [lagrangeEnergy_def, inner_fin2]]
  refine ((hE.sub (((hc1 0).const_mul (Λ.1 0)).add ((hc1 1).const_mul (Λ.1 1)))).sub
    (hc2.const_mul Λ.2)).congr_deriv ?_
  rw [pIn_sub hg ⟨hG1, hG2⟩ (cont_lLC hκ hg hg_ne Λ) ⟨hU1_1, hU1_2⟩,
    pIn_lag hκ hg hg_ne ⟨hU1_1, hU1_2⟩ Λ, pIn_comm g U₁, pIn_comm g U₁, pIn_comm g U₁]; ring

/-- Critical-point stationarity of `lagrangeEnergy` when $G = \Lambda \cdot \nabla_{\mathrm{I}}
\mathcal{C}$. -/
theorem hasDerivAt_lagrangeEnergy_eq_zero {E : (ℝ → ℝ) → (ℝ → ℝ) → ℝ} {κ g : ℝ → ℝ}
    (hκ : Continuous κ) (hg : Continuous g) (hg_ne : ∀ s, g s ≠ 0) {G U₁ U₂ : PairFn}
    (Λ : E2 × ℝ) (hG : G = lLC κ g Λ)
    (hU1_1 : Continuous U₁.1) (hU1_2 : Continuous U₁.2)
    (hU2_1 : Continuous U₂.1) (hU2_2 : Continuous U₂.2)
    (hE : HasDerivAt (fun δ ↦ E (qP κ U₁.1 U₂.1 δ) (qP g U₁.2 U₂.2 δ)) (pIn g G U₁) 0) :
    HasDerivAt (fun δ ↦ lagrangeEnergy E Λ (qP κ U₁.1 U₂.1 δ) (qP g U₁.2 U₂.2 δ)) 0 0 := by
  obtain ⟨hG1, hG2⟩ := hG ▸ cont_lLC hκ hg hg_ne Λ
  refine (hasDerivAt_lagrangeEnergy hκ hg hg_ne Λ hG1 hG2 hU1_1 hU1_2 hU2_1 hU2_2 hE).congr_deriv ?_
  simp [hG, surfacePairInner_def]

/-- Second variation of `lagrangeEnergy` at a critical point equals the pairing with
`lagrangeHessianOp`, independent of $U_2$. -/
theorem hasDerivAt_deriv_lagrangeEnergy {E : (ℝ → ℝ) → (ℝ → ℝ) → ℝ} {κ g : ℝ → ℝ}
    (hκ : Continuous κ) (hg : Continuous g) (hg_ne : ∀ s, g s ≠ 0) {G U₁ U₂ : PairFn}
    {hessE : PairFn → PairFn} (Λ : E2 × ℝ) (hG : G = lLC κ g Λ)
    (hU1_1 : Continuous U₁.1) (hU1_2 : Continuous U₁.2)
    (hU2_1 : Continuous U₂.1) (hU2_2 : Continuous U₂.2)
    (hH_E1 : Continuous (hessE U₁).1) (hH_E2 : Continuous (hessE U₁).2)
    (hE_diff : ∀ᶠ δ in 𝓝 0,
      DifferentiableAt ℝ (fun τ ↦ E (qP κ U₁.1 U₂.1 τ) (qP g U₁.2 U₂.2 τ)) δ)
    (hE2 : HasDerivAt (fun δ ↦ deriv (fun τ ↦ E (qP κ U₁.1 U₂.1 τ) (qP g U₁.2 U₂.2 τ)) δ)
      (pIn g (hessE U₁) U₁ + pIn g G U₂) 0) :
    HasDerivAt (fun δ ↦ deriv (fun τ ↦
      lagrangeEnergy E Λ (qP κ U₁.1 U₂.1 τ) (qP g U₁.2 U₂.2 τ)) δ)
      (pIn g (lagrangeHessianOp κ g hessE Λ U₁) U₁) 0 := by
  obtain ⟨hd_c1, hd_c2⟩ :=
    differentiableAt_closureConstraint_quadPerturb hκ hg hU1_1 hU1_2 hU2_1 hU2_2 hg_ne
  have hdd_c1 (j : Fin 2) :=
    hasDerivAt_deriv_closureConstraint_fst hκ hg hU1_1 hU1_2 hU2_1 hU2_2 hg_ne j
  have hdd_c2 := hasDerivAt_deriv_closureConstraint_snd hκ hg hU1_1 hU1_2 hU2_1 hU2_2 hg_ne
  let c₀ τ := ((cCon (qP κ U₁.1 U₂.1 τ) (qP g U₁.2 U₂.2 τ)).1 0)
  let c₁ τ := ((cCon (qP κ U₁.1 U₂.1 τ) (qP g U₁.2 U₂.2 τ)).1 1)
  let c₂ τ := (cCon (qP κ U₁.1 U₂.1 τ) (qP g U₁.2 U₂.2 τ)).2
  have hev : (fun δ ↦ deriv (fun τ ↦
      lagrangeEnergy E Λ (qP κ U₁.1 U₂.1 τ) (qP g U₁.2 U₂.2 τ)) δ) =ᶠ[𝓝 0] fun δ ↦
      deriv (fun τ ↦ E (qP κ U₁.1 U₂.1 τ) (qP g U₁.2 U₂.2 τ)) δ -
        (Λ.1 0 * deriv c₀ δ + Λ.1 1 * deriv c₁ δ) - Λ.2 * deriv c₂ δ :=
    hE_diff.mono fun δ hEd ↦ by
      rw [show (fun τ ↦ lagrangeEnergy E Λ (qP κ U₁.1 U₂.1 τ) (qP g U₁.2 U₂.2 τ)) = fun τ ↦
          E (qP κ U₁.1 U₂.1 τ) (qP g U₁.2 U₂.2 τ) - (Λ.1 0 * c₀ τ + Λ.1 1 * c₁ τ) - Λ.2 * c₂ τ from
        funext fun _ ↦ by simp only [lagrangeEnergy_def, inner_fin2, c₀, c₁, c₂]]
      exact (((hEd.hasDerivAt.sub (((hd_c1 0 δ).hasDerivAt.const_mul (Λ.1 0)).add
        ((hd_c1 1 δ).hasDerivAt.const_mul (Λ.1 1)))).sub
        ((hd_c2 δ).hasDerivAt.const_mul Λ.2))).deriv
  refine (((hE2.sub (((hdd_c1 0).const_mul (Λ.1 0)).add ((hdd_c1 1).const_mul (Λ.1 1)))).sub
    (hdd_c2.const_mul Λ.2)).congr_deriv ?_).congr_of_eventuallyEq hev
  rw [hG, pIn_lag hκ hg hg_ne ⟨hU2_1, hU2_2⟩ Λ, pIn_comm g U₂, pIn_comm g U₂, pIn_comm g U₂,
    pIn_lagHess hκ hg hg_ne Λ ⟨hU1_1, hU1_2⟩ ⟨hH_E1, hH_E2⟩]; ring

private lemma nonneg_of_isLocalMin_hasDerivAt_deriv {φ : ℝ → ℝ} {d₂ : ℝ}
    (hmin : IsLocalMin φ 0) (hφ0 : DifferentiableAt ℝ φ 0) (hd2 : HasDerivAt (deriv φ) d₂ 0) :
    0 ≤ d₂ := by
  by_contra! hneg; have hd0 : deriv φ 0 = 0 := hmin.deriv_eq_zero
  have hslope : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t⁻¹ * deriv φ t < 0 :=
    (hd2.tendsto_slope_zero.eventually (gt_mem_nhds hneg)).mono fun t ht ↦ by
      simpa [hd0, smul_eq_mul] using ht
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
    (hmin.and (eventually_nhdsWithin_iff.mp hslope))
  have hδ : 0 < ε / 2 := half_pos hε
  have hneg_on {τ : ℝ} (hτ : τ ∈ Ioc 0 (ε / 2)) : deriv φ τ < 0 := by
    have hlt := (hball (y := τ) (by rw [Real.dist_0_eq_abs, abs_of_pos hτ.1]; linarith [hτ.2])).2
      hτ.1.ne'
    nlinarith [inv_pos.mpr hτ.1]
  have hdiff_on {τ : ℝ} (hτ : τ ∈ Ioc 0 (ε / 2)) : DifferentiableAt ℝ φ τ := by
    by_contra hnd; exact (hneg_on hτ).ne (deriv_zero_of_not_differentiableAt hnd)
  have hcont : ContinuousOn φ (Icc 0 (ε / 2)) := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hpos
    · exact hφ0.continuousAt.continuousWithinAt
    · exact (hdiff_on ⟨hpos, hx.2⟩).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope φ hδ hcont
    (fun x hx ↦ (hdiff_on (Ioo_subset_Ioc_self hx)).differentiableWithinAt)
  have hφδ : φ 0 ≤ φ (ε / 2) := (hball (y := ε / 2) (by
    rw [Real.dist_0_eq_abs, abs_of_pos hδ]; linarith)).1
  rw [sub_zero] at hce
  have hc_neg : (φ (ε / 2) - φ 0) / (ε / 2) < 0 := hce ▸ hneg_on (Ioo_subset_Ioc_self hc)
  have hlt := mul_lt_mul_of_pos_right hc_neg hδ
  rw [div_mul_cancel₀ _ hδ.ne', zero_mul] at hlt; linarith

private lemma hd_fst_uncurry {F : ℝ → ℝ → ℝ} {n : WithTop ℕ∞} (hF : ContDiff ℝ (n + 1) F.uncurry) :
    ContDiff ℝ n (Function.uncurry fun δ s ↦ deriv (F · s) δ) ∧
      ∀ s δ, HasDerivAt (F · s) (deriv (F · s) δ) δ := by
  let ap := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))
  have hd (s δ : ℝ) : HasDerivAt (F · s) (ap (fderiv ℝ F.uncurry (δ, s))) δ := by
    change HasDerivAt (F.uncurry ∘ (·, s)) _ δ
    exact (hF.differentiable (by simp) (δ, s)).hasFDerivAt.comp_hasDerivAt δ
      ((hasDerivAt_id δ).prodMk (hasDerivAt_const δ s))
  have heq : (Function.uncurry fun δ s ↦ deriv (F · s) δ) = ap ∘ fderiv ℝ F.uncurry :=
    funext fun ⟨δ, s⟩ ↦ (hd s δ).deriv
  exact ⟨heq ▸ ap.contDiff.comp (hF.fderiv_right le_rfl),
    fun s δ ↦ (hd s δ).congr_deriv (hd s δ).deriv.symm⟩

private lemma cont_deriv₂_uncurry {F : ℝ → ℝ → ℝ} {u : ℝ → ℝ} (hu0 : F 0 = u)
    (hF : ContDiff ℝ 2 F.uncurry) :
    Continuous u ∧ Continuous (fun s ↦ deriv (F · s) 0) ∧
      Continuous (fun s ↦ deriv (fun δ ↦ deriv (F · s) δ) 0) := by
  obtain ⟨hF', -⟩ := hd_fst_uncurry (n := 1) hF
  obtain ⟨hF'', -⟩ := hd_fst_uncurry (n := 0) hF'
  exact ⟨hu0 ▸ hF.continuous.comp (.prodMk_right 0), hF'.continuous.comp (.prodMk_right 0),
    hF''.continuous.comp (.prodMk_right 0)⟩

/-- First- and second-order closure-constraint identities along any $C^2$ curve family satisfying
$\mathcal{C}(\kappa(\delta), g(\delta)) = (0, 0)$ near $\delta = 0$. -/
theorem closureConstraint_eq_zero_variations {κf gf : ℝ → ℝ → ℝ} {κ g : ℝ → ℝ}
    (hκ0 : κf 0 = κ) (hg0 : gf 0 = g) (hg_ne : ∀ s, g s ≠ 0)
    (hκf : ContDiff ℝ 2 κf.uncurry) (hgf : ContDiff ℝ 2 gf.uncurry)
    (hC : ∀ᶠ δ in 𝓝 0, cCon (κf δ) (gf δ) = (0, 0)) :
    let U₁ : PairFn := (fun s ↦ deriv (κf · s) 0, fun s ↦ deriv (gf · s) 0)
    let U₂ : PairFn := (fun s ↦ deriv (fun δ ↦ deriv (κf · s) δ) 0,
      fun s ↦ deriv (fun δ ↦ deriv (gf · s) δ) 0)
    IsOrthogonalToConstraintGrads κ g U₁ ∧
      pIn g U₂ (cG₁ κ g) = -pIn g (cHV κ g 0 U₁) U₁ ∧
      pIn g U₂ (cG₂ κ g) = -pIn g (cHV κ g 1 U₁) U₁ ∧
      pIn g U₂ (cG₃ κ g) = -pIn g (cH₃ g U₁) U₁ := by
  intro U₁ U₂
  obtain ⟨hd1_1, hd1_2, hd2_1, hd2_2⟩ :=
    hasDerivAt_closureConstraint_contDiff hκ0 hg0 hg_ne hκf hgf
  have hz {f : ℝ → ℝ} {a b : ℝ} (hev : f =ᶠ[𝓝 0] fun _ ↦ 0)
      (h1 : HasDerivAt f a 0) (h2 : HasDerivAt (deriv f) b 0) : a = 0 ∧ b = 0 := by
    have hd_ev : deriv f =ᶠ[𝓝 0] fun _ ↦ 0 :=
      hev.eventually_nhds.mono fun δ hδ ↦ (EventuallyEq.deriv_eq hδ).trans (deriv_const δ 0)
    exact ⟨h1.unique (hev.hasDerivAt_iff.mpr (hasDerivAt_const 0 0)),
      h2.unique (hd_ev.hasDerivAt_iff.mpr (hasDerivAt_const 0 0))⟩
  obtain ⟨ho0, hh0⟩ := hz (hC.mono fun δ h ↦ by simp [h]) (hd1_1 0) (hd2_1 0)
  obtain ⟨ho1, hh1⟩ := hz (hC.mono fun δ h ↦ by simp [h]) (hd1_1 1) (hd2_1 1)
  obtain ⟨ho2, hh2⟩ := hz (hC.mono fun δ h ↦ by simp [h]) hd1_2 hd2_2
  exact ⟨⟨ho0, ho1, ho2⟩, by linarith, by linarith, by linarith⟩

/-- Second-order non-negativity of `lagrangeHessianOp` from a 1D local minimum and second-order
constraint elimination identities. -/
theorem nonneg_lagrangeHessianOp_of_isLocalMin_of_constraint_eq {φ : ℝ → ℝ} {κ g : ℝ → ℝ}
    (hκ : Continuous κ) (hg : Continuous g) (hg_ne : ∀ s, g s ≠ 0) {G U₁ U₂ : PairFn}
    {hessE : PairFn → PairFn} (Λ : E2 × ℝ) (hG : G = lLC κ g Λ)
    (hU1_1 : Continuous U₁.1) (hU1_2 : Continuous U₁.2)
    (hU2_1 : Continuous U₂.1) (hU2_2 : Continuous U₂.2)
    (hH_E1 : Continuous (hessE U₁).1) (hH_E2 : Continuous (hessE U₁).2)
    (hmin : IsLocalMin φ 0) (hφ0 : DifferentiableAt ℝ φ 0)
    (hd2 : HasDerivAt (deriv φ) (pIn g (hessE U₁) U₁ + pIn g G U₂) 0)
    (hC1 : pIn g U₂ (cG₁ κ g) = -pIn g (cHV κ g 0 U₁) U₁)
    (hC2 : pIn g U₂ (cG₂ κ g) = -pIn g (cHV κ g 1 U₁) U₁)
    (hC3 : pIn g U₂ (cG₃ κ g) = -pIn g (cH₃ g U₁) U₁) :
    0 ≤ pIn g (lagrangeHessianOp κ g hessE Λ U₁) U₁ := by
  rw [← (surfacePairInner_lagrangeLinearComb_elim hκ hg hg_ne Λ hG hU1_1 hU1_2 hU2_1 hU2_2
    hH_E1 hH_E2 hC1 hC2 hC3).2]
  exact nonneg_of_isLocalMin_hasDerivAt_deriv hmin hφ0 hd2

/-- Constrained second-variation optimality: along any $C^2$ curve family $(\kappa(\delta),
g(\delta))$ satisfying $\mathcal{C}(\kappa(\delta), g(\delta)) = (0, 0)$ near $\delta = 0$, a local
minimum of $\mathcal{E}$ at a critical point $G = \Lambda \cdot \nabla_{\mathrm{I}} \mathcal{C}$
satisfies $0 \le \langle \mathcal{L}_\Lambda U_1, U_1 \rangle_{L^2(\mathbb{S})}$. -/
theorem nonneg_lagrangeHessianOp_of_isLocalMin {E : (ℝ → ℝ) → (ℝ → ℝ) → ℝ} {κf gf : ℝ → ℝ → ℝ}
    {κ g : ℝ → ℝ} {G U₁ U₂ : PairFn} {hessE : PairFn → PairFn} (Λ : E2 × ℝ)
    (hκ0 : κf 0 = κ) (hg0 : gf 0 = g) (hg_ne : ∀ s, g s ≠ 0)
    (hκf : ContDiff ℝ 2 κf.uncurry) (hgf : ContDiff ℝ 2 gf.uncurry)
    (hC : ∀ᶠ δ in 𝓝 0, cCon (κf δ) (gf δ) = (0, 0)) (hG : G = lLC κ g Λ)
    (hU₁ : U₁ = (fun s ↦ deriv (κf · s) 0, fun s ↦ deriv (gf · s) 0))
    (hU₂ : U₂ = (fun s ↦ deriv (fun δ ↦ deriv (κf · s) δ) 0,
      fun s ↦ deriv (fun δ ↦ deriv (gf · s) δ) 0))
    (hmin : IsLocalMin (fun δ ↦ E (κf δ) (gf δ)) 0)
    (hE0 : DifferentiableAt ℝ (fun δ ↦ E (κf δ) (gf δ)) 0)
    (hH_E1 : Continuous (hessE U₁).1) (hH_E2 : Continuous (hessE U₁).2)
    (hE2 : HasDerivAt (deriv (fun δ ↦ E (κf δ) (gf δ))) (pIn g (hessE U₁) U₁ + pIn g G U₂) 0) :
    0 ≤ pIn g (lagrangeHessianOp κ g hessE Λ U₁) U₁ := by
  subst hU₁ hU₂; obtain ⟨hκ, hU1_1, hU2_1⟩ := cont_deriv₂_uncurry hκ0 hκf
  obtain ⟨hg, hU1_2, hU2_2⟩ := cont_deriv₂_uncurry hg0 hgf
  obtain ⟨-, hC1, hC2, hC3⟩ := closureConstraint_eq_zero_variations hκ0 hg0 hg_ne hκf hgf hC
  exact nonneg_lagrangeHessianOp_of_isLocalMin_of_constraint_eq hκ hg hg_ne Λ hG
    hU1_1 hU1_2 hU2_1 hU2_2 hH_E1 hH_E2 hmin hE0 hE2 hC1 hC2 hC3

/-! ### 2. Extrinsic-velocity characterization of $\mathcal{A}'(U)$ and $H^4$ counterexample -/

private lemma exQ {κ g : ℝ → ℝ} (h : AdmissibleClosedPair κ g) {U₁ : PairFn}
    (hU₁ : U₁ ∈ aTS κ g) :
    ∃ (V : PairFn) (θ₁ : ℝ → ℝ), Sob 3 V.1 ∧ Sob 3 V.2 ∧ Sob 3 θ₁ ∧
      e2i κ g V = U₁ ∧ ∀ s, deriv V.1 s = g s * (κ s * V.2 s - θ₁ s) := by
  obtain ⟨hτ3, hn3, hdτ2⟩ := memCircleSobolevPos_angleFrame_reconstructedAngle h
  obtain ⟨hκ, hg, hg_pos, -⟩ := h
  obtain ⟨hU1, hU2, ho1, ho2, ho3⟩ := hU₁; have hg_ne : ∀ s, g s ≠ 0 := fun s ↦ (hg_pos s).ne'
  let θ := rAng κ g; let φ₁ s := U₁.1 s + U₁.2 s * (κ s / g s)
  have hφ₁_2 : Sob 2 φ₁ := hU1.add (hU2.mul (hκ.div_two hg hg_ne))
  have hm₁ : (∫ s in (0 : ℝ)..1, g s * φ₁ s) = 0 := by
    rw [iCongr fun s _ ↦ show g s * φ₁ s =
      (U₁.1 s * (cG₃ κ g).1 s + U₁.2 s * (cG₃ κ g).2 s) * g s by
        simp only [φ₁, constraintGrad₃_fst_apply, constraintGrad₃_snd_apply]; ring,
      ← surfacePairInner_def, ho3]
  let θ₁ := sAnti g φ₁; have hθ₁_3 : Sob 3 θ₁ := a3 (hg.mul hφ₁_2) hm₁
  let Φ (j : Fin 2) s := θ₁ s * dτ (θ s) j + (U₁.2 s / g s) * τc (θ s) j
  have hΦ_2 (j : Fin 2) : Sob 2 (Φ j) :=
    ((sob2_of_3 hθ₁_3).mul (hdτ2 j)).add ((hU2.div_two hg hg_ne).mul (sob2_of_3 (hτ3 j)))
  have hmΦ (j : Fin 2) : (∫ s in (0 : ℝ)..1, g s * Φ j s) = 0 := by
    rw [iCongr fun s _ ↦ show g s * Φ j s = U₁.2 s * τc (θ s) j + g s * (dτ (θ s) j * θ₁ s) by
      dsimp only [Φ]; field_simp [hg_ne s]; ring,
      integral_closureFirstVar_eq_surfacePairInner_constraintGradVec hκ.continuous hg.continuous
        hU1.continuous hU2.continuous hg_ne j]
    fin_cases j; exacts [ho1, ho2]
  let X (j : Fin 2) := sAnti g (Φ j); have hX_3 (j : Fin 2) := a3 (hg.mul (hΦ_2 j)) (hmΦ j)
  let Vn s := X 0 s * angN (θ s) 0 + X 1 s * angN (θ s) 1
  let Vτ s := X 0 s * τc (θ s) 0 + X 1 s * τc (θ s) 1
  have hVn_3 : Sob 3 Vn := ((hX_3 0).mul (hn3 0)).add ((hX_3 1).mul (hn3 1))
  have hVτ_3 : Sob 3 Vτ := ((hX_3 0).mul (hτ3 0)).add ((hX_3 1).mul (hτ3 1))
  have hdθ := hDA_θ hκ.continuous hg.continuous
  have hdX0 (s : ℝ) : HasDerivAt (X 0) (-g s * θ₁ s * Real.sin (θ s) + U₁.2 s * Real.cos (θ s)) s :=
    (hDA_D hg.continuous (hΦ_2 0).continuous s).congr_deriv (by
      simp only [Φ, dτ, τc, deriv_angleTangent, PiLp.neg_apply, angleNormal_apply_zero,
        angleTangent_apply_zero, smul_eq_mul]; field_simp [hg_ne s])
  have hdX1 (s : ℝ) : HasDerivAt (X 1) (g s * θ₁ s * Real.cos (θ s) + U₁.2 s * Real.sin (θ s)) s :=
    (hDA_D hg.continuous (hΦ_2 1).continuous s).congr_deriv (by
      simp only [Φ, dτ, τc, deriv_angleTangent, PiLp.neg_apply, angleNormal_apply_one,
        angleTangent_apply_one, smul_eq_mul]; field_simp [hg_ne s])
  have hds (s : ℝ) := (Real.hasDerivAt_sin (θ s)).comp s (hdθ s)
  have hdc (s : ℝ) := (Real.hasDerivAt_cos (θ s)).comp s (hdθ s)
  have hdVn (s : ℝ) : HasDerivAt Vn (g s * (κ s * Vτ s - θ₁ s)) s := by
    have hd := ((hdX0 s).mul (hds s)).add ((hdX1 s).mul (hdc s).neg)
    rw [show X 0 * (Real.sin ∘ θ) + X 1 * -(Real.cos ∘ θ) = Vn from
      funext fun _ ↦ by simp [Vn]] at hd
    exact hd.congr_deriv (by
      simp only [Vτ, τc, Function.comp_apply, Pi.neg_apply, angleTangent_apply_zero,
        angleTangent_apply_one]
      trans g s * (κ s * (X 0 s * Real.cos (θ s) + X 1 s * Real.sin (θ s)) -
        θ₁ s * (Real.sin (θ s) ^ 2 + Real.cos (θ s) ^ 2))
      · ring
      · rw [Real.sin_sq_add_cos_sq, mul_one])
  have hdVτ (s : ℝ) : HasDerivAt Vτ (U₁.2 s - g s * κ s * Vn s) s := by
    have hd := ((hdX0 s).mul (hdc s)).add ((hdX1 s).mul (hds s))
    rw [show X 0 * (Real.cos ∘ θ) + X 1 * (Real.sin ∘ θ) = Vτ from
      funext fun _ ↦ by simp [Vτ]] at hd
    exact hd.congr_deriv (by
      simp only [Vn, Function.comp_apply, angleNormal_apply_zero, angleNormal_apply_one]
      trans U₁.2 s * (Real.sin (θ s) ^ 2 + Real.cos (θ s) ^ 2) -
        g s * κ s * (X 0 s * Real.sin (θ s) + X 1 s * -Real.cos (θ s))
      · ring
      · rw [Real.sin_sq_add_cos_sq, mul_one])
  refine ⟨(Vn, Vτ), θ₁, hVn_3, hVτ_3, hθ₁_3, ?_, fun s ↦ (hdVn s).deriv⟩
  ext s
  · change sHelm κ g Vn s + sGrad g κ s * Vτ s = U₁.1 s
    have hgVn : sGrad g Vn = fun u ↦ κ u * Vτ u - θ₁ u := funext fun u ↦ by
      rw [surfaceGrad_real_apply, (hdVn u).deriv]; field_simp [hg_ne u]
    have hgVτ : sGrad g Vτ s = U₁.2 s / g s - κ s * Vn s := by
      rw [surfaceGrad_real_apply, (hdVτ s).deriv]; field_simp [hg_ne s]
    have hdκ := diff1 (cd1_sob2 hκ) s; have hdVτ_d := diff1 (cd1_sob2 (sob2_of_3 hVτ_3)) s
    have hdθ₁_d := (hDA_D hg.continuous hφ₁_2.continuous s).differentiableAt
    rw [surfaceHelmholtz_def, surfaceLaplacian_def, hgVn,
      surfaceGrad_sub (hdκ.fun_mul hdVτ_d) hdθ₁_d g, surfaceGrad_mul hdκ hdVτ_d g, hgVτ,
      surfaceGrad_surfaceAntideriv (E := ℝ) hg.continuous hφ₁_2.continuous (hg_ne s)]
    simp only [φ₁]; ring
  · change g s * κ s * Vn s + g s * sGrad g Vτ s = U₁.2 s
    rw [surfaceGrad_real_apply, (hdVτ s).deriv]; field_simp [hg_ne s]; ring

/-- Sharp extrinsic-velocity characterization of $\mathcal{A}'(\kappa, g)$ for every admissible
pair $(\kappa, g) \in \mathcal{A}$. -/
theorem admissibleTangentSpace_eq_range_extrinsicToIntrinsic {κ g : ℝ → ℝ}
    (h : AdmissibleClosedPair κ g) :
    aTS κ g = {e2i κ g V | (V : PairFn) (_ : Sob 3 V.1 ∧ Sob 3 V.2 ∧ Sob 2 (e2i κ g V).1)} := by
  ext U₁; constructor
  · intro hU₁; obtain ⟨V, -, hV1, hV2, -, hMV, -⟩ := exQ h hU₁
    exact ⟨V, ⟨hV1, hV2, hMV.symm ▸ hU₁.1⟩, hMV⟩
  · rintro ⟨V, ⟨hV1, hV2, hMV1⟩, rfl⟩
    obtain ⟨hPV, hP3⟩ := memCircleSobolevPos_constraintGrad h
    obtain ⟨hκ, hg, hg_pos, -⟩ := h; have hg_ne : ∀ s, g s ≠ 0 := fun s ↦ (hg_pos s).ne'
    obtain ⟨-, -, hdV2⟩ := (sob_add1 2 (by norm_num)).mp (by norm_num; exact hV2)
    have hMV2_eq : (e2i κ g V).2 = fun s ↦ g s * κ s * V.1 s + deriv V.2 s := funext fun s ↦ by
      rw [extrinsicToIntrinsic_snd_apply, surfaceGrad_real_apply, mul_div_cancel₀ _ (hg_ne s)]
    have hκ_cd := cd1_sob2 hκ; have hg_cd := cd1_sob2 hg
    have hoW {W : PairFn} (hW1 : ContDiff ℝ 2 W.1) (hp1 : Periodic W.1 1)
        (hW2 : ContDiff ℝ 1 W.2) (hp2 : Periodic W.2 1) (h0 : e2iA κ g W = 0) :
        pIn g (e2i κ g V) W = 0 := by
      rw [surfacePairInner_extrinsicToIntrinsic_eq hκ_cd hg_cd hg.periodic hg_ne (cd2_sob3 hV1)
        hV1.periodic (cd1_sob2 (sob2_of_3 hV2)) hV2.periodic hW1 hp1 hW2 hp2, h0]
      simp [surfacePairInner_def]
    have hoj (j : Fin 2) := hoW (cd2_sob3 (hPV j).1) (hPV j).1.periodic (cd1_sob2 (hPV j).2.2)
      (hPV j).2.2.periodic (extrinsicToIntrinsicAdj_constraintGradVec hκ_cd hg.continuous hg_ne j)
    exact ⟨hMV1, hMV2_eq ▸ ((hg.mul hκ).mul (sob2_of_3 hV1)).add hdV2, hoj 0, hoj 1,
      hoW contDiff_const (fun _ ↦ rfl) (cd1_sob2 hP3.2) hP3.2.periodic
        (extrinsicToIntrinsicAdj_constraintGrad₃ hg_ne)⟩

/-- Sharp extrinsic-velocity characterization of $\mathcal{A}'(\kappa, g)$ for smooth admissible
pairs: $\mathcal{A}'(\kappa, g) = \{\mathcal{M}(\kappa, g)V \mid V \in H^4(\mathbb{S}) \times
H^3(\mathbb{S})\}$. -/
theorem admissibleTangentSpace_smooth_eq {κ g : ℝ → ℝ} (h : AdmissibleClosedPair κ g)
    (hκ_sm : ContDiff ℝ ⊤ κ) (hg_sm : ContDiff ℝ ⊤ g) :
    aTS κ g = {e2i κ g V | (V : PairFn) (_ : Sob 4 V.1 ∧ Sob 3 V.2)} := by
  ext U₁; constructor
  · intro hU₁; obtain ⟨V, θ₁, hV1, hV2, hθ₁_3, hMV, hdV1⟩ := exQ h hU₁
    have h4 := (sob_add1 3 (by norm_num)).mpr ⟨diff1 (cd1_sob2 (sob2_of_3 hV1)), hV1,
      (funext hdV1) ▸ (cd_top hg_sm h.2.1.periodic 3 (by norm_num)).mul
        (((cd_top hκ_sm h.1.periodic 3 (by norm_num)).mul hV2).sub hθ₁_3)⟩
    norm_num at h4; exact ⟨V, ⟨h4, hV2⟩, hMV⟩
  · rintro ⟨V, ⟨hV1_4, hV2_3⟩, rfl⟩
    rw [admissibleTangentSpace_eq_range_extrinsicToIntrinsic h]
    have hg_ne : ∀ s, g s ≠ 0 := fun s ↦ (h.2.2.1 s).ne'
    have hinv3 := cd_top (hg_sm.inv hg_ne)
      (fun s ↦ congrArg Inv.inv (h.2.1.periodic s)) 3 (by norm_num)
    have hgk2 := cd_top (contDiff_surfaceGrad hg_sm hg_ne hκ_sm)
      (periodic_surfaceGrad h.2.1.periodic h.1.periodic) 2 (by norm_num)
    obtain ⟨-, hV1_3, hdV1_3⟩ := (sob_add1 3 (by norm_num)).mp (by norm_num; exact hV1_4)
    have hgV1_3 : Sob 3 (sGrad g V.1) := (show sGrad g V.1 = fun s ↦ (g s)⁻¹ * deriv V.1 s from
      funext fun _ ↦ by rw [surfaceGrad_def, smul_eq_mul]) ▸ hinv3.mul hdV1_3
    obtain ⟨-, -, hdgV1_2⟩ := (sob_add1 2 (by norm_num)).mp (by norm_num; exact hgV1_3)
    have hlV1_2 : Sob 2 (sLap g V.1) := (show sLap g V.1 = fun s ↦ (g s)⁻¹ * deriv (sGrad g V.1) s
      from funext fun _ ↦ by rw [surfaceLaplacian_def, surfaceGrad_def, smul_eq_mul]) ▸
      (sob2_of_3 hinv3).mul hdgV1_2
    have hMV1 : (e2i κ g V).1 =
        fun s ↦ (-sLap g V.1 s - (κ s * κ s) * V.1 s) + sGrad g κ s * V.2 s :=
      funext fun _ ↦ by simp only [extrinsicToIntrinsic_fst_apply, surfaceHelmholtz_def]; ring
    exact ⟨V, ⟨hV1_3, hV2_3, hMV1 ▸ (hlV1_2.neg.sub ((h.1.mul h.1).mul (sob2_of_3 hV1_3))).add
      (hgk2.mul (sob2_of_3 hV2_3))⟩, rfl⟩

private lemma cG_circle_snd : (cG₁ κ₀ g₀).2 = g₀ ∧ (cG₂ κ₀ g₀).2 = fun _ ↦ 0 := by
  have hθ (u : ℝ) : rAng κ₀ g₀ u = 2 * π * u := by simp [reconstructedAngle_def, κ₀, g₀]; ring
  have hd0 (u : ℝ) : HasDerivAt (fun x ↦ unitPerimeterCircle x 0) (Real.cos (2 * π * u)) u :=
    (proj2 0).hasFDerivAt.comp_hasDerivAt u (hasDerivAt_unitPerimeterCircle u)
  have hd1 (u : ℝ) : HasDerivAt (fun x ↦ -unitPerimeterCircle x 1) (-Real.sin (2 * π * u)) u :=
    ((proj2 1).hasFDerivAt.comp_hasDerivAt u (hasDerivAt_unitPerimeterCircle u)).neg
  have hDa0 (s : ℝ) : sAdj g₀ (fun u ↦ dτ (rAng κ₀ g₀ u) 0) s =
      (1 - Real.cos (2 * π * s)) / (2 * π) := by
    simp only [surfaceAntiderivAdj_def, g₀, dτ, hθ, deriv_angleTangent, one_smul, PiLp.neg_apply,
      angleNormal_apply_zero]; rw [iFTC (fun u _ ↦ hd1 u) (iint (by fun_prop) s 1)]
    simp only [unitPerimeterCircle_apply_one, mul_one, Real.cos_two_pi]; ring
  have hDa1 (s : ℝ) : sAdj g₀ (fun u ↦ dτ (rAng κ₀ g₀ u) 1) s =
      -Real.sin (2 * π * s) / (2 * π) := by
    simp only [surfaceAntiderivAdj_def, g₀, dτ, hθ, deriv_angleTangent, one_smul, PiLp.neg_apply,
      angleNormal_apply_one, neg_neg]; rw [iFTC (fun u _ ↦ hd0 u) (iint (by fun_prop) s 1)]
    simp only [unitPerimeterCircle_apply_zero, mul_one, Real.sin_two_pi]; ring
  refine ⟨funext fun s ↦ ?_, funext fun s ↦ ?_⟩
  · rw [constraintGradVec_snd_apply, hDa0 s]; simp only [κ₀, g₀, hθ s, angleTangent_apply_zero]
    field_simp [Real.two_pi_pos.ne']; ring
  · rw [constraintGradVec_snd_apply, hDa1 s]; simp only [κ₀, g₀, hθ s, angleTangent_apply_one]
    field_simp [Real.two_pi_pos.ne']; ring

/-- On `unitPerimeterCircle` $(\kappa_0, g_0) = (2\pi, 1)$,
$\{\mathcal{M}(\kappa_0, g_0) V \mid V \in H^4(\mathbb{S})^2\} \ne
\mathcal{A}'(\kappa_0, g_0)$. -/
theorem range_extrinsicToIntrinsic_sobolevFour_ne_admissibleTangentSpace :
    {e2i (fun _ ↦ 2 * π) (fun _ ↦ 1) V | (V : PairFn) (_ : Sob 4 V.1 ∧ Sob 4 V.2)} ≠
      aTS (fun _ ↦ 2 * π) (fun _ ↦ 1) := by
  intro hs_eq; let c : ℤ → ℂ := fun n ↦ if n = 0 then 0 else ((weight (-3) n : ℝ) : ℂ)
  have hsum2 : Summable (fun n : ℤ ↦ (weight 2 n * ‖c n‖) ^ 2) := by
    refine (summable_weight (by norm_num : (-2 : ℝ) < -1)).of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      fun n ↦ ?_
    by_cases hn : n = 0
    · simp [c, hn, weight_nonneg]
    · simp only [c, hn, ↓reduceIte, Complex.norm_real, norm_weight]
      rw [show weight 2 n * weight (-3) n = weight (-1) n by rw [← weight_add]; norm_num,
        show weight (-1) n ^ 2 = weight (-2) n by rw [sq, ← weight_add]; norm_num]
  obtain ⟨u₂, hu₂⟩ :=
    (exists_coeff_eq_iff (s := 2) c).mpr ((memℓp_weight_smul_iff (s := 2) c).mpr hsum2)
  have hs2 : (1 : ℝ) / 2 < 2 := by norm_num
  let F := toContinuousMap (1 : ℝ) hs2 u₂; let g₁ (x : ℝ) : ℝ := (F (x : UnitAddCircle)).re
  have hFr (x : ℝ) : F (x : UnitAddCircle) = (g₁ x : ℂ) := by
    refine (Complex.conj_eq_iff_re.mp ?_).symm
    change conj (toContinuousMap (1 : ℝ) hs2 u₂ (x : UnitAddCircle)) = _
    rw [toContinuousMap_apply, Complex.conj_tsum]
    have hterm (n : ℤ) : conj (fourier n (x : UnitAddCircle) • u₂.coeff n) =
        fourier (-n) (x : UnitAddCircle) • u₂.coeff (-n) := by
      have hcn : u₂.coeff (-n) = u₂.coeff n := by rw [hu₂]; simp [c, weight_neg_right]
      have hcr : conj (u₂.coeff n) = u₂.coeff n := by rw [hu₂]; dsimp [c]; split_ifs <;> simp
      rw [hcn]; change conj ((fourier n (x : UnitAddCircle) : ℂ) * u₂.coeff n) = _
      rw [map_mul, ← fourier_neg, hcr]; rfl
    simp_rw [hterm]
    exact (Equiv.neg ℤ).tsum_eq fun n ↦ fourier n (x : UnitAddCircle) • u₂.coeff n
  have hn3 : ¬ Sob 3 g₁ := by
    rintro ⟨hs3, u₃, hu₃⟩
    have hF_eq : toContinuousMap (1 : ℝ) hs3 u₃ = F := by
      ext z; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z; exact (hu₃ x).trans (hFr x).symm
    have hcoeff (n : ℤ) : u₃.coeff n = c n := by
      rw [← fourierCoeff_toContinuousMap (1 : ℝ) hs3 u₃ n, hF_eq,
        fourierCoeff_toContinuousMap (1 : ℝ) hs2 u₂ n, hu₂]
    have hs := u₃.hasSum_sq_weight_mul_norm_coeff.summable.comp_injective
      (fun (a b : ℕ) (hab : (a : ℤ) + 1 = (b : ℤ) + 1) ↦ by omega)
    have hsum3 : Summable (fun _ : ℕ ↦ (1 : ℝ)) := hs.congr fun k ↦ by
      have hne : ((k : ℤ) + 1) ≠ 0 := by omega
      have hw : weight 3 ((k : ℤ) + 1) * weight (-3) ((k : ℤ) + 1) = 1 := by
        rw [← weight_add, add_neg_cancel, weight_zero_left]
      simp only [Function.comp_apply, hcoeff, c, hne, ↓reduceIte, Complex.norm_real, norm_weight,
        hw, one_pow]
    exact absurd (tendsto_nhds_unique tendsto_const_nhds hsum3.tendsto_atTop_zero) one_ne_zero
  have hi0 : (∫ s in (0 : ℝ)..1, g₁ s) = 0 := by
    have hc0 : fourierCoeff F 0 = 0 := by
      rw [fourierCoeff_toContinuousMap (1 : ℝ) hs2 u₂ 0, hu₂]; simp [c]
    rw [fourierCoeff_eq_intervalIntegral F 0 0] at hc0
    have hintC : (∫ x in (0 : ℝ)..1, (g₁ x : ℂ)) = 0 := by simpa [fourier_zero, hFr] using hc0
    rw [intervalIntegral.integral_ofReal] at hintC; exact Complex.ofReal_eq_zero.mp hintC
  obtain ⟨hcG1_2, hcG2_2⟩ := cG_circle_snd
  have hp0 (W : PairFn) : pIn g₀ (fun _ ↦ 0, g₁) W = ∫ s in (0 : ℝ)..1, g₁ s * W.2 s := by
    simp [surfacePairInner_def, g₀]
  have hmem : ((fun _ : ℝ ↦ (0 : ℝ)), g₁) ∈ aTS κ₀ g₀ := by
    refine ⟨.const (by norm_num) 0, ⟨hs2, u₂, hFr⟩, ?_, ?_, ?_⟩
    · rw [hp0, hcG1_2]; simpa [g₀] using hi0
    · rw [hp0, hcG2_2]; simp
    · rw [hp0]; simp only [constraintGrad₃_snd_apply, κ₀, g₀, div_one, mul_comm (g₁ _), iCMul,
        hi0, mul_zero]
  rw [← hs_eq] at hmem; rcases hmem with ⟨V, ⟨hV1_4, hV2_4⟩, hMV⟩
  obtain ⟨-, -, hdV2_3⟩ := (sob_add1 3 (by norm_num)).mp (by norm_num; exact hV2_4)
  have hg₁_eq : g₁ = fun s ↦ 2 * π * V.1 s + deriv V.2 s := funext fun s ↦ by
    simpa [extrinsicToIntrinsic_snd_apply, surfaceGrad_real_apply] using
      (congrFun (congrArg Prod.snd hMV) s).symm
  exact hn3 (hg₁_eq ▸ ((hV1_4.mono (s := 3) (by norm_num) (by norm_num)).smul (2 * π)).add hdV2_3)

end Papers.arxiv_2501_15342
