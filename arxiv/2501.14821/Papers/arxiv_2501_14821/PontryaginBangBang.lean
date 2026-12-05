module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregorio Diaz, Jesus Ildefonso Diaz, "A
   bang-bang optimal control for a nonlinear system modeling the Gate Control Theory of Pain",
   arXiv:2501.14821, https://arxiv.org/abs/2501.14821. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_14821/README.md.
-/

public import PaperLib.Optimization.Control.MaximumPrinciple.Nonlinear
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2501_14821.OptimalControlExistence

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# Gate Control Theory of Pain: Pontryagin Maximum Principle and Bang-Bang Switching

Formalizes Section 4 (`eq:ecHamilton`–`eq:uniqueotimalcontrolcontrol2`, lines 796–1080) of
Gregorio Díaz and Jesús Ildefonso Díaz, *"A bang-bang optimal control for a nonlinear system
modeling the Gate Control Theory of Pain"* (`arXiv:2501.14821`), under standard Lean axioms.

## Main declarations

* `painHamiltonian`, `painHamiltonian_def`, `painHamiltonian_apply`, `painHamiltonian_sub_eq`:
  optimality Hamiltonian (`eq:ecHamilton`) and its control-difference identity.
* `IsPainAdjointIntegral`, `isPainAdjointIntegral_def`, `IsPainAdjointODE`,
  `isPainAdjointODE_def`, `existsUnique_painAdjoint`, `painAdjoint`, `painAdjoint_spec`,
  `adjoint_variation_of_constants`: unique backward transpose adjoint `P` (`eq:moments`) and
  variation-of-constants formula (`eq:variacionconstanteP`).
* `pontryagin_adjoint_and_maximization`: backward transpose adjoint ODE, transversality, strict
  normality, and a.e. Hamiltonian maximization (`eq:maximumHamiltonian`) via `ContDiffBump`
  cutoff.
* `deriv_responseE_eq_zero_of_le`, `adjoint_zero_eq_zero_of_deriv_E_eq_zero`,
  `ae_eq_xsMin_of_adjoint_lt`, `ae_eq_xsMax_of_gt_adjoint`, `painHamiltonian_const_at_switching`,
  `exists_pos_adjoint_gt_near_terminal`: vanishing of `P_E*` (`eq:momentE`), bang-bang law
  (`eq:optimalcontrol`), and terminal regime (`eq:finaloptimality-`).
* `tHat`, `tHat_def`, `tHat_apply`, `tHat_mem_Ioo_of_K_gt`, `strictMonoOn_exp_add_of_deriv_gt`,
  `bangBang_switching_of_strictMonoOn`, `bangBang_switching_of_adjoint_sandwich`,
  `bangBang_optimalControl_unique_switching`, `exists_bangBang_switching_witness`: Theorem 5
  (`theo:PTdecre`) switching-time uniqueness for each optimal trajectory, lower estimate
  `\hat{t} < t_*`, `Real.sign` form, and non-vacuity witness.

## Formalization Notes

See `Papers/arxiv_2501_14821/README.md` on `eq:moments`, `eq:variacionconstanteP`, `eq:Klarge`,
global `C^1`/`LipschitzWith` hypotheses, and non-uniqueness across distinct global minimizers.
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2501_14821

/-! ### 1. Optimality Hamiltonian, adjoint system, and variation of constants -/

section HamiltonianAndAdjoint

/-- Optimality Hamiltonian `H(V, P, a) = ⟨f(V, a), P⟩ - (1/2) V_T^2 + Q g_{sT}(a)`. -/
@[expose] noncomputable def painHamiltonian (p : GateControlSystem) (obj : PainControlObjective)
    (v P : EuclideanSpace ℝ (Fin 3)) (a : ℝ) : ℝ :=
  inner ℝ (gateField p a v) P - (1 / 2 : ℝ) * (v 2) ^ 2 + obj.Q * p.gST a

/-- Definitional unfolding of `painHamiltonian`. -/
theorem painHamiltonian_def (p : GateControlSystem) (obj : PainControlObjective)
    (v P : EuclideanSpace ℝ (Fin 3)) (a : ℝ) : painHamiltonian p obj v P a =
    inner ℝ (gateField p a v) P - (1 / 2 : ℝ) * (v 2) ^ 2 + obj.Q * p.gST a := rfl

/-- Evaluation formula for `painHamiltonian` in `simp`-normal form. -/
@[simp, grind =]
theorem painHamiltonian_apply (p : GateControlSystem) (obj : PainControlObjective)
    (v P : EuclideanSpace ℝ (Fin 3)) (a : ℝ) : painHamiltonian p obj v P a =
    inner ℝ (gateField p a v) P - (2 : ℝ)⁻¹ * (v 2) ^ 2 + obj.Q * p.gST a := by
  rw [painHamiltonian_def, one_div]

/-- Control-dependent difference identity for `painHamiltonian`. -/
theorem painHamiltonian_sub_eq (p : GateControlSystem) (obj : PainControlObjective)
    (v P : EuclideanSpace ℝ (Fin 3)) (a b : ℝ) :
    painHamiltonian p obj v P a - painHamiltonian p obj v P b =
      ((P 0 / p.tauE) * p.gSE a + (P 2 / p.tauT + obj.Q) * p.gST a) -
        ((P 0 / p.tauE) * p.gSE b + (P 2 / p.tauT + obj.Q) * p.gST b) := by
  simp only [painHamiltonian_def, PiLp.inner_apply, Fin.sum_univ_three, gateField_zero,
    gateField_one, gateField_two, RCLike.inner_apply, conj_trivial]; ring

private noncomputable def eN {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Pi.single i 1)
private noncomputable def projN {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i
private lemma inner_eN_right {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (eN i) x = x i := by rw [PiLp.inner_apply]; simp [eN]

private lemma adjoint_smulRight_eN {n : ℕ} (i j : Fin n) (w : EuclideanSpace ℝ (Fin n)) :
    ((projN j).smulRight (eN i)).adjoint w = w i • eN j := by
  refine ext_inner_left ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.smulRight_apply,
    inner_smul_left, RCLike.conj_to_real, inner_eN_right, inner_smul_right,
    (real_inner_comm (eN j) v).trans (inner_eN_right j v), show projN j v = v j from rfl]; ring

private noncomputable def gateJacobian (p : GateControlSystem) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  -(1 / p.tauE) • (projN 0).smulRight (eN 0) - (1 / p.tauI) • (projN 1).smulRight (eN 1) +
    (deriv (responseT p) (v 2) / p.tauI) • (projN 2).smulRight (eN 1) +
    (deriv (responseE p) (v 0) / p.tauT) • (projN 0).smulRight (eN 2) -
    (deriv (responseI p) (v 1) / p.tauT) • (projN 1).smulRight (eN 2) -
    (1 / p.tauT) • (projN 2).smulRight (eN 2)

private lemma continuous_gateJacobian (p : GateControlSystem) (hE_cd : ContDiff ℝ 1 (responseE p))
    (hI_cd : ContDiff ℝ 1 (responseI p)) (hT_cd : ContDiff ℝ 1 (responseT p)) :
    Continuous (gateJacobian p) := by
  have hc {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (k : Fin 3) :=
    hg.continuous_deriv_one.comp (projN k).continuous
  exact (((((continuous_const.sub continuous_const).add (((hc hT_cd 2).div_const _).smul
    continuous_const)).add (((hc hE_cd 0).div_const _).smul continuous_const)).sub
    (((hc hI_cd 1).div_const _).smul continuous_const)).sub continuous_const)

private lemma adjoint_gateJacobian_apply (p : GateControlSystem)
    (v w : EuclideanSpace ℝ (Fin 3)) :
    (gateJacobian p v).adjoint w 0 = -w 0 / p.tauE + deriv (responseE p) (v 0) * w 2 / p.tauT ∧
    (gateJacobian p v).adjoint w 1 = -w 1 / p.tauI - deriv (responseI p) (v 1) * w 2 / p.tauT ∧
    (gateJacobian p v).adjoint w 2 = deriv (responseT p) (v 2) * w 1 / p.tauI - w 2 / p.tauT := by
  simp only [gateJacobian, map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply,
    adjoint_smulRight_eN, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨by simp [eN]; ring, by simp [eN]; ring, by simp [eN]; ring⟩

private lemma intervalIntegrable_Icc_sub {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {a b t₁ t₂ : ℝ} (h1 : a ≤ t₁) (h2 : t₁ ≤ t₂) (h3 : t₂ ≤ b)
    (hf : IntegrableOn f (Icc a b)) : IntervalIntegrable f volume t₁ t₂ :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le h2).mpr (hf.mono_set (Icc_subset_Icc h1 h3))

private lemma piLp_integral_apply {n : ℕ} {u v : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin n)}
    (hf : IntervalIntegrable f volume u v) (i : Fin n) :
    (∫ s in u..v, f s) i = ∫ s in u..v, f s i := ((projN i).intervalIntegral_comp_comm hf).symm

/-- Backward transpose adjoint integral equations associated with `V` on `[0, obj.tf]`. -/
@[expose] def IsPainAdjointIntegral (p : GateControlSystem) (obj : PainControlObjective)
    (V P : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop := ∀ t ∈ Icc 0 obj.tf,
  P t 0 = -∫ s in t..obj.tf, (P s 0 / p.tauE - deriv (responseE p) (V s 0) * P s 2 / p.tauT) ∧
  P t 1 = -∫ s in t..obj.tf, (P s 1 / p.tauI + deriv (responseI p) (V s 1) * P s 2 / p.tauT) ∧
  P t 2 = -deriv obj.S (V obj.tf 2) - ∫ s in t..obj.tf,
    (P s 2 / p.tauT - deriv (responseT p) (V s 2) * P s 1 / p.tauI + V s 2)

/-- Definitional unfolding of `IsPainAdjointIntegral`. -/
theorem isPainAdjointIntegral_def (p : GateControlSystem) (obj : PainControlObjective)
    (V P : ℝ → EuclideanSpace ℝ (Fin 3)) : IsPainAdjointIntegral p obj V P ↔ ∀ t ∈ Icc 0 obj.tf,
    P t 0 = -∫ s in t..obj.tf, (P s 0 / p.tauE - deriv (responseE p) (V s 0) * P s 2 / p.tauT) ∧
    P t 1 = -∫ s in t..obj.tf, (P s 1 / p.tauI + deriv (responseI p) (V s 1) * P s 2 / p.tauT) ∧
    P t 2 = -deriv obj.S (V obj.tf 2) - ∫ s in t..obj.tf,
      (P s 2 / p.tauT - deriv (responseT p) (V s 2) * P s 1 / p.tauI + V s 2) := Iff.rfl

/-- A.e. componentwise backward transpose adjoint ODE associated with `V` on `[0, obj.tf]`. -/
@[expose] def IsPainAdjointODE (p : GateControlSystem) (obj : PainControlObjective)
    (V P : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop := ∀ᵐ t ∂volume.restrict (Icc 0 obj.tf),
  HasDerivAt (fun s ↦ P s 0) (P t 0 / p.tauE - deriv (responseE p) (V t 0) * P t 2 / p.tauT) t ∧
  HasDerivAt (fun s ↦ P s 1) (P t 1 / p.tauI + deriv (responseI p) (V t 1) * P t 2 / p.tauT) t ∧
  HasDerivAt (fun s ↦ P s 2)
    (P t 2 / p.tauT - deriv (responseT p) (V t 2) * P t 1 / p.tauI + V t 2) t

/-- Definitional unfolding of `IsPainAdjointODE`. -/
theorem isPainAdjointODE_def (p : GateControlSystem) (obj : PainControlObjective)
    (V P : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsPainAdjointODE p obj V P ↔ ∀ᵐ t ∂volume.restrict (Icc 0 obj.tf),
      HasDerivAt (fun s ↦ P s 0)
        (P t 0 / p.tauE - deriv (responseE p) (V t 0) * P t 2 / p.tauT) t ∧
      HasDerivAt (fun s ↦ P s 1)
        (P t 1 / p.tauI + deriv (responseI p) (V t 1) * P t 2 / p.tauT) t ∧
      HasDerivAt (fun s ↦ P s 2)
        (P t 2 / p.tauT - deriv (responseT p) (V t 2) * P t 1 / p.tauI + V t 2) t := Iff.rfl

/-- **Existence and uniqueness of the backward linear adjoint co-state `P`** (`eq:moments`):
given a continuous trajectory `V` on `[0, t_f]`, there exists a unique continuous (and AC)
curve `P` solving the backward transpose adjoint system with `P(t_f) = (0, 0, -S'(V_T(t_f)))`. -/
theorem existsUnique_painAdjoint (p : GateControlSystem)
    (hE_cd : ContDiff ℝ 1 (responseE p)) (hI_cd : ContDiff ℝ 1 (responseI p))
    (hT_cd : ContDiff ℝ 1 (responseT p)) (obj : PainControlObjective)
    [hobj : IsAdmissiblePainObjective obj] (V : ℝ → EuclideanSpace ℝ (Fin 3))
    (hV_cont : ContinuousOn V (Icc 0 obj.tf)) : ∃ P : ℝ → EuclideanSpace ℝ (Fin 3),
    AbsolutelyContinuousOnInterval P 0 obj.tf ∧
    P obj.tf = WithLp.toLp 2 ![0, 0, -deriv obj.S (V obj.tf 2)] ∧
    IsPainAdjointIntegral p obj V P ∧ IsPainAdjointODE p obj V P ∧
    ∀ Q : ℝ → EuclideanSpace ℝ (Fin 3), ContinuousOn Q (Icc 0 obj.tf) →
      Q obj.tf = WithLp.toLp 2 ![0, 0, -deriv obj.S (V obj.tf 2)] →
      IsPainAdjointIntegral p obj V Q → EqOn Q P (Icc 0 obj.tf) := by
  let A := gateJacobian p ∘ V
  let g : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ WithLp.toLp 2 ![0, 0, -V s 2]
  let p_b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, -deriv obj.S (V obj.tf 2)]
  have hA_cont := (continuous_gateJacobian p hE_cd hI_cd hT_cd).comp_continuousOn hV_cont
  have hg_cont : ContinuousOn g (Icc 0 obj.tf) := (PiLp.continuous_toLp 2 _).comp_continuousOn
    (continuousOn_pi.mpr fun i ↦ by fin_cases i <;> [exact continuousOn_const;
      exact continuousOn_const; exact ((projN 2).continuous.comp_continuousOn hV_cont).neg])
  obtain ⟨P, hP_ac, hP_pb, hP_int, hP_deriv, hP_uniq⟩ := ODE.existsUnique_backwardAdjointSol
    hobj.tf_pos.le (hA_cont.aestronglyMeasurable measurableSet_Icc)
    hA_cont.norm.integrableOn_Icc hg_cont.integrableOn_Icc p_b
  have hcoord (Q : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
      ((A s).adjoint (Q s) + g s) 0 =
        -(Q s 0 / p.tauE - deriv (responseE p) (V s 0) * Q s 2 / p.tauT) ∧
      ((A s).adjoint (Q s) + g s) 1 =
        -(Q s 1 / p.tauI + deriv (responseI p) (V s 1) * Q s 2 / p.tauT) ∧
      ((A s).adjoint (Q s) + g s) 2 =
        -(Q s 2 / p.tauT - deriv (responseT p) (V s 2) * Q s 1 / p.tauI + V s 2) := by
    obtain ⟨c0, c1, c2⟩ := adjoint_gateJacobian_apply p (V s) (Q s)
    simp only [PiLp.add_apply, A, Function.comp_apply, g, Matrix.cons_val_zero,
      Matrix.cons_val_one, c0, c1, c2]
    exact ⟨by change _ + (0 : ℝ) = _; ring, by change _ + (0 : ℝ) = _; ring,
      by change _ + (-V s 2) = _; ring⟩
  have hproj (Q : ℝ → EuclideanSpace ℝ (Fin 3)) (hQ : ContinuousOn Q (Icc 0 obj.tf))
      {t : ℝ} (ht : t ∈ Icc 0 obj.tf) (i : Fin 3) :
      (p_b + ∫ s in t..obj.tf, ((A s).adjoint (Q s) + g s)) i =
        p_b i + ∫ s in t..obj.tf, ((A s).adjoint (Q s) + g s) i := by
    rw [PiLp.add_apply]
    exact congrArg (p_b i + ·) (piLp_integral_apply
      (intervalIntegrable_Icc_sub ht.1 ht.2 le_rfl (((ODE.isCaratheodoryLipschitzOn_neg_adjoint
        hobj.tf_pos.le (hA_cont.aestronglyMeasurable measurableSet_Icc)
        hA_cont.norm.integrableOn_Icc hg_cont.integrableOn_Icc).integrableOn_comp
        hQ).neg.congr_fun
        (fun s _ ↦ by change -(-(A s).adjoint (Q s) - g s) = _; abel) measurableSet_Icc)) i)
  have hP_ac := (uIcc_of_le hobj.tf_pos.le ▸ hP_ac.continuousOn : ContinuousOn P (Icc 0 obj.tf))
  refine ⟨P, ‹_›, hP_pb, fun t ht ↦ ?_, ?_, fun Q hQ_cont _ hQ_eq ↦ ?_⟩
  · have hc (i : Fin 3) := (congrArg (· i) (hP_int t ht)).trans (hproj P hP_ac ht i)
    have h0 := hc 0; simp_rw [(hcoord P _).1, intervalIntegral.integral_neg] at h0
    have h1 := hc 1; simp_rw [(hcoord P _).2.1, intervalIntegral.integral_neg] at h1
    have h2 := hc 2; simp_rw [(hcoord P _).2.2, intervalIntegral.integral_neg] at h2
    exact ⟨by simpa [p_b] using h0, by simpa [p_b] using h1,
      by simpa [p_b, sub_eq_add_neg] using h2⟩
  · filter_upwards [hP_deriv] with t ht
    have hd (k : Fin 3) : HasDerivAt (fun s ↦ P s k) (-((A t).adjoint (P t) + g t) k) t :=
      ((projN k).hasFDerivAt.comp_hasDerivAt t ht).congr_deriv
        (by change (-(A t).adjoint (P t) - g t) k = _; simp; ring)
    exact ⟨(hd 0).congr_deriv (by rw [(hcoord P t).1, neg_neg]), (hd 1).congr_deriv
      (by rw [(hcoord P t).2.1, neg_neg]), (hd 2).congr_deriv (by rw [(hcoord P t).2.2, neg_neg])⟩
  · refine hP_uniq Q hQ_cont fun t ht ↦ PiLp.ext fun i ↦ ?_
    change Q t i = (p_b + ∫ s in t..obj.tf, ((A s).adjoint (Q s) + g s)) i
    rw [hproj Q hQ_cont ht i]; have hQt := hQ_eq t ht
    have hi {a b : ℝ → ℝ} (h : ∀ s, -(a s) = b s) :
        -(∫ s in t..obj.tf, a s) = ∫ s in t..obj.tf, b s :=
      intervalIntegral.integral_neg.symm.trans (intervalIntegral.integral_congr fun s _ ↦ h s)
    fin_cases i <;> [simpa [p_b, hQt.1] using hi fun s ↦ (hcoord Q s).1.symm;
      simpa [p_b, hQt.2.1] using hi fun s ↦ (hcoord Q s).2.1.symm;
      simpa [p_b, hQt.2.2, sub_eq_add_neg] using hi fun s ↦ (hcoord Q s).2.2.symm]

/-- Canonical backward adjoint trajectory `P` associated with `V` on `[0, obj.tf]`. -/
noncomputable def painAdjoint (p : GateControlSystem) (hE_cd : ContDiff ℝ 1 (responseE p))
    (hI_cd : ContDiff ℝ 1 (responseI p)) (hT_cd : ContDiff ℝ 1 (responseT p))
    (obj : PainControlObjective) [hobj : IsAdmissiblePainObjective obj]
    (V : ℝ → EuclideanSpace ℝ (Fin 3)) (hV_cont : ContinuousOn V (Icc 0 obj.tf)) :
    ℝ → EuclideanSpace ℝ (Fin 3) :=
  Classical.choose (existsUnique_painAdjoint p hE_cd hI_cd hT_cd obj V hV_cont)

/-- Specification of `painAdjoint`: AC, terminal value, integral/ODE equations, uniqueness. -/
theorem painAdjoint_spec (p : GateControlSystem) (hE_cd : ContDiff ℝ 1 (responseE p))
    (hI_cd : ContDiff ℝ 1 (responseI p)) (hT_cd : ContDiff ℝ 1 (responseT p))
    (obj : PainControlObjective) [hobj : IsAdmissiblePainObjective obj]
    (V : ℝ → EuclideanSpace ℝ (Fin 3)) (hV_cont : ContinuousOn V (Icc 0 obj.tf)) :
    let P := painAdjoint p hE_cd hI_cd hT_cd obj V hV_cont
    AbsolutelyContinuousOnInterval P 0 obj.tf ∧
    P obj.tf = WithLp.toLp 2 ![0, 0, -deriv obj.S (V obj.tf 2)] ∧
    IsPainAdjointIntegral p obj V P ∧ IsPainAdjointODE p obj V P ∧
    ∀ Q : ℝ → EuclideanSpace ℝ (Fin 3), ContinuousOn Q (Icc 0 obj.tf) →
      Q obj.tf = WithLp.toLp 2 ![0, 0, -deriv obj.S (V obj.tf 2)] →
      IsPainAdjointIntegral p obj V Q → EqOn Q P (Icc 0 obj.tf) :=
  Classical.choose_spec (existsUnique_painAdjoint p hE_cd hI_cd hT_cd obj V hV_cont)

private lemma integrableOn_mul_cont {g h : ℝ → ℝ} {tf : ℝ}
    (hg : IntegrableOn g (Icc 0 tf)) (hh : ContinuousOn h (Icc 0 tf)) :
    IntegrableOn (fun s ↦ g s * h s) (Icc 0 tf) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  refine (hg.norm.const_mul (max M 0)).mono'
    (hg.aestronglyMeasurable.mul (hh.aestronglyMeasurable measurableSet_Icc))
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hM s hs).trans (le_max_left M 0)) (abs_nonneg _))

private lemma integrableOn_mulVec_fin3 {tf : ℝ}
    {M : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {v : ℝ → (Fin 3 → ℝ)}
    (hm : ∀ i j : Fin 3, IntegrableOn (fun t ↦ M t i j * v t j) (Icc 0 tf)) :
    IntegrableOn (fun t ↦ Matrix.mulVec (M t) (v t)) (Icc 0 tf) := by
  have hc (i : Fin 3) : IntegrableOn (fun s ↦ Matrix.mulVec (M s) (v s) i) (Icc 0 tf) :=
    (((hm i 0).add (hm i 1)).add (hm i 2)).congr_fun
      (fun s _ ↦ by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]) measurableSet_Icc
  exact (show (fun t ↦ Matrix.mulVec (M t) (v t)) = fun t ↦ (Matrix.mulVec (M t) (v t) 0) •
      Pi.single (0 : Fin 3) 1 + ((Matrix.mulVec (M t) (v t) 1) • Pi.single (1 : Fin 3) 1 +
      (Matrix.mulVec (M t) (v t) 2) • Pi.single (2 : Fin 3) 1) from
    funext fun t ↦ funext fun i ↦ by fin_cases i <;> simp) ▸
    ((hc 0).smul_const _).add (((hc 1).smul_const _).add ((hc 2).smul_const _))

/-- **Matrix variation-of-constants formula (`eq:variacionconstanteP`)**. -/
theorem adjoint_variation_of_constants {tf : ℝ} (htf : 0 ≤ tf)
    {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {F : ℝ → (Fin 3 → ℝ)} {Φ : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {P : ℝ → (Fin 3 → ℝ)} (hA_int : ∀ i j : Fin 3, IntegrableOn (fun t ↦ A t i j) (Icc 0 tf))
    (hF_int : IntegrableOn F (Icc 0 tf))
    (hX_ac : ∀ i j : Fin 3, AbsolutelyContinuousOnInterval (fun t ↦ Φ (t - tf) i j) 0 tf)
    (hX_det : ∀ t ∈ Icc 0 tf, IsUnit (Φ (t - tf)).det)
    (hX_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 tf),
      ∀ i j : Fin 3, HasDerivAt (fun s ↦ Φ (s - tf) i j) ((A t * Φ (t - tf)) i j) t)
    (hP_ac : AbsolutelyContinuousOnInterval P 0 tf) (hP_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 tf),
      HasDerivAt P (Matrix.mulVec (A t) (P t) + F t) t) :
    ∀ t ∈ Icc 0 tf, P t = Matrix.mulVec (Φ (-(tf - t)))
      (Matrix.mulVec (Φ 0)⁻¹ (P tf) - ∫ s in t..tf, Matrix.mulVec (Φ (-(tf - s)))⁻¹ (F s)) := by
  let X : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ Φ (t - tf)
  have hX_dom := continuousOn_iff_continuous_domRestrict.mp (continuousOn_pi.mpr fun i ↦
    continuousOn_pi.mpr fun j ↦ uIcc_of_le htf ▸ (hX_ac i j).continuousOn : ContinuousOn X _)
  have hXinv_top : ContinuousOn (fun t ↦ (X t)⁻¹) (Icc 0 tf) :=
    (show (fun t ↦ (X t)⁻¹) = fun t ↦ ((X t).det)⁻¹ • (X t).adjugate from funext fun t ↦ by
      ext i j; simp [Matrix.inv_def, Ring.inverse_eq_inv]) ▸
    ((continuousOn_iff_continuous_domRestrict.mpr hX_dom.matrix_det).inv₀ fun t ht ↦
      (hX_det t ht).ne_zero).smul
      (continuousOn_iff_continuous_domRestrict.mpr hX_dom.matrix_adjugate)
  let G : ℝ → (Fin 3 → ℝ) := fun s ↦ Matrix.mulVec (X s)⁻¹ (F s)
  have hG_int : IntegrableOn G (Icc 0 tf) := integrableOn_mulVec_fin3 fun i j ↦
    (integrableOn_mul_cont ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ)
      j).integrable_comp hF_int) (continuousOn_pi.mp (continuousOn_pi.mp
      hXinv_top i) j)).congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Icc
  let C_ext : ℝ → (Fin 3 → ℝ) := fun t ↦
    (Matrix.mulVec (Φ 0)⁻¹ (P tf) - ∫ s in (0 : ℝ)..tf, G s) + ∫ s in (0 : ℝ)..t, G s
  obtain ⟨hC_ac, hC_deriv⟩ :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := C_ext) htf hG_int).mpr fun t _ ↦ by simp [C_ext]
  have hC_eq {t : ℝ} (ht : t ∈ Icc 0 tf) :
      C_ext t = Matrix.mulVec (Φ 0)⁻¹ (P tf) - ∫ s in t..tf, G s := by
    dsimp only [C_ext]; rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_Icc_sub le_rfl ht.1 ht.2 hG_int)
      (intervalIntegrable_Icc_sub ht.1 ht.2 le_rfl hG_int)]; abel
  let W : ℝ → (Fin 3 → ℝ) := fun t ↦ Matrix.mulVec (X t) (C_ext t)
  have hWi_eq (s : ℝ) (i : Fin 3) :
      W s i = X s i 0 * C_ext s 0 + X s i 1 * C_ext s 1 + X s i 2 * C_ext s 2 := by
    simp [W, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hW_ac : AbsolutelyContinuousOnInterval W 0 tf := by
    have hCe (j : Fin 3) := (LipschitzWith.of_dist_le_mul (f := fun v : Fin 3 → ℝ ↦ v j) (K := 1)
      fun x y ↦ by simpa [dist_eq_norm] using norm_le_pi_norm (x - y) j
      ).comp_absolutelyContinuousOnInterval hC_ac
    have hWi (i : Fin 3) := ((show (fun t ↦ W t i) = (fun t ↦ Φ (t - tf) i 0) *
      ((fun v : Fin 3 → ℝ ↦ v 0) ∘ C_ext) + (fun t ↦ Φ (t - tf) i 1) * ((fun v : Fin 3 → ℝ ↦ v 1)
      ∘ C_ext) + (fun t ↦ Φ (t - tf) i 2) * ((fun v : Fin 3 → ℝ ↦ v 2) ∘ C_ext) from funext fun t
      ↦ by simpa [Function.comp] using hWi_eq t i) ▸ (((hX_ac i 0).mul (hCe 0)).add
      ((hX_ac i 1).mul (hCe 1))).add ((hX_ac i 2).mul (hCe 2)) :
      AbsolutelyContinuousOnInterval (fun t ↦ W t i) 0 tf)
    have hc (v : Fin 3 → ℝ) :=
      (LipschitzWith.const v).lipschitzOnWith.absolutelyContinuousOnInterval (a := 0) (b := tf)
    exact (show W = fun t ↦ (W t 0) • Pi.single (0 : Fin 3) 1 + ((W t 1) • Pi.single (1 : Fin 3) 1
      + (W t 2) • Pi.single (2 : Fin 3) 1) from funext fun t ↦ funext fun i ↦ by
      fin_cases i <;> simp) ▸ ((hWi 0).smul (hc _)).add (((hWi 1).smul (hc _)).add
      ((hWi 2).smul (hc _)))
  have hW_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 tf),
      HasDerivAt W (Matrix.mulVec (A t) (W t) + F t) t := by
    filter_upwards [hX_deriv, hC_deriv, ae_restrict_mem measurableSet_Icc] with t hXt hCt ht
    refine (hasDerivAt_pi.mpr fun i ↦ (show (fun s ↦ W s i) = _ from funext fun s ↦ hWi_eq s i) ▸
      (((hXt i 0).fun_mul ((hasDerivAt_pi.mp hCt) 0)).fun_add ((hXt i 1).fun_mul
        ((hasDerivAt_pi.mp hCt) 1))).fun_add ((hXt i 2).fun_mul
        ((hasDerivAt_pi.mp hCt) 2))).congr_deriv (funext fun i ↦ ?_)
    have hinv : Matrix.mulVec (X t) (G t) = F t := by
      simp [G, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (X t) (hX_det t ht)]
    rw [← show (Matrix.mulVec (A t * X t) (C_ext t)) i + (Matrix.mulVec (X t) (G t)) i =
        (Matrix.mulVec (A t) (W t) + F t) i from by rw [hinv, Matrix.mulVec_mulVec]; rfl]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  let D : ℝ → (Fin 3 → ℝ) := fun t ↦ P t - W t
  have hD_cont : ContinuousOn D (Icc 0 tf) := uIcc_of_le htf ▸ (hP_ac.sub hW_ac).continuousOn
  have hAD_int : IntegrableOn (fun t ↦ Matrix.mulVec (A t) (D t)) (Icc 0 tf) :=
    integrableOn_mulVec_fin3 fun i j ↦
      integrableOn_mul_cont (hA_int i j) ((continuous_apply j).comp_continuousOn hD_cont)
  have hD_eq :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
      (x := D) htf hAD_int).mp ⟨hP_ac.sub hW_ac, hP_deriv.mp (hW_deriv.mono fun t hWt hPt ↦
      (hPt.sub hWt).congr_deriv (funext fun i ↦ by
        simp only [D, Matrix.mulVec_sub, Pi.sub_apply, Pi.add_apply]; ring))⟩
  let k : ℝ → ℝ := fun t ↦ ∑ i : Fin 3, ∑ j : Fin 3, |A t i j|
  have hk_int : IntegrableOn k (Icc 0 tf) := by
    simp only [k, Fin.sum_univ_three]
    exact ((((hA_int 0 0).abs.add (hA_int 0 1).abs).add (hA_int 0 2).abs).add
      (((hA_int 1 0).abs.add (hA_int 1 1).abs).add (hA_int 1 2).abs)).add
      (((hA_int 2 0).abs.add (hA_int 2 1).abs).add (hA_int 2 2).abs)
  have hk_nn (t : ℝ) : 0 ≤ k t :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right hD_cont.norm hk_int
    (Eventually.of_forall hk_nn) (C := 0) fun t ht ↦ by
      have hDtf : D tf = 0 := by
        simp only [D, W, hC_eq (right_mem_Icc.mpr htf), intervalIntegral.integral_same, sub_zero,
          show X tf = Φ 0 by simp [X], Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (Φ 0)
            (by simpa [X] using hX_det tf (right_mem_Icc.mpr htf)), Matrix.one_mulVec, sub_self]
      rw [zero_add, hD_eq t ht, hDtf, zero_sub, norm_neg]
      refine (intervalIntegral.norm_integral_le_integral_norm ht.2).trans
        (intervalIntegral.integral_mono_on ht.2 (intervalIntegrable_Icc_sub ht.1 ht.2 le_rfl
          hAD_int).norm (intervalIntegrable_Icc_sub ht.1 ht.2 le_rfl (integrableOn_mul_cont hk_int
          hD_cont.norm)) fun s _ ↦ (pi_norm_le_iff_of_nonneg (mul_nonneg (hk_nn s)
          (norm_nonneg _))).mpr fun i ↦ ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (D s) j)
              (abs_nonneg _))).trans ((Finset.sum_mul _ _ _).symm.le.trans
          (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun a : Fin 3 ↦
            ∑ j : Fin 3, |A s a j|) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ i)) (norm_nonneg _))))
  exact fun t ht ↦ by
    rw [show P t = W t from sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (by simpa using hgron t ht) (norm_nonneg _))),
      show W t = Matrix.mulVec (X t) (C_ext t) from rfl, hC_eq ht]; simp only [G, X, neg_sub]

end HamiltonianAndAdjoint

/-! ### 2. Pontryagin Maximum Principle via state-cutoff augmentation -/

section PontryaginMaximumPrinciple

private lemma gateCoord_abs_sub_le (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p)) (hI : LipschitzWith KI (responseI p))
    (hT : LipschitzWith KT (responseT p)) (obj : PainControlObjective)
    [hobj : IsAdmissiblePainObjective obj] (v₀ : EuclideanSpace ℝ (Fin 3))
    (xs : ℝ → ℝ) (hxs : IsAdmissibleControl obj xs) (k : Fin 3) (τ M c : ℝ)
    (hτ : 0 < τ) (hM : 0 ≤ M)
    (hbd : ∀ᵐ s ∂volume.restrict (Icc 0 obj.tf),
      |τ * gateField p (xs s) (controlledTrajectory p hE hI hT obj v₀ xs hxs s) k +
        (controlledTrajectory p hE hI hT obj v₀ xs hxs s k - c)| ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 obj.tf) :
    |controlledTrajectory p hE hI hT obj v₀ xs hxs t k - c| ≤ |v₀ k - c - M| + M := by
  let V := controlledTrajectory p hE hI hT obj v₀ xs hxs
  have hres := (abs_le_abs_sub_mul_exp_add_of_deriv_add_le (y := fun s ↦ V s k - c)
    (y' := fun s ↦ gateField p (xs s) (V s) k) hτ hM hobj.tf_pos.le
    (((projN k).lipschitzWith.comp_absolutelyContinuousOnInterval
      (absolutelyContinuousOnInterval_gateTrajectory p hE hI hT hobj.tf_pos.le xs hxs.1
        hxs.ae_nonneg v₀)).sub
      (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval)
    ((ae_hasDerivAt_gateTrajectory p hE hI hT hobj.tf_pos.le xs hxs.1 hxs.ae_nonneg v₀).mono
      fun s hs ↦ ((projN k).hasFDerivAt.comp_hasDerivAt s hs).sub_const c) hbd t ht).2
  have hy0 := congrArg (· k) (controlledTrajectory_zero p hE hI hT obj v₀ xs hxs)
  exact (by simpa [V, hy0] using hres : |V t k - c| ≤ |v₀ k - c - M| + M)

private lemma controlledTrajectory_uniform_box (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] {KE KI KT : ℝ≥0}
    (hE : LipschitzWith KE (responseE p)) (hI : LipschitzWith KI (responseI p))
    (hT : LipschitzWith KT (responseT p)) (obj : PainControlObjective)
    [hobj : IsAdmissiblePainObjective obj] (v₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (xs : ℝ → ℝ) (hxs : IsAdmissibleControl obj xs),
      ∀ t ∈ Icc 0 obj.tf, ∀ i : Fin 3,
        |controlledTrajectory p hE hI hT obj v₀ xs hxs t i| ≤ R - 1 := by
  obtain ⟨MSE, _, hMSE⟩ := hp.gSE_adm.exists_nonneg_bound
  obtain ⟨MT_resp, _, hMT_resp⟩ := exists_nonneg_bound_responseT p
  obtain ⟨RT, hRT_nn, hRT⟩ := controlledTrajectory_abs_T_le p hE hI hT obj v₀
  let ME : ℝ := |p.vE0| + MSE; let RE : ℝ := |v₀ 0 - ME| + ME
  let MI : ℝ := |p.vI0| + |p.gLI p.xl| + MT_resp + |p.alphaCI * p.gCI (p.psi p.xl)|
  let RI : ℝ := |v₀ 1 - MI| + MI
  refine ⟨max RE (max RI RT) + 1, by
    linarith [hRT_nn.trans ((le_max_right RI RT).trans (le_max_right RE (max RI RT)))],
    fun xs hxs t ht i ↦ ?_⟩
  let V := controlledTrajectory p hE hI hT obj v₀ xs hxs; fin_cases i
  · have hb := gateCoord_abs_sub_le p hE hI hT obj v₀ xs hxs 0 p.tauE ME 0 hp.tauE_pos
      (by positivity) (hxs.ae_nonneg.mono fun s hs ↦ by
        rw [show p.tauE * gateField p (xs s) (V s) 0 + (V s 0 - 0) = p.vE0 + p.gSE (xs s) by
          simp only [gateField_zero]; field_simp [hp.tauE_pos.ne']; ring]
        have ha := abs_add_le p.vE0 (p.gSE (xs s))
        rw [abs_of_nonneg (hp.gSE_adm.nonneg _ hs)] at ha; linarith [hMSE _ hs]) ht
    simp only [sub_zero] at hb; exact hb.trans (by linarith [le_max_left RE (max RI RT)])
  · have hb := gateCoord_abs_sub_le p hE hI hT obj v₀ xs hxs 1 p.tauI MI 0 hp.tauI_pos
      (by positivity) (Eventually.of_forall fun s ↦ by
        rw [show p.tauI * gateField p (xs s) (V s) 1 + (V s 1 - 0) = p.vI0 + p.gLI p.xl +
            responseT p (V s 2) + p.alphaCI * p.gCI (p.psi p.xl) by
          simp only [gateField_one]; field_simp [hp.tauI_pos.ne']; ring]
        have ha := abs_add_le (p.vI0 + p.gLI p.xl) (responseT p (V s 2))
        rw [abs_of_nonneg (responseT_nonneg p (V s 2))] at ha
        linarith [abs_add_le (p.vI0 + p.gLI p.xl + responseT p (V s 2))
          (p.alphaCI * p.gCI (p.psi p.xl)), abs_add_le p.vI0 (p.gLI p.xl), hMT_resp (V s 2)]) ht
    simp only [sub_zero] at hb
    exact hb.trans (by linarith [(le_max_left RI RT).trans (le_max_right RE (max RI RT))])
  · exact (hRT xs hxs t ht).trans
      (by linarith [(le_max_right RI RT).trans (le_max_right RE (max RI RT))])

private lemma exists_bumpCutoff {R : ℝ} (hR : 1 ≤ R) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ 1 χ ∧ (∀ x, |deriv χ x| ≤ 1) ∧ (∀ x, |χ x| ≤ R + 1) ∧
      (∀ x, |x| ≤ R → χ x = x) ∧ (∀ x, |x| ≤ R → deriv χ x = 1) := by
  let b : ContDiffBump (0 : ℝ) := ⟨R, R + 1, by linarith, by linarith⟩
  let χ : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, b s
  have hd (x : ℝ) : HasDerivAt χ (b x) x := intervalIntegral.integral_hasDerivAt_right
    (b.continuous.intervalIntegrable 0 x) (b.continuous.stronglyMeasurableAtFilter _ (𝓝 x))
    b.continuous.continuousAt
  have hdeq : deriv χ = b := funext fun x ↦ (hd x).deriv
  have hint_le (z : ℝ) (hz : |z| ≤ R + 1) : |χ z| ≤ R + 1 := by
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := z) (C := 1)
      (f := fun s ↦ (b s : ℝ)) fun s _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (b.nonneg' s)]; exact b.le_one
    rw [Real.norm_eq_abs, one_mul, sub_zero] at hn; exact hn.trans hz
  refine ⟨χ, contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hd x).differentiableAt, hdeq ▸ b.continuous⟩,
    fun x ↦ by rw [hdeq, abs_of_nonneg (b.nonneg' x)]; exact b.le_one, fun x ↦ ?_, fun x hx ↦ ?_,
    fun x hx ↦ hdeq ▸ b.one_of_mem_closedBall (by simpa [Metric.mem_closedBall] using hx)⟩
  · rcases le_or_gt |x| (R + 1) with hx | hx; · exact hint_le x hx
    have htail (z : ℝ) (hz : |z| = R + 1) (hd : ∀ s ∈ uIcc z x, R + 1 ≤ |s|) : |χ x| ≤ R + 1 := by
      have ht : (∫ s in z..x, b s) = 0 := (intervalIntegral.integral_congr fun s hs ↦
        b.zero_of_le_dist (by simpa [Real.dist_eq] using hd s hs)).trans
        intervalIntegral.integral_zero
      rw [show χ x = χ z by
        dsimp only [χ]; rw [← intervalIntegral.integral_add_adjacent_intervals
          (b.continuous.intervalIntegrable 0 z) (b.continuous.intervalIntegrable z x), ht]
        ring]
      exact hint_le z hz.le
    rcases le_or_gt 0 x with hx0 | hx0
    · exact htail (R + 1) (abs_of_nonneg (by linarith)) fun s hs ↦ by
        rw [uIcc_of_le (by rwa [abs_of_nonneg hx0] at hx : R + 1 < x).le] at hs
        rw [abs_of_nonneg (by linarith [hs.1])]; exact hs.1
    · exact htail (-(R + 1)) (by rw [abs_neg, abs_of_nonneg (by linarith)]) fun s hs ↦ by
        rw [uIcc_of_ge (by rw [abs_of_neg hx0] at hx; linarith : x < -(R + 1)).le] at hs
        rw [abs_of_nonpos (by linarith [hs.2])]; linarith [hs.2]
  · dsimp only [χ]; rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) fun s hs ↦
      b.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
        rcases le_total 0 x with hx0 | hx0
        · rw [uIcc_of_le hx0, abs_of_nonneg hs.1] at *; exact hs.2.trans (abs_of_nonneg hx0 ▸ hx)
        · rw [uIcc_of_ge hx0] at hs; rw [abs_of_nonpos hs.2]
          linarith [hs.1, abs_of_nonpos hx0 ▸ hx]),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]

private noncomputable def cutoffFieldBox (p : GateControlSystem) (obj : PainControlObjective)
    (w : ((ℝ × ℝ) × ℝ) × Set.Icc obj.xsMin obj.xsMax) : EuclideanSpace ℝ (Fin 4) :=
  ((-(w.1.1.1 - p.vE0) + p.gSE w.2.1) / p.tauE) • eN 0 +
    ((-(w.1.1.2 - p.vI0) + p.gLI p.xl + responseT p w.1.2 +
        p.alphaCI * p.gCI (p.psi p.xl)) / p.tauI) • eN 1 +
    ((-(w.1.2 - p.vT0) + p.gST w.2.1 + p.gLT p.xl + responseE p w.1.1.1 -
        responseI p w.1.1.2) / p.tauT) • eN 2 +
    ((1 / 2 : ℝ) * w.1.2 ^ 2 - obj.Q * p.gST w.2.1) • eN 3

private noncomputable def cutoffGateField (p : GateControlSystem) (obj : PainControlObjective)
    (χ : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 4) × Set.Icc obj.xsMin obj.xsMax) :
    EuclideanSpace ℝ (Fin 4) := cutoffFieldBox p obj (((χ (q.1 0), χ (q.1 1)), χ (q.1 2)), q.2)

private noncomputable def cutoffJacobianBox (p : GateControlSystem)
    (w : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  -(w.2.1.1 / p.tauE) • (projN 0).smulRight (eN 0) -
    (w.2.1.2 / p.tauI) • (projN 1).smulRight (eN 1) +
    (deriv (responseT p) w.1.2 * w.2.2 / p.tauI) • (projN 2).smulRight (eN 1) +
    (deriv (responseE p) w.1.1.1 * w.2.1.1 / p.tauT) • (projN 0).smulRight (eN 2) -
    (deriv (responseI p) w.1.1.2 * w.2.1.2 / p.tauT) • (projN 1).smulRight (eN 2) -
    (w.2.2 / p.tauT) • (projN 2).smulRight (eN 2) + (w.1.2 * w.2.2) • (projN 2).smulRight (eN 3)

private noncomputable def cutoffGateJacobian (p : GateControlSystem) (χ : ℝ → ℝ)
    (Y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  cutoffJacobianBox p (((χ (Y 0), χ (Y 1)), χ (Y 2)),
    ((deriv χ (Y 0), deriv χ (Y 1)), deriv χ (Y 2)))

private lemma cutoffGateJacobian_adjoint_apply (p : GateControlSystem) (χ : ℝ → ℝ)
    (Y w : EuclideanSpace ℝ (Fin 4)) : (cutoffGateJacobian p χ Y).adjoint w = WithLp.toLp 2
      ![ -(deriv χ (Y 0) / p.tauE) * w 0 +
            (deriv (responseE p) (χ (Y 0)) * deriv χ (Y 0) / p.tauT) * w 2,
         -(deriv χ (Y 1) / p.tauI) * w 1 -
            (deriv (responseI p) (χ (Y 1)) * deriv χ (Y 1) / p.tauT) * w 2,
         (deriv (responseT p) (χ (Y 2)) * deriv χ (Y 2) / p.tauI) * w 1 -
            (deriv χ (Y 2) / p.tauT) * w 2 + (χ (Y 2) * deriv χ (Y 2)) * w 3, 0 ] := by
  simp only [cutoffGateJacobian, cutoffJacobianBox, map_add, map_sub, map_smul, add_apply,
    sub_apply, smul_apply, adjoint_smulRight_eN]; ext i; fin_cases i <;> simp [eN]

private lemma hasFDerivAt_cutoffGateField (p : GateControlSystem) (obj : PainControlObjective)
    (hE_cd : ContDiff ℝ 1 (responseE p)) (hI_cd : ContDiff ℝ 1 (responseI p))
    (hT_cd : ContDiff ℝ 1 (responseT p)) {χ : ℝ → ℝ} (hχ_cd : ContDiff ℝ 1 χ)
    (Y : EuclideanSpace ℝ (Fin 4)) (u : Set.Icc obj.xsMin obj.xsMax) :
    HasFDerivAt (fun Z ↦ cutoffGateField p obj χ (Z, u)) (cutoffGateJacobian p χ Y) Y := by
  have hc (i : Fin 4) := ((hχ_cd.differentiable one_ne_zero (Y i)).hasDerivAt).comp_hasFDerivAt Y
    (projN i).hasFDerivAt
  have hcomp (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (i : Fin 4) :=
    ((hg.differentiable one_ne_zero (χ (Y i))).hasDerivAt).comp_hasFDerivAt Y (hc i)
  have hd0 := (((hc 0).sub_const p.vE0).neg.add_const (p.gSE u.1)).mul_const p.tauE⁻¹
  have hd1 := (((((hc 1).sub_const p.vI0).neg.add_const (p.gLI p.xl)).add
    (hcomp _ hT_cd 2)).add_const (p.alphaCI * p.gCI (p.psi p.xl))).mul_const p.tauI⁻¹
  have hd2 := ((((((hc 2).sub_const p.vT0).neg.add_const (p.gST u.1)).add_const
    (p.gLT p.xl)).add (hcomp _ hE_cd 0)).sub (hcomp _ hI_cd 1)).mul_const p.tauT⁻¹
  have hd3 := (((hasDerivAt_pow 2 (χ (Y 2))).comp_hasFDerivAt Y (hc 2)).const_mul
    (1 / 2 : ℝ)).sub_const (obj.Q * p.gST u.1)
  refine ((((hd0.smul_const (eN 0)).add (hd1.smul_const (eN 1))).add
    (hd2.smul_const (eN 2))).add (hd3.smul_const (eN 3))).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  ext i; fin_cases i <;>
    simp [cutoffGateJacobian, cutoffJacobianBox, eN, projN, div_eq_mul_inv] <;> ring

private lemma isRegularControlField_cutoffGateField (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] (obj : PainControlObjective)
    [hobj : IsAdmissiblePainObjective obj] (hE_cd : ContDiff ℝ 1 (responseE p))
    (hI_cd : ContDiff ℝ 1 (responseI p)) (hT_cd : ContDiff ℝ 1 (responseT p))
    {R : ℝ} {χ : ℝ → ℝ} (hχ_cd : ContDiff ℝ 1 χ)
    (hχ_dle : ∀ x, |deriv χ x| ≤ 1) (hχ_bd : ∀ x, |χ x| ≤ R + 1) :
    ∃ M L : ℝ, Dynamics.IsRegularControlField (cutoffGateField p obj χ) M L := by
  let U := Set.Icc obj.xsMin obj.xsMax
  let _ : CompactSpace U := isCompact_iff_compactSpace.mp isCompact_Icc
  have hg_c {g : ℝ → ℝ} (hg : IsAdmissibleSynapticGain g) : Continuous (fun u : U ↦ g u.1) :=
    hg.contDiffOn.continuousOn.comp_continuous continuous_subtype_val
      fun u ↦ hobj.xsMin_nonneg.trans u.2.1
  let FBox := ((ℝ × ℝ) × ℝ) × U; have hF₀_c : Continuous (cutoffFieldBox p obj) := by
    have hE : Continuous fun w : FBox ↦ p.gSE w.2.1 := (hg_c hp.gSE_adm).comp continuous_snd
    have hT : Continuous fun w : FBox ↦ p.gST w.2.1 := (hg_c hp.gST_adm).comp continuous_snd
    have hw : Continuous fun w : FBox ↦ w.1 := continuous_fst
    exact ((((((hw.fst.fst.sub continuous_const).neg.add hE).div_const p.tauE).smul
      continuous_const).add (((((hw.fst.snd.sub continuous_const).neg.add continuous_const).add
      (hT_cd.continuous.comp hw.snd)).add continuous_const).div_const p.tauI |>.smul
      continuous_const)).add ((((((hw.snd.sub continuous_const).neg.add hT).add
      continuous_const).add (hE_cd.continuous.comp hw.fst.fst)).sub (hI_cd.continuous.comp
      hw.fst.snd)).div_const p.tauT |>.smul continuous_const)).add (((continuous_const.mul
      (hw.snd.pow 2)).sub (continuous_const.mul hT)).smul continuous_const)
  let JBox := ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ); have hJ₀_c : Continuous (cutoffJacobianBox p) := by
    have ha : Continuous fun w : JBox ↦ w.1 := continuous_fst
    have hb : Continuous fun w : JBox ↦ w.2 := continuous_snd
    exact (((((((hb.fst.fst.div_const p.tauE).neg.smul continuous_const).sub
      ((hb.fst.snd.div_const p.tauI).smul continuous_const)).add
      ((((hT_cd.continuous_deriv_one.comp ha.snd).mul hb.snd).div_const p.tauI).smul
      continuous_const)).add ((((hE_cd.continuous_deriv_one.comp ha.fst.fst).mul
      hb.fst.fst).div_const p.tauT).smul continuous_const)).sub
      ((((hI_cd.continuous_deriv_one.comp ha.fst.snd).mul hb.fst.snd).div_const p.tauT).smul
      continuous_const)).sub ((hb.snd.div_const p.tauT).smul continuous_const)).add
      ((ha.snd.mul hb.snd).smul continuous_const)
  have hχc (i : Fin 4) := hχ_cd.continuous.comp (projN i).continuous
  have hdχ (i : Fin 4) := hχ_cd.continuous_deriv_one.comp (projN i).continuous
  have hF_cont := hF₀_c.comp (((((hχc 0).comp continuous_fst).prodMk
    ((hχc 1).comp continuous_fst)).prodMk ((hχc 2).comp continuous_fst)).prodMk continuous_snd)
  have hJ_cont := hJ₀_c.comp (((((hχc 0).prodMk (hχc 1)).prodMk (hχc 2))).prodMk
    (((hdχ 0).prodMk (hdχ 1)).prodMk (hdχ 2)))
  have hfd (u : U) (Y) : fderiv ℝ (fun Z ↦ cutoffGateField p obj χ (Z, u)) Y =
      cutoffGateJacobian p χ Y :=
    (hasFDerivAt_cutoffGateField p obj hE_cd hI_cd hT_cd hχ_cd Y u).fderiv
  let B := Icc (-(R + 1)) (R + 1)
  have hB3 : IsCompact ((B ×ˢ B) ×ˢ B) := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  obtain ⟨M, hM⟩ := (hB3.prod isCompact_univ).exists_bound_of_continuousOn hF₀_c.continuousOn
  obtain ⟨L, hL⟩ := (hB3.prod ((isCompact_Icc.prod isCompact_Icc).prod
    isCompact_Icc)).exists_bound_of_continuousOn hJ₀_c.continuousOn
  refine ⟨max M 0, max L 0, le_max_right _ _, le_max_right _ _, hF_cont, fun u ↦
    contDiff_one_iff_fderiv.mpr ⟨fun Y ↦ (hasFDerivAt_cutoffGateField p obj hE_cd hI_cd hT_cd
      hχ_cd Y u).differentiableAt, funext (hfd u) ▸ hJ_cont⟩,
    (by simp_rw [hfd]; exact hJ_cont.comp continuous_fst : Continuous fun q :
      EuclideanSpace ℝ (Fin 4) × U ↦ fderiv ℝ (fun Z ↦ cutoffGateField p obj χ (Z, q.2)) q.1),
    fun Y u ↦ (hM (((χ (Y 0), χ (Y 1)), χ (Y 2)), u) ⟨⟨⟨abs_le.mp (hχ_bd _),
      abs_le.mp (hχ_bd _)⟩, abs_le.mp (hχ_bd _)⟩, mem_univ u⟩).trans (le_max_left M 0),
    fun Y u ↦ hfd u Y ▸ (hL (((χ (Y 0), χ (Y 1)), χ (Y 2)),
      ((deriv χ (Y 0), deriv χ (Y 1)), deriv χ (Y 2))) ⟨⟨⟨abs_le.mp (hχ_bd _),
      abs_le.mp (hχ_bd _)⟩, abs_le.mp (hχ_bd _)⟩, ⟨⟨abs_le.mp (hχ_dle _),
      abs_le.mp (hχ_dle _)⟩, abs_le.mp (hχ_dle _)⟩⟩).trans (le_max_left L 0)⟩

/-- **Pontryagin Maximum Principle for Gate Control of Pain**: every optimal control `x_s^*`
admits an AC backward adjoint `P` equal to `painAdjoint`, satisfying transversality, the backward
transpose adjoint ODE, and a.e. Hamiltonian maximization over
`[\underline{x_s}, \overline{x_s}]`. -/
theorem pontryagin_adjoint_and_maximization (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] {KE KI KT : ℝ≥0}
    (hE : LipschitzWith KE (responseE p)) (hI : LipschitzWith KI (responseI p))
    (hT : LipschitzWith KT (responseT p)) (hE_cd : ContDiff ℝ 1 (responseE p))
    (hI_cd : ContDiff ℝ 1 (responseI p)) (hT_cd : ContDiff ℝ 1 (responseT p))
    (obj : PainControlObjective) [hobj : IsAdmissiblePainObjective obj]
    (v₀ : EuclideanSpace ℝ (Fin 3)) (xs_star : ℝ → ℝ) (hxs_star : IsAdmissibleControl obj xs_star)
    (hopt : ∀ (xs : ℝ → ℝ) (hxs : IsAdmissibleControl obj xs),
      painCost p hE hI hT obj v₀ xs_star hxs_star ≤ painCost p hE hI hT obj v₀ xs hxs) :
    let V_star := controlledTrajectory p hE hI hT obj v₀ xs_star hxs_star
    let P := painAdjoint p hE_cd hI_cd hT_cd obj V_star
      (continuousOn_gateTrajectory p hE hI hT hobj.tf_pos.le xs_star hxs_star.1
        hxs_star.ae_nonneg v₀)
    AbsolutelyContinuousOnInterval P 0 obj.tf ∧
    P obj.tf = WithLp.toLp 2 ![0, 0, -deriv obj.S (V_star obj.tf 2)] ∧
    IsPainAdjointIntegral p obj V_star P ∧ IsPainAdjointODE p obj V_star P ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 obj.tf), ∀ a ∈ Set.Icc obj.xsMin obj.xsMax,
      (P t 0 / p.tauE) * p.gSE a + (P t 2 / p.tauT + obj.Q) * p.gST a ≤
        (P t 0 / p.tauE) * p.gSE (xs_star t) +
          (P t 2 / p.tauT + obj.Q) * p.gST (xs_star t)) := by
  intro V_star P
  obtain ⟨hP_ac, hP_pb, hP_int, hP_deriv, hP_uniq⟩ := painAdjoint_spec p hE_cd hI_cd hT_cd obj
    V_star (continuousOn_gateTrajectory p hE hI hT hobj.tf_pos.le xs_star hxs_star.1
      hxs_star.ae_nonneg v₀)
  refine ⟨hP_ac, hP_pb, hP_int, hP_deriv, ?_⟩
  obtain ⟨R, hR1, hbox⟩ := controlledTrajectory_uniform_box p hE hI hT obj v₀
  obtain ⟨χ, hχ_cd, hχ_dle, hχ_bd, hχ_id, hχ_d1⟩ := exists_bumpCutoff hR1
  let U := Set.Icc obj.xsMin obj.xsMax; obtain ⟨M, L, hf_reg⟩ :=
    isRegularControlField_cutoffGateField p obj hE_cd hI_cd hT_cd hχ_cd hχ_dle hχ_bd
  obtain ⟨MST, _, hMST⟩ := hp.gST_adm.exists_nonneg_bound
  let clamp : ℝ → U := fun x ↦ ⟨max obj.xsMin (min x obj.xsMax),
    ⟨le_max_left _ _, max_le hobj.xs_le (min_le_right _ _)⟩⟩
  let u_bar : Dynamics.EkelandControl 0 obj.tf U := Dynamics.EkelandControl.mk (clamp ∘ xs_star)
    ((Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _
      : Continuous clamp).comp_aestronglyMeasurable hxs_star.1)
  have hu_bar_ae : ∀ᵐ t ∂volume.restrict (Icc 0 obj.tf), (u_bar.rep t).1 = xs_star t := by
    filter_upwards [Dynamics.EkelandControl.rep_mk_ae (a := 0) (b := obj.tf) (clamp ∘ xs_star) _,
      hxs_star.2] with t hrep hm
    rw [hrep]; change max obj.xsMin (min (xs_star t) obj.xsMax) = xs_star t
    rw [min_eq_left hm.2, max_eq_right hm.1]
  let Y₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![v₀ 0, v₀ 1, v₀ 2, 0]
  have haug_match (xs : ℝ → ℝ) (hxs : IsAdmissibleControl obj xs)
      (u : Dynamics.EkelandControl 0 obj.tf U)
      (hu_ae : ∀ᵐ t ∂volume.restrict (Icc 0 obj.tf), (u.rep t).1 = xs t) :
      let V := controlledTrajectory p hE hI hT obj v₀ xs hxs
      EqOn (fun t ↦ WithLp.toLp 2 ![V t 0, V t 1, V t 2,
          ∫ σ in (0 : ℝ)..t, ((1 / 2 : ℝ) * (V σ 2) ^ 2 - obj.Q * p.gST (xs σ))])
        (Dynamics.controlTraj hf_reg hobj.tf_pos.le Y₀ u) (Icc 0 obj.tf) := by
    intro V
    let Z : ℝ → ℝ := fun t ↦ ∫ σ in (0 : ℝ)..t, (1 / 2 : ℝ) * (V σ 2) ^ 2 - obj.Q * p.gST (xs σ)
    let Y : ℝ → EuclideanSpace ℝ (Fin 4) := fun t ↦ WithLp.toLp 2 ![V t 0, V t 1, V t 2, Z t]
    have hV_cont :=
      continuousOn_gateTrajectory p hE hI hT hobj.tf_pos.le xs hxs.1 hxs.ae_nonneg v₀
    have hcost_int : IntegrableOn
        (fun σ ↦ (1 / 2 : ℝ) * (V σ 2) ^ 2 - obj.Q * p.gST (xs σ)) (Icc 0 obj.tf) :=
      (continuousOn_const.mul (((projN 2).continuous.comp_continuousOn hV_cont).pow
        2)).integrableOn_Icc.sub ((integrableOn_const (C := obj.Q * MST)
        (hs := measure_Icc_lt_top.ne)).mono' (((continuous_const.mul
          (hp.gST_adm.contDiffOn.continuousOn.comp_continuous (by fun_prop)
            fun x ↦ le_max_right x 0)).comp_aestronglyMeasurable hxs.1).congr
          (hxs.ae_nonneg.mono fun σ hσ ↦ by
            change obj.Q * p.gST (max (xs σ) 0) = obj.Q * p.gST (xs σ); rw [max_eq_left hσ]))
        (hxs.ae_nonneg.mono fun σ hσ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hobj.Q_pos,
            abs_of_nonneg (hp.gST_adm.nonneg _ hσ)]
          exact mul_le_mul_of_nonneg_left (hMST _ hσ) hobj.Q_pos.le))
    obtain ⟨hZ_ac, _⟩ :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        (x := Z) hobj.tf_pos.le hcost_int).mpr fun t _ ↦ by simp [Z]
    have hY_cont : ContinuousOn Y (Icc 0 obj.tf) :=
      (PiLp.continuous_toLp 2 _).comp_continuousOn <| continuousOn_pi.mpr fun i ↦ by
        fin_cases i <;> [exact (projN 0).continuous.comp_continuousOn hV_cont;
          exact (projN 1).continuous.comp_continuousOn hV_cont;
          exact (projN 2).continuous.comp_continuousOn hV_cont;
          exact uIcc_of_le hobj.tf_pos.le ▸ hZ_ac.continuousOn]
    refine Dynamics.eqOn_controlTraj_of_eq_add_intervalIntegral hf_reg hobj.tf_pos.le hY_cont
      fun t ht ↦ ?_
    let F_rhs : ℝ → EuclideanSpace ℝ (Fin 4) := fun s ↦ gateField p (xs s) (V s) 0 • eN 0 +
      gateField p (xs s) (V s) 1 • eN 1 + gateField p (xs s) (V s) 2 • eN 2 +
      ((1 / 2 : ℝ) * (V s 2) ^ 2 - obj.Q * p.gST (xs s)) • eN 3
    have hF_ae : ∀ᵐ s ∂volume.restrict (Icc 0 obj.tf),
        cutoffGateField p obj χ (Y s, u.rep s) = F_rhs s := by
      filter_upwards [hu_ae, ae_restrict_mem measurableSet_Icc] with s hus hs
      dsimp only [cutoffGateField, cutoffFieldBox, F_rhs]
      rw [show Y s 0 = V s 0 from rfl, show Y s 1 = V s 1 from rfl, show Y s 2 = V s 2 from rfl,
        hχ_id (V s 0) ((hbox xs hxs s hs 0).trans (by linarith)),
        hχ_id (V s 1) ((hbox xs hxs s hs 1).trans (by linarith)),
        hχ_id (V s 2) ((hbox xs hxs s hs 2).trans (by linarith)), hus]
      simp only [gateField_zero, gateField_one, gateField_two]
    have hsub_ae : ∀ᵐ s ∂volume,
        s ∈ uIoc 0 t → cutoffGateField p obj χ (Y s, u.rep s) = F_rhs s :=
      (ae_restrict_iff' measurableSet_Icc).mp hF_ae |>.mono fun s hs hst ↦ by
        rw [uIoc_of_le ht.1] at hst; exact hs ⟨hst.1.le, hst.2.trans ht.2⟩
    refine PiLp.ext fun i ↦ ?_
    change _ = Y₀ i + projN i (∫ s in (0 : ℝ)..t, cutoffGateField p obj χ (Y s, u.rep s))
    rw [intervalIntegral.integral_congr_ae hsub_ae, ((projN i).intervalIntegral_comp_comm
      ((intervalIntegrable_Icc_sub le_rfl ht.1 ht.2 ((hf_reg.isCaratheodoryLipschitzOn_control
        hobj.tf_pos.le u.aestronglyMeasurable_rep).integrableOn_comp hY_cont)).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr hsub_ae))).symm]
    have hgate (j : Fin 3) : V t j = v₀ j + ∫ s in (0 : ℝ)..t, gateField p (xs s) (V s) j := by
      have h1 := congrArg (· j) (gateTrajectory_eq_add_intervalIntegral p hE hI hT
        hobj.tf_pos.le xs hxs.1 hxs.ae_nonneg v₀ ht)
      rw [PiLp.add_apply, piLp_integral_apply (intervalIntegrable_Icc_sub le_rfl ht.1 ht.2
        ((isCaratheodoryLipschitzOn_gateField p hE hI hT hobj.tf_pos.le xs hxs.1
          hxs.ae_nonneg).integrableOn_comp hV_cont)) j] at h1
      dsimp only [V]; rw [controlledTrajectory_def]; exact h1
    fin_cases i <;> [simpa [F_rhs, Y₀, projN, eN] using hgate 0;
      simpa [F_rhs, Y₀, projN, eN] using hgate 1; simpa [F_rhs, Y₀, projN, eN] using hgate 2;
      (change Z t = 0 + _; simp [F_rhs, Z, projN, eN])]
  let φ : EuclideanSpace ℝ (Fin 4) → ℝ := fun Y ↦ Y 3 + obj.S (Y 2)
  have hφ_grad (Y) : gradient φ Y = deriv obj.S (Y 2) • eN 2 + eN 3 :=
    HasGradientAt.gradient <| hasGradientAt_iff_hasFDerivAt.mpr <| ((projN 3).hasFDerivAt.add
      (((hobj.S_contDiff.differentiable one_ne_zero (Y 2)).hasDerivAt).comp_hasFDerivAt
        Y (projN 2).hasFDerivAt)).congr_fderiv <| ContinuousLinearMap.ext fun v ↦ by
      rw [InnerProductSpace.toDual_apply_apply, inner_add_left, inner_smul_left,
        RCLike.conj_to_real, inner_eN_right, inner_eN_right]; simp [projN, add_comm]
  let C : Set (WithLp 2 (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))) :=
    WithLp.ofLp ⁻¹' ({Y₀} ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 4))))
  have hY_bar_eq := haug_match xs_star hxs_star u_bar hu_bar_ae
  obtain ⟨lam, q, hlam_nn, hnontriv, hq_ac, hq_sol, htrans, hmax⟩ :=
    Dynamics.pontryagin_maximum_principle_fixedHorizon hobj.tf_pos hf_reg
      ((projN 3).contDiff.add (hobj.S_contDiff.comp (projN 2).contDiff))
      ((isClosed_singleton.prod isClosed_univ).preimage
        (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 4))
          (EuclideanSpace ℝ (Fin 4))).continuous) Y₀ u_bar
      (show WithLp.toLp 2 (Dynamics.controlTraj hf_reg hobj.tf_pos.le Y₀ u_bar 0,
          Dynamics.controlTraj hf_reg hobj.tf_pos.le Y₀ u_bar obj.tf) ∈ C from
        ⟨Dynamics.controlTraj_initial hf_reg hobj.tf_pos.le Y₀ u_bar, mem_univ _⟩)
      fun y₀ u hmem ↦ by
        rcases (show y₀ = Y₀ by simpa [C] using hmem) with rfl
        have hxs : IsAdmissibleControl obj (fun t ↦ (u.rep t).1) :=
          ⟨continuous_subtype_val.comp_aestronglyMeasurable u.aestronglyMeasurable_rep,
            Eventually.of_forall fun t ↦ (u.rep t).2⟩
        have hm : obj.tf ∈ Icc 0 obj.tf := right_mem_Icc.mpr hobj.tf_pos.le
        have hu_eq := haug_match _ hxs u (Eventually.of_forall fun _ ↦ rfl) hm
        have hcost := hopt _ hxs; simp only [painCost_apply, painCostFromTraj_def] at hcost
        change Dynamics.controlTraj hf_reg hobj.tf_pos.le Y₀ u_bar obj.tf 3 +
          obj.S (Dynamics.controlTraj hf_reg hobj.tf_pos.le Y₀ u_bar obj.tf 2) ≤
          Dynamics.controlTraj hf_reg hobj.tf_pos.le Y₀ u obj.tf 3 +
          obj.S (Dynamics.controlTraj hf_reg hobj.tf_pos.le Y₀ u obj.tf 2)
        rwa [← congrArg (· (3 : Fin 4)) (hY_bar_eq hm), ← congrArg (· (2 : Fin 4)) (hY_bar_eq hm),
          ← congrArg (· (3 : Fin 4)) hu_eq, ← congrArg (· (2 : Fin 4)) hu_eq]
  have hq_tf : q obj.tf = -(lam • (deriv obj.S (V_star obj.tf 2) • eN 2 + eN 3)) := by
    have h2 := (VariationalAnalysis.mem_innerLimitingNormalCone_prodLp_iff.mp htrans).2
    rw [VariationalAnalysis.innerLimitingNormalCone_univ, mem_singleton_iff] at h2
    change -(q obj.tf) - lam • gradient φ
      (Dynamics.controlTraj hf_reg hobj.tf_pos.le Y₀ u_bar obj.tf) = 0 at h2
    have hVtf2 : Dynamics.controlTraj hf_reg hobj.tf_pos.le Y₀ u_bar obj.tf 2 = V_star obj.tf 2 :=
      (congrArg (· (2 : Fin 4)) (hY_bar_eq (right_mem_Icc.mpr hobj.tf_pos.le))).symm
    rw [hφ_grad, hVtf2, sub_eq_zero] at h2; rw [← h2]; abel
  have hq_cont : ContinuousOn q (Icc 0 obj.tf) := uIcc_of_le hobj.tf_pos.le ▸ hq_ac.continuousOn
  have hproj_q {t : ℝ} (ht : t ∈ Icc 0 obj.tf) (i : Fin 4) :
      q t i = q obj.tf i + ∫ s in t..obj.tf,
        (Dynamics.controlJacobian hf_reg hobj.tf_pos.le Y₀ u_bar s).adjoint (q s) i := by
    have hii_on : IntegrableOn (fun s ↦
        (Dynamics.controlJacobian hf_reg hobj.tf_pos.le Y₀ u_bar s).adjoint (q s))
        (Icc 0 obj.tf) := (((ODE.isCaratheodoryLipschitzOn_neg_adjoint hobj.tf_pos.le
      (Dynamics.aestronglyMeasurable_controlJacobian hf_reg hobj.tf_pos.le Y₀ u_bar)
      (Dynamics.integrableOn_norm_controlJacobian hf_reg hobj.tf_pos.le Y₀ u_bar)
      (integrableOn_zero (μ := volume))).integrableOn_comp hq_cont).neg).congr_fun (fun s _ ↦ by
        change -(-(Dynamics.controlJacobian hf_reg hobj.tf_pos.le Y₀ u_bar s).adjoint
          (q s) - 0) = _; abel) measurableSet_Icc
    have h1 := congrArg (· i) (hq_sol t ht); rwa [PiLp.add_apply,
      piLp_integral_apply (intervalIntegrable_Icc_sub ht.1 ht.2 le_rfl hii_on)] at h1
  have hq_3 {t : ℝ} (ht : t ∈ Icc 0 obj.tf) : q t 3 = -lam := by
    have h0 := hproj_q ht 3; have hz (s : ℝ) :
        (Dynamics.controlJacobian hf_reg hobj.tf_pos.le Y₀ u_bar s).adjoint (q s) 3 = 0 := by
      rw [Dynamics.controlJacobian_def,
        (hasFDerivAt_cutoffGateField p obj hE_cd hI_cd hT_cd hχ_cd _ (u_bar.rep s)).fderiv,
        cutoffGateJacobian_adjoint_apply]; rfl
    simp_rw [hz, intervalIntegral.integral_zero, add_zero] at h0; rw [h0, hq_tf]; simp [eN]
  have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_nn fun h0 ↦ hnontriv <| by
    rw [← h0, show q obj.tf = 0 by rw [hq_tf, ← h0, zero_smul, neg_zero], norm_zero, add_zero]
  have hχ_bar {s : ℝ} (hs : s ∈ Icc 0 obj.tf) :
      χ (Dynamics.controlTraj hf_reg hobj.tf_pos.le Y₀ u_bar s 0) = V_star s 0 ∧
      χ (Dynamics.controlTraj hf_reg hobj.tf_pos.le Y₀ u_bar s 1) = V_star s 1 ∧
      χ (Dynamics.controlTraj hf_reg hobj.tf_pos.le Y₀ u_bar s 2) = V_star s 2 := by
    rw [← hY_bar_eq hs]; exact ⟨hχ_id _ ((hbox xs_star hxs_star s hs 0).trans (by linarith)),
      hχ_id _ ((hbox xs_star hxs_star s hs 1).trans (by linarith)),
      hχ_id _ ((hbox xs_star hxs_star s hs 2).trans (by linarith))⟩
  let Q : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ (1 / lam) • WithLp.toLp 2 ![q t 0, q t 1, q t 2]
  have hQ_cont : ContinuousOn Q (Icc 0 obj.tf) :=
    ((PiLp.continuous_toLp 2 _).comp_continuousOn <| continuousOn_pi.mpr fun i ↦ by
      fin_cases i <;> exact (projN _).continuous.comp_continuousOn hq_cont).const_smul (1 / lam)
  have hQ_pb : Q obj.tf = WithLp.toLp 2 ![0, 0, -deriv obj.S (V_star obj.tf 2)] := by
    ext i; rw [show Q obj.tf i = (1 / lam) * ![q obj.tf 0, q obj.tf 1, q obj.tf 2] i from rfl,
      hq_tf]; fin_cases i <;> simp [eN, hlam_pos.ne']
  have hqQ (s : ℝ) : q s 0 = lam * Q s 0 ∧ q s 1 = lam * Q s 1 ∧ q s 2 = lam * Q s 2 := by
    have h (k : Fin 3) : q s k.castSucc = lam * ((1 / lam) * q s k.castSucc) := by
      field_simp [hlam_pos.ne']
    exact ⟨h 0, h 1, h 2⟩
  have hQ_int : IsPainAdjointIntegral p obj V_star Q := fun t ht ↦ by
    have hadj_on {s : ℝ} (hs : s ∈ Icc 0 obj.tf) :
        let A := (Dynamics.controlJacobian hf_reg hobj.tf_pos.le Y₀ u_bar s).adjoint (q s)
        A 0 = -lam * (Q s 0 / p.tauE - deriv (responseE p) (V_star s 0) * Q s 2 / p.tauT) ∧
        A 1 = -lam * (Q s 1 / p.tauI + deriv (responseI p) (V_star s 1) * Q s 2 / p.tauT) ∧
        A 2 = -lam * (Q s 2 / p.tauT - deriv (responseT p) (V_star s 2) * Q s 1 / p.tauI +
          V_star s 2) := by
      have hd : deriv χ (Dynamics.controlTraj hf_reg hobj.tf_pos.le Y₀ u_bar s 0) = 1 ∧
          deriv χ (Dynamics.controlTraj hf_reg hobj.tf_pos.le Y₀ u_bar s 1) = 1 ∧
          deriv χ (Dynamics.controlTraj hf_reg hobj.tf_pos.le Y₀ u_bar s 2) = 1 := by
        rw [← hY_bar_eq hs]; exact ⟨hχ_d1 _ ((hbox xs_star hxs_star s hs 0).trans (by linarith)),
          hχ_d1 _ ((hbox xs_star hxs_star s hs 1).trans (by linarith)),
          hχ_d1 _ ((hbox xs_star hxs_star s hs 2).trans (by linarith))⟩
      rw [Dynamics.controlJacobian_def,
        (hasFDerivAt_cutoffGateField p obj hE_cd hI_cd hT_cd hχ_cd _ (u_bar.rep s)).fderiv,
        cutoffGateJacobian_adjoint_apply]; refine ⟨?_, ?_, ?_⟩
      · change -(deriv χ _ / p.tauE) * q s 0 +
          (deriv (responseE p) (χ _) * deriv χ _ / p.tauT) * q s 2 = _
        rw [hd.1, (hχ_bar hs).1, (hqQ s).1, (hqQ s).2.2]; ring
      · change -(deriv χ _ / p.tauI) * q s 1 -
          (deriv (responseI p) (χ _) * deriv χ _ / p.tauT) * q s 2 = _
        rw [hd.2.1, (hχ_bar hs).2.1, (hqQ s).2.1, (hqQ s).2.2]; ring
      · change (deriv (responseT p) (χ _) * deriv χ _ / p.tauI) * q s 1 -
          (deriv χ _ / p.tauT) * q s 2 + (χ _ * deriv χ _) * q s 3 = _
        rw [hd.2.2, (hχ_bar hs).2.2, (hqQ s).2.1, (hqQ s).2.2, hq_3 hs]; ring
    have hcongr_k (k : Fin 4) (g : ℝ → ℝ) (hg : ∀ s ∈ Icc 0 obj.tf,
        (Dynamics.controlJacobian hf_reg hobj.tf_pos.le Y₀ u_bar s).adjoint (q s) k =
          -lam * g s) :
        (∫ s in t..obj.tf, (Dynamics.controlJacobian hf_reg
          hobj.tf_pos.le Y₀ u_bar s).adjoint (q s) k) = -lam * ∫ s in t..obj.tf, g s :=
      (intervalIntegral.integral_const_mul (-lam) g).symm ▸ intervalIntegral.integral_congr
        fun s hs ↦ by rw [uIcc_of_le ht.2] at hs; exact hg s ⟨ht.1.trans hs.1, hs.2⟩
    refine ⟨?_, ?_, ?_⟩
    · have h0 := hproj_q ht 0; rw [show q obj.tf 0 = 0 by rw [hq_tf]; simp [eN], zero_add,
        hcongr_k 0 _ fun s hs ↦ (hadj_on hs).1] at h0
      change (1 / lam) * q t 0 = _; rw [h0]; field_simp [hlam_pos.ne']
    · have h1 := hproj_q ht 1; rw [show q obj.tf 1 = 0 by rw [hq_tf]; simp [eN], zero_add,
        hcongr_k 1 _ fun s hs ↦ (hadj_on hs).2.1] at h1
      change (1 / lam) * q t 1 = _; rw [h1]; field_simp [hlam_pos.ne']
    · have h2 := hproj_q ht 2; rw [show q obj.tf 2 = -lam * deriv obj.S (V_star obj.tf 2) by
        rw [hq_tf]; simp [eN], hcongr_k 2 _ fun s hs ↦ (hadj_on hs).2.2] at h2
      change (1 / lam) * q t 2 = _; rw [h2]; field_simp [hlam_pos.ne']; ring
  have hQP : EqOn Q P (Icc 0 obj.tf) := hP_uniq Q hQ_cont hQ_pb hQ_int
  filter_upwards [hmax, hu_bar_ae, ae_restrict_mem measurableSet_Icc] with t hmax_t hu_t ht a ha
  have hinner (u : U) : inner ℝ (q t) (cutoffGateField p obj χ
        (Dynamics.controlTraj hf_reg hobj.tf_pos.le Y₀ u_bar t, u)) =
      lam * painHamiltonian p obj (V_star t) (P t) u.1 := by
    dsimp only [cutoffGateField, cutoffFieldBox]
    have hie (k : Fin 4) := (real_inner_comm (eN k) (q t)).trans (inner_eN_right k (q t))
    have hqP := hQP ht ▸ hqQ t
    rw [painHamiltonian_def, (hχ_bar ht).1, (hχ_bar ht).2.1, (hχ_bar ht).2.2,
      inner_add_right, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_smul_right, hie 0, hie 1, hie 2, hie 3,
      PiLp.inner_apply (x := gateField p u.1 (V_star t)), Fin.sum_univ_three]
    simp only [gateField_zero, gateField_one, gateField_two, RCLike.inner_apply, conj_trivial,
      hqP.1, hqP.2.1, hqP.2.2, hq_3 ht]; ring
  have hineq := div_le_div_of_nonneg_right
    (by simpa only [hinner ⟨a, ha⟩, hinner (u_bar.rep t), hu_t] using hmax_t ⟨a, ha⟩) hlam_pos.le
  rw [mul_div_cancel_left₀ _ hlam_pos.ne', mul_div_cancel_left₀ _ hlam_pos.ne'] at hineq
  linarith [painHamiltonian_sub_eq p obj (V_star t) (P t) a (xs_star t)]

end PontryaginMaximumPrinciple

/-! ### 3. Vanishing of `P_E*`, bang-bang law, and terminal regime -/

section BangBangLawAndTerminalRegime

/-- Below and up to the excitatory firing threshold `vuE`, a `C^1` composite excitatory response
has zero derivative. -/
theorem deriv_responseE_eq_zero_of_le (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    (hE_cd : ContDiff ℝ 1 (responseE p)) {v : ℝ} (hv : v ≤ p.vuE) :
    deriv (responseE p) v = 0 := by
  have hlt (u : ℝ) (hu : u < p.vuE) : deriv (responseE p) u = 0 := by
    rw [EventuallyEq.deriv_eq (Filter.eventually_of_mem (Iio_mem_nhds hu)
      fun _ hx ↦ responseE_eq_zero_of_le p hx.le), deriv_const]
  rcases hv.lt_or_eq with h | rfl; · exact hlt v h
  exact tendsto_nhds_unique (((funext fun n : ℕ ↦ hlt _ (sub_lt_self p.vuE (by positivity)) :
    (deriv (responseE p) ∘ fun n : ℕ ↦ p.vuE - 1 / ((n : ℝ) + 1)) = fun _ ↦ 0) ▸
    hE_cd.continuous_deriv_one.continuousAt.tendsto.comp <| by
      simpa only [sub_zero] using tendsto_const_nhds.sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))) tendsto_const_nhds

/-- **Exact vanishing criterion for `P_E*`**: if `G_E'(V_E*(t)) = 0` almost everywhere on
`[0, t_f]`, then the backward adjoint component `P_E*(t)` vanishes identically on `[0, t_f]`. -/
theorem adjoint_zero_eq_zero_of_deriv_E_eq_zero (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] (obj : PainControlObjective)
    {V P : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hP0_cont : ContinuousOn (fun t ↦ P t 0) (Icc 0 obj.tf))
    (hP_int : IsPainAdjointIntegral p obj V P)
    (hE0 : ∀ᵐ t ∂volume.restrict (Icc 0 obj.tf), deriv (responseE p) (V t 0) = 0) :
    ∀ t ∈ Icc 0 obj.tf, P t 0 = 0 := by
  have hk : IntegrableOn (fun _ : ℝ ↦ 1 / p.tauE) (Icc 0 obj.tf) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right hP0_cont.abs hk
    (Eventually.of_forall fun _ ↦ div_nonneg zero_le_one hp.tauE_pos.le) (C := 0) fun t ht ↦ by
      rw [zero_add, (hP_int t ht).1, intervalIntegral.integral_congr_ae
        (by filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hE0] with s hs hst
            rw [uIoc_of_le ht.2] at hst
            rw [hs ⟨ht.1.trans hst.1.le, hst.2⟩, zero_mul, zero_div, sub_zero] :
          ∀ᵐ s ∂volume, s ∈ uIoc t obj.tf →
            P s 0 / p.tauE - deriv (responseE p) (V s 0) * P s 2 / p.tauT = P s 0 / p.tauE),
        ← Real.norm_eq_abs, norm_neg]
      exact (intervalIntegral.norm_integral_le_integral_norm ht.2).trans
        (intervalIntegral.integral_mono_on ht.2 (intervalIntegrable_Icc_sub ht.1 ht.2 le_rfl
          (hP0_cont.div_const p.tauE).integrableOn_Icc).norm
          (intervalIntegrable_Icc_sub ht.1 ht.2 le_rfl (integrableOn_mul_cont hk hP0_cont.abs))
          fun s _ ↦ by
            rw [Real.norm_eq_abs, abs_div, abs_of_pos hp.tauE_pos, one_div, div_eq_inv_mul])
  exact fun t ht ↦ abs_eq_zero.mp (le_antisymm (by simpa using hgron t ht) (abs_nonneg _))

/-- **Lower bang-bang branch**: on the set where `P_E*(t) = 0` and `P_T*(t) < -\tau_T Q`, a.e.
Hamiltonian maximization forces `x_s^*(t) = \underline{x_s}`. -/
theorem ae_eq_xsMin_of_adjoint_lt (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    (obj : PainControlObjective) [hobj : IsAdmissiblePainObjective obj]
    {P : ℝ → EuclideanSpace ℝ (Fin 3)} {xs_star : ℝ → ℝ}
    (hxs_star : IsAdmissibleControl obj xs_star) (hP0 : ∀ t ∈ Icc 0 obj.tf, P t 0 = 0)
    (hmax : ∀ᵐ t ∂volume.restrict (Icc 0 obj.tf), ∀ a ∈ Set.Icc obj.xsMin obj.xsMax,
      (P t 0 / p.tauE) * p.gSE a + (P t 2 / p.tauT + obj.Q) * p.gST a ≤
        (P t 0 / p.tauE) * p.gSE (xs_star t) + (P t 2 / p.tauT + obj.Q) * p.gST (xs_star t)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 obj.tf), P t 2 < -p.tauT * obj.Q → xs_star t = obj.xsMin := by
  filter_upwards [hmax, hxs_star.2, ae_restrict_mem measurableSet_Icc] with t hmt hxt ht hlt
  have hineq := hmt obj.xsMin ⟨le_rfl, hobj.xs_le⟩
  simp only [hP0 t ht, zero_div, zero_mul, zero_add] at hineq; by_contra hne
  nlinarith [(div_lt_iff₀ hp.tauT_pos).mpr (by linarith : P t 2 < (-obj.Q) * p.tauT),
    hp.gST_adm.strictMonoOn hobj.xsMin_nonneg (hobj.xsMin_nonneg.trans hxt.1)
      (lt_of_le_of_ne hxt.1 (Ne.symm hne))]

/-- **Upper bang-bang branch**: on the set where `P_E*(t) = 0` and `P_T*(t) > -\tau_T Q`, a.e.
Hamiltonian maximization forces `x_s^*(t) = \overline{x_s}`. -/
theorem ae_eq_xsMax_of_gt_adjoint (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    (obj : PainControlObjective) [hobj : IsAdmissiblePainObjective obj]
    {P : ℝ → EuclideanSpace ℝ (Fin 3)} {xs_star : ℝ → ℝ}
    (hxs_star : IsAdmissibleControl obj xs_star) (hP0 : ∀ t ∈ Icc 0 obj.tf, P t 0 = 0)
    (hmax : ∀ᵐ t ∂volume.restrict (Icc 0 obj.tf), ∀ a ∈ Set.Icc obj.xsMin obj.xsMax,
      (P t 0 / p.tauE) * p.gSE a + (P t 2 / p.tauT + obj.Q) * p.gST a ≤
        (P t 0 / p.tauE) * p.gSE (xs_star t) + (P t 2 / p.tauT + obj.Q) * p.gST (xs_star t)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 obj.tf), -p.tauT * obj.Q < P t 2 → xs_star t = obj.xsMax := by
  filter_upwards [hmax, hxs_star.2, ae_restrict_mem measurableSet_Icc] with t hmt hxt ht hgt_P
  have hineq := hmt obj.xsMax ⟨hobj.xs_le, le_rfl⟩
  simp only [hP0 t ht, zero_div, zero_mul, zero_add] at hineq; by_contra hne
  nlinarith [(lt_div_iff₀ hp.tauT_pos).mpr (by linarith : (-obj.Q) * p.tauT < P t 2),
    hp.gST_adm.strictMonoOn (hobj.xsMin_nonneg.trans hxt.1) (hobj.xsMin_nonneg.trans hobj.xs_le)
      (lt_of_le_of_ne hxt.2 hne)]

/-- **Switching-time irrelevancy**: when `P_E = 0` and `P_T = -\tau_T Q`, the Hamiltonian is
independent of the control input `a`. -/
theorem painHamiltonian_const_at_switching (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    (obj : PainControlObjective) (v P : EuclideanSpace ℝ (Fin 3))
    (hP0 : P 0 = 0) (hP2 : P 2 = -p.tauT * obj.Q) (a b : ℝ) :
    painHamiltonian p obj v P a = painHamiltonian p obj v P b := by
  have hz : P 2 / p.tauT + obj.Q = 0 := by rw [hP2]; field_simp [hp.tauT_pos.ne']; ring
  linarith [painHamiltonian_sub_eq p obj v P a b,
    show (P 0 / p.tauE) * p.gSE a + (P 2 / p.tauT + obj.Q) * p.gST a = 0 by simp [hP0, hz],
    show (P 0 / p.tauE) * p.gSE b + (P 2 / p.tauT + obj.Q) * p.gST b = 0 by simp [hP0, hz]]

/-- **Near-terminal regime**: if `S'_+ < \tau_T Q` and `P_T*(t_f) \in [-S'_+, -S'_-]`, then
`P_T*(t) > -\tau_T Q` on a left neighborhood `(t_f - \varepsilon, t_f]` of the final time. -/
theorem exists_pos_adjoint_gt_near_terminal (p : GateControlSystem) (obj : PainControlObjective)
    [hobj : IsAdmissiblePainObjective obj] (hfinal : obj.dSMax < p.tauT * obj.Q)
    {P : ℝ → EuclideanSpace ℝ (Fin 3)} (hPT_cont : ContinuousOn (fun t ↦ P t 2) (Icc 0 obj.tf))
    (hPT_tf : P obj.tf 2 ∈ Set.Icc (-obj.dSMax) (-obj.dSMin)) :
    ∃ ε > 0, ε ≤ obj.tf ∧ ∀ t ∈ Set.Ioc (obj.tf - ε) obj.tf, -p.tauT * obj.Q < P t 2 := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hPT_cont obj.tf
    (right_mem_Icc.mpr hobj.tf_pos.le) ((P obj.tf 2 - (-p.tauT * obj.Q)) / 2)
    (by linarith [hPT_tf.1])
  refine ⟨min δ obj.tf, lt_min hδ_pos hobj.tf_pos, min_le_right _ _, fun t ht ↦ ?_⟩
  have hclose := hδ t ⟨by linarith [ht.1, min_le_right δ obj.tf], ht.2⟩ <| by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]; linarith [ht.1, min_le_left δ obj.tf]
  rw [Real.dist_eq] at hclose; linarith [(abs_lt.mp hclose).1, hPT_tf.1, hfinal]

end BangBangLawAndTerminalRegime

/-! ### 4. Switching-time uniqueness and lower bound -/

section SwitchingUniqueness

/-- Lower-bound time `\hat{t} = t_f - \tau_T \ln((K - S'_-)/(K - \tau_T Q))` for the bang-bang
switching time. -/
@[expose] noncomputable def tHat (tauT Q dSMin tf K : ℝ) : ℝ :=
  tf - tauT * Real.log ((K - dSMin) / (K - tauT * Q))

/-- Definitional unfolding of `tHat`. -/
theorem tHat_def (tauT Q dSMin tf K : ℝ) :
    tHat tauT Q dSMin tf K = tf - tauT * Real.log ((K - dSMin) / (K - tauT * Q)) := rfl

/-- Evaluation formula for `tHat` in `simp`-normal form. -/
@[simp, grind =] theorem tHat_apply (tauT Q dSMin tf K : ℝ) :
    tHat tauT Q dSMin tf K = tf - tauT * Real.log ((K - dSMin) / (K - tauT * Q)) := rfl

/-- Compatibility criterion ensuring `0 < \tau_T \ln((K - S'_-)/(K - \tau_T Q)) < t_f` and
`\hat{t} \in (0, t_f)` whenever `K` exceeds `\tau_T Q` and
`(\tau_T Q e^{t_f / \tau_T} - S'_-) / (e^{t_f / \tau_T} - 1)`. -/
theorem tHat_mem_Ioo_of_K_gt {tauT Q dSMin tf K : ℝ} (htauT : 0 < tauT) (htf : 0 < tf)
    (hdS_lt : dSMin < tauT * Q) (hKQ : tauT * Q < K)
    (hKexp : (tauT * Q * Real.exp (tf / tauT) - dSMin) / (Real.exp (tf / tauT) - 1) < K) :
    0 < tauT * Real.log ((K - dSMin) / (K - tauT * Q)) ∧
    tauT * Real.log ((K - dSMin) / (K - tauT * Q)) < tf ∧
    tHat tauT Q dSMin tf K ∈ Set.Ioo 0 tf := by
  have hden : 0 < K - tauT * Q := sub_pos.mpr hKQ
  have hgt1 : 1 < (K - dSMin) / (K - tauT * Q) := (one_lt_div hden).mpr (by linarith)
  have hmul_exp :=
    (div_lt_iff₀ (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos htf htauT)))).mp hKexp
  have hlog_lt :=
    (Real.log_lt_iff_lt_exp (zero_lt_one.trans hgt1)).mpr ((div_lt_iff₀ hden).mpr (by nlinarith))
  have hpos := mul_pos htauT (Real.log_pos hgt1)
  have hprod_lt : tauT * Real.log ((K - dSMin) / (K - tauT * Q)) < tf := by
    have := (lt_div_iff₀' htauT).mp hlog_lt; linarith
  exact ⟨hpos, hprod_lt, by rw [tHat_def]; exact ⟨by linarith, by linarith⟩⟩

/-- **Generalized strict monotonicity**: if `PT` is absolutely continuous on `[0, t_f]` and
`K < \tau_T PT'(t) - PT(t)` almost everywhere on `[0, t_f]`, then
`t \mapsto (PT(t) + K) e^{-t / \tau_T}` is strictly increasing on `[0, t_f]`. -/
theorem strictMonoOn_exp_add_of_deriv_gt {tauT tf K : ℝ} (htauT : 0 < tauT) (htf : 0 ≤ tf)
    {PT : ℝ → ℝ} (hPT_ac : AbsolutelyContinuousOnInterval PT 0 tf)
    (hderiv : ∀ᵐ t ∂volume.restrict (Icc 0 tf),
      ∃ PT', HasDerivAt PT PT' t ∧ K < tauT * PT' - PT t) :
    StrictMonoOn (fun t ↦ (PT t + K) * Real.exp (-t / tauT)) (Icc 0 tf) := by
  let E : ℝ → ℝ := fun t ↦ Real.exp (-t / tauT)
  have hΦ_ac : AbsolutelyContinuousOnInterval (fun t ↦ (PT t + K) * E t) 0 tf :=
    (hPT_ac.add (LipschitzWith.const K).lipschitzOnWith.absolutelyContinuousOnInterval).mul
      ((Real.contDiff_exp.comp (contDiff_id.neg.div_const tauT) :
        ContDiff ℝ 1 E).contDiffOn.absolutelyContinuousOnInterval)
  have hd_pos : ∀ᵐ t ∂volume.restrict (Icc 0 tf), 0 < deriv (fun s ↦ (PT s + K) * E s) t := by
    filter_upwards [hderiv] with t ⟨PT', hPT', hgt⟩
    have hEd : HasDerivAt E (-(1 / tauT) * E t) t :=
      (((hasDerivAt_id t).fun_neg.div_const tauT).exp).congr_deriv (by dsimp [E]; ring)
    rw [(((hPT'.add_const K).fun_mul hEd).congr_deriv
        (by dsimp [E]; field_simp [htauT.ne']; ring) :
      HasDerivAt (fun s ↦ (PT s + K) * E s) (((tauT * PT' - PT t - K) / tauT) * E t) t).deriv]
    exact mul_pos (div_pos (by linarith) htauT) (Real.exp_pos _)
  intro t₁ ht₁ t₂ ht₂ hlt
  have hΦ_sub := hΦ_ac.mono
    (by rw [uIcc_of_le hlt.le, uIcc_of_le htf]; exact Icc_subset_Icc ht₁.1 ht₂.2)
  have hd_ioc := ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht₁.1 ht₂.2)) hd_pos
  rw [← sub_pos, ← hΦ_sub.integral_deriv_eq_sub, intervalIntegral.integral_of_le hlt.le]
  exact (setIntegral_pos_iff_support_of_nonneg_ae (hd_ioc.mono fun _ h ↦ h.le)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le).mp
      hΦ_sub.intervalIntegrable_deriv)).mpr <|
    lt_of_lt_of_le (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt))
      (measure_mono_ae <| (ae_restrict_iff' measurableSet_Ioc).mp hd_ioc |>.mono
        fun s hs hmem ↦ ⟨(hs hmem).ne', hmem⟩)

/-- Core switching-time uniqueness and monotonicity consequences from strict generalized
monotonicity of `t \mapsto (PT(t) + K) e^{-t / \tau_T}` on `[0, t_f]`. -/
theorem bangBang_switching_of_strictMonoOn (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    (obj : PainControlObjective) [hobj : IsAdmissiblePainObjective obj]
    (hfinal : obj.dSMax < p.tauT * obj.Q) {PT : ℝ → ℝ} {K : ℝ}
    (hPT_cont : ContinuousOn PT (Icc 0 obj.tf))
    (hPT_tf : PT obj.tf ∈ Set.Icc (-obj.dSMax) (-obj.dSMin)) (hKQ : p.tauT * obj.Q < K)
    (hKexp : (p.tauT * obj.Q * Real.exp (obj.tf / p.tauT) - obj.dSMin) /
      (Real.exp (obj.tf / p.tauT) - 1) < K)
    (hmono : StrictMonoOn (fun t ↦ (PT t + K) * Real.exp (-t / p.tauT)) (Icc 0 obj.tf)) :
    ∃ t_star ∈ Set.Ioo 0 obj.tf,
      PT t_star = -p.tauT * obj.Q ∧ tHat p.tauT obj.Q obj.dSMin obj.tf K < t_star ∧
      (∀ t ∈ Icc 0 obj.tf, PT t = -p.tauT * obj.Q → t = t_star) ∧
      (∀ t ∈ Set.Ico 0 t_star, PT t < -p.tauT * obj.Q) ∧
      (∀ t ∈ Set.Ioc t_star obj.tf, -p.tauT * obj.Q < PT t) ∧
      StrictMonoOn PT (Icc t_star obj.tf) := by
  obtain ⟨_, _, htHat_mem⟩ := tHat_mem_Ioo_of_K_gt hp.tauT_pos hobj.tf_pos
    (lt_of_le_of_lt (by linarith [hPT_tf.1, hPT_tf.2]) hfinal) hKQ hKexp
  let th := tHat p.tauT obj.Q obj.dSMin obj.tf K
  have hK_Q : 0 < K - p.tauT * obj.Q := sub_pos.mpr hKQ
  have hth_id : (K - obj.dSMin) * Real.exp (-obj.tf / p.tauT) =
      (K - p.tauT * obj.Q) * Real.exp (-th / p.tauT) := by
    rw [show -th / p.tauT = -obj.tf / p.tauT + Real.log ((K - obj.dSMin) / (K - p.tauT * obj.Q))
        by dsimp only [th]; rw [tHat_def]; field_simp [hp.tauT_pos.ne']; ring,
      Real.exp_add, Real.exp_log (div_pos (by linarith [hPT_tf.1, hPT_tf.2]) hK_Q)]
    field_simp [hK_Q.ne']
  have hPT_th_lt : PT th < -p.tauT * obj.Q := by
    have h1 := hmono ⟨htHat_mem.1.le, htHat_mem.2.le⟩
      (right_mem_Icc.mpr hobj.tf_pos.le) htHat_mem.2
    have h2 := mul_le_mul_of_nonneg_right (by linarith [hPT_tf.2] : PT obj.tf + K ≤ K - obj.dSMin)
      (Real.exp_nonneg (-obj.tf / p.tauT))
    linarith [lt_of_mul_lt_mul_right (by dsimp only at h1; linarith [hth_id] :
      (PT th + K) * Real.exp (-th / p.tauT) < (K - p.tauT * obj.Q) * Real.exp (-th / p.tauT))
      (Real.exp_nonneg _)]
  obtain ⟨t_star, hts_mem, hPT_ts⟩ := intermediate_value_Icc htHat_mem.2.le
    (hPT_cont.mono (Icc_subset_Icc_left htHat_mem.1.le)) ⟨hPT_th_lt.le, by linarith [hPT_tf.1]⟩
  have hth_lt_ts : th < t_star := lt_of_le_of_ne hts_mem.1 fun h ↦ by linarith [h ▸ hPT_ts]
  have hts_ioo : t_star ∈ Set.Ioo 0 obj.tf := ⟨htHat_mem.1.trans hth_lt_ts,
    lt_of_le_of_ne hts_mem.2 fun h ↦ by linarith [h ▸ hPT_ts, hPT_tf.1]⟩
  have hts_icc : t_star ∈ Icc 0 obj.tf := ⟨hts_ioo.1.le, hts_ioo.2.le⟩
  have hexp_dec {a b : ℝ} (hab : a < b) : Real.exp (-b / p.tauT) < Real.exp (-a / p.tauT) :=
    Real.exp_lt_exp.mpr ((div_lt_div_iff_of_pos_right hp.tauT_pos).mpr (by linarith))
  have hinc {a b : ℝ} (ha : a ∈ Icc 0 obj.tf) (hb : b ∈ Icc 0 obj.tf) (hab : a < b)
      (hpos : 0 < PT a + K) : PT a < PT b := by
    have h1 := hmono ha hb hab; dsimp only at h1; by_contra hle; push Not at hle
    linarith [mul_le_mul_of_nonneg_right (by linarith : PT b + K ≤ PT a + K)
      (Real.exp_nonneg (-b / p.tauT)), mul_lt_mul_of_pos_left (hexp_dec hab) hpos]
  have hlt_before : ∀ t ∈ Set.Ico 0 t_star, PT t < -p.tauT * obj.Q := fun t ht ↦ by
    have h1 := hmono ⟨ht.1, ht.2.le.trans hts_ioo.2.le⟩ hts_icc ht.2; dsimp only at h1
    rw [hPT_ts] at h1; linarith [lt_of_mul_lt_mul_right (h1.trans
      (mul_lt_mul_of_pos_left (hexp_dec ht.2) (by linarith))) (Real.exp_nonneg _)]
  have hgt_after : ∀ t ∈ Set.Ioc t_star obj.tf, -p.tauT * obj.Q < PT t := fun t ht ↦
    hPT_ts ▸ hinc hts_icc ⟨hts_ioo.1.le.trans ht.1.le, ht.2⟩ ht.1 (by rw [hPT_ts]; linarith)
  refine ⟨t_star, hts_ioo, hPT_ts, hth_lt_ts, fun t ht heq ↦ ?_, hlt_before, hgt_after,
    fun t₁ ht₁ t₂ ht₂ h12 ↦ hinc ⟨hts_ioo.1.le.trans ht₁.1, ht₁.2⟩
      ⟨hts_ioo.1.le.trans ht₂.1, ht₂.2⟩ h12 (by
        have hge : -p.tauT * obj.Q ≤ PT t₁ := ht₁.1.eq_or_lt.elim
          (fun h ↦ by rw [← h, hPT_ts]) (fun h ↦ (hgt_after t₁ ⟨h, ht₁.2⟩).le)
        linarith)⟩
  rcases lt_trichotomy t t_star with hlt | rfl | hgt
  · exact absurd heq (hlt_before t ⟨ht.1, hlt⟩).ne
  · rfl
  · exact absurd heq (hgt_after t ⟨hgt, ht.2⟩).ne'

/-- **Sandwiched adjoint switching theorem**: an absolutely continuous co-state `PT` on
`[0, t_f]` satisfying `PT(t_f) \in [-S'_+, -S'_-]`, `S'_+ < \tau_T Q`, and the two-sided `K`
sandwich admits a unique switching time `t_* \in (\hat{t}, t_f) \subseteq (0, t_f)`. -/
theorem bangBang_switching_of_adjoint_sandwich (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] (obj : PainControlObjective)
    [hobj : IsAdmissiblePainObjective obj] (hfinal : obj.dSMax < p.tauT * obj.Q)
    {PT : ℝ → ℝ} {K : ℝ} (hPT_ac : AbsolutelyContinuousOnInterval PT 0 obj.tf)
    (hPT_tf : PT obj.tf ∈ Set.Icc (-obj.dSMax) (-obj.dSMin)) (hKQ : p.tauT * obj.Q < K)
    (hKexp : (p.tauT * obj.Q * Real.exp (obj.tf / p.tauT) - obj.dSMin) /
      (Real.exp (obj.tf / p.tauT) - 1) < K) (hderiv : ∀ᵐ t ∂volume.restrict (Icc 0 obj.tf),
      ∃ PT', HasDerivAt PT PT' t ∧ K < p.tauT * PT' - PT t) :
    StrictMonoOn (fun t ↦ (PT t + K) * Real.exp (-t / p.tauT)) (Icc 0 obj.tf) ∧
    ∃ t_star ∈ Set.Ioo 0 obj.tf,
      PT t_star = -p.tauT * obj.Q ∧ tHat p.tauT obj.Q obj.dSMin obj.tf K < t_star ∧
      (∀ t ∈ Icc 0 obj.tf, PT t = -p.tauT * obj.Q → t = t_star) ∧
      (∀ t ∈ Set.Ico 0 t_star, PT t < -p.tauT * obj.Q) ∧
      (∀ t ∈ Set.Ioc t_star obj.tf, -p.tauT * obj.Q < PT t) ∧
      StrictMonoOn PT (Icc t_star obj.tf) :=
  have hmono := strictMonoOn_exp_add_of_deriv_gt hp.tauT_pos hobj.tf_pos.le hPT_ac hderiv
  ⟨hmono, bangBang_switching_of_strictMonoOn p obj hfinal
    (uIcc_of_le hobj.tf_pos.le ▸ hPT_ac.continuousOn) hPT_tf hKQ hKexp hmono⟩

/-- **Bang-bang uniqueness and switching-time lower bound**: under `S'_+ < \tau_T Q`, a.e.
vanishing of `G_E'(V_E*(t))`, and a constant `K` sandwiched between the compatibility lower
bounds and `\tau_T V_T*(t) - (\tau_T / \tau_I) G_T'(V_T*(t)) P_I*(t)`, any optimal control
`x_s^*` switches uniquely at `t_* \in (\hat{t}, t_f)` from `\underline{x_s}` to
`\overline{x_s}` and satisfies the `Real.sign` representation a.e. on `[0, t_f]`. -/
theorem bangBang_optimalControl_unique_switching (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] {KE KI KT : ℝ≥0}
    (hE : LipschitzWith KE (responseE p)) (hI : LipschitzWith KI (responseI p))
    (hT : LipschitzWith KT (responseT p)) (hE_cd : ContDiff ℝ 1 (responseE p))
    (hI_cd : ContDiff ℝ 1 (responseI p)) (hT_cd : ContDiff ℝ 1 (responseT p))
    (obj : PainControlObjective) [hobj : IsAdmissiblePainObjective obj]
    (hfinal : obj.dSMax < p.tauT * obj.Q) (v₀ : EuclideanSpace ℝ (Fin 3)) (xs_star : ℝ → ℝ)
    (hxs_star : IsAdmissibleControl obj xs_star)
    (hopt : ∀ (xs : ℝ → ℝ) (hxs : IsAdmissibleControl obj xs),
      painCost p hE hI hT obj v₀ xs_star hxs_star ≤ painCost p hE hI hT obj v₀ xs hxs)
    (hE_zero : ∀ᵐ t ∂volume.restrict (Icc 0 obj.tf),
      deriv (responseE p) (controlledTrajectory p hE hI hT obj v₀ xs_star hxs_star t 0) = 0)
    {K : ℝ} (hKQ : p.tauT * obj.Q < K)
    (hKexp : (p.tauT * obj.Q * Real.exp (obj.tf / p.tauT) - obj.dSMin) /
      (Real.exp (obj.tf / p.tauT) - 1) < K) (hK_upper : ∀ᵐ t ∂volume.restrict (Icc 0 obj.tf),
      let V_star := controlledTrajectory p hE hI hT obj v₀ xs_star hxs_star
      let P := painAdjoint p hE_cd hI_cd hT_cd obj V_star
        (continuousOn_gateTrajectory p hE hI hT hobj.tf_pos.le xs_star hxs_star.1
          hxs_star.ae_nonneg v₀)
      K < p.tauT * V_star t 2 - (p.tauT / p.tauI) * deriv (responseT p) (V_star t 2) * P t 1) :
    let V_star := controlledTrajectory p hE hI hT obj v₀ xs_star hxs_star
    let P := painAdjoint p hE_cd hI_cd hT_cd obj V_star
      (continuousOn_gateTrajectory p hE hI hT hobj.tf_pos.le xs_star hxs_star.1
        hxs_star.ae_nonneg v₀)
    ∃ t_star ∈ Set.Ioo 0 obj.tf, P t_star 2 = -p.tauT * obj.Q ∧
      tHat p.tauT obj.Q obj.dSMin obj.tf K < t_star ∧
      (∀ t ∈ Icc 0 obj.tf, P t 2 = -p.tauT * obj.Q → t = t_star) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioo 0 t_star), xs_star t = obj.xsMin) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioo t_star obj.tf), xs_star t = obj.xsMax) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 obj.tf), xs_star t =
        ((obj.xsMax - obj.xsMin) / 2) * (1 + Real.sign (t - t_star)) + obj.xsMin) := by
  intro V_star P; obtain ⟨hP_ac, hP_pb, hP_int, hP_ode, hmax⟩ :=
    pontryagin_adjoint_and_maximization p hE hI hT hE_cd hI_cd hT_cd obj v₀ xs_star hxs_star hopt
  have hP0 := adjoint_zero_eq_zero_of_deriv_E_eq_zero p obj
    ((projN 0).continuous.comp_continuousOn <|
      hP_ac.continuousOn.mono (by rw [uIcc_of_le hobj.tf_pos.le])) hP_int hE_zero
  have hPT_tf : P obj.tf 2 ∈ Set.Icc (-obj.dSMax) (-obj.dSMin) := by
    have hmem := hobj.deriv_S_mem (V_star obj.tf 2)
    have hp2 : P obj.tf 2 = -deriv obj.S (V_star obj.tf 2) := by
      simpa using congrArg (· (2 : Fin 3)) hP_pb
    rw [hp2]; exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  obtain ⟨_, t_star, hts_ioo, hPT_ts, hth_lt, hts_uniq, hlt_bef, hgt_aft, _⟩ :=
    bangBang_switching_of_adjoint_sandwich p obj hfinal
      ((projN 2).lipschitzWith.comp_absolutelyContinuousOnInterval hP_ac) hPT_tf hKQ hKexp <| by
      filter_upwards [hP_ode, hK_upper] with t ht hKu; refine ⟨_, ht.2.2, ?_⟩
      change K < p.tauT * (P t 2 / p.tauT - deriv (responseT p) (V_star t 2) * P t 1 / p.tauI +
        V_star t 2) - P t 2
      have : p.tauT * (P t 2 / p.tauT - deriv (responseT p) (V_star t 2) * P t 1 / p.tauI +
          V_star t 2) - P t 2 = p.tauT * V_star t 2 -
          (p.tauT / p.tauI) * deriv (responseT p) (V_star t 2) * P t 1 := by
        field_simp [hp.tauT_pos.ne', hp.tauI_pos.ne']; ring
      linarith
  have hae_min := ae_eq_xsMin_of_adjoint_lt p obj hxs_star hP0 hmax
  have hae_max := ae_eq_xsMax_of_gt_adjoint p obj hxs_star hP0 hmax
  refine ⟨t_star, hts_ioo, hPT_ts, hth_lt, hts_uniq, ?_, ?_, ?_⟩
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Icc_self.trans
      (Icc_subset_Icc_right hts_ioo.2.le)) hae_min, ae_restrict_mem measurableSet_Ioo]
      with t ht hm using ht (hlt_bef t ⟨hm.1.le, hm.2⟩)
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Icc_self.trans
      (Icc_subset_Icc_left hts_ioo.1.le)) hae_max, ae_restrict_mem measurableSet_Ioo]
      with t ht hm using ht (hgt_aft t ⟨hm.1, hm.2.le⟩)
  · filter_upwards [hae_min, hae_max, ae_restrict_of_ae (by rw [ae_iff]; simp : ∀ᵐ t, t ≠ t_star),
      ae_restrict_mem measurableSet_Icc] with t hmin hmax_t hne ht
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [hmin (hlt_bef t ⟨ht.1, hlt⟩), Real.sign_of_neg (sub_neg.mpr hlt)]; ring
    · rw [hmax_t (hgt_aft t ⟨hgt, ht.2⟩), Real.sign_of_pos (sub_pos.mpr hgt)]; ring

private noncomputable def smoothRect (vu x : ℝ) : ℝ :=
  (max (x - vu) 0) ^ 2 / (1 + (max (x - vu) 0) ^ 2)

private lemma hasDerivAt_smoothRect (vu x : ℝ) :
    HasDerivAt (smoothRect vu) (2 * max (x - vu) 0 / (1 + max (x - vu) 0 ^ 2) ^ 2) x := by
  have hz {a y : ℝ} (hy : y ≤ a) : smoothRect a y = 0 := by
    dsimp only [smoothRect]; rw [max_eq_right (sub_nonpos.mpr hy)]; ring
  rcases lt_trichotomy x vu with hlt | rfl | hgt
  · rw [max_eq_right (sub_nonpos.mpr hlt.le), mul_zero, zero_div]
    exact (hasDerivAt_const x 0).congr_of_eventuallyEq <|
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun _ hy ↦ hz hy.le
  · rw [sub_self, max_self, mul_zero, zero_div, hasDerivAt_iff_tendsto_slope_zero,
      Metric.tendsto_nhdsWithin_nhds]; refine fun ε hε ↦ ⟨ε, hε, fun t hne ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at ht ⊢; rw [show smoothRect x x = 0 from hz le_rfl, sub_zero,
      smul_eq_mul, abs_mul, abs_inv, inv_mul_eq_div]
    have hbd : |smoothRect x (x + t)| ≤ |t| ^ 2 := by
      rw [abs_of_nonneg (by dsimp only [smoothRect]; positivity)]
      rcases le_or_gt t 0 with hle | hlt; · rw [hz (by linarith)]; positivity
      dsimp only [smoothRect]; rw [show x + t - x = t by ring, max_eq_left hlt.le]
      exact (div_le_self (sq_nonneg t) (by linarith [sq_nonneg t])).trans (by rw [sq_abs])
    exact ((div_le_div_of_nonneg_right hbd (abs_nonneg _)).trans_eq
      (by rw [sq, mul_div_cancel_right₀ _ (abs_ne_zero.mpr hne)])).trans_lt ht
  · have hd : HasDerivAt (fun t ↦ (t - vu) ^ 2) (2 * (x - vu)) x := by
      simpa [id_eq] using ((hasDerivAt_id x).sub_const vu).fun_pow 2
    rw [max_eq_left (sub_nonneg.mpr hgt.le)]
    exact ((hd.div (hd.const_add 1) (by positivity)).congr_of_eventuallyEq <|
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun _ hy ↦ by
        dsimp only [smoothRect, Pi.div_apply]
        rw [max_eq_left (sub_nonneg.mpr hy.le)]).congr_deriv (by ring)

private lemma contDiff_smoothRect (vu : ℝ) : ContDiff ℝ 1 (smoothRect vu) :=
  contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hasDerivAt_smoothRect vu x).differentiableAt, by
    rw [show deriv (smoothRect vu) = fun x ↦ 2 * max (x - vu) 0 /
        (1 + max (x - vu) 0 ^ 2) ^ 2 from funext fun x ↦ (hasDerivAt_smoothRect vu x).deriv]
    have hc : Continuous (fun x : ℝ ↦ max (x - vu) 0) :=
      (continuous_id.sub continuous_const).max continuous_const
    exact (continuous_const.mul hc).div ((continuous_const.add (hc.pow 2)).pow 2)
      fun _ ↦ by positivity⟩

private lemma isAdmissibleFiringRate_smoothRect (vu : ℝ) :
    IsAdmissibleFiringRate (smoothRect vu) vu where
  continuous := (contDiff_smoothRect vu).continuous
  zero_of_lt _ hs := by dsimp only [smoothRect]; rw [max_eq_right (sub_nonpos.mpr hs.le)]; ring
  nonneg _ := by dsimp only [smoothRect]; positivity
  contDiffOn := (contDiff_smoothRect vu).contDiffOn
  strictMonoOn _ hx _ hy hxy := by
    dsimp only [smoothRect]; rw [max_eq_left (sub_pos.mpr hx).le,
      max_eq_left (sub_pos.mpr hy).le, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sub_pos.mpr hx, sub_pos.mpr hy, sub_lt_sub_right hxy vu]

private lemma abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x)]
  exact (div_le_one (Real.cosh_pos x)).mpr <| (sq_le_sq₀ (abs_nonneg _)
    (Real.cosh_pos x).le).mp (by rw [sq_abs]; linarith [Real.cosh_sq_sub_sinh_sq x])

/-- **Intended-domain non-vacuity witness for Theorem 5 (`theo:PTdecre`)**: there exist an
admissible `C^1` Gate Control system, an admissible pain objective, an optimal control `x_s^*`,
a sandwiched constant `K`, and a unique switching time `t_* \in (\hat{t}, t_f) \subseteq (0, t_f)`
satisfying all hypotheses and conclusions of `bangBang_optimalControl_unique_switching`
simultaneously under standard Lean axioms. -/
theorem exists_bangBang_switching_witness :
    ∃ (p : GateControlSystem) (_hp : IsAdmissibleGateSystem p) (KE KI KT : ℝ≥0)
      (hE : LipschitzWith KE (responseE p)) (hI : LipschitzWith KI (responseI p))
      (hT : LipschitzWith KT (responseT p)) (hE_cd : ContDiff ℝ 1 (responseE p))
      (hI_cd : ContDiff ℝ 1 (responseI p)) (hT_cd : ContDiff ℝ 1 (responseT p))
      (obj : PainControlObjective) (_hobj : IsAdmissiblePainObjective obj)
      (v₀ : EuclideanSpace ℝ (Fin 3)) (xs_star : ℝ → ℝ)
      (hxs_star : IsAdmissibleControl obj xs_star) (K t_star : ℝ),
      let V_star := controlledTrajectory p hE hI hT obj v₀ xs_star hxs_star
      let P := painAdjoint p hE_cd hI_cd hT_cd obj V_star
        (continuousOn_gateTrajectory p hE hI hT _hobj.tf_pos.le xs_star hxs_star.1
          hxs_star.ae_nonneg v₀)
      obj.xsMin < obj.xsMax ∧ obj.dSMax < p.tauT * obj.Q ∧ p.tauT * obj.Q < K ∧
      (p.tauT * obj.Q * Real.exp (obj.tf / p.tauT) - obj.dSMin) /
        (Real.exp (obj.tf / p.tauT) - 1) < K ∧ (∀ᵐ t ∂volume.restrict (Icc 0 obj.tf),
        K < p.tauT * V_star t 2 -
          (p.tauT / p.tauI) * deriv (responseT p) (V_star t 2) * P t 1) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 obj.tf), deriv (responseE p) (V_star t 0) = 0) ∧
      (∀ (xs : ℝ → ℝ) (hxs : IsAdmissibleControl obj xs),
        painCost p hE hI hT obj v₀ xs_star hxs_star ≤ painCost p hE hI hT obj v₀ xs hxs) ∧
      t_star ∈ Set.Ioo 0 obj.tf ∧ P t_star 2 = -p.tauT * obj.Q ∧
      tHat p.tauT obj.Q obj.dSMin obj.tf K < t_star ∧
      (∀ t ∈ Icc 0 obj.tf, P t 2 = -p.tauT * obj.Q → t = t_star) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioo 0 t_star), xs_star t = obj.xsMin) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioo t_star obj.tf), xs_star t = obj.xsMax) := by
  let g1 : ℝ → ℝ := fun x ↦ (1 : ℝ) * Real.tanh x
  let gSmall : ℝ → ℝ := fun x ↦ (1 / 100 : ℝ) * Real.tanh x; let p : GateControlSystem :=
    { tauE := 1, tauI := 1, tauT := 1, vuE := -50, vuI := -55, vuT := 0,
      vE0 := -60, vI0 := -60, vT0 := 20, alphaCI := 0, xl := 0,
      fE := smoothRect (-50), fI := smoothRect (-55), fT := smoothRect 0,
      gSE := g1, gST := g1, gLI := g1, gLT := g1, gDI := gSmall, gCI := g1,
      gET := g1, gIT := gSmall, varphi := id, psi := id }
  have h1 : (0 : ℝ) < 1 := zero_lt_one; have hs : (0 : ℝ) < 1 / 100 := by norm_num
  have hTg {c : ℝ} (hc : 0 < c) := isAdmissibleSynapticGain_mul_tanh hc
  have hR (vu : ℝ) := isAdmissibleFiringRate_smoothRect vu
  let hp : IsAdmissibleGateSystem p := ⟨h1, h1, h1, by norm_num, le_rfl, hR _, hR _, hR _,
    hTg h1, hTg h1, hTg h1, hTg h1, hTg hs, hTg h1, hTg h1, hTg hs,
    isAdmissibleControlResponse_id, isAdmissibleControlResponse_id⟩
  let cs : ℝ≥0 := ⟨1 / 100, hs.le⟩
  let KE : ℝ≥0 := 1 * 1; let KI : ℝ≥0 := cs * 1; let KT : ℝ≥0 := cs * 1 * 1
  have hrect_d (vu s : ℝ) : ‖deriv (smoothRect vu) s‖ ≤ (1 : ℝ≥0) := by
    change |deriv (smoothRect vu) s| ≤ 1; rw [(hasDerivAt_smoothRect vu s).deriv]
    set u := max (s - vu) 0; rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by nlinarith [sq_nonneg (u - 1), sq_nonneg (u ^ 2)]) (by positivity)
  have htanh_d (c : ℝ) (hc : 0 < c) (x : ℝ) : ‖deriv (fun t ↦ c * Real.tanh t) x‖ ≤ c := by
    have hd : HasDerivAt (fun t ↦ c * Real.tanh t) (c * (1 / Real.cosh x ^ 2)) x :=
      ((((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x)
        (Real.cosh_pos x).ne').congr_of_eventuallyEq (Eventually.of_forall
        Real.tanh_eq_sinh_div_cosh)).congr_deriv (by
        rw [← Real.cosh_sq_sub_sinh_sq x]; ring)).const_mul c
    rw [Real.norm_eq_abs, hd.deriv, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right hc.le
      ((div_le_one (by positivity)).mpr (by nlinarith [Real.one_le_cosh x]))
  have hE : LipschitzWith KE (responseE p) :=
    lipschitzWith_responseE_of_bounds p (fun s _ ↦ hrect_d _ s) fun x _ ↦ htanh_d 1 h1 x
  have hI : LipschitzWith KI (responseI p) :=
    lipschitzWith_responseI_of_bounds p (fun s _ ↦ hrect_d _ s) fun x _ ↦ htanh_d _ hs x
  have hT : LipschitzWith KT (responseT p) := lipschitzWith_responseT_of_bounds p
    (fun s _ ↦ hrect_d _ s) (fun _ _ ↦ by simp [p]) fun x _ ↦ htanh_d _ hs x
  have hcd_resp (c vu : ℝ) : ContDiff ℝ 1 (fun v ↦ c * Real.tanh (smoothRect vu v)) :=
    contDiff_const.mul ((((show Real.tanh = fun t ↦ Real.sinh t / Real.cosh t from
      funext Real.tanh_eq_sinh_div_cosh) ▸ Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦
      (Real.cosh_pos x).ne' : ContDiff ℝ 1 Real.tanh)).comp (contDiff_smoothRect vu))
  have hE_cd : ContDiff ℝ 1 (responseE p) := funext (responseE_apply p) ▸ hcd_resp 1 (-50)
  have hI_cd : ContDiff ℝ 1 (responseI p) := funext (responseI_apply p) ▸ hcd_resp (1 / 100) (-55)
  have hT_cd : ContDiff ℝ 1 (responseT p) := funext (responseT_apply p) ▸ hcd_resp (1 / 100) 0
  let obj : PainControlObjective := ⟨1, 0, 1, 2, id, 1, 1⟩
  have hobj : IsAdmissiblePainObjective obj := ⟨h1, le_rfl, zero_le_one, by norm_num, contDiff_id,
    h1, fun v ↦ by change (1 : ℝ) ≤ deriv id v ∧ deriv id v ≤ 1; simp⟩
  let v₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-60, -60, 20]
  obtain ⟨xs_star, hxs_star, hopt⟩ := exists_optimalControl p hE hI hT obj
    (convex_gainPairImage_of_proportional p obj ⟨1, fun a _ ↦ by simp [p, g1]⟩) v₀
  let V_star := controlledTrajectory p hE hI hT obj v₀ xs_star hxs_star
  have hV_cont := continuousOn_gateTrajectory p hE hI hT hobj.tf_pos.le xs_star hxs_star.1
    hxs_star.ae_nonneg v₀
  have hV0_bound {t : ℝ} (ht : t ∈ Icc 0 obj.tf) : V_star t 0 ≤ -58 := by
    have hbd := gateCoord_abs_sub_le p hE hI hT obj v₀ xs_star hxs_star 0 1 1 (-60) h1 zero_le_one
      (Eventually.of_forall fun s ↦ by
        rw [one_mul, show gateField p (xs_star s) (V_star s) 0 + (V_star s 0 - -60) =
            Real.tanh (xs_star s) by simp only [gateField_zero, p, g1]; ring]
        exact abs_tanh_le_one _) ht
    have h0 : v₀ 0 = -60 := rfl; have h1r : |-60 - -60 - (1 : ℝ)| + 1 = 2 := by norm_num
    dsimp only [V_star] at hbd ⊢; rw [h0, h1r] at hbd; linarith [(abs_le.mp hbd).2]
  have hE_zero : ∀ᵐ t ∂volume.restrict (Icc 0 obj.tf), deriv (responseE p) (V_star t 0) = 0 :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦
      deriv_responseE_eq_zero_of_le p hE_cd (by linarith [hV0_bound ht] : V_star t 0 ≤ p.vuE)
  have hV2_bound {t : ℝ} (ht : t ∈ Icc 0 obj.tf) : V_star t 2 ∈ Icc 16 24 := by
    have hbd := gateCoord_abs_sub_le p hE hI hT obj v₀ xs_star hxs_star 2 1 2 20 h1 (by norm_num)
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hsm
          have hre := responseE_eq_zero_of_le p (by linarith [hV0_bound hsm] : V_star s 0 ≤ p.vuE)
          rw [one_mul, show gateField p (xs_star s) (V_star s) 2 + (V_star s 2 - 20) =
              Real.tanh (xs_star s) - (1 / 100 : ℝ) * Real.tanh (smoothRect (-55) (V_star s 1)) by
            simp only [gateField_two, responseI_apply, hre, p, g1, gSmall, Real.tanh_zero]; ring]
          have ht1 := abs_tanh_le_one (xs_star s)
          have ht2 := abs_tanh_le_one (smoothRect (-55) (V_star s 1))
          exact (abs_sub _ _).trans (by rw [abs_mul, abs_of_pos hs]; linarith)) ht
    have h2 : v₀ 2 = 20 := rfl; have h2r : |(20 : ℝ) - 20 - 2| + 2 = 4 := by norm_num
    dsimp only [V_star] at hbd ⊢; rw [h2, h2r] at hbd
    exact ⟨by linarith [(abs_le.mp hbd).1], by linarith [(abs_le.mp hbd).2]⟩
  let P := painAdjoint p hE_cd hI_cd hT_cd obj V_star hV_cont
  have ⟨hP_ac, hP_pb, hP_int, _, _⟩ := painAdjoint_spec p hE_cd hI_cd hT_cd obj V_star hV_cont
  have hP_cont : ContinuousOn P (Icc 0 obj.tf) := uIcc_of_le hobj.tf_pos.le ▸ hP_ac.continuousOn
  have hresp_d {K0 : ℝ≥0} {g : ℝ → ℝ} (hg : LipschitzWith K0 g) (hK : K0 = cs) (v : ℝ) :
      |deriv g v| ≤ 1 / 100 :=
    (Real.norm_eq_abs _ ▸ norm_deriv_le_of_lipschitz hg (x₀ := v)).trans_eq (hK ▸ rfl)
  have hT_d := hresp_d hT (by dsimp [KT]; rw [mul_one, mul_one])
  have hI_d := hresp_d hI (by dsimp [KI]; rw [mul_one])
  let u : ℝ → ℝ := fun t ↦ |P t 1| + |P t 2|
  have hP1c := (projN 1).continuous.comp_continuousOn hP_cont
  have hP2c := (projN 2).continuous.comp_continuousOn hP_cont
  have hu_cont : ContinuousOn u (Icc 0 obj.tf) := hP1c.abs.add hP2c.abs
  have hint_c {t : ℝ} (ht : t ∈ Icc 0 obj.tf) {C : ℝ} (hC : 0 ≤ C) : ∫ _ in t..obj.tf, C ≤ C := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    nlinarith [show obj.tf - t ≤ 1 by simp only [obj]; linarith [ht.1]]
  have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right hu_cont
    (integrableOn_const (C := (2 : ℝ)) (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ zero_le_two) (C := 25) fun t ht ↦ by
    have hi_u := intervalIntegrable_Icc_sub ht.1 ht.2 le_rfl hu_cont.integrableOn_Icc
    have hpI : p.tauI = 1 := rfl; have hpT : p.tauT = 1 := rfl
    have hmul_int (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (k : Fin 3) (P' : ℝ → ℝ)
        (hPc : ContinuousOn P' (Icc 0 obj.tf)) := integrableOn_mul_cont
      ((hf.continuous_deriv_one.comp_continuousOn
        ((projN k).continuous.comp_continuousOn hV_cont)).integrableOn_Icc) hPc
    have h1_le : |P t 1| ≤ ∫ s in t..obj.tf, u s := by
      have hg1 := (hP1c.div_const p.tauI).integrableOn_Icc.add
        ((hmul_int _ hI_cd 1 _ hP2c).div_const p.tauT)
      rw [(hP_int t ht).2.1, ← Real.norm_eq_abs, norm_neg]
      refine (intervalIntegral.norm_integral_le_integral_norm ht.2).trans
        (intervalIntegral.integral_mono_on ht.2 (intervalIntegrable_Icc_sub ht.1 ht.2 le_rfl
          hg1).norm hi_u fun s _ ↦ ?_)
      have ha := abs_add_le (P s 1 / p.tauI) (deriv (responseI p) (V_star s 1) * P s 2 / p.tauT)
      have hm := mul_le_mul_of_nonneg_right (hI_d (V_star s 1)) (abs_nonneg (P s 2))
      rw [Real.norm_eq_abs]; rw [hpI, hpT, div_one, div_one] at ha ⊢
      rw [abs_mul] at ha; dsimp only [u]; linarith [abs_nonneg (P s 2)]
    have h2_le : |P t 2| ≤ 1 + (∫ s in t..obj.tf, u s) + ∫ _ in t..obj.tf, (24 : ℝ) := by
      have hg2 := ((hP2c.div_const p.tauT).integrableOn_Icc.sub ((hmul_int _ hT_cd 2 _
        hP1c).div_const p.tauI)).add ((projN 2).continuous.comp_continuousOn
        hV_cont).integrableOn_Icc; have hint_2 : |∫ s in t..obj.tf, (P s 2 / p.tauT -
          deriv (responseT p) (V_star s 2) * P s 1 / p.tauI + V_star s 2)| ≤
          (∫ s in t..obj.tf, u s) + ∫ _ in t..obj.tf, (24 : ℝ) := by
        rw [← intervalIntegral.integral_add hi_u intervalIntegrable_const, ← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_integral_norm ht.2).trans
          (intervalIntegral.integral_mono_on ht.2 (intervalIntegrable_Icc_sub ht.1 ht.2 le_rfl
            hg2).norm (hi_u.add intervalIntegrable_const) fun s hsm ↦ ?_)
        have hV2 : |V_star s 2| ≤ 24 := have hs' := ⟨ht.1.trans hsm.1, hsm.2⟩
          abs_le.mpr ⟨by linarith [(hV2_bound hs').1], (hV2_bound hs').2⟩
        have ha := abs_add_le (P s 2 - deriv (responseT p) (V_star s 2) * P s 1) (V_star s 2)
        have hb := abs_sub (P s 2) (deriv (responseT p) (V_star s 2) * P s 1)
        have hm := mul_le_mul_of_nonneg_right (hT_d (V_star s 2)) (abs_nonneg (P s 1))
        rw [abs_mul] at hb; rw [Real.norm_eq_abs, hpT, hpI, div_one, div_one]
        dsimp only [u]; linarith [abs_nonneg (P s 1)]
      have hsub : P t 2 = -1 - ∫ s in t..obj.tf,
          (P s 2 / p.tauT - deriv (responseT p) (V_star s 2) * P s 1 / p.tauI + V_star s 2) := by
        simpa [obj] using (hP_int t ht).2.2
      have htri := abs_sub (-1) (∫ s in t..obj.tf,
        (P s 2 / p.tauT - deriv (responseT p) (V_star s 2) * P s 1 / p.tauI + V_star s 2))
      rw [← hsub, abs_neg, abs_one] at htri; linarith
    have h2u : ∫ s in t..obj.tf, (2 : ℝ) * u s = 2 * ∫ s in t..obj.tf, u s :=
      intervalIntegral.integral_const_mul 2 u
    dsimp only [u]; linarith [hint_c ht (by norm_num : (0 : ℝ) ≤ 24)]
  have hP1_bd {t : ℝ} (ht : t ∈ Icc 0 obj.tf) : |P t 1| < 225 := by
    have hu_le := hgron t ht; have hexp2 := (Real.exp_le_exp.mpr
      (hint_c ht zero_le_two)).trans_lt (show Real.exp 2 < 9 by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith [Real.exp_one_lt_three, Real.exp_pos 1])
    dsimp only [u] at hu_le; linarith [abs_nonneg (P t 2)]
  have hfinal : obj.dSMax < p.tauT * obj.Q := by norm_num [obj, p]
  have hKQ : p.tauT * obj.Q < (4 : ℝ) := by norm_num [obj, p]
  have hKexp : (p.tauT * obj.Q * Real.exp (obj.tf / p.tauT) - obj.dSMin) /
      (Real.exp (obj.tf / p.tauT) - 1) < (4 : ℝ) := by
    simp only [obj, p, div_one]; rw [div_lt_iff₀ (by linarith [Real.exp_one_gt_two])]
    linarith [Real.exp_one_gt_two]
  have hKu : ∀ᵐ t ∂volume.restrict (Icc 0 obj.tf), (4 : ℝ) < p.tauT * V_star t 2 -
      (p.tauT / p.tauI) * deriv (responseT p) (V_star t 2) * P t 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hV2 : 16 ≤ V_star t 2 := (hV2_bound ht).1
    have hmul : |deriv (responseT p) (V_star t 2) * P t 1| ≤ 225 / 100 := by
      rw [abs_mul]; have := mul_le_mul_of_nonneg_right (hT_d (V_star t 2)) (abs_nonneg (P t 1))
      have := mul_le_mul_of_nonneg_left (hP1_bd ht).le (by norm_num : (0 : ℝ) ≤ 1 / 100); linarith
    have hle := (abs_le.mp hmul).2; simp only [p, one_mul, div_one]; linarith
  obtain ⟨t_star, hts_ioo, hPT_ts, hth_lt, hts_uniq, hae_min, hae_max, _⟩ :=
    bangBang_optimalControl_unique_switching p hE hI hT hE_cd hI_cd hT_cd obj hfinal v₀ xs_star
      hxs_star hopt hE_zero hKQ hKexp hKu
  exact ⟨p, hp, KE, KI, KT, hE, hI, hT, hE_cd, hI_cd, hT_cd, obj, hobj, v₀, xs_star, hxs_star, 4,
    t_star, by norm_num [obj], hfinal, hKQ, hKexp, hKu, hE_zero, hopt, hts_ioo, hPT_ts, hth_lt,
    hts_uniq, hae_min, hae_max⟩

end SwitchingUniqueness

end Papers.arxiv_2501_14821
