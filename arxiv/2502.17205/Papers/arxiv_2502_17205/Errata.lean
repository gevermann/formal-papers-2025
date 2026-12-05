module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, Christian Rohde, "A
   hyperbolic model for two-layer thin film flow with a perfectly soluble anti-surfactant",
   arXiv:2502.17205, https://arxiv.org/abs/2502.17205, DOI: https://doi.org/10.1137/25m1736992.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17205.HyperbolicSystem
public import Papers.arxiv_2502_17205.RiemannInvariants
public import Papers.arxiv_2502_17205.EntropyPairs
public import Papers.arxiv_2502_17205.ConvexEntropyDefs
public import Papers.arxiv_2502_17205.ConvexEntropyRQuad
public import Papers.arxiv_2502_17205.ConvexEntropyPair
public import Papers.arxiv_2502_17205.RiemannCase1
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Source Discrepancies and Counterexamples (`arXiv:2502.17205v2`)

Formal machine-checked counterexamples and exact comparisons documenting mathematical
discrepancies in `main.tex` (`arXiv:2502.17205v2`, DOI
10.1137/25m1736992), all proved under standard Lean axioms; see `## Formalization Notes` in
`Papers/arxiv_2502_17205/README.md` (see `ErrataThinFilm.lean` for item 9, `eq: 2.4d`):

1. `main.tex:995` (`GL`): printed $\nabla \lambda_2 \cdot \mathbf{r}_2 = 3fb$ and
   $\nabla \lambda_4 \cdot \mathbf{r}_4 = 3gq$ vs. exact
   $\frac{3(fb - 3gq)}{4q} < 0$ and $3g$ (`erratum_eq_GL_eigenval_grad_dot`).
2. `main.tex:1056` (`lemma` proof): printed $\partial_b w_4 = f / (bq)^{1/4}$ vs. exact
   $f / (gq)^{1/4}$ (`erratum_lemma_grad_riemannInv4`).
3. `main.tex:1082–1083` (`theo1`, `eq:entropyclass`): printed flux $Q$ missing `1/2` on
   $(fb)^{3/2}\mu$ and using $(fb + gq)$ instead of $(fb + gq/2)$ on $\sqrt{gq}\nu$
   (`erratum_theo1_printed_flux_not_entropyPair`).
4. `main.tex:1120` (`Entropytheorem`): printed $\bar Q$ using $g^{5/2}\sqrt{q}$ instead of
   $g^{3/2}/\sqrt{q}$ (`erratum_entropyTheorem_printed_flux_not_entropyPair`).
5. `main.tex:1128–1129` (`Entropytheorem` proof): printed $(0,1)/(1,0)$ Hessian entry missing
   $f^2$ in $3f^2\sqrt{fb}$ (`erratum_hessian_01_10`), while the remaining 14 entries agree on
   $\mathcal{U}$ (`hessian_other_entries_match`).
6. `main.tex:1134–1137` (`Entropytheorem` proof): printed scalar quadratic forms
   $\mathbf{r}_k^\top H_{\bar E} \mathbf{r}_k$ differ from exact values
   (`erratum_quadratic_forms_r1_r4`).
7. `main.tex:1328–1330` (Section 5.2.1, `subsubsec: 5.1.1`): false sufficiency of
   $f_L b_L \le f_R b_R < g_L q_L$ for $F_1(g_{\min}) < 0$ and $F_1(g_L) > 0$
   (`erratum_case1_root_sufficiency`, `erratum_case1_gL_non_strict`).
8. `main.tex:1456` (Section 6.1): numerical test right state violating $fb < gq$
   (`erratum_sec61_rightState_not_inStateSpace`).
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17205

open Matrix

private lemma inStateSpace_witness_2357 : InStateSpace (mkState 2 3 5 7) := by
  rw [inStateSpace_mkState_iff]; norm_num

private lemma not_entropyPair_of_update_diff {E Qprinted Qtrue : State → ℝ}
    (hTrue : IsEntropyPair E Qtrue) {U : State} (hU : InStateSpace U) {c : ℝ} (hc : c ≠ 0)
    (hdiff : HasDerivAt (fun t : ℝ ↦ Qprinted (Function.update U 0 t) -
      Qtrue (Function.update U 0 t)) c (U 0)) :
    ¬ IsEntropyPair E Qprinted := by
  intro hPrinted
  obtain ⟨dE1, dQ1, hE1, hQ1, hc1⟩ := (isEntropyPair_iff _ _).mp hTrue U hU
  obtain ⟨dE2, dQ2, hE2, hQ2, hc2⟩ := (isEntropyPair_iff _ _).mp hPrinted U hU
  have hdE : dE1 = dE2 := dotCLM_injective (hE1.unique hE2)
  have hdQ : dQ1 = dQ2 := by rw [← hc1, ← hc2, hdE]
  have hu : HasDerivAt (fun t : ℝ ↦ Function.update U 0 t) (Pi.single 0 1) (U 0) := by
    rw [show (fun t : ℝ ↦ Function.update U 0 t) =
        fun t ↦ U + (t - U 0) • Pi.single 0 (1 : ℝ) by
      funext t; ext i; by_cases hi : i = 0 <;> simp [hi]]
    simpa using (((hasDerivAt_id (U 0)).sub_const (U 0)).smul_const _).const_add U
  have hQ1' : HasDerivAt (fun t : ℝ ↦ Qtrue (Function.update U 0 t))
      (dotCLM dQ1 (Pi.single 0 1)) (U 0) := by
    simpa only [Function.comp_def] using
      (show HasFDerivAt Qtrue (dotCLM dQ1) (Function.update U 0 (U 0)) by
        rwa [Function.update_eq_self]).comp_hasDerivAt (U 0) hu
  have hQ2' : HasDerivAt (fun t : ℝ ↦ Qprinted (Function.update U 0 t))
      (dotCLM dQ1 (Pi.single 0 1)) (U 0) := by
    rw [hdQ]
    simpa only [Function.comp_def] using
      (show HasFDerivAt Qprinted (dotCLM dQ2) (Function.update U 0 (U 0)) by
        rwa [Function.update_eq_self]).comp_hasDerivAt (U 0) hu
  have hzero : HasDerivAt (fun t : ℝ ↦ Qprinted (Function.update U 0 t) -
      Qtrue (Function.update U 0 t)) 0 (U 0) := by
    simpa only [sub_self] using hQ2'.fun_sub hQ1'
  exact hc (hdiff.unique hzero)

/-! ### 1. Genuine nonlinearity formulas (`main.tex:995`, `GL`) -/

/-- Counterexample to `main.tex:995` (`GL`): on all $\mathbf{U} \in \mathcal{U}$,
$\nabla \lambda_2 \cdot \mathbf{r}_2 < 0 < 3 f b$, and whenever $q \ne 1$,
$\nabla \lambda_4 \cdot \mathbf{r}_4 = 3 g \ne 3 g q$ (in particular at $(1, 1, 2, 2)^\top$). -/
theorem erratum_eq_GL_eigenval_grad_dot :
    (∀ U : State, InStateSpace U →
      dotProduct (gradEigenval2 U) (rightEigenvector2 U) ≠ 3 * U 0 * U 1) ∧
    (∃ U : State, InStateSpace U ∧
      dotProduct (gradEigenval2 U) (rightEigenvector2 U) ≠ 3 * U 0 * U 1 ∧
      dotProduct (gradEigenval4 U) (rightEigenvector4 U) ≠ 3 * U 2 * U 3) := by
  refine ⟨fun U hU ↦ ?_, mkState 1 1 2 2, witness_inStateSpace, ?_⟩
  · have hU' := (inStateSpace_iff _).mp hU
    have hfb : 0 < U 0 * U 1 := mul_pos hU'.1 hU'.2.1
    linarith [(gradEigenval2_dot_r2 hU).2]
  · refine ⟨by
      have h := (gradEigenval2_dot_r2 witness_inStateSpace).1
      norm_num [mkState_zero, mkState_one, mkState_two, mkState_three] at h ⊢; linarith, ?_⟩
    have h := (gradEigenval4_dot_r4 witness_inStateSpace).1
    norm_num [mkState_two, mkState_three] at h ⊢; linarith

/-! ### 2. Fourth Riemann invariant gradient (`main.tex:1056`, `lemma` proof) -/

/-- Counterexample to `main.tex:1056`: at $\mathbf{U} = (2, 3, 5, 7)^\top \in \mathcal{U}$,
$(\nabla w_4)_1 = f / (gq)^{1/4} \ne f / (bq)^{1/4}$. -/
theorem erratum_lemma_grad_riemannInv4 :
    ∃ U : State, InStateSpace U ∧ gradRiemannInv4 U 1 ≠ U 0 / (U 1 * U 3) ^ (1 / 4 : ℝ) := by
  refine ⟨mkState 2 3 5 7, inStateSpace_witness_2357, ?_⟩
  simp only [gradRiemannInv4_apply, mkState_zero, mkState_one, mkState_two, mkState_three]
  intro heq
  have hlt : ((3 : ℝ) * 7) ^ (1 / 4 : ℝ) < (5 * 7) ^ (1 / 4 : ℝ) :=
    Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  have hdiv : (2 : ℝ) / (5 * 7) ^ (1 / 4 : ℝ) < 2 / (3 * 7) ^ (1 / 4 : ℝ) :=
    div_lt_div_of_pos_left (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _) hlt
  exact hdiv.ne heq

/-! ### 3. General entropy-flux formula (`main.tex:1082–1083`, `theo1` / `eq:entropyclass`) -/

/-- Verbatim printed entropy-flux formula from `main.tex:1082–1083` (`eq:entropyclass`), which omits
the `1/2` factor on $(fb)^{3/2}\mu$ and prints $(fb + gq)$ rather than $(fb + gq/2)$ on
$\sqrt{gq}\nu$. -/
def printedFamilyEntropyFlux (psi muTilde nuTilde : ℝ → ℝ) (U : State) : ℝ :=
  psi (U 0 * U 1) +
    (U 0 * U 1) ^ (3 / 2 : ℝ) * muTilde (U 1 / Real.sqrt (U 0 * U 1)) +
    Real.sqrt (U 2 * U 3) * nuTilde (U 3 / Real.sqrt (U 2 * U 3)) * (U 0 * U 1 + U 2 * U 3) -
    Real.log ((U 0 * U 1 + U 2 * U 3) ^ (3 / 2 : ℝ)) -
    (U 0 * U 1) / (2 * (U 0 * U 1 + U 2 * U 3))

/-- Counterexample to `main.tex:1082–1083`: for $\rho = \psi = 0$ and $\mu = \nu = 1$ in
$C^1(0, \infty)$ (satisfying $\psi' = \frac{3}{2}w\rho'$), the verbatim printed formula
`printedFamilyEntropyFlux` fails `IsEntropyPair` on $\mathcal{U}$. -/
theorem erratum_theo1_printed_flux_not_entropyPair :
    ¬ IsEntropyPair
      (familyEntropySqrt (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1))
      (printedFamilyEntropyFlux (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1)) := by
  let U := mkState 1 1 2 2
  have htrue : IsEntropyPair
      (familyEntropySqrt (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1))
      (familyEntropyFlux (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1)) := by
    have hfam := familyEntropy_isEntropyPair (rho := fun _ ↦ 0) (psi := fun _ ↦ 0)
      (mu := fun _ ↦ 1) (nu := fun _ ↦ 1)
      (fun _ _ ↦ differentiableAt_const _)
      (fun x _ ↦ by simp only [deriv_const']; simpa using hasDerivAt_const x (0 : ℝ))
      (fun _ _ ↦ differentiableAt_const _) (fun _ _ ↦ differentiableAt_const _)
    rw [isEntropyPair_iff] at hfam ⊢; intro V hV
    obtain ⟨dE, dQ, hE, hQ, hc⟩ := hfam V hV
    refine ⟨dE, dQ, hE.congr_of_eventuallyEq ?_, hQ, hc⟩
    filter_upwards [isOpen_inStateSpace.mem_nhds hV] with W hW
    have hW' := (inStateSpace_iff _).mp hW
    exact (familyEntropy_reparameterization (rho := fun _ ↦ 0) (psi := fun _ ↦ 0)
      (mu := fun _ ↦ 1) (nu := fun _ ↦ 1) (muTilde := fun _ ↦ 1) (nuTilde := fun _ ↦ 1)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hW'.1 hW'.2.1 hW'.2.2.1 hW'.2.2.2.1).1
  have hsqrt : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (t * Real.sqrt t) + 4) (3 / 4 : ℝ) 1 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t * Real.sqrt t)
        (1 * Real.sqrt 1 + 1 * (1 / (2 * Real.sqrt 1))) 1 :=
      (hasDerivAt_id (1 : ℝ)).fun_mul (Real.hasDerivAt_sqrt one_ne_zero)
    refine ((h1.const_mul (1 / 2 : ℝ)).add_const 4).congr_deriv ?_
    norm_num
  have hdiff : HasDerivAt (fun t : ℝ ↦
      printedFamilyEntropyFlux (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) (Function.update U 0 t) -
      familyEntropyFlux (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) (Function.update U 0 t))
      (3 / 4 : ℝ) (U 0) := by
    rw [show U 0 = 1 by simp [U]]
    refine hsqrt.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds one_pos] with t (ht : 0 < t)
    simp only [printedFamilyEntropyFlux, familyEntropyFlux_def, U, mkState_one,
      mkState_two, mkState_three, Function.update_self, Function.update_of_ne, Fin.reduceEq,
      ne_eq, not_false_eq_true, mul_one, zero_add]
    have h32 : t ^ (3 / 2 : ℝ) = t * Real.sqrt t := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have h4 : (2 : ℝ) * 2 = 2 ^ 2 := by norm_num
    rw [Real.log_rpow (by positivity), h32, h4, Real.sqrt_sq (by norm_num)]
    ring
  exact not_entropyPair_of_update_diff htrue witness_inStateSpace (by norm_num) hdiff

/-! ### 4. Convex entropy flux (`main.tex:1120`, `Entropytheorem`) -/

/-- Verbatim printed convex entropy flux $\bar Q$ from `main.tex:1120`, which prints
$g^{5/2}\sqrt{q}$ instead of $g^{3/2}/\sqrt{q}$. -/
def printedConvexEntropyFlux (U : State) : ℝ :=
  -(3 / 2 : ℝ) * Real.log (U 0 * U 1 * (U 0 * U 1 + U 2 * U 3)) +
    (1 / 2 : ℝ) * U 0 ^ (5 / 2 : ℝ) * Real.sqrt (U 1) -
    (U 0 * U 1) / (2 * (U 0 * U 1 + U 2 * U 3)) +
    U 2 ^ (5 / 2 : ℝ) * Real.sqrt (U 3) * (U 0 * U 1 + (1 / 2 : ℝ) * (U 2 * U 3))

/-- Counterexample to `main.tex:1120`: $(\bar E, \bar Q_{\mathrm{printed}})$ fails
`IsEntropyPair` on $\mathcal{U}$. -/
theorem erratum_entropyTheorem_printed_flux_not_entropyPair :
    ¬ IsEntropyPair convexEntropy printedConvexEntropyFlux := by
  let U := mkState 1 1 2 2
  have hlin : HasDerivAt (fun t : ℝ ↦ 6 * (t + 2)) 6 1 := by
    simpa using (((hasDerivAt_id (1 : ℝ)).add_const 2).const_mul (6 : ℝ))
  have hdiff : HasDerivAt (fun t : ℝ ↦
      printedConvexEntropyFlux (Function.update U 0 t) -
      convexEntropyFlux (Function.update U 0 t)) 6 (U 0) := by
    rw [show U 0 = 1 by simp [U]]
    refine hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [printedConvexEntropyFlux, convexEntropyFlux_def, U, mkState_one,
      mkState_two, mkState_three, Function.update_self, Function.update_of_ne, Fin.reduceEq,
      ne_eq, not_false_eq_true, mul_one]
    have h25 : (2 : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt 2 = 8 := by
      rw [show (5 / 2 : ℝ) = (2 : ℕ) + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_natCast, ← Real.sqrt_eq_rpow, mul_assoc, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have h23 : (2 : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt 2 = 2 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
        ← Real.sqrt_eq_rpow]
      have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp
    rw [h25, h23]
    ring
  exact not_entropyPair_of_update_diff convexEntropy_isEntropyPair witness_inStateSpace
    (by norm_num) hdiff

/-! ### 5. Hessian matrix of $\bar E$ (`main.tex:1128–1129`, `Entropytheorem` proof) -/

/-- Verbatim printed Hessian matrix of $\bar E$ from `main.tex:1128–1129`, which omits the factor
$f^2$ in $3 f^2 \sqrt{fb}$ in entries `(0, 1)` and `(1, 0)`. -/
def printedConvexEntropyHessian (U : State) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    let f := U 0; let b := U 1; let g := U 2; let q := U 3; let s := f * b + g * q
    match i, j with
    | 0, 0 => 2 * b ^ 2 / s ^ 3 + (8 + 3 * f ^ 2 * Real.sqrt (f * b)) / (4 * b * f ^ 3)
    | 0, 1 | 1, 0 =>
      (4 - 3 * Real.sqrt (f * b)) / (4 * b ^ 2 * f ^ 2) + (b * f - g * q) / s ^ 3
    | 0, 2 | 2, 0 => 2 * b * q / s ^ 3
    | 0, 3 | 3, 0 => 2 * b * g / s ^ 3
    | 1, 1 => 2 * f ^ 2 / s ^ 3 + (8 + 3 * f ^ 2 * Real.sqrt (f * b)) / (4 * b ^ 3 * f)
    | 1, 2 | 2, 1 => 2 * f * q / s ^ 3
    | 1, 3 | 3, 1 => 2 * f * g / s ^ 3
    | 2, 2 => 2 * q ^ 2 / s ^ 3 + 3 / (4 * Real.sqrt (g * q))
    | 2, 3 | 3, 2 => (g * q - b * f) / s ^ 3 - 3 * Real.sqrt g / (4 * q ^ (3 / 2 : ℝ))
    | 3, 3 => 2 * g ^ 2 / s ^ 3 + 3 * g ^ (3 / 2 : ℝ) / (4 * q ^ (5 / 2 : ℝ))

/-- Counterexample to `main.tex:1128–1129`: at $\mathbf{U} = (2, 3, 5, 7)^\top \in \mathcal{U}$,
the printed `(0, 1)` and `(1, 0)` entries differ from the true Hessian `convexEntropyHessian`. -/
theorem erratum_hessian_01_10 :
    ∃ U : State, InStateSpace U ∧
      convexEntropyHessian U 0 1 ≠ printedConvexEntropyHessian U 0 1 ∧
      convexEntropyHessian U 1 0 ≠ printedConvexEntropyHessian U 1 0 := by
  refine ⟨mkState 2 3 5 7, inStateSpace_witness_2357, ?_⟩
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hne : convexEntropyHessian (mkState 2 3 5 7) 0 1 ≠
      printedConvexEntropyHessian (mkState 2 3 5 7) 0 1 := by
    simp only [convexEntropyHessian_apply, printedConvexEntropyHessian, Matrix.of_apply,
      mkState_zero, mkState_one, mkState_two, mkState_three]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    intro heq
    have h0 : Real.sqrt 2 * Real.sqrt 3 = 0 := by
      have h1 : (1 / (2 ^ 2 * 3 ^ 2) - 3 * Real.sqrt 2 / (4 * 3 * Real.sqrt 3) +
            (2 * 3 - 5 * 7) / (2 * 3 + 5 * 7) ^ 3) -
          ((4 - 3 * (Real.sqrt 2 * Real.sqrt 3)) / (4 * 3 ^ 2 * 2 ^ 2) +
            (3 * 2 - 5 * 7) / (2 * 3 + 5 * 7) ^ 3) = 0 := sub_eq_zero.mpr heq
      have h2 : (1 / (2 ^ 2 * 3 ^ 2) - 3 * Real.sqrt 2 / (4 * 3 * Real.sqrt 3) +
            (2 * 3 - 5 * 7) / (2 * 3 + 5 * 7) ^ 3) -
          ((4 - 3 * (Real.sqrt 2 * Real.sqrt 3)) / (4 * 3 ^ 2 * 2 ^ 2) +
            (3 * 2 - 5 * 7) / (2 * 3 + 5 * 7) ^ 3) =
          -(Real.sqrt 2 * Real.sqrt 3) / 16 := by
        field_simp [hs3.ne']
        ring_nf
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        ring
      linarith [h1, h2]
    exact (mul_pos hs2 hs3).ne' h0
  exact ⟨hne, by simpa [convexEntropyHessian_apply, printedConvexEntropyHessian] using hne⟩

/-- All 14 entries of `printedConvexEntropyHessian` other than `(0, 1)` and `(1, 0)` agree with
`convexEntropyHessian` on $\mathcal{U}$. -/
theorem hessian_other_entries_match {U : State} (hU : InStateSpace U) (i j : Fin 4)
    (h01 : ¬ (i = 0 ∧ j = 1)) (h10 : ¬ (i = 1 ∧ j = 0)) :
    convexEntropyHessian U i j = printedConvexEntropyHessian U i j := by
  rcases (inStateSpace_iff _).mp hU with ⟨hf, hb, hg, hq, _⟩
  have hs0 : U 0 * U 1 + U 2 * U 3 ≠ 0 := by positivity
  have hs1 : U 1 * U 0 + U 2 * U 3 ≠ 0 := by positivity
  have hsf := (Real.sqrt_pos.mpr hf).ne'; have hsb := (Real.sqrt_pos.mpr hb).ne'
  have hr32 : ∀ {x : ℝ}, 0 ≤ x → x ^ (3 / 2 : ℝ) = x * Real.sqrt x := fun {x} hx ↦ by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add_of_nonneg hx zero_le_one
      (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]
  have hr52 : ∀ {x : ℝ}, 0 ≤ x → x ^ (5 / 2 : ℝ) = x ^ 2 * Real.sqrt x := fun {x} hx ↦ by
    rw [show (5 / 2 : ℝ) = (2 : ℕ) + 1 / 2 by norm_num, Real.rpow_add_of_nonneg hx (by norm_num)
      (by norm_num), Real.rpow_natCast, Real.sqrt_eq_rpow]
  fin_cases i <;> fin_cases j
  · simp only [convexEntropyHessian_apply, printedConvexEntropyHessian, Matrix.of_apply]
    rw [Real.sqrt_mul hf.le]; field_simp [hf.ne', hb.ne', hs0, hsf, hsb]; ring_nf
    simp only [Real.sq_sqrt hf.le, Real.sq_sqrt hb.le]; ring
  · exact absurd ⟨rfl, rfl⟩ h01
  · simp [convexEntropyHessian_apply, printedConvexEntropyHessian, mul_comm]
  · simp [convexEntropyHessian_apply, printedConvexEntropyHessian, mul_comm]
  · exact absurd ⟨rfl, rfl⟩ h10
  · simp only [convexEntropyHessian_apply, printedConvexEntropyHessian, Matrix.of_apply]
    rw [Real.sqrt_mul hf.le]; field_simp [hf.ne', hb.ne', hs0, hsf, hsb]; ring_nf
    simp only [Real.sq_sqrt hb.le]; ring
  · simp [convexEntropyHessian_apply, printedConvexEntropyHessian, mul_comm]
  · simp [convexEntropyHessian_apply, printedConvexEntropyHessian, mul_comm]
  · simp [convexEntropyHessian_apply, printedConvexEntropyHessian, mul_comm]
  · simp [convexEntropyHessian_apply, printedConvexEntropyHessian, mul_comm]
  · simp only [convexEntropyHessian_apply, printedConvexEntropyHessian, Matrix.of_apply]
    rw [Real.sqrt_mul hg.le]; ring
  · simp only [convexEntropyHessian_apply, printedConvexEntropyHessian, Matrix.of_apply]
    rw [hr32 hq.le]; ring_nf
  · simp [convexEntropyHessian_apply, printedConvexEntropyHessian, mul_comm]
  · simp [convexEntropyHessian_apply, printedConvexEntropyHessian, mul_comm]
  · simp only [convexEntropyHessian_apply, printedConvexEntropyHessian, Matrix.of_apply]
    rw [hr32 hq.le]; ring_nf
  · simp only [convexEntropyHessian_apply, printedConvexEntropyHessian, Matrix.of_apply]
    rw [hr32 hg.le, hr52 hq.le]; ring_nf

/-! ### 6. Quadratic forms $\mathbf{r}_k^\top H_{\bar E} \mathbf{r}_k$ (`main.tex:1134–1137`) -/

/-- Counterexample to `main.tex:1134–1137`: at $\mathbf{U} = (2, 3, 5, 7)^\top \in \mathcal{U}$,
all four printed formulas for $\mathbf{r}_k^\top H_{\bar E} \mathbf{r}_k$ differ from the exact
values proved in `r1_hessian_r1_pos`–`r4_hessian_r4_pos`. -/
theorem erratum_quadratic_forms_r1_r4 :
    ∃ U : State, InStateSpace U ∧
      dotProduct (rightEigenvector1 U) (convexEntropyHessian U *ᵥ rightEigenvector1 U) ≠
        3 * U 0 ^ (3 / 2 : ℝ) / Real.sqrt (U 1) + 2 * U 1 * U 0 / (U 1 * U 0 + U 2 * U 3) ^ 2 +
          2 / (U 1 * U 0) ∧
      dotProduct (rightEigenvector2 U) (convexEntropyHessian U *ᵥ rightEigenvector2 U) ≠
        6 * (3 * U 2 ^ 2 * U 3 ^ 2 + 2 * U 1 * U 0 * (U 2 * U 3 - U 0 * U 1)) /
          (U 1 ^ 3 * U 0 ^ 3 * (3 * U 2 * U 3 - U 0 * U 1) * (U 1 * U 0 + U 2 * U 3)) ∧
      dotProduct (rightEigenvector3 U) (convexEntropyHessian U *ᵥ rightEigenvector3 U) ≠
        2 * U 2 * U 3 / (U 1 * U 0 + U 2 * U 3) ^ 2 + 3 * U 2 ^ (3 / 2 : ℝ) / Real.sqrt (U 3) ∧
      dotProduct (rightEigenvector4 U) (convexEntropyHessian U *ᵥ rightEigenvector4 U) ≠
        2 * U 2 * U 3 * (3 * U 2 * U 3 - U 1 * U 0) / (U 1 * U 0 + U 2 * U 3) ^ 3 := by
  let U := mkState 2 3 5 7
  have hU := inStateSpace_witness_2357
  refine ⟨U, hU, ?_, ?_, ?_, ?_⟩
  · rw [(r1_hessian_r1_pos hU).1]
    have h2 : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
        Real.sqrt_eq_rpow]
    have h3 : (3 : ℝ) ^ (5 / 2 : ℝ) = 9 * Real.sqrt 3 := by
      rw [show (5 / 2 : ℝ) = (2 : ℕ) + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_natCast, Real.sqrt_eq_rpow]; norm_num
    simp only [U, mkState_zero, mkState_one, mkState_two, mkState_three, h2, h3]
    have hpos : 3 * (2 * Real.sqrt 2) / (9 * Real.sqrt 3) + 2 * 2 / (3 * (2 * 3 + 5 * 7) ^ 2) +
          2 / (3 ^ 3 * 2) <
        3 * (2 * Real.sqrt 2) / Real.sqrt 3 + 2 * 3 * 2 / (3 * 2 + 5 * 7) ^ 2 + 2 / (3 * 2) := by
      have hs : 0 < Real.sqrt 2 / Real.sqrt 3 := div_pos (Real.sqrt_pos.mpr (by norm_num))
        (Real.sqrt_pos.mpr (by norm_num))
      nlinarith [show 3 * (2 * Real.sqrt 2) / (9 * Real.sqrt 3) =
          (2 / 3 : ℝ) * (Real.sqrt 2 / Real.sqrt 3) by ring,
        show 3 * (2 * Real.sqrt 2) / Real.sqrt 3 =
          6 * (Real.sqrt 2 / Real.sqrt 3) by ring]
    exact hpos.ne
  · rw [(r2_hessian_r2_pos hU).1]
    simp only [U, mkState_zero, mkState_one, mkState_two, mkState_three]; norm_num
  · rw [(r3_hessian_r3_pos hU).1]
    have h5 : (5 : ℝ) ^ (3 / 2 : ℝ) = 5 * Real.sqrt 5 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
        Real.sqrt_eq_rpow]
    have h7 : (7 : ℝ) ^ (5 / 2 : ℝ) = 49 * Real.sqrt 7 := by
      rw [show (5 / 2 : ℝ) = (2 : ℕ) + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_natCast, Real.sqrt_eq_rpow]; norm_num
    simp only [U, mkState_zero, mkState_one, mkState_two, mkState_three, h5, h7]
    have hpos : 2 * 5 / (7 * (2 * 3 + 5 * 7) ^ 2) + 3 * (5 * Real.sqrt 5) / (49 * Real.sqrt 7) <
        2 * 5 * 7 / (3 * 2 + 5 * 7) ^ 2 + 3 * (5 * Real.sqrt 5) / Real.sqrt 7 := by
      have hs : 0 < Real.sqrt 5 / Real.sqrt 7 := div_pos (Real.sqrt_pos.mpr (by norm_num))
        (Real.sqrt_pos.mpr (by norm_num))
      nlinarith [show 3 * (5 * Real.sqrt 5) / (49 * Real.sqrt 7) =
          (15 / 49 : ℝ) * (Real.sqrt 5 / Real.sqrt 7) by ring,
        show 3 * (5 * Real.sqrt 5) / Real.sqrt 7 =
          15 * (Real.sqrt 5 / Real.sqrt 7) by ring]
    exact hpos.ne
  · rw [(r4_hessian_r4_pos hU).1]
    simp only [U, mkState_zero, mkState_one, mkState_two, mkState_three]; norm_num

/-! ### 7. Case 1 root sufficiency & interval claim (`main.tex:1328–1330`, `subsubsec: 5.1.1`) -/

/-- The condition $f_L b_L \le f_R b_R < g_L q_L$ on $\mathbf{U}_L, \mathbf{U}_R \in \mathcal{U}$
from `main.tex:1328–1330` (Section 5.2.1, `subsubsec: 5.1.1`) does not imply $F_1(g_{\min}) < 0$
or the existence of an admissible $R_2$ state in $\mathcal{U}$; witness
$\mathbf{U}_L = (1, 1, 2, 2)^\top$, $\mathbf{U}_R = (2, 3/2, 5, 5)^\top$. -/
theorem erratum_case1_root_sufficiency :
    ∃ UL UR : State, InStateSpace UL ∧ InStateSpace UR ∧
      UL 0 * UL 1 < UR 0 * UR 1 ∧ UR 0 * UR 1 < UL 2 * UL 3 ∧
      0 < case1Func UL UR (case1GMin UL) ∧ ¬ Case1Admissible UL UR ∧
      ¬ ∃ gM : ℝ, InStateSpace (riemannUMStar UL UR gM) ∧
        InRarefaction2Curve (riemannULStar UL UR) (riemannUMStar UL UR gM) := by
  let UL := mkState 1 1 2 2; let UR := mkState 2 (3 / 2) 5 5
  have hUL : InStateSpace UL := witness_inStateSpace
  have hUR : InStateSpace UR := by rw [inStateSpace_mkState_iff]; norm_num
  have hnot_adm : ¬ Case1Admissible UL UR := by
    have h44 : (4 : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt 2 := by
      nth_rw 1 [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show ((2 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    have h16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num
    have h3 : (3 : ℝ) ^ (3 / 4 : ℝ) = (27 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num
    have hpow : 2 < (27 : ℝ) ^ (1 / 4 : ℝ) :=
      h16 ▸ Real.rpow_lt_rpow (by norm_num) (by norm_num : (16 : ℝ) < 27) (by norm_num)
    have hs2_gt : (5 / 4 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h54 : (5 : ℝ) / Real.sqrt 2 < 4 := by
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
    rw [case1Admissible_iff, riemannInv4_apply]
    simp only [UL, UR, mkState_zero, mkState_one, mkState_two, mkState_three]
    norm_num [h44, h3]
    linarith
  have hgmin_pos : 0 < case1Func UL UR (case1GMin UL) := by
    have hle : ¬ case1Func UL UR (case1GMin UL) ≤ 0 := by
      rw [case1Func_at_gMin_le_zero hUL]; intro hle'
      apply hnot_adm; rw [case1Admissible_iff]; refine ⟨by norm_num [UL, UR], ?_⟩
      have hnonneg : 0 ≤ riemannInv4 UL / 4 := by
        rw [riemannInv4_apply]
        simp only [UL, mkState_zero, mkState_one, mkState_two, mkState_three]
        norm_num
        positivity
      have hdiv : (UR 0 * UR 1 / 3) ^ (3 / 4 : ℝ) ≤ riemannInv4 UL / 4 := by
        calc (UR 0 * UR 1 / 3) ^ (3 / 4 : ℝ)
            ≤ ((riemannInv4 UL / 4) ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) :=
              Real.rpow_le_rpow (by norm_num [UR]) (by linarith) (by norm_num)
          _ = riemannInv4 UL / 4 := by
              rw [← Real.rpow_mul hnonneg]; norm_num
      have h44 : (4 : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt 2 := by
        nth_rw 1 [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          show ((2 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      have hs2_gt : (5 / 4 : ℝ) < Real.sqrt 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      rw [riemannInv4_apply] at hdiv
      simp only [UL, UR, mkState_zero, mkState_one, mkState_two, mkState_three] at hdiv
      norm_num [h44] at hdiv
      have h54 : (5 : ℝ) / Real.sqrt 2 < 4 := by
        rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
      linarith
    exact lt_of_not_ge hle
  exact ⟨UL, UR, hUL, hUR, by norm_num [UL, UR], by norm_num [UL, UR], hgmin_pos, hnot_adm,
    (case1Admissible_iff_exists_root hUL hUR).not.mp hnot_adm⟩

/-- Counterexample to `main.tex:1328–1330` (Section 5.2.1, `subsubsec: 5.1.1`): for every
$\mathbf{U}_L \in \mathcal{U}$, $[g_L, g_{\min})$ is empty (`case1GMin_lt_gL`), and when
$f_L b_L = f_R b_R$, $F_1(g_L) = 0$ rather than $F_1(g_L) > 0$. -/
theorem erratum_case1_gL_non_strict :
    (∀ UL : State, InStateSpace UL → Set.Ico (UL 2) (case1GMin UL) = ∅) ∧
    (∃ UL UR : State, InStateSpace UL ∧ InStateSpace UR ∧
      UL 0 * UL 1 ≤ UR 0 * UR 1 ∧ case1Func UL UR (UL 2) = 0) :=
  ⟨fun _ hUL ↦ Set.Ico_eq_empty_of_le (case1GMin_lt_gL hUL).le,
   mkState 1 1 2 2, mkState 1 1 2 2, witness_inStateSpace, witness_inStateSpace, le_rfl,
   by rw [case1Func_at_gL witness_inStateSpace]; norm_num⟩

/-! ### 8. Section 6.1 numerical test right state outside $\mathcal{U}$ (`main.tex:1456`) -/

/-- The Section 6.1 right initial state $(1.5, 1.56, 1.7, 0.90)^\top$ (`main.tex:1456`) violates
$f b < g q$ ($2.34 \not< 1.53$) and lies outside $\mathcal{U}$. -/
theorem erratum_sec61_rightState_not_inStateSpace :
    ¬ InStateSpace (mkState (15 / 10) (156 / 100) (17 / 10) (90 / 100)) := by
  rw [inStateSpace_mkState_iff]; norm_num

end Papers.arxiv_2502_17205
