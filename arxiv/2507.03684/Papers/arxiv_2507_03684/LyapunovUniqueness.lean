module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heike Faßbender, Serkan Gugercin, and Till Peters, "Bilinear quadratic output systems and
balanced truncation", arXiv:2507.03684 (v1), https://arxiv.org/abs/2507.03684. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.Matrix.PositiveLyapunov.Basic
public import PaperLib.Analysis.Matrix.PositiveLyapunov.Kraus
public import PaperLib.Analysis.Matrix.PositiveLyapunov.Symmetric
public import Papers.arxiv_2507_03684.BalancedTruncation
public import Papers.arxiv_2507_03684.GramianExistence

import PaperLib.Optimization.Control.Controllability.Gramian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Generalized Lyapunov Uniqueness, System-Level Balancing, and Intended-Domain Witnesses

Formalization of Theorem 4.4, fixed-point partial-sum convergence
(lines 493–497 and 789–793), Remarks 3.6, 3.9, and 3.10, end-to-end
`Papers.arxiv_2507_03684.System` bridges for
Section 6 and Section 7 (input rescaling
and heat-equation output identities), exact kernel column counts, standing-assumption-compliant
errata counterexamples, and a non-degenerate `2 × 2` MIMO BQO witness simultaneously inhabiting
all Gramian existence, uniqueness, positivity, and balanced-truncation hypotheses of Heike
Faßbender, Serkan Gugercin, and Till Peters, *Bilinear quadratic output systems and balanced
truncation* (`arXiv:2507.03684v1`).

## Main declarations

- **Series positivity, fixed-point limits, & Section 3 specializations**:
  `Papers.arxiv_2507_03684.posSemidef_reachGramian`,
  `Papers.arxiv_2507_03684.posSemidef_obsStdGramian`,
  `Papers.arxiv_2507_03684.posSemidef_obsAltGramian`,
  `Papers.arxiv_2507_03684.posSemidef_obsBilinearGramian`,
  `Papers.arxiv_2507_03684.posSemidef_obsPadhiGramian`,
  `Papers.arxiv_2507_03684.obsStdPartialSum_lyapunov_of_isSymmOutput`,
  `Papers.arxiv_2507_03684.tendsto_reachPartialSum`,
  `Papers.arxiv_2507_03684.tendsto_obsStdPartialSum`,
  `Papers.arxiv_2507_03684.obsStdGramian_eq_obsBilinearGramian_of_isBilinear`,
  `Papers.arxiv_2507_03684.obsStdGramian_lyapunov_of_isBilinear`,
  `Papers.arxiv_2507_03684.obsAltGramian_eq_infiniteControllabilityGramian_of_isBilinear`,
  `Papers.arxiv_2507_03684.obsAltGramian_lyapunov_of_isBilinear`,
  `Papers.arxiv_2507_03684.obsAltGramian_eq_obsStdGramian_of_isLQO`,
  `Papers.arxiv_2507_03684.existsUnique_obsAlt_lyapunov`,
  `Papers.arxiv_2507_03684.existsUnique_obsAlt_lyapunov_of_isSymmOutput`.
- **Small-gain bounds & generalized Lyapunov uniqueness (`\label{thm:Layp-exist}`, Theorem 4.4)**:
  `Papers.arxiv_2507_03684.norm_lyapunovInv_comp_kraus_le`,
  `Papers.arxiv_2507_03684.norm_lyapunovInv_comp_kraus_lt_one`,
  `Papers.arxiv_2507_03684.norm_lyapunovTransposeInv_comp_krausTranspose_le`,
  `Papers.arxiv_2507_03684.norm_lyapunovTransposeInv_comp_krausTranspose_lt_one`,
  `Papers.arxiv_2507_03684.existsUnique_reachGramian_lyapunov`,
  `Papers.arxiv_2507_03684.posDef_reachGramian_of_isControllable`,
  `Papers.arxiv_2507_03684.existsUnique_obsStdGramian_lyapunov`,
  `Papers.arxiv_2507_03684.existsUnique_obsStdGramian_lyapunov_of_isSymmOutput`,
  `Papers.arxiv_2507_03684.posDef_obsStdGramian_of_isObservable`.
- **System-level Section 6 & Section 7 results**:
  `Papers.arxiv_2507_03684.System.stateRHS_eq_bqoStateRHS`,
  `Papers.arxiv_2507_03684.System.output_eq_bqoOutput`,
  `Papers.arxiv_2507_03684.isUnreachable_of_ker_reachGramian`,
  `Papers.arxiv_2507_03684.isUnobservableHom_of_ker_obsStdGramian`,
  `Papers.arxiv_2507_03684.obsEnergyFunctional_zero_eq_zero_of_ker_obsStdGramian`,
  `Papers.arxiv_2507_03684.obsEnergyFunctional_zero_eq_zero_of_ker_obsAltGramian`,
  `Papers.arxiv_2507_03684.btReducedSystem`,
  `Papers.arxiv_2507_03684.isSymmOutput_btReducedSystem`,
  `Papers.arxiv_2507_03684.hankelSingularValues_obsAltGramian_le_obsStdGramian`,
  `Papers.arxiv_2507_03684.hankelSingularValues_truncObsAltGramian_le_truncObsStdGramian`,
  `Papers.arxiv_2507_03684.hankelSingularValues_truncObsAltGramian_le_truncObsPadhiGramian`,
  `Papers.arxiv_2507_03684.gammaP_rescaleInput`,
  `Papers.arxiv_2507_03684.exists_rescaleInput_existsReachGramian`,
  `Papers.arxiv_2507_03684.heatAverageOutput_sq_eq`.
- **Column counts, errata counterexamples, & `2 × 2` MIMO witness**:
  `Papers.arxiv_2507_03684.card_iterCol`, `Papers.arxiv_2507_03684.card_barQACol`,
  `Papers.arxiv_2507_03684.card_barQSCol`,
  `Papers.arxiv_2507_03684.barQSCol_three_counterexample`,
  `Papers.arxiv_2507_03684.not_isUnreachable_zero_system_witness`,
  `Papers.arxiv_2507_03684.obsAltGramian_rescaleInput_missing_A_counterexample`,
  `Papers.arxiv_2507_03684.mimoBQOWitness`, `Papers.arxiv_2507_03684.mimoBQOWitness_spec`.

## Source correspondence

Corresponds to `bqo_bt.tex` (`arXiv:2507.03684v1`):
- Lines 434–443, 493–497, 551–567
  (`\label{rem:gen_standard}`, Remark 3.6), and 621–627 (Remarks 3.9–3.10).
- Lines 789–793 (fixed-point convergence of `\hat{P}_\ell` and `\hat{Q}^S_\ell`) and lines
  811–856 (`\label{thm:Layp-exist}`, Theorem 4.4 and Corollary 4.5).
- Lines 969–1044, lines 1065–1083
  (input rescaling), and line 1171 (heat-equation quadratic output).

## Formalization Notes

- `\label{eq:Qisbar}` (Eq. (3.16), line 441): `card_barQSCol` and `barQSCol_three_counterexample`.
- `\label{thm:nullPQ}`(a) (Theorem 6.1(a), line 971): `not_isUnreachable_zero_system_witness`.
- Section 7 rescaled Lyapunov display (line 1079):
  `obsAltGramian_rescaleInput_missing_A_counterexample`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped Kronecker Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2507_03684

/-! ### 1. Positivity, Fixed-Point Convergence, Specializations, and Standard `Q^A` Uniqueness -/

section PositivityAndSection3

private lemma posSemidef_sum_mat {n ι : Type*} (s : Finset ι) (f : ι → Matrix n n ℝ)
    (hf : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma posSemidef_tsum_mat {n : Type*} {f : ℕ → Matrix n n ℝ} (hf : Summable f)
    (hpsd : ∀ i, (f i).PosSemidef) : (∑' i : ℕ, f i).PosSemidef :=
  isClosed_setOfPred_posSemidef.mem_of_tendsto hf.hasSum.tendsto_sum_nat
    (Eventually.of_forall fun N ↦ posSemidef_sum_mat (Finset.range N) f fun i _ ↦ hpsd i)

private lemma sum_Icc_one_eq_sum_range_succ {E : Type*} [AddCommMonoid E] {f : ℕ → E}
    (hf0 : f 0 = 0) (ℓ : ℕ) :
    ∑ i ∈ Finset.Icc 1 ℓ, f i = ∑ i ∈ Finset.range (ℓ + 1), f i := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos ℓ), hf0, zero_add]
  rfl

private lemma tendsto_Icc_partialSum_of_summable {E : Type*} [NormedAddCommGroup E] {f : ℕ → E}
    (hf0 : f 0 = 0) (hf : Summable f) :
    Tendsto (fun ℓ : ℕ ↦ ∑ i ∈ Finset.Icc 1 ℓ, f i) atTop (𝓝 (∑' i : ℕ, f i)) := by
  simp_rw [sum_Icc_one_eq_sum_range_succ hf0]
  exact hf.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

private lemma isControllable_add_of_posSemidef_right {n : Type*} [Fintype n] [DecidableEq n]
    {M F₁ F₂ : Matrix n n ℝ} (hF₁ : F₁.PosSemidef) (hF₂ : F₂.PosSemidef)
    (hctrl : M.IsControllable F₂) : M.IsControllable (F₁ + F₂) := by
  have hsym₁ : F₁ᵀ = F₁ := hF₁.isHermitian.isSymm.eq
  have hsym₂ : F₂ᵀ = F₂ := hF₂.isHermitian.isSymm.eq
  have hsym12 : (F₁ + F₂)ᵀ = F₁ + F₂ := by rw [Matrix.transpose_add, hsym₁, hsym₂]
  rw [Matrix.isControllable_iff_isObservable_transpose, hsym12,
    Matrix.isObservable_iff_forall_eq_zero]
  have hobs₂ : Mᵀ.IsObservable F₂ := by
    have h := Matrix.isControllable_iff_isObservable_transpose.mp hctrl
    rwa [hsym₂] at h
  refine fun v hv ↦ (Matrix.isObservable_iff_forall_eq_zero.mp hobs₂) v fun k ↦ ?_
  let w : n → ℝ := Mᵀ ^ k *ᵥ v
  have hw0 : (F₁ + F₂) *ᵥ w = 0 := by simpa only [w, Matrix.mulVec_mulVec] using hv k
  have hdot : w ⬝ᵥ (F₁ *ᵥ w) + w ⬝ᵥ (F₂ *ᵥ w) = 0 := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, hw0, dotProduct_zero]
  have h1 : 0 ≤ w ⬝ᵥ (F₁ *ᵥ w) := by simpa [star_trivial] using hF₁.dotProduct_mulVec_nonneg w
  have h2 : 0 ≤ w ⬝ᵥ (F₂ *ᵥ w) := by simpa [star_trivial] using hF₂.dotProduct_mulVec_nonneg w
  have hwF₂ : w ⬝ᵥ (F₂ *ᵥ w) = 0 := by linarith
  obtain ⟨R, hR⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hF₂
  have hRT : F₂ = Rᵀ * R := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hR
  have hRw : (R *ᵥ w) ⬝ᵥ (R *ᵥ w) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      dotProduct_comm, Matrix.mulVec_mulVec, ← hRT]
    exact hwF₂
  have hRw0 : R *ᵥ w = 0 := dotProduct_self_eq_zero.mp hRw
  rw [← Matrix.mulVec_mulVec]
  change F₂ *ᵥ w = 0
  rw [hRT, ← Matrix.mulVec_mulVec, hRw0, Matrix.mulVec_zero]

private lemma sum_M_symm' {n m p : Type*} [Fintype n] [Fintype p] {sys : System n m p}
    (hSymm : sys.IsSymmOutput) (P : Matrix n n ℝ) :
    (∑ j : p, sys.M j * P * (sys.M j)ᵀ) = ∑ j : p, sys.M j * P * sys.M j :=
  Finset.sum_congr rfl fun j _ ↦ by rw [(hSymm j).eq]

universe u v
variable {n : Type u} {m p : Type v} [Fintype n] [DecidableEq n]

section ReachPosAndTendsto
variable [Fintype m] [DecidableEq m]

/-- Under Hurwitz stability of `sys.A` and `ExistsReachGramian sys`, the infinite-series
reachability Gramian `reachGramian sys` is symmetric positive semidefinite. -/
theorem posSemidef_reachGramian {sys : System n m p} (hA : sys.A.IsHurwitzStable)
    (hP : ExistsReachGramian sys) : (reachGramian sys).PosSemidef :=
  posSemidef_tsum_mat hP.2 (posSemidef_reachTerm hA)

/-- Fixed-point partial-sum convergence `reachPartialSum sys ℓ → reachGramian sys` as `ℓ → ∞`. -/
theorem tendsto_reachPartialSum {sys : System n m p} (hP : ExistsReachGramian sys) :
    Tendsto (reachPartialSum sys) atTop (𝓝 (reachGramian sys)) :=
  tendsto_Icc_partialSum_of_summable rfl hP.2

end ReachPosAndTendsto

section ObsPosTendstoAndSpecializations
variable [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]

/-- Under Hurwitz stability of `sys.A` and `ExistsObsStdGramian sys`, the infinite-series standard
observability Gramian `obsStdGramian sys` is symmetric positive semidefinite. -/
theorem posSemidef_obsStdGramian {sys : System n m p} (hA : sys.A.IsHurwitzStable)
    (hQS : ExistsObsStdGramian sys) : (obsStdGramian sys).PosSemidef :=
  posSemidef_tsum_mat hQS.2 (posSemidef_obsStdTerm hA)

/-- Under Hurwitz stability of `sys.A` and `ExistsObsAltGramian sys`, the infinite-series
alternative observability Gramian `obsAltGramian sys` is symmetric positive semidefinite. -/
theorem posSemidef_obsAltGramian {sys : System n m p} (hA : sys.A.IsHurwitzStable)
    (hQA : ExistsObsAltGramian sys) : (obsAltGramian sys).PosSemidef :=
  posSemidef_tsum_mat hQA.2 (posSemidef_obsAltTerm hA)

omit [DecidableEq p] in
/-- Under Hurwitz stability of `sys.A` and `ExistsObsBilinearGramian sys`, the bilinear
observability Gramian `obsBilinearGramian sys` is symmetric positive semidefinite. -/
theorem posSemidef_obsBilinearGramian {sys : System n m p} (hA : sys.A.IsHurwitzStable)
    (hQB : ExistsObsBilinearGramian sys) : (obsBilinearGramian sys).PosSemidef :=
  posSemidef_tsum_mat hQB.2 (posSemidef_obsBilinearTerm hA)

/-- Under Hurwitz stability of `sys.A` and `ExistsObsPadhiGramian sys`, Padhi's observability
Gramian `obsPadhiGramian sys` is symmetric positive semidefinite. -/
theorem posSemidef_obsPadhiGramian {sys : System n m p} (hA : sys.A.IsHurwitzStable)
    (hQP : ExistsObsPadhiGramian sys) : (obsPadhiGramian sys).PosSemidef := by
  rw [← obsStdGramian_eq_obsPadhiGramian hA hQP]
  exact posSemidef_obsStdGramian hA (existsObsStdGramian_of_existsObsPadhiGramian hA hQP)

/-- Symmetric-output fixed-point partial-sum equation for `\hat{Q}^S_ℓ` (`ℓ ≥ 2`). -/
theorem obsStdPartialSum_lyapunov_of_isSymmOutput {sys : System n m p}
    (hA : sys.A.IsHurwitzStable) (hSymm : sys.IsSymmOutput) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    sys.Aᵀ * obsStdPartialSum sys ℓ + obsStdPartialSum sys ℓ * sys.A +
      (∑ k : m, (sys.N k)ᵀ * obsStdPartialSum sys (ℓ - 1) * sys.N k) +
      (∑ j : p, sys.M j * reachPartialSum sys (ℓ - 1) * sys.M j) + sys.Cᵀ * sys.C = 0 := by
  rw [← sum_M_symm' hSymm]; exact obsStdPartialSum_lyapunov hA hℓ

/-- Fixed-point partial-sum convergence `obsStdPartialSum sys ℓ → obsStdGramian sys` as `ℓ → ∞`. -/
theorem tendsto_obsStdPartialSum {sys : System n m p} (hQS : ExistsObsStdGramian sys) :
    Tendsto (obsStdPartialSum sys) atTop (𝓝 (obsStdGramian sys)) :=
  tendsto_Icc_partialSum_of_summable rfl hQS.2

private lemma barQS_outer_eq_barQB_of_isBilinear {sys : System n m p} (hBil : sys.IsBilinear) :
    ∀ (k : ℕ) (t : Fin (k + 1) → ℝ),
      barQS sys k t * (barQS sys k t)ᵀ = barQB sys k t * (barQB sys k t)ᵀ
  | 0, t => by rw [barQS_zero_mul_transpose, barQB_zero_mul_transpose]
  | k + 1, t => by
      rw [barQS_succ_mul_transpose, barQB_succ_mul_transpose]
      simp [hBil _, barQS_outer_eq_barQB_of_isBilinear hBil k (Fin.init t)]

/-- For a purely bilinear system (`sys.IsBilinear`), `obsStdGramian sys` coincides with
`obsBilinearGramian sys`. -/
theorem obsStdGramian_eq_obsBilinearGramian_of_isBilinear {sys : System n m p}
    (hBil : sys.IsBilinear) : obsStdGramian sys = obsBilinearGramian sys := by
  change (∑' i : ℕ, obsStdTerm sys i) = ∑' i : ℕ, obsBilinearTerm sys i
  refine tsum_congr fun i ↦ ?_
  cases i with
  | zero => rfl
  | succ k =>
      change ∫ t in nonnegOrthant (k + 1), barQS sys k t * (barQS sys k t)ᵀ =
        ∫ t in nonnegOrthant (k + 1), barQB sys k t * (barQB sys k t)ᵀ
      simp_rw [barQS_outer_eq_barQB_of_isBilinear hBil k]

/-- For a purely bilinear system (`sys.IsBilinear`) with Hurwitz-stable `sys.A`, if `Q^S` exists,
then `Q^S` solves the bilinear observability Lyapunov equation
`Aᵀ Q^S + Q^S A + ∑ k, N_kᵀ Q^S N_k + Cᵀ C = 0`. -/
theorem obsStdGramian_lyapunov_of_isBilinear {sys : System n m p} (hA : sys.A.IsHurwitzStable)
    (hBil : sys.IsBilinear) (hQS : ExistsObsStdGramian sys) :
    sys.Aᵀ * obsStdGramian sys + obsStdGramian sys * sys.A +
      (∑ k : m, (sys.N k)ᵀ * obsStdGramian sys * sys.N k) + sys.Cᵀ * sys.C = 0 := by
  have hterm : obsBilinearTerm sys = obsStdTerm sys := funext fun i ↦ by
    cases i with
    | zero => rfl
    | succ k =>
        change ∫ t in nonnegOrthant (k + 1), barQB sys k t * (barQB sys k t)ᵀ =
          ∫ t in nonnegOrthant (k + 1), barQS sys k t * (barQS sys k t)ᵀ
        simp_rw [barQS_outer_eq_barQB_of_isBilinear hBil k]
  have hQB : ExistsObsBilinearGramian sys :=
    ⟨fun k ↦ by simpa only [← barQS_outer_eq_barQB_of_isBilinear hBil k] using hQS.1 k,
      hterm ▸ hQS.2⟩
  rw [obsStdGramian_eq_obsBilinearGramian_of_isBilinear hBil]
  exact obsBilinearGramian_lyapunov hA hQB

/-- For a purely bilinear system (`sys.IsBilinear`), `obsAltGramian sys` reduces to the linear
observability Gramian `Matrix.infiniteControllabilityGramian sys.Aᵀ sys.Cᵀ`. -/
theorem obsAltGramian_eq_infiniteControllabilityGramian_of_isBilinear {sys : System n m p}
    (hBil : sys.IsBilinear) :
    obsAltGramian sys = Matrix.infiniteControllabilityGramian sys.Aᵀ sys.Cᵀ := by
  have hzero : ∀ i : ℕ, i ≠ 1 → obsAltTerm sys i = 0 := by
    intro i hi
    cases i with
    | zero => rfl
    | succ k =>
        cases k with
        | zero => exact absurd rfl hi
        | succ k =>
            change ∫ t in nonnegOrthant (k + 2), barQA sys (k + 1) t * (barQA sys (k + 1) t)ᵀ = 0
            have h0 : (fun t ↦ barQA sys (k + 1) t * (barQA sys (k + 1) t)ᵀ) = fun _ ↦ 0 :=
              funext fun t ↦ by rw [barQA_succ_mul_transpose]; simp [hBil _]
            rw [h0, integral_zero]
  change (∑' i : ℕ, obsAltTerm sys i) = _
  rw [tsum_eq_single 1 hzero]
  change ∫ t in nonnegOrthant 1, barQA sys 0 t * (barQA sys 0 t)ᵀ = _
  simp_rw [barQA_zero_mul_transpose]
  rw [setIntegral_nonnegOrthant_one (f := fun r ↦
    NormedSpace.exp (r • sys.Aᵀ) * (sys.Cᵀ * sys.C) * NormedSpace.exp (r • sys.A)),
    Matrix.infiniteControllabilityGramian_def]
  simp only [Matrix.transpose_transpose]

/-- For a purely bilinear system (`sys.IsBilinear`) with Hurwitz-stable `sys.A`, `obsAltGramian sys`
solves the linear observability Lyapunov equation `Aᵀ Q^A + Q^A A + Cᵀ C = 0`. -/
theorem obsAltGramian_lyapunov_of_isBilinear {sys : System n m p} (hA : sys.A.IsHurwitzStable)
    (hBil : sys.IsBilinear) :
    sys.Aᵀ * obsAltGramian sys + obsAltGramian sys * sys.A + sys.Cᵀ * sys.C = 0 := by
  rw [obsAltGramian_eq_infiniteControllabilityGramian_of_isBilinear hBil]
  have h := hA.transpose.mul_infiniteControllabilityGramian_add_mul_transpose sys.Cᵀ
  simp only [Matrix.transpose_transpose] at h
  rw [h, neg_add_cancel]

private lemma barQS_outer_eq_barQA_of_isLQO {sys : System n m p} (hLQO : sys.IsLQO) :
    ∀ (k : ℕ) (t : Fin (k + 1) → ℝ),
      barQS sys k t * (barQS sys k t)ᵀ = barQA sys k t * (barQA sys k t)ᵀ
  | 0, t => by rw [barQS_zero_mul_transpose, barQA_zero_mul_transpose]
  | k + 1, t => by rw [barQS_succ_mul_transpose, barQA_succ_mul_transpose]; simp [hLQO _]

/-- For a linear quadratic output system (`sys.IsLQO`), `obsAltGramian sys = obsStdGramian sys`. -/
theorem obsAltGramian_eq_obsStdGramian_of_isLQO {sys : System n m p} (hLQO : sys.IsLQO) :
    obsAltGramian sys = obsStdGramian sys := by
  change (∑' i : ℕ, obsAltTerm sys i) = ∑' i : ℕ, obsStdTerm sys i
  refine tsum_congr fun i ↦ ?_
  cases i with
  | zero => rfl
  | succ k =>
      change ∫ t in nonnegOrthant (k + 1), barQA sys k t * (barQA sys k t)ᵀ =
        ∫ t in nonnegOrthant (k + 1), barQS sys k t * (barQS sys k t)ᵀ
      simp_rw [barQS_outer_eq_barQA_of_isLQO hLQO k]

end ObsPosTendstoAndSpecializations

section ObsAltStandardUniqueness
variable [Fintype p]

/-- Unique solvability, positive semidefiniteness, and observability-implies-positive-definiteness
for the standard `P`-dependent Lyapunov equation of `Q^A` whenever `sys.A` is Hurwitz stable and
`P` is positive semidefinite. -/
theorem existsUnique_obsAlt_lyapunov {sys : System n m p} {P : Matrix n n ℝ}
    (hA : sys.A.IsHurwitzStable) (hP : P.PosSemidef) :
    let F := (∑ j : p, sys.M j * P * (sys.M j)ᵀ) + sys.Cᵀ * sys.C
    (∃! Q : Matrix n n ℝ, sys.Aᵀ * Q + Q * sys.A + F = 0) ∧
      (∀ Q : Matrix n n ℝ, sys.Aᵀ * Q + Q * sys.A + F = 0 →
        Q.PosSemidef ∧ (sys.Aᵀ.IsControllable sys.Cᵀ ↔ sys.A.IsObservable sys.C) ∧
          (sys.A.IsObservable sys.C → Q.PosDef)) := by
  intro F
  have hF₁_psd : (∑ j : p, sys.M j * P * (sys.M j)ᵀ).PosSemidef :=
    posSemidef_sum_mat Finset.univ _ fun j _ ↦ by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hP.mul_mul_conjTranspose_same (sys.M j)
  have hF₂_psd : (sys.Cᵀ * sys.C).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self sys.C
  have hF_psd : F.PosSemidef := hF₁_psd.add hF₂_psd
  let N₀ : Empty → Matrix n n ℝ := isEmptyElim
  have hkraus0 : Matrix.krausCLM N₀ = 0 := by ext X i j; simp [N₀]
  have hnorm0 :
      ‖(Ring.inverse (Matrix.lyapunovLeftRightCLM sys.Aᵀ)).comp (Matrix.krausCLM N₀)‖ < 1 := by
    rw [hkraus0, ContinuousLinearMap.comp_zero, norm_zero]; exact zero_lt_one
  obtain ⟨hu, hall⟩ :=
    Matrix.existsUnique_posSemidef_generalizedLyapunov_of_norm_lt_one hA.transpose N₀ hnorm0 hF_psd
  simp only [N₀, Fintype.univ_ofIsEmpty, Finset.sum_empty, add_zero,
    Matrix.transpose_transpose] at hu hall
  refine ⟨hu, fun Q hQ ↦ ⟨(hall Q hQ).1, Matrix.isObservable_iff_isControllable_transpose.symm,
    fun hobs ↦ (hall Q hQ).2 ?_⟩⟩
  refine isControllable_add_of_posSemidef_right hF₁_psd hF₂_psd ?_
  have hctrlCT : sys.Aᵀ.IsControllable sys.Cᵀ :=
    Matrix.isObservable_iff_isControllable_transpose.mp hobs
  simpa only [Matrix.transpose_transpose] using
    (Matrix.isControllable_mul_transpose_iff sys.Aᵀ sys.Cᵀ).mpr hctrlCT

/-- Symmetric-output form of `existsUnique_obsAlt_lyapunov` under `sys.IsSymmOutput`. -/
theorem existsUnique_obsAlt_lyapunov_of_isSymmOutput {sys : System n m p} {P : Matrix n n ℝ}
    (hA : sys.A.IsHurwitzStable) (hSymm : sys.IsSymmOutput) (hP : P.PosSemidef) :
    (∃! Q : Matrix n n ℝ,
        sys.Aᵀ * Q + Q * sys.A + (∑ j : p, sys.M j * P * sys.M j) + sys.Cᵀ * sys.C = 0) ∧
      (∀ Q : Matrix n n ℝ,
        sys.Aᵀ * Q + Q * sys.A + (∑ j : p, sys.M j * P * sys.M j) + sys.Cᵀ * sys.C = 0 →
          Q.PosSemidef ∧ (sys.Aᵀ.IsControllable sys.Cᵀ ↔ sys.A.IsObservable sys.C) ∧
            (sys.A.IsObservable sys.C → Q.PosDef)) := by
  have h := existsUnique_obsAlt_lyapunov (sys := sys) hA hP
  dsimp only at h
  rw [sum_M_symm' hSymm P] at h
  simpa only [add_assoc] using h

end ObsAltStandardUniqueness

end PositivityAndSection3

/-! ### 2. Small-Gain Operator Bounds and Generalized Lyapunov Uniqueness -/

section Theorem44

private lemma norm_lyapunovInv_comp_kraus_blockRow_le {n q : Type*} [Fintype n] [DecidableEq n]
    [Fintype q] [DecidableEq q] {M : Matrix n n ℝ} {α β : ℝ}
    (hM : IsExpStableWith M α β) (G : q → Matrix n n ℝ) :
    ‖(Ring.inverse (Matrix.lyapunovLeftRightCLM M)).comp (Matrix.krausCLM G)‖ ≤
      (β ^ 2 / (2 * α)) * ‖blockRow G‖ ^ 2 := by
  have h2α : 0 < 2 * α := by linarith [hM.1]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (div_nonneg (sq_nonneg β) h2α.le) (sq_nonneg _)) fun X ↦ ?_
  change ‖Ring.inverse (Matrix.lyapunovLeftRightCLM M) (Matrix.krausCLM G X)‖ ≤ _
  rw [Matrix.ringInverse_lyapunovLeftRightCLM_eq_neg_integral hM.isHurwitzStable _, norm_neg]
  let W : Matrix n n ℝ := Matrix.krausCLM G X
  have hW_le : ‖W‖ ≤ ‖blockRow G‖ ^ 2 * ‖X‖ := by
    change ‖∑ k : q, G k * X * (G k)ᵀ‖ ≤ _
    rw [← blockRow_mul_one_kronecker_mul_blockRow_transpose G X]
    have hT : ‖(blockRow G)ᵀ‖ = ‖blockRow G‖ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.l2_opNorm_conjTranspose (blockRow G)
    calc ‖blockRow G * ((1 : Matrix q q ℝ) ⊗ₖ X) * (blockRow G)ᵀ‖
        ≤ (‖blockRow G‖ * ‖(1 : Matrix q q ℝ) ⊗ₖ X‖) * ‖(blockRow G)ᵀ‖ :=
          (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ (‖blockRow G‖ * ‖X‖) * ‖blockRow G‖ := by
          rw [hT]; exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (l2_opNorm_one_kronecker_le X) (norm_nonneg _))
            (norm_nonneg _)
      _ = ‖blockRow G‖ ^ 2 * ‖X‖ := by ring
  have hpt : ∀ t ∈ Set.Ici (0 : ℝ),
      ‖NormedSpace.exp (t • M) * W * NormedSpace.exp (t • Mᵀ)‖ ≤
        (β ^ 2 * ‖blockRow G‖ ^ 2 * ‖X‖) * Real.exp (-(2 * α) * t) := fun t ht ↦ by
    have hexp : Real.exp (-α * t) * Real.exp (-α * t) = Real.exp (-(2 * α) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ‖NormedSpace.exp (t • M) * W * NormedSpace.exp (t • Mᵀ)‖
        ≤ (‖NormedSpace.exp (t • M)‖ * ‖W‖) * ‖NormedSpace.exp (t • Mᵀ)‖ :=
          (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ ((β * Real.exp (-α * t)) * (‖blockRow G‖ ^ 2 * ‖X‖)) * (β * Real.exp (-α * t)) :=
          mul_le_mul
            (mul_le_mul (hM.2.2 t ht) hW_le (norm_nonneg _)
              (mul_nonneg hM.2.1.le (Real.exp_pos _).le))
            (hM.transpose.2.2 t ht) (norm_nonneg _)
            (mul_nonneg (mul_nonneg hM.2.1.le (Real.exp_pos _).le)
              (mul_nonneg (sq_nonneg _) (norm_nonneg _)))
      _ = (β ^ 2 * ‖blockRow G‖ ^ 2 * ‖X‖) * (Real.exp (-α * t) * Real.exp (-α * t)) := by ring
      _ = (β ^ 2 * ‖blockRow G‖ ^ 2 * ‖X‖) * Real.exp (-(2 * α) * t) := by rw [hexp]
  have hint_lhs := (hM.isHurwitzStable.integrableOn_exp_smul_mul_exp_smul_transpose W).norm
  have hint_rhs : IntegrableOn
      (fun t : ℝ ↦ (β ^ 2 * ‖blockRow G‖ ^ 2 * ‖X‖) * Real.exp (-(2 * α) * t)) (Set.Ici 0) :=
    ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr h2α) 0)).const_mul _
  calc ‖∫ t in Set.Ici (0 : ℝ), NormedSpace.exp (t • M) * W * NormedSpace.exp (t • Mᵀ)‖
      ≤ ∫ t in Set.Ici (0 : ℝ), ‖NormedSpace.exp (t • M) * W * NormedSpace.exp (t • Mᵀ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ici (0 : ℝ), (β ^ 2 * ‖blockRow G‖ ^ 2 * ‖X‖) * Real.exp (-(2 * α) * t) :=
        setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ici hpt
    _ = (β ^ 2 * ‖blockRow G‖ ^ 2 * ‖X‖) * (2 * α)⁻¹ := by
        rw [integral_const_mul, integral_Ici_eq_integral_Ioi,
          integral_exp_mul_Ioi (neg_lt_zero.mpr h2α) 0]; simp
    _ = (β ^ 2 / (2 * α)) * ‖blockRow G‖ ^ 2 * ‖X‖ := by rw [div_eq_mul_inv]; ring

private lemma mul_lt_one_of_lt_div {α β Γ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hΓ : Γ < 2 * α / β ^ 2) : (β ^ 2 / (2 * α)) * Γ < 1 := by
  have hβ2 : 0 < β ^ 2 := sq_pos_of_pos hβ
  have h2α : 0 < 2 * α := by linarith
  calc (β ^ 2 / (2 * α)) * Γ
      < (β ^ 2 / (2 * α)) * (2 * α / β ^ 2) :=
        mul_lt_mul_of_pos_left hΓ (div_pos hβ2 h2α)
    _ = 1 := by field_simp [hβ2.ne', h2α.ne']

universe u v
variable {n : Type u} {m p : Type v} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Operator-norm bound `‖ℒ_A⁻¹ ∘ Π‖ ≤ (β² / (2α)) Γ_P` for the reachability Kraus perturbation. -/
theorem norm_lyapunovInv_comp_kraus_le {sys : System n m p} {α β : ℝ}
    (hA : IsExpStableWith sys.A α β) :
    ‖(Ring.inverse (Matrix.lyapunovLeftRightCLM sys.A)).comp (Matrix.krausCLM sys.N)‖ ≤
      (β ^ 2 / (2 * α)) * gammaP sys :=
  norm_lyapunovInv_comp_kraus_blockRow_le hA sys.N

/-- Under `IsExpStableWith sys.A α β` and `Γ_P < 2α / β²`, the operator norm of `ℒ_A⁻¹ ∘ Π` is
strictly less than `1`. -/
theorem norm_lyapunovInv_comp_kraus_lt_one {sys : System n m p} {α β : ℝ}
    (hA : IsExpStableWith sys.A α β) (hΓ : gammaP sys < 2 * α / β ^ 2) :
    ‖(Ring.inverse (Matrix.lyapunovLeftRightCLM sys.A)).comp (Matrix.krausCLM sys.N)‖ < 1 :=
  (norm_lyapunovInv_comp_kraus_le hA).trans_lt (mul_lt_one_of_lt_div hA.1 hA.2.1 hΓ)

/-- Existence, uniqueness (both on `Matrix n n ℝ` and on the positive semidefinite cone), positive
semidefiniteness, identification with `reachGramian sys`, and positive definiteness under
controllability of `(sys.A, sys.B)` for the generalized reachability Lyapunov equation under
`Γ_P < 2α / β²`. -/
theorem existsUnique_reachGramian_lyapunov {sys : System n m p} {α β : ℝ}
    (hA : IsExpStableWith sys.A α β) (hΓ : gammaP sys < 2 * α / β ^ 2) :
    (∃! P : Matrix n n ℝ,
        sys.A * P + P * sys.Aᵀ + (∑ k : m, sys.N k * P * (sys.N k)ᵀ) + sys.B * sys.Bᵀ = 0) ∧
      (∃! P : Matrix n n ℝ, P.PosSemidef ∧
        sys.A * P + P * sys.Aᵀ + (∑ k : m, sys.N k * P * (sys.N k)ᵀ) + sys.B * sys.Bᵀ = 0) ∧
      (reachGramian sys).PosSemidef ∧
      (∀ X : Matrix n n ℝ,
        sys.A * X + X * sys.Aᵀ + (∑ k : m, sys.N k * X * (sys.N k)ᵀ) + sys.B * sys.Bᵀ = 0 →
          X = reachGramian sys) ∧
      (sys.A.IsControllable sys.B → (reachGramian sys).PosDef) := by
  have hF_psd : (sys.B * sys.Bᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose sys.B
  obtain ⟨hu, hall⟩ := Matrix.existsUnique_posSemidef_generalizedLyapunov_of_norm_lt_one
    hA.isHurwitzStable sys.N (norm_lyapunovInv_comp_kraus_lt_one hA hΓ) hF_psd
  have hP_lyap := reachGramian_lyapunov hA.isHurwitzStable (existsReachGramian_of_gammaP_lt hA hΓ)
  have hP_psd := (hall (reachGramian sys) hP_lyap).1
  have huniq : ∀ X : Matrix n n ℝ,
      sys.A * X + X * sys.Aᵀ + (∑ k : m, sys.N k * X * (sys.N k)ᵀ) + sys.B * sys.Bᵀ = 0 →
        X = reachGramian sys :=
    fun X hX ↦ hu.unique hX hP_lyap
  refine ⟨hu, ⟨reachGramian sys, ⟨hP_psd, hP_lyap⟩, fun X hX ↦ huniq X hX.2⟩, hP_psd, huniq,
    fun hctrl ↦ (hall (reachGramian sys) hP_lyap).2
      ((Matrix.isControllable_mul_transpose_iff sys.A sys.B).mpr hctrl)⟩

/-- If `IsExpStableWith sys.A α β`, `Γ_P < 2α / β²`, and `(sys.A, sys.B)` is controllable, then
`reachGramian sys` is positive definite. -/
theorem posDef_reachGramian_of_isControllable {sys : System n m p} {α β : ℝ}
    (hA : IsExpStableWith sys.A α β) (hΓ : gammaP sys < 2 * α / β ^ 2)
    (hctrl : sys.A.IsControllable sys.B) : (reachGramian sys).PosDef :=
  (existsUnique_reachGramian_lyapunov hA hΓ).2.2.2.2 hctrl

variable [Fintype p] [DecidableEq p]

/-- Operator-norm bound `‖ℒ_{Aᵀ}⁻¹ ∘ Π_T‖ ≤ (β² / (2α)) ‖𝒩_T‖² ≤ (β² / (2α)) Γ_{Q^S}` for the
dual observability Kraus perturbation. -/
theorem norm_lyapunovTransposeInv_comp_krausTranspose_le {sys : System n m p} {α β : ℝ}
    (hA : IsExpStableWith sys.A α β) :
    ‖(Ring.inverse (Matrix.lyapunovLeftRightCLM sys.Aᵀ)).comp
        (Matrix.krausCLM (fun k ↦ (sys.N k)ᵀ))‖ ≤
      (β ^ 2 / (2 * α)) * ‖sys.mathcalNT‖ ^ 2 ∧
      (β ^ 2 / (2 * α)) * ‖sys.mathcalNT‖ ^ 2 ≤ (β ^ 2 / (2 * α)) * gammaQS sys :=
  ⟨norm_lyapunovInv_comp_kraus_blockRow_le hA.transpose (fun k ↦ (sys.N k)ᵀ),
    mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _))
      (div_nonneg (sq_nonneg β) (by linarith [hA.1]))⟩

/-- Under `IsExpStableWith sys.A α β` and `Γ_{Q^S} < 2α / β²`, the dual observability Kraus
resolvent has operator norm strictly less than `1`. -/
theorem norm_lyapunovTransposeInv_comp_krausTranspose_lt_one {sys : System n m p} {α β : ℝ}
    (hA : IsExpStableWith sys.A α β) (hΓ : gammaQS sys < 2 * α / β ^ 2) :
    ‖(Ring.inverse (Matrix.lyapunovLeftRightCLM sys.Aᵀ)).comp
        (Matrix.krausCLM (fun k ↦ (sys.N k)ᵀ))‖ < 1 := by
  have hb := norm_lyapunovTransposeInv_comp_krausTranspose_le hA
  exact (hb.1.trans hb.2).trans_lt (mul_lt_one_of_lt_div hA.1 hA.2.1 hΓ)

/-- Existence, uniqueness (both on `Matrix n n ℝ` and on the positive semidefinite cone), positive
semidefiniteness, identification with `obsStdGramian sys = obsPadhiGramian sys`, Kalman duality
`(Aᵀ, Cᵀ)` controllable `↔ (A, C)` observable, and positive definiteness under observability of
`(sys.A, sys.C)` for the generalized observability Lyapunov equation under `Γ_{Q^S} < 2α / β²`. -/
theorem existsUnique_obsStdGramian_lyapunov {sys : System n m p} {α β : ℝ}
    (hA : IsExpStableWith sys.A α β) (hΓ : gammaQS sys < 2 * α / β ^ 2) :
    let F := (∑ j : p, sys.M j * reachGramian sys * (sys.M j)ᵀ) + sys.Cᵀ * sys.C
    (∃! Q : Matrix n n ℝ,
        sys.Aᵀ * Q + Q * sys.A + (∑ k : m, (sys.N k)ᵀ * Q * sys.N k) + F = 0) ∧
      (∃! Q : Matrix n n ℝ, Q.PosSemidef ∧
        sys.Aᵀ * Q + Q * sys.A + (∑ k : m, (sys.N k)ᵀ * Q * sys.N k) + F = 0) ∧
      (obsStdGramian sys).PosSemidef ∧
      obsStdGramian sys = obsPadhiGramian sys ∧
      (∀ Q : Matrix n n ℝ,
        sys.Aᵀ * Q + Q * sys.A + (∑ k : m, (sys.N k)ᵀ * Q * sys.N k) + F = 0 →
          Q = obsStdGramian sys) ∧
      (sys.Aᵀ.IsControllable sys.Cᵀ ↔ sys.A.IsObservable sys.C) ∧
      (sys.A.IsObservable sys.C → (obsStdGramian sys).PosDef) := by
  intro F
  have hΓP : gammaP sys < 2 * α / β ^ 2 := (le_max_left _ _).trans_lt hΓ
  have hP_ex := existsReachGramian_of_gammaP_lt hA hΓP
  have hP_psd := posSemidef_reachGramian hA.isHurwitzStable hP_ex
  have hQS_ex := existsObsStdGramian_of_gammaQS_lt hA hΓ
  have hF₁_psd : (∑ j : p, sys.M j * reachGramian sys * (sys.M j)ᵀ).PosSemidef :=
    posSemidef_sum_mat Finset.univ _ fun j _ ↦ by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hP_psd.mul_mul_conjTranspose_same (sys.M j)
  have hF₂_psd : (sys.Cᵀ * sys.C).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self sys.C
  obtain ⟨hu, hall⟩ := Matrix.existsUnique_posSemidef_generalizedLyapunov_of_norm_lt_one
    hA.isHurwitzStable.transpose (fun k ↦ (sys.N k)ᵀ)
    (norm_lyapunovTransposeInv_comp_krausTranspose_lt_one hA hΓ) (hF₁_psd.add hF₂_psd)
  simp only [Matrix.transpose_transpose] at hu hall
  have hQS_lyap :
      sys.Aᵀ * obsStdGramian sys + obsStdGramian sys * sys.A +
        (∑ k : m, (sys.N k)ᵀ * obsStdGramian sys * sys.N k) + F = 0 := by
    simpa only [F, add_assoc] using obsStdGramian_lyapunov hA.isHurwitzStable hP_ex hQS_ex
  have hQS_psd := (hall (obsStdGramian sys) hQS_lyap).1
  have huniq : ∀ Q : Matrix n n ℝ,
      sys.Aᵀ * Q + Q * sys.A + (∑ k : m, (sys.N k)ᵀ * Q * sys.N k) + F = 0 →
        Q = obsStdGramian sys :=
    fun Q hQ ↦ hu.unique hQ hQS_lyap
  refine ⟨hu, ⟨obsStdGramian sys, ⟨hQS_psd, hQS_lyap⟩, fun Q hQ ↦ huniq Q hQ.2⟩, hQS_psd,
    obsStdGramian_eq_obsPadhiGramian_of_gammaQS_lt hA hΓ, huniq,
    Matrix.isObservable_iff_isControllable_transpose.symm, fun hobs ↦ ?_⟩
  refine (hall (obsStdGramian sys) hQS_lyap).2
    (isControllable_add_of_posSemidef_right hF₁_psd hF₂_psd ?_)
  have hctrlCT : sys.Aᵀ.IsControllable sys.Cᵀ :=
    Matrix.isObservable_iff_isControllable_transpose.mp hobs
  simpa only [Matrix.transpose_transpose] using
    (Matrix.isControllable_mul_transpose_iff sys.Aᵀ sys.Cᵀ).mpr hctrlCT

/-- Symmetric-output form of `existsUnique_obsStdGramian_lyapunov` under `sys.IsSymmOutput`,
matching the `M_j P M_j` generalized observability Lyapunov equation. -/
theorem existsUnique_obsStdGramian_lyapunov_of_isSymmOutput {sys : System n m p} {α β : ℝ}
    (hA : IsExpStableWith sys.A α β) (hSymm : sys.IsSymmOutput)
    (hΓ : gammaQS sys < 2 * α / β ^ 2) :
    (∃! Q : Matrix n n ℝ,
        sys.Aᵀ * Q + Q * sys.A + (∑ k : m, (sys.N k)ᵀ * Q * sys.N k) +
          (∑ j : p, sys.M j * reachGramian sys * sys.M j) + sys.Cᵀ * sys.C = 0) ∧
      (∃! Q : Matrix n n ℝ, Q.PosSemidef ∧
        sys.Aᵀ * Q + Q * sys.A + (∑ k : m, (sys.N k)ᵀ * Q * sys.N k) +
          (∑ j : p, sys.M j * reachGramian sys * sys.M j) + sys.Cᵀ * sys.C = 0) ∧
      (obsStdGramian sys).PosSemidef ∧
      obsStdGramian sys = obsPadhiGramian sys ∧
      (∀ Q : Matrix n n ℝ,
        sys.Aᵀ * Q + Q * sys.A + (∑ k : m, (sys.N k)ᵀ * Q * sys.N k) +
          (∑ j : p, sys.M j * reachGramian sys * sys.M j) + sys.Cᵀ * sys.C = 0 →
          Q = obsStdGramian sys) ∧
      (sys.Aᵀ.IsControllable sys.Cᵀ ↔ sys.A.IsObservable sys.C) ∧
      (sys.A.IsObservable sys.C → (obsStdGramian sys).PosDef) := by
  have h := existsUnique_obsStdGramian_lyapunov hA hΓ
  dsimp only at h
  rw [sum_M_symm' hSymm (reachGramian sys)] at h
  simpa only [add_assoc] using h

/-- If `IsExpStableWith sys.A α β`, `Γ_{Q^S} < 2α / β²`, and `(sys.A, sys.C)` is observable, then
`obsStdGramian sys` is positive definite. -/
theorem posDef_obsStdGramian_of_isObservable {sys : System n m p} {α β : ℝ}
    (hA : IsExpStableWith sys.A α β) (hΓ : gammaQS sys < 2 * α / β ^ 2)
    (hobs : sys.A.IsObservable sys.C) : (obsStdGramian sys).PosDef :=
  (existsUnique_obsStdGramian_lyapunov hA hΓ).2.2.2.2.2.2 hobs

end Theorem44

/-! ### 3. End-to-End Section 6 and Section 7 System-Level Bridges -/

section SystemBridges

/-- Definitional agreement between `System.stateRHS` and `bqoStateRHS`. -/
theorem System.stateRHS_eq_bqoStateRHS {n m p : Type*} [Fintype n] [Fintype m]
    (sys : System n m p) (u : m → ℝ) (x : n → ℝ) :
    sys.stateRHS u x = bqoStateRHS sys.A sys.B sys.N u x := rfl

/-- Definitional agreement between `System.output` and `bqoOutput`. -/
theorem System.output_eq_bqoOutput {n m p : Type*} [Fintype n]
    (sys : System n m p) (x : n → ℝ) :
    sys.output x = bqoOutput sys.C sys.M x := rfl

section NullspaceSystemBridges
universe u v
variable {n : Type u} {m p : Type v} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Nonzero states in `ker(reachGramian sys)` are unreachable (`L_c(x₀) = ∞`) whenever `sys.A` is
Hurwitz stable and `ExistsReachGramian sys` holds. -/
theorem isUnreachable_of_ker_reachGramian {sys : System n m p} (hA : sys.A.IsHurwitzStable)
    (hP : ExistsReachGramian sys) {x₀ : n → ℝ} (hx₀ : reachGramian sys *ᵥ x₀ = 0)
    (hne : x₀ ≠ 0) : IsUnreachable sys.A sys.B sys.N x₀ :=
  isUnreachable_of_lyapunov hA (posSemidef_reachGramian hA hP) (reachGramian_lyapunov hA hP)
    hx₀ hne

variable [Fintype p] [DecidableEq p]

/-- States in `ker(obsStdGramian sys)` are unobservable on the homogeneous BQO system for every
input bound `α ≥ 0` whenever `sys.A` is Hurwitz stable, `sys.IsSymmOutput`, `P` and `Q^S` exist,
and `reachGramian sys` is positive definite. -/
theorem isUnobservableHom_of_ker_obsStdGramian {sys : System n m p} (hA : sys.A.IsHurwitzStable)
    (hSymm : sys.IsSymmOutput) (hP : ExistsReachGramian sys) (hQS : ExistsObsStdGramian sys)
    (hP_pd : (reachGramian sys).PosDef) {α : ℝ} (hα : 0 ≤ α) {x₀ : n → ℝ}
    (hx₀ : obsStdGramian sys *ᵥ x₀ = 0) : IsUnobservableHom sys.A sys.C sys.N sys.M α x₀ :=
  homObsEnergyFunctional_eq_zero_of_lyapunov hP_pd (posSemidef_obsStdGramian hA hQS) hSymm
    (obsStdGramian_lyapunov_of_isSymmOutput hA hSymm hP hQS) hx₀ hα

/-- States in `ker(obsStdGramian sys)` have zero observability energy at `α = 0` (`u ≡ 0`) on the
full BQO system whenever `sys.A` is Hurwitz stable, `sys.IsSymmOutput`, `P` and `Q^S` exist, and
`reachGramian sys` is positive definite. -/
theorem obsEnergyFunctional_zero_eq_zero_of_ker_obsStdGramian {sys : System n m p}
    (hA : sys.A.IsHurwitzStable) (hSymm : sys.IsSymmOutput) (hP : ExistsReachGramian sys)
    (hQS : ExistsObsStdGramian sys) (hP_pd : (reachGramian sys).PosDef) {x₀ : n → ℝ}
    (hx₀ : obsStdGramian sys *ᵥ x₀ = 0) :
    obsEnergyFunctional sys.A sys.B sys.C sys.N sys.M 0 x₀ = 0 :=
  obsEnergyFunctional_zero_eq_zero_of_lyapunov_standard hP_pd (posSemidef_obsStdGramian hA hQS)
    hSymm (obsStdGramian_lyapunov_of_isSymmOutput hA hSymm hP hQS) hx₀

/-- States in `ker(obsAltGramian sys)` have zero observability energy at `α = 0` (`u ≡ 0`) on the
full BQO system whenever `sys.A` is Hurwitz stable, `sys.IsSymmOutput`, `P` and `Q^A` exist, and
`reachGramian sys` is positive definite. -/
theorem obsEnergyFunctional_zero_eq_zero_of_ker_obsAltGramian {sys : System n m p}
    (hA : sys.A.IsHurwitzStable) (hSymm : sys.IsSymmOutput) (hP : ExistsReachGramian sys)
    (hQA : ExistsObsAltGramian sys) (hP_pd : (reachGramian sys).PosDef) {x₀ : n → ℝ}
    (hx₀ : obsAltGramian sys *ᵥ x₀ = 0) :
    obsEnergyFunctional sys.A sys.B sys.C sys.N sys.M 0 x₀ = 0 :=
  obsEnergyFunctional_zero_eq_zero_of_lyapunov_alt hP_pd (posSemidef_obsAltGramian hA hQA)
    hSymm (obsAltGramian_lyapunov_of_isSymmOutput hA hSymm hP hQA) hx₀

end NullspaceSystemBridges

/-- Reduced-order BQO system `(Wᵀ A V, Wᵀ B, C V, Wᵀ N_k V, Vᵀ M_j V)` produced by Petrov–Galerkin
projection `(W, V)`. -/
def btReducedSystem {n m p r : ℕ} (sys : System (Fin n) (Fin m) (Fin p))
    (W V : Matrix (Fin n) (Fin r) ℝ) : System (Fin r) (Fin m) (Fin p) where
  A := btReducedA W V sys.A
  B := btReducedB W sys.B
  C := btReducedC sys.C V
  N := btReducedN W V sys.N
  M := btReducedM V sys.M

@[simp] theorem btReducedSystem_A {n m p r : ℕ} (sys : System (Fin n) (Fin m) (Fin p))
    (W V : Matrix (Fin n) (Fin r) ℝ) : (btReducedSystem sys W V).A = btReducedA W V sys.A := rfl
@[simp] theorem btReducedSystem_B {n m p r : ℕ} (sys : System (Fin n) (Fin m) (Fin p))
    (W V : Matrix (Fin n) (Fin r) ℝ) : (btReducedSystem sys W V).B = btReducedB W sys.B := rfl
@[simp] theorem btReducedSystem_C {n m p r : ℕ} (sys : System (Fin n) (Fin m) (Fin p))
    (W V : Matrix (Fin n) (Fin r) ℝ) : (btReducedSystem sys W V).C = btReducedC sys.C V := rfl
@[simp] theorem btReducedSystem_N {n m p r : ℕ} (sys : System (Fin n) (Fin m) (Fin p))
    (W V : Matrix (Fin n) (Fin r) ℝ) : (btReducedSystem sys W V).N = btReducedN W V sys.N := rfl
@[simp] theorem btReducedSystem_M {n m p r : ℕ} (sys : System (Fin n) (Fin m) (Fin p))
    (W V : Matrix (Fin n) (Fin r) ℝ) : (btReducedSystem sys W V).M = btReducedM V sys.M := rfl

/-- Petrov–Galerkin balanced truncation preserves `System.IsSymmOutput`. -/
theorem isSymmOutput_btReducedSystem {n m p r : ℕ} {sys : System (Fin n) (Fin m) (Fin p)}
    (hSymm : sys.IsSymmOutput) (W V : Matrix (Fin n) (Fin r) ℝ) :
    (btReducedSystem sys W V).IsSymmOutput :=
  isSymm_btReducedM V hSymm

section SystemHSVComparison
universe u v
variable {n : Type u} {m p : Type v} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype p] [DecidableEq p]

/-- Hankel singular values computed with `obsAltGramian sys` are dominated indexwise by those
computed with `obsStdGramian sys`. -/
theorem hankelSingularValues_obsAltGramian_le_obsStdGramian {k₀ k₁ k₂ : Type*} [Fintype k₀]
    [Fintype k₁] [DecidableEq k₁] [Fintype k₂] [DecidableEq k₂] {sys : System n m p}
    (hA : sys.A.IsHurwitzStable) (hQS : ExistsObsStdGramian sys) (hQA : ExistsObsAltGramian sys)
    (U : Matrix n k₀ ℝ) {L_A : Matrix n k₁ ℝ} {L_S : Matrix n k₂ ℝ}
    (hLA : obsAltGramian sys = L_A * L_Aᵀ) (hLS : obsStdGramian sys = L_S * L_Sᵀ) (i : ℕ) :
    (Uᵀ * L_A).toEuclideanLin.singularValues i ≤ (Uᵀ * L_S).toEuclideanLin.singularValues i :=
  hankelSingularValues_mono U hLA hLS (posSemidef_obsStdGramian_sub_obsAltGramian hA hQS hQA) i

/-- Hankel singular values computed with `truncObsAltGramian sys` are dominated indexwise by those
computed with `truncObsStdGramian sys`. -/
theorem hankelSingularValues_truncObsAltGramian_le_truncObsStdGramian {k₀ k₁ k₂ : Type*}
    [Fintype k₀] [Fintype k₁] [DecidableEq k₁] [Fintype k₂] [DecidableEq k₂] {sys : System n m p}
    (hA : sys.A.IsHurwitzStable) (U : Matrix n k₀ ℝ) {L_A : Matrix n k₁ ℝ} {L_S : Matrix n k₂ ℝ}
    (hLA : truncObsAltGramian sys = L_A * L_Aᵀ) (hLS : truncObsStdGramian sys = L_S * L_Sᵀ)
    (i : ℕ) :
    (Uᵀ * L_A).toEuclideanLin.singularValues i ≤ (Uᵀ * L_S).toEuclideanLin.singularValues i :=
  hankelSingularValues_mono U hLA hLS
    (posSemidef_truncObsStdGramian_sub_truncObsAltGramian hA) i

/-- Hankel singular values computed with `truncObsAltGramian sys` are dominated indexwise by those
computed with `truncObsPadhiGramian sys`. -/
theorem hankelSingularValues_truncObsAltGramian_le_truncObsPadhiGramian {k₀ k₁ k₂ : Type*}
    [Fintype k₀] [Fintype k₁] [DecidableEq k₁] [Fintype k₂] [DecidableEq k₂] {sys : System n m p}
    (hA : sys.A.IsHurwitzStable) (U : Matrix n k₀ ℝ) {L_A : Matrix n k₁ ℝ} {L_P : Matrix n k₂ ℝ}
    (hLA : truncObsAltGramian sys = L_A * L_Aᵀ) (hLP : truncObsPadhiGramian sys = L_P * L_Pᵀ)
    (i : ℕ) :
    (Uᵀ * L_A).toEuclideanLin.singularValues i ≤ (Uᵀ * L_P).toEuclideanLin.singularValues i :=
  hankelSingularValues_mono U hLA hLP
    (posSemidef_truncObsPadhiGramian_sub_truncObsAltGramian hA) i

end SystemHSVComparison

section RescalingAndHeat
universe u v
variable {n : Type u} {m p : Type v} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Input rescaling by `γ` scales the reachability threshold constant by `γ²`:
`gammaP (sys.rescaleInput γ) = γ ^ 2 * gammaP sys`. -/
theorem gammaP_rescaleInput (sys : System n m p) (γ : ℝ) :
    gammaP (sys.rescaleInput γ) = γ ^ 2 * gammaP sys := by
  have hN : (sys.rescaleInput γ).mathcalN = γ • sys.mathcalN := by
    ext i kj; rfl
  rw [gammaP_def, gammaP_def, hN, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- For every BQO system whose state matrix satisfies `IsExpStableWith sys.A α β`, there exists a
rescaling factor `γ ∈ (0, 1)` such that `gammaP (sys.rescaleInput γ) < 2α / β²` and
`ExistsReachGramian (sys.rescaleInput γ)` holds. -/
theorem exists_rescaleInput_existsReachGramian {sys : System n m p} {α β : ℝ}
    (hA : IsExpStableWith sys.A α β) :
    ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      gammaP (sys.rescaleInput γ) < 2 * α / β ^ 2 ∧ ExistsReachGramian (sys.rescaleInput γ) := by
  let c : ℝ := 2 * α / β ^ 2
  have hc : 0 < c := div_pos (by linarith [hA.1]) (sq_pos_of_pos hA.2.1)
  let d : ℝ := gammaP sys + 1
  have hd : 0 < d := by linarith [gammaP_nonneg sys]
  let γ : ℝ := min (1 / 2) (Real.sqrt (c / (2 * d)))
  have hγ_pos : 0 < γ :=
    lt_min (by norm_num) (Real.sqrt_pos.mpr (div_pos hc (by linarith)))
  have hγ_lt1 : γ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hγ_sq : γ ^ 2 ≤ c / (2 * d) := by
    have hle : γ ≤ Real.sqrt (c / (2 * d)) := min_le_right _ _
    exact (pow_le_pow_left₀ hγ_pos.le hle 2).trans_eq
      (Real.sq_sqrt (div_nonneg hc.le (by linarith)))
  have hΓ_lt : gammaP (sys.rescaleInput γ) < c := by
    rw [gammaP_rescaleInput]
    calc γ ^ 2 * gammaP sys
        ≤ (c / (2 * d)) * d :=
          mul_le_mul hγ_sq (by dsimp [d]; linarith) (gammaP_nonneg sys)
            (div_nonneg hc.le (by linarith))
      _ = c / 2 := by field_simp [hd.ne']
      _ < c := by linarith
  have hA_res : IsExpStableWith (sys.rescaleInput γ).A α β := hA
  exact ⟨γ, ⟨hγ_pos, hγ_lt1⟩, hΓ_lt, existsReachGramian_of_gammaP_lt hA_res hΓ_lt⟩

/-- Constant-weight mixed observability Gramian Lyapunov identity matching the `γ²`-scaled
bilinear term of the input-rescaled standard observability equation. -/
theorem obsMixedGramian_const_lyapunov [Fintype p] [DecidableEq p] {sys : System n m p}
    (hA : sys.A.IsHurwitzStable) (hSymm : sys.IsSymmOutput) (γ : ℝ)
    (hP : ExistsReachGramian sys) (hQM : ExistsObsMixedGramian sys (fun _ ↦ γ)) :
    sys.Aᵀ * obsMixedGramian sys (fun _ ↦ γ) + obsMixedGramian sys (fun _ ↦ γ) * sys.A +
      γ ^ 2 • (∑ k : m, (sys.N k)ᵀ * obsMixedGramian sys (fun _ ↦ γ) * sys.N k) +
      (∑ j : p, sys.M j * reachGramian sys * sys.M j) + sys.Cᵀ * sys.C = 0 := by
  simpa only [Finset.smul_sum] using
    obsMixedGramian_lyapunov_of_isSymmOutput hA hSymm (fun _ ↦ γ) hP hQM

end RescalingAndHeat

/-- Square of the discrete average temperature output `y₁ = k⁻² ∑_i x_i` equals the all-ones
quadratic output `y₂ = xᵀ (k⁻⁴ 𝟏_{k²}) x`. -/
theorem heatAverageOutput_sq_eq (k : ℕ) (x : Fin (k ^ 2) → ℝ) :
    ((1 / (k : ℝ) ^ 2) * ∑ i : Fin (k ^ 2), x i) ^ 2 =
      x ⬝ᵥ (((1 / (k : ℝ) ^ 4) • Matrix.of (fun (_ _ : Fin (k ^ 2)) ↦ (1 : ℝ))) *ᵥ x) := by
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_pow]
  have hpow : (1 / (k : ℝ) ^ 2) ^ 2 = 1 / (k : ℝ) ^ 4 := by ring
  rw [hpow]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, sq, Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

end SystemBridges

/-! ### 4. Column Counts, Standing-Assumption Errata Witnesses, and `2 × 2` MIMO Witness -/

section ColumnCountsAndWitnesses

universe v

/-- Exact column count `|b| * |m|^k` of `IterCol m b k`. -/
theorem card_iterCol (m b : Type v) [Fintype m] [Fintype b] :
    ∀ k : ℕ, Fintype.card (IterCol m b k) = Fintype.card b * Fintype.card m ^ k
  | 0 => by change Fintype.card b = _; simp
  | k + 1 => by
      change Fintype.card (m × IterCol m b k) = _
      rw [Fintype.card_prod, card_iterCol m b k, pow_succ]; ring

/-- Exact column count `|p| * |m|^k` of `BarQACol m p k` (`i = k + 1`). -/
theorem card_barQACol (m p : Type v) [Fintype m] [Fintype p] :
    ∀ k : ℕ, Fintype.card (BarQACol m p k) = Fintype.card p * Fintype.card m ^ k
  | 0 => by change Fintype.card p = _; simp
  | k + 1 => by
      change Fintype.card (p × IterCol m m k) = _
      rw [Fintype.card_prod, card_iterCol m m k, pow_succ]; ring

/-- Exact column count `(k + 1) * |p| * |m|^k` of `BarQSCol m p k` (so `i * p * m^{i-1}` for the
1-based index `i = k + 1`). -/
theorem card_barQSCol (m p : Type v) [Fintype m] [Fintype p] :
    ∀ k : ℕ, Fintype.card (BarQSCol m p k) = (k + 1) * Fintype.card p * Fintype.card m ^ k
  | 0 => by change Fintype.card p = _; simp
  | k + 1 => by
      change Fintype.card ((m × BarQSCol m p k) ⊕ (p × IterCol m m k)) = _
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, card_barQSCol m p k,
        card_iterCol m m k, pow_succ]; ring

/-- At 1-based step `i = 3` (`k = 2`) with `m = p = Fin 1`, `\bar{Q}^S_3` has `3` columns rather
than `2 * p * m^{3-1} = 2`. -/
theorem barQSCol_three_counterexample :
    Fintype.card (BarQSCol (Fin 1) (Fin 1) 2) = 3 ∧
      Fintype.card (BarQSCol (Fin 1) (Fin 1) 2) ≠
        2 * Fintype.card (Fin 1) * Fintype.card (Fin 1) ^ 2 := by
  rw [card_barQSCol]; norm_num

private lemma isExpStableWith_neg_smul_one {d : ℕ} {α : ℝ} (hα : 0 < α) :
    IsExpStableWith ((-α) • (1 : Matrix (Fin d) (Fin d) ℝ)) α 1 := by
  refine ⟨hα, zero_lt_one, fun t ht ↦ ?_⟩
  have hexp : NormedSpace.exp (t • ((-α) • (1 : Matrix (Fin d) (Fin d) ℝ))) =
      Real.exp (-α * t) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [smul_smul, mul_comm t (-α), ← Algebra.algebraMap_eq_smul_one,
      ← NormedSpace.algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ, Algebra.algebraMap_eq_smul_one]
  have h1_le : ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    change ‖(1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x‖ ≤ 1 * ‖x‖
    simp [Matrix.toEuclideanLin]
  rw [hexp, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
  exact mul_le_of_le_one_right (Real.exp_pos _).le h1_le

private lemma l2_opNorm_finTwo_le {M : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hF : (M 0 0) ^ 2 + (M 0 1) ^ 2 + (M 1 0) ^ 2 + (M 1 1) ^ 2 ≤ c ^ 2) : ‖M‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x ↦ ?_
  change ‖M.toEuclideanLin x‖ ≤ c * ‖x‖
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg x))).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two]
  have c0 : (M.toEuclideanLin x).ofLp 0 = M 0 0 * x.ofLp 0 + M 0 1 * x.ofLp 1 := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have c1 : (M.toEuclideanLin x).ofLp 1 = M 1 0 * x.ofLp 0 + M 1 1 * x.ofLp 1 := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [c0, c1]
  have hcs : (M 0 0 * x.ofLp 0 + M 0 1 * x.ofLp 1) ^ 2 +
      (M 1 0 * x.ofLp 0 + M 1 1 * x.ofLp 1) ^ 2 ≤
      ((M 0 0) ^ 2 + (M 0 1) ^ 2 + (M 1 0) ^ 2 + (M 1 1) ^ 2) *
        (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) := by
    nlinarith [sq_nonneg (M 0 0 * x.ofLp 1 - M 0 1 * x.ofLp 0),
      sq_nonneg (M 1 0 * x.ofLp 1 - M 1 1 * x.ofLp 0)]
  exact hcs.trans (mul_le_mul_of_nonneg_right hF (add_nonneg (sq_nonneg _) (sq_nonneg _)))

private def zeroReachWitnessSys : System (Fin 2) (Fin 1) (Fin 1) where
  A := (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  B := Matrix.of fun i _ ↦ if i = 0 then 0 else 1
  C := 0
  N _ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then (1 / 2 : ℝ) else 0
  M := 0

/-- Exists a concrete `2 × 2` BQO system satisfying all standing assumptions (`A` Hurwitz stable,
`M_j` symmetric, `ExistsReachGramian sys`, `(reachGramian sys).PosSemidef`, `B ≠ 0`, `N ≠ 0`) for
which `x₀ = 0 ∈ ker(reachGramian sys)` has `L_c(0) = 0 ≠ ∞` (`¬ IsUnreachable`). -/
theorem not_isUnreachable_zero_system_witness :
    ∃ sys : System (Fin 2) (Fin 1) (Fin 1),
      sys.A.IsHurwitzStable ∧ sys.IsSymmOutput ∧ ExistsReachGramian sys ∧
        (reachGramian sys).PosSemidef ∧ sys.B ≠ 0 ∧ sys.N 0 ≠ 0 ∧
        reachGramian sys *ᵥ (0 : Fin 2 → ℝ) = 0 ∧
        reachEnergyFunctional sys.A sys.B sys.N 0 = 0 ∧
        ¬ IsUnreachable sys.A sys.B sys.N 0 := by
  refine ⟨zeroReachWitnessSys, ?_⟩
  have hExp : IsExpStableWith zeroReachWitnessSys.A 1 1 :=
    isExpStableWith_neg_smul_one zero_lt_one
  have hN_le : ‖zeroReachWitnessSys.N 0‖ ≤ 1 / 2 :=
    l2_opNorm_finTwo_le (by norm_num) (by simp [zeroReachWitnessSys])
  have hsum_lt : ∑ k : Fin 1, ‖zeroReachWitnessSys.N k‖ ^ 2 < 2 * (1 : ℝ) / (1 : ℝ) ^ 2 := by
    rw [Fin.sum_univ_one]
    have hsq : ‖zeroReachWitnessSys.N 0‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hN_le 2
    linarith
  have hP := existsReachGramian_of_sum_sq_lt hExp hsum_lt
  have hL0 : reachEnergyFunctional zeroReachWitnessSys.A zeroReachWitnessSys.B
      zeroReachWitnessSys.N 0 = 0 := le_antisymm (by
    rw [reachEnergyFunctional_def]
    exact (iInf_le _ 0).trans (iInf_le_of_le ⟨0, ⟨MemLp.zero, continuousOn_const,
      fun _ _ _ _ ↦ by simp, tendsto_const_nhds, rfl⟩⟩ (by simp))) bot_le
  exact ⟨hExp.isHurwitzStable, fun _ ↦ Matrix.transpose_zero, hP,
    posSemidef_reachGramian hExp.isHurwitzStable hP,
    fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0)
      (by simpa [zeroReachWitnessSys] using congrFun (congrFun h 1) 0),
    fun h ↦ (by norm_num : (1 / 2 : ℝ) ≠ 0)
      (by simpa [zeroReachWitnessSys] using congrFun (congrFun h 1) 1),
    Matrix.mulVec_zero _, hL0, by rw [isUnreachable_def, hL0]; exact ENNReal.zero_ne_top⟩

private def rescaleAltWitnessSys : System (Fin 2) (Fin 1) (Fin 1) where
  A := (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  B := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  C := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  N _ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 / 2 : ℝ) else 0
  M _ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

private lemma rescaleAltWitness_missing_A_ne_zero
    {P Q : Matrix (Fin 2) (Fin 2) ℝ} (hP_psd : P.PosSemidef)
    (hSymm : rescaleAltWitnessSys.IsSymmOutput) :
    rescaleAltWitnessSys.Aᵀ * Q + Q +
      (∑ j : Fin 1, rescaleAltWitnessSys.M j * P * rescaleAltWitnessSys.M j) +
      rescaleAltWitnessSys.Cᵀ * rescaleAltWitnessSys.C ≠ 0 := by
  intro hbad
  have hA_eq : rescaleAltWitnessSys.Aᵀ = -1 := by
    change ((-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ = -1
    rw [Matrix.transpose_smul, Matrix.transpose_one, neg_one_smul]
  have hcancel : rescaleAltWitnessSys.Aᵀ * Q + Q = 0 := by
    rw [hA_eq, Matrix.neg_mul, Matrix.one_mul, neg_add_cancel]
  rw [hcancel, zero_add] at hbad
  let e₀ : Fin 2 → ℝ := ![1, 0]
  have hM_nn : 0 ≤ e₀ ⬝ᵥ ((rescaleAltWitnessSys.M 0 * P * rescaleAltWitnessSys.M 0) *ᵥ e₀) := by
    have hpsdM : (rescaleAltWitnessSys.M 0 * P * rescaleAltWitnessSys.M 0).PosSemidef := by
      have hT : (rescaleAltWitnessSys.M 0)ᴴ = rescaleAltWitnessSys.M 0 := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact (hSymm 0).eq
      simpa only [hT] using hP_psd.mul_mul_conjTranspose_same (rescaleAltWitnessSys.M 0)
    simpa [star_trivial] using hpsdM.dotProduct_mulVec_nonneg e₀
  have hCC : e₀ ⬝ᵥ ((rescaleAltWitnessSys.Cᵀ * rescaleAltWitnessSys.C) *ᵥ e₀) = 1 := by
    simp [rescaleAltWitnessSys, e₀, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have h0 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ e₀ ⬝ᵥ (X *ᵥ e₀)) hbad
  simp only [Fin.sum_univ_one, Matrix.add_mulVec, dotProduct_add, Matrix.zero_mulVec,
    dotProduct_zero, hCC] at h0
  linarith

/-- Exists a concrete `2 × 2` BQO system with Hurwitz-stable `A`, symmetric `M ≠ 0`, nonzero
`B, C, N`, and rescaling parameter `γ = 1/2 ∈ (0, 1)` for which
`\tilde{Q}^A = obsAltGramian (sys.rescaleInput γ)` satisfies the repaired rescaled Lyapunov
equation with `\tilde{Q}^A * sys.A`, while omitting the right factor `sys.A` yields a nonzero
matrix. -/
theorem obsAltGramian_rescaleInput_missing_A_counterexample :
    ∃ (sys : System (Fin 2) (Fin 1) (Fin 1)) (γ : ℝ),
      γ ∈ Set.Ioo (0 : ℝ) 1 ∧ sys.A.IsHurwitzStable ∧ sys.IsSymmOutput ∧
        sys.B ≠ 0 ∧ sys.C ≠ 0 ∧ sys.N 0 ≠ 0 ∧ sys.M 0 ≠ 0 ∧
        ExistsReachGramian (sys.rescaleInput γ) ∧ ExistsObsAltGramian (sys.rescaleInput γ) ∧
        sys.Aᵀ * obsAltGramian (sys.rescaleInput γ) + obsAltGramian (sys.rescaleInput γ) * sys.A +
          (∑ j : Fin 1, sys.M j * reachGramian (sys.rescaleInput γ) * sys.M j) +
            sys.Cᵀ * sys.C = 0 ∧
        sys.Aᵀ * obsAltGramian (sys.rescaleInput γ) + obsAltGramian (sys.rescaleInput γ) +
          (∑ j : Fin 1, sys.M j * reachGramian (sys.rescaleInput γ) * sys.M j) +
            sys.Cᵀ * sys.C ≠ 0 := by
  refine ⟨rescaleAltWitnessSys, 1 / 2, ?_⟩
  have hExp : IsExpStableWith rescaleAltWitnessSys.A 1 1 :=
    isExpStableWith_neg_smul_one zero_lt_one
  have hExp' : IsExpStableWith (rescaleAltWitnessSys.rescaleInput (1 / 2)).A 1 1 := hExp
  have hN0_eq : (rescaleAltWitnessSys.rescaleInput (1 / 2)).N 0 =
      (1 / 2 : ℝ) • rescaleAltWitnessSys.N 0 := rfl
  have hM0_eq : (rescaleAltWitnessSys.rescaleInput (1 / 2)).M 0 =
      rescaleAltWitnessSys.M 0 := rfl
  have hN_le : ‖(rescaleAltWitnessSys.rescaleInput (1 / 2)).N 0‖ ≤ 1 / 4 := by
    rw [hN0_eq]
    exact l2_opNorm_finTwo_le (by norm_num) (by simp [rescaleAltWitnessSys]; norm_num)
  have hM_le : ‖(rescaleAltWitnessSys.rescaleInput (1 / 2)).M 0‖ ≤ 1 / √2 := by
    rw [hM0_eq]
    exact l2_opNorm_finTwo_le (div_nonneg zero_le_one (Real.sqrt_nonneg 2))
      (by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        simp [rescaleAltWitnessSys]; norm_num)
  have hNM_lt : max (∑ k : Fin 1, ‖(rescaleAltWitnessSys.rescaleInput (1 / 2)).N k‖ ^ 2)
      (∑ j : Fin 1, ‖(rescaleAltWitnessSys.rescaleInput (1 / 2)).M j‖ ^ 2) <
      2 * (1 : ℝ) / (1 : ℝ) ^ 2 := by
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
    have h1 : ‖(rescaleAltWitnessSys.rescaleInput (1 / 2)).N 0‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hN_le 2
    have h2 : ‖(rescaleAltWitnessSys.rescaleInput (1 / 2)).M 0‖ ^ 2 ≤ 1 / 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hM_le 2).trans_eq (by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])
    exact max_lt (by linarith) (by linarith)
  have hP := existsReachGramian_of_sum_sq_lt hExp' (lt_of_le_of_lt (le_max_left _ _) hNM_lt)
  have hQA := existsObsAltGramian_of_sum_sq_lt hExp' hNM_lt
  have hSymm : rescaleAltWitnessSys.IsSymmOutput := fun _ ↦ by
    change ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    rw [Matrix.transpose_smul, Matrix.transpose_one]
  have hB_ne : rescaleAltWitnessSys.B ≠ 0 := fun h ↦
    (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [rescaleAltWitnessSys] using congrFun (congrFun h 0) 0)
  have hC_ne : rescaleAltWitnessSys.C ≠ 0 := fun h ↦
    (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [rescaleAltWitnessSys] using congrFun (congrFun h 0) 0)
  have hN_ne : rescaleAltWitnessSys.N 0 ≠ 0 := fun h ↦
    (by norm_num : (1 / 2 : ℝ) ≠ 0)
      (by simpa [rescaleAltWitnessSys] using congrFun (congrFun h 0) 1)
  have hM_ne : rescaleAltWitnessSys.M 0 ≠ 0 := fun h ↦
    (by norm_num : (1 / 2 : ℝ) ≠ 0)
      (by simpa [rescaleAltWitnessSys] using congrFun (congrFun h 0) 0)
  exact ⟨⟨by norm_num, by norm_num⟩, hExp.isHurwitzStable, hSymm, hB_ne, hC_ne, hN_ne, hM_ne,
    hP, hQA, obsAltGramian_rescaleInput_lyapunov hExp.isHurwitzStable hSymm (1 / 2) hP hQA,
    rescaleAltWitness_missing_A_ne_zero (posSemidef_reachGramian hExp'.isHurwitzStable hP) hSymm⟩

/-- Non-degenerate `2 × 2` MIMO (`n = 2, m = 2, p = 2`) BQO benchmark system with coupled
off-diagonal bilinear matrices `N₀, N₁` and symmetric coupled quadratic output matrices `M₀, M₁`. -/
def mimoBQOWitness : System (Fin 2) (Fin 2) (Fin 2) where
  A := (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  B := 1
  C := 1
  N k := if k = 0 then Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 / 2 : ℝ) else 0
    else Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then (1 / 2 : ℝ) else 0
  M j := if j = 0 then Matrix.of fun a b ↦ if a = 0 ∧ b = 0 then (1 / 2 : ℝ) else 0
    else Matrix.of fun a b ↦ if a ≠ b then (1 / 2 : ℝ) else 0

/-- Joint intended-domain non-vacuity check: `mimoBQOWitness` is genuinely BQO (`¬ IsBilinear` and
`¬ IsLQO`), has symmetric quadratic outputs, controllable `(A, B)`, observable `(A, C)`, satisfies
the strict small-gain threshold `gammaQS mimoBQOWitness < 2α / β²`, and possesses positive-definite
unique Lyapunov Gramians `P`, `Q^S = Q^P`, and `Q^A`. -/
theorem mimoBQOWitness_spec :
    ¬ mimoBQOWitness.IsBilinear ∧
      ¬ mimoBQOWitness.IsLQO ∧
      mimoBQOWitness.IsSymmOutput ∧
      IsExpStableWith mimoBQOWitness.A 2 1 ∧
      mimoBQOWitness.A.IsControllable mimoBQOWitness.B ∧
      mimoBQOWitness.A.IsObservable mimoBQOWitness.C ∧
      gammaQS mimoBQOWitness < 2 * (2 : ℝ) / (1 : ℝ) ^ 2 ∧
      ExistsReachGramian mimoBQOWitness ∧
      ExistsObsStdGramian mimoBQOWitness ∧
      ExistsObsPadhiGramian mimoBQOWitness ∧
      ExistsObsAltGramian mimoBQOWitness ∧
      (reachGramian mimoBQOWitness).PosDef ∧
      (obsStdGramian mimoBQOWitness).PosDef ∧
      (obsAltGramian mimoBQOWitness).PosDef ∧
      obsStdGramian mimoBQOWitness = obsPadhiGramian mimoBQOWitness := by
  have hnotBil : ¬ mimoBQOWitness.IsBilinear := fun h ↦
    (by norm_num : (1 / 2 : ℝ) ≠ 0) (by simpa [mimoBQOWitness] using congrFun (congrFun (h 0) 0) 0)
  have hnotLQO : ¬ mimoBQOWitness.IsLQO := fun h ↦
    (by norm_num : (1 / 2 : ℝ) ≠ 0) (by simpa [mimoBQOWitness] using congrFun (congrFun (h 0) 0) 1)
  have hSymm : mimoBQOWitness.IsSymmOutput := fun j ↦ by
    ext a b; fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [mimoBQOWitness]
  have hExp : IsExpStableWith mimoBQOWitness.A 2 1 :=
    isExpStableWith_neg_smul_one (by norm_num : (0 : ℝ) < 2)
  have hctrl : mimoBQOWitness.A.IsControllable mimoBQOWitness.B := by
    rw [Matrix.isControllable_iff, eq_top_iff]; intro v _
    simpa [mimoBQOWitness] using
      Matrix.mulVec_mem_reachableSubmodule mimoBQOWitness.A (1 : Matrix (Fin 2) (Fin 2) ℝ) v
  have hobs : mimoBQOWitness.A.IsObservable mimoBQOWitness.C := by
    rw [Matrix.isObservable_iff_forall_eq_zero]; intro v hv
    simpa [mimoBQOWitness] using hv 0
  have hN0 : ‖mimoBQOWitness.N 0‖ ≤ 1 / 2 :=
    l2_opNorm_finTwo_le (by norm_num) (by simp [mimoBQOWitness])
  have hN1 : ‖mimoBQOWitness.N 1‖ ≤ 1 / 2 :=
    l2_opNorm_finTwo_le (by norm_num) (by simp [mimoBQOWitness])
  have hM0 : ‖mimoBQOWitness.M 0‖ ≤ 1 / 2 :=
    l2_opNorm_finTwo_le (by norm_num) (by simp [mimoBQOWitness])
  have hM1 : ‖mimoBQOWitness.M 1‖ ≤ 1 / √2 :=
    l2_opNorm_finTwo_le (div_nonneg zero_le_one (Real.sqrt_nonneg 2))
      (by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        simp [mimoBQOWitness]; norm_num)
  have hsumN : ∑ k : Fin 2, ‖mimoBQOWitness.N k‖ ^ 2 ≤ 1 / 2 := by
    rw [Fin.sum_univ_two]
    have s0 := pow_le_pow_left₀ (norm_nonneg _) hN0 2
    have s1 := pow_le_pow_left₀ (norm_nonneg _) hN1 2
    linarith
  have hsumM : ∑ j : Fin 2, ‖mimoBQOWitness.M j‖ ^ 2 ≤ 3 / 4 := by
    rw [Fin.sum_univ_two]
    have s0 := pow_le_pow_left₀ (norm_nonneg _) hM0 2
    have s1 : ‖mimoBQOWitness.M 1‖ ^ 2 ≤ 1 / 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hM1 2).trans_eq
        (by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])
    linarith
  have hΓQS_lt : gammaQS mimoBQOWitness < 2 * (2 : ℝ) / (1 : ℝ) ^ 2 := by
    have hle : gammaQS mimoBQOWitness ≤ 3 / 4 :=
      max_le ((gammaP_le_sum_sq mimoBQOWitness).trans (hsumN.trans (by norm_num)))
        (max_le ((norm_mathcalNT_sq_le_sum_sq mimoBQOWitness).trans (hsumN.trans (by norm_num)))
          ((norm_mathcalM_sq_le_sum_sq mimoBQOWitness).trans hsumM))
    linarith
  have hΓP_lt : gammaP mimoBQOWitness < 2 * (2 : ℝ) / (1 : ℝ) ^ 2 :=
    (le_max_left _ _).trans_lt hΓQS_lt
  have hΓQA_lt : gammaQA mimoBQOWitness < 2 * (2 : ℝ) / (1 : ℝ) ^ 2 :=
    (max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hΓQS_lt
  have hP := existsReachGramian_of_gammaP_lt hExp hΓP_lt
  have hQS := existsObsStdGramian_of_gammaQS_lt hExp hΓQS_lt
  have hQP := existsObsPadhiGramian_of_gammaQS_lt hExp hΓQS_lt
  have hQA := existsObsAltGramian_of_gammaQA_lt hExp hΓQA_lt
  have hP_pd := posDef_reachGramian_of_isControllable hExp hΓP_lt hctrl
  have hQS_pd := posDef_obsStdGramian_of_isObservable hExp hΓQS_lt hobs
  have hQA_pd : (obsAltGramian mimoBQOWitness).PosDef :=
    ((existsUnique_obsAlt_lyapunov_of_isSymmOutput hExp.isHurwitzStable hSymm
      hP_pd.posSemidef).2 (obsAltGramian mimoBQOWitness)
      (obsAltGramian_lyapunov_of_isSymmOutput hExp.isHurwitzStable hSymm hP hQA)).2.2 hobs
  exact ⟨hnotBil, hnotLQO, hSymm, hExp, hctrl, hobs, hΓQS_lt, hP, hQS, hQP, hQA, hP_pd, hQS_pd,
    hQA_pd, obsStdGramian_eq_obsPadhiGramian_of_gammaQS_lt hExp hΓQS_lt⟩

/-- Separation `Q^A_T ≠ Q^A` (`bqo_bt.tex` line 926): on `mimoBQOWitness`, the truncated
alternative observability Gramian `truncObsAltGramian` differs strictly from the full alternative
observability Gramian `obsAltGramian`. -/
theorem truncObsAltGramian_ne_obsAltGramian_witness :
    truncObsAltGramian mimoBQOWitness ≠ obsAltGramian mimoBQOWitness := by
  have hspec := mimoBQOWitness_spec
  have hA := hspec.2.2.2.1.isHurwitzStable
  have hQA := hspec.2.2.2.2.2.2.2.2.2.2.1
  have hP1 : reachTerm mimoBQOWitness 1 = (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine hA.eq_of_mul_add_mul_transpose_eq ?_
    have h1 := reachTerm_one_lyapunov (sys := mimoBQOWitness) hA
    have h2 : mimoBQOWitness.A * ((1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) +
        ((1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * mimoBQOWitness.Aᵀ +
        mimoBQOWitness.B * mimoBQOWitness.Bᵀ = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [mimoBQOWitness] <;> norm_num
    exact (eq_neg_of_add_eq_zero_left h1).trans (eq_neg_of_add_eq_zero_left h2).symm
  have hP2 : reachTerm mimoBQOWitness 2 = (1 / 64 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine hA.eq_of_mul_add_mul_transpose_eq ?_
    have h1 := reachTerm_succ_lyapunov (sys := mimoBQOWitness) hA (i := 2) le_rfl
    rw [show 2 - 1 = 1 from rfl, hP1] at h1
    have h2 : mimoBQOWitness.A * ((1 / 64 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) +
        ((1 / 64 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * mimoBQOWitness.Aᵀ +
        ∑ k : Fin 2, mimoBQOWitness.N k * ((1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
          (mimoBQOWitness.N k)ᵀ = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [mimoBQOWitness, Fin.sum_univ_two, Matrix.mul_apply] <;> norm_num
    exact (eq_neg_of_add_eq_zero_left h1).trans (eq_neg_of_add_eq_zero_left h2).symm
  have hP3 : reachTerm mimoBQOWitness 3 = (1 / 1024 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine hA.eq_of_mul_add_mul_transpose_eq ?_
    have h1 := reachTerm_succ_lyapunov (sys := mimoBQOWitness) hA (i := 3) (by omega)
    rw [show 3 - 1 = 2 from rfl, hP2] at h1
    have h2 : mimoBQOWitness.A * ((1 / 1024 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) +
        ((1 / 1024 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * mimoBQOWitness.Aᵀ +
        ∑ k : Fin 2, mimoBQOWitness.N k * ((1 / 64 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
          (mimoBQOWitness.N k)ᵀ = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [mimoBQOWitness, Fin.sum_univ_two, Matrix.mul_apply] <;> norm_num
    exact (eq_neg_of_add_eq_zero_left h1).trans (eq_neg_of_add_eq_zero_left h2).symm
  have hQA4 : obsAltTerm mimoBQOWitness 4 =
      Matrix.diagonal ![1 / 8192, 1 / 16384] := by
    refine hA.transpose.eq_of_mul_add_mul_transpose_eq ?_
    have h1 := obsAltTerm_succ_lyapunov (sys := mimoBQOWitness) hA (i := 4) (by omega)
    rw [show 4 - 1 = 3 from rfl, hP3] at h1
    have h2 : mimoBQOWitness.Aᵀ * Matrix.diagonal ![1 / 8192, 1 / 16384] +
        Matrix.diagonal ![1 / 8192, 1 / 16384] * mimoBQOWitness.Aᵀᵀ +
        ∑ j : Fin 2, mimoBQOWitness.M j * ((1 / 1024 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
          (mimoBQOWitness.M j)ᵀ = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [mimoBQOWitness, Fin.sum_univ_two, Matrix.mul_apply] <;> norm_num
    simpa only [Matrix.transpose_transpose] using
      (eq_neg_of_add_eq_zero_left h1).trans (eq_neg_of_add_eq_zero_left h2).symm
  have hsum_split : obsAltGramian mimoBQOWitness =
      truncObsAltGramian mimoBQOWitness + ∑' k : ℕ, obsAltTerm mimoBQOWitness (k + 4) := by
    change (∑' i : ℕ, obsAltTerm mimoBQOWitness i) = _
    rw [hQA.2.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hQA.2).tsum_eq_zero_add,
      ((summable_nat_add_iff 2).mpr hQA.2).tsum_eq_zero_add,
      ((summable_nat_add_iff 3).mpr hQA.2).tsum_eq_zero_add]
    have h0 : obsAltTerm mimoBQOWitness 0 = 0 := rfl
    rw [h0, zero_add, truncObsAltGramian_def]
    simp only [Nat.zero_add, Nat.add_assoc]
    abel
  have htail_psd : (∑' k : ℕ, obsAltTerm mimoBQOWitness (k + 4)).PosSemidef :=
    posSemidef_tsum_mat ((summable_nat_add_iff 4).mpr hQA.2) fun k ↦
      posSemidef_obsAltTerm hA (k + 4)
  have htail_sub : (∑' k : ℕ, obsAltTerm mimoBQOWitness (k + 4)) - obsAltTerm mimoBQOWitness 4 =
      ∑' k : ℕ, obsAltTerm mimoBQOWitness (k + 5) := by
    rw [((summable_nat_add_iff 4).mpr hQA.2).tsum_eq_zero_add]; simp
  have htail5_psd : (∑' k : ℕ, obsAltTerm mimoBQOWitness (k + 5)).PosSemidef :=
    posSemidef_tsum_mat ((summable_nat_add_iff 5).mpr hQA.2) fun k ↦
      posSemidef_obsAltTerm hA (k + 5)
  have hnn5 : 0 ≤ (∑' k : ℕ, obsAltTerm mimoBQOWitness (k + 5)) 0 0 := by
    simpa [Matrix.mulVec, dotProduct] using
      htail5_psd.dotProduct_mulVec_nonneg (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
  have hpos_tail : 0 < (∑' k : ℕ, obsAltTerm mimoBQOWitness (k + 4)) 0 0 := by
    have h4 : obsAltTerm mimoBQOWitness 4 0 0 = 1 / 8192 := by simp [hQA4]
    have hdiff0 : (∑' k : ℕ, obsAltTerm mimoBQOWitness (k + 4)) 0 0 -
        obsAltTerm mimoBQOWitness 4 0 0 = (∑' k : ℕ, obsAltTerm mimoBQOWitness (k + 5)) 0 0 :=
      congrFun (congrFun htail_sub 0) 0
    linarith
  intro heq
  have h0 : (∑' k : ℕ, obsAltTerm mimoBQOWitness (k + 4)) 0 0 = 0 := by
    have hmat : ∑' k : ℕ, obsAltTerm mimoBQOWitness (k + 4) = 0 := by
      have h1 := congrArg (· - truncObsAltGramian mimoBQOWitness) hsum_split
      rw [heq, sub_self, add_sub_cancel_left] at h1
      exact h1.symm
    simp [hmat]
  linarith

end ColumnCountsAndWitnesses

end Papers.arxiv_2507_03684

end
