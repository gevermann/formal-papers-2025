module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumik Ghosh, Sathyawageeswar Subramanian,
   Wei Zhan, "Unconditional Pseudorandomness against Shallow Quantum Circuits",
   arXiv:2507.18796, https://arxiv.org/abs/2507.18796. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18796.AC0QNC
public import Papers.arxiv_2507_18796.SubspaceDesign
import CslibFrontier.Probability.SmallBias.AlmostIndependent
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Unconditional pseudoentanglement against `QNC⁰` and `AC⁰ ∘ QNC⁰`

This module combines the `AC⁰ ∘ QNC⁰` and `QNC⁰` pseudorandom state theorems (`AC0QNC.lean`,
`QNCPRS.lean`) with random `d`-dimensional phased subspace state designs (`SubspaceDefs.lean`,
`SubspaceDesign.lean`) and a Rényi-2 lower bound on von Neumann entropy to prove
**Corollary `col:pre`** of `arXiv:2507.18796`: random phased subspace states with a `4`-wise
independent phase distribution yield unconditional pseudoentanglement against both `QNC⁰`
(`d = ω(log n)`) and `AC⁰ ∘ QNC⁰` with `polylog(n)` ancillae (`d = log^{ω(1)} n`).

## Main results

* `Papers.arxiv_2507_18796.neg_logb_frobNormSq_le_vonNeumannEntropy`: Rényi-2 entropy lower bound
  `-log₂(Tr(ρ²)) ≤ S(ρ)` for every density matrix `ρ`.
* `Papers.arxiv_2507_18796.expect_vonNeumannEntropy_ge_of_approxStateDesign`: expected
  entanglement entropy lower bound `|S| - 2` for approximate state `2`-designs.
* `Papers.arxiv_2507_18796.exists_fourWiseIndependent_phaseDist`: explicit existence of a
  `4`-wise independent phase distribution on `(Fin n → Bool) → Bool`.
* `Papers.arxiv_2507_18796.corollary_pre_phasedSubspace_4wise`: **Corollary `col:pre`**.
* `Papers.arxiv_2507_18796.demonstratesPseudoentanglement_phasedSubspace_4wise`: explicit
  `DemonstratesPseudoentanglement` instantiation for **Corollary `col:pre`**.

## References

* S. Ghosh, S. Subramanian, W. Zhan, *Unconditional Pseudorandomness against Shallow Quantum
  Circuits*, arXiv:2507.18796.
-/

public section

namespace Papers.arxiv_2507_18796

open Matrix Finset MeasureTheory
open scoped BigOperators ENNReal ComplexOrder MatrixOrder

/-! ### Rényi-2 entropy lower bound and Corollary `col:pre` (Pseudoentanglement) -/

/-- **Rényi-2 lower bound on von Neumann entropy**: for every density matrix `ρ`,
`-log₂(Tr(ρ²)) ≤ S(ρ)`. -/
theorem neg_logb_frobNormSq_le_vonNeumannEntropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    -Real.logb 2 (frobNormSq ρ) ≤ vonNeumannEntropy ρ := by
  have hH : ρ.IsHermitian := hρ.posSemidef.isHermitian
  let ev := hH.eigenvalues
  have hev_nn : ∀ i : ι, 0 ≤ ev i := fun i => hρ.posSemidef.eigenvalues_nonneg i
  have hev_sum : ∑ i : ι, ev i = 1 := by
    have htr := congrArg Complex.re hH.trace_eq_sum_eigenvalues
    rw [hρ.trace_eq_one, Complex.one_re, Complex.re_sum] at htr
    simpa [ev] using htr.symm
  have hP_eq : frobNormSq ρ = ∑ i : ι, ev i ^ 2 := by
    rw [frobNormSq_eq_re_trace_conjTranspose_mul, hH.eq]
    let U := hH.eigenvectorUnitary
    let D : Matrix ι ι ℂ := diagonal fun i => (ev i : ℂ)
    have hUD : Unitary.conjStarAlgAut ℂ _ (star U) ρ = D :=
      hH.conjStarAlgAut_star_eigenvectorUnitary
    rw [← Matrix.trace_conjStarAlgAut (star U) (ρ * ρ), map_mul, hUD]
    change (D * D).trace.re = _
    rw [diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [sq]
  have hP_pos : 0 < frobNormSq ρ := by
    rw [hP_eq]
    by_contra hle
    push Not at hle
    have hzero : ∀ i : ι, ev i = 0 := fun i => by
      have hsq : ev i ^ 2 ≤ 0 :=
        (Finset.single_le_sum (fun j _ => sq_nonneg (ev j)) (Finset.mem_univ i)).trans hle
      nlinarith
    have : ∑ i : ι, ev i = 0 := Finset.sum_eq_zero fun i _ => hzero i
    linarith
  set P := frobNormSq ρ
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hstep : ∑ i : ι, ev i * Real.log (ev i) ≤ Real.log P := by
    have hterm : ∀ i : ι, ev i * Real.log (ev i) - ev i * Real.log P ≤ ev i ^ 2 / P - ev i := by
      intro i
      rcases eq_or_lt_of_le (hev_nn i) with h0 | hpos
      · rw [← h0]; simp
      · have hle := Real.log_le_sub_one_of_pos (div_pos hpos hP_pos)
        rw [Real.log_div hpos.ne' hP_pos.ne'] at hle
        have hmul := mul_le_mul_of_nonneg_left hle hpos.le
        have hrhs : ev i * (ev i / P - 1) = ev i ^ 2 / P - ev i := by ring
        linarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hterm i
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div,
      hev_sum, one_mul, ← hP_eq, div_self hP_pos.ne', sub_self] at hsum
    linarith
  rw [vonNeumannEntropy_eq_neg_sum_eigenvalues hH]
  simp only [Real.logb]
  rw [show (∑ i : ι, ev i * (Real.log (ev i) / Real.log 2)) =
      (∑ i : ι, ev i * Real.log (ev i)) / Real.log 2 by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring]
  have hdiv := div_le_div_of_nonneg_right hstep hlog2.le
  linarith

/-- Expected entanglement entropy lower bound for an approximate state `2`-design: across any cut
`S` with `|S| ≤ n / 2`, if `ε ≤ 2^{-|S|}`, then `𝔼_{ψ ~ E}[S(ρ_S)] ≥ |S| - 2`. -/
theorem expect_vonNeumannEntropy_ge_of_approxStateDesign {n : ℕ} {E : StateEnsemble n} {ε : ℝ}
    (hE : IsApproxStateDesign E 2 ε) (S : Finset (Fin n)) (hSn : 2 * S.card ≤ n)
    (hε_le : ε ≤ ((2 : ℝ) ^ S.card)⁻¹) :
    (S.card : ℝ) - 2 ≤
      E.expectReal (fun ψ => vonNeumannEntropy (reducedState S (Cslib.Quantum.pureState ψ))) := by
  have hsum1 : ∑ i : E.Index, (E.weight i).toReal = 1 := by
    have h := E.weight.tsum_coe; rw [tsum_fintype] at h
    have h' := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_sum (fun i _ => PMF.apply_ne_top E.weight i), ENNReal.toReal_one] at h'
  have hpur_le : E.expectReal (fun ψ => frobNormSq (reducedState S (Cslib.Quantum.pureState ψ))) ≤
      4 * ((2 : ℝ) ^ S.card)⁻¹ := by
    have hdes := expect_frobNormSq_reducedState_le_of_approxStateDesign hE S
    have hhaar_sub := expected_frobNormSq_sub_maxMixed_haar_le S
    have hshift : (∫ U, frobNormSq (reducedState S (Cslib.Quantum.pureState (haarState n U)))
          ∂(haarUnitaryMeasure (Fin n → Bool))) ≤
        (2 : ℝ) ^ S.card / (2 : ℝ) ^ n + ((2 : ℝ) ^ S.card)⁻¹ := by
      have : CompactSpace (Matrix.unitaryGroup (Fin n → Bool) ℂ) :=
        isCompact_iff_compactSpace.mp (isCompact_unitaryGroup (Fin n → Bool))
      have : IsProbabilityMeasure (haarUnitaryMeasure (Fin n → Bool)) :=
        isProbabilityMeasure_haarUnitary (Fin n → Bool)
      have hpt : ∀ U : Matrix.unitaryGroup (Fin n → Bool) ℂ,
          frobNormSq (reducedState S (Cslib.Quantum.pureState (haarState n U)) -
            maxMixed ({i : Fin n // i ∈ S} → Bool)) =
          frobNormSq (reducedState S (Cslib.Quantum.pureState (haarState n U))) -
            ((2 : ℝ) ^ S.card)⁻¹ := fun U => by
        have hdm := isDensityMatrix_reducedState S
          (Cslib.Quantum.isDensityMatrix_pureState (norm_haarState n U))
        rw [frobNormSq_sub_maxMixed hdm.posSemidef.isHermitian hdm.trace_eq_one,
          frobNormSq_eq_re_trace_conjTranspose_mul, hdm.posSemidef.isHermitian.eq]
        simp
      have hint : Integrable (fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
          frobNormSq (reducedState S (Cslib.Quantum.pureState (haarState n U))))
          (haarUnitaryMeasure (Fin n → Bool)) := by
        have hcont : Continuous fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
            frobNormSq (reducedState S (Cslib.Quantum.pureState (haarState n U))) := by
          have hc : ∀ z : Fin n → Bool,
              Continuous fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
                (haarState n U).ofLp z := fun z => by
            have heq : (fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ => (haarState n U).ofLp z) =
                fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
                  (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) z (bitZero n) := by
              funext U; simp [haarState_eq, Matrix.mulVec, dotProduct]
            rw [heq]
            have h1 : Continuous
                (fun M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ => M z (bitZero n)) :=
              (continuous_apply (bitZero n)).comp (continuous_apply z)
            exact h1.comp continuous_subtype_val
          simp_rw [frobNormSq_eq_sum_norm_sq, reducedState_apply, Cslib.Quantum.pureState_apply]
          exact continuous_finsetSum Finset.univ fun a₁ _ =>
            continuous_finsetSum Finset.univ fun a₂ _ =>
              (Continuous.norm (continuous_finsetSum Finset.univ fun b _ =>
                (hc ((qubitSplitEquiv S).symm (a₁, b))).mul
                  (continuous_star.comp (hc ((qubitSplitEquiv S).symm (a₂, b)))))).pow 2
        exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      simp_rw [hpt] at hhaar_sub
      rw [integral_sub hint (integrable_const _)] at hhaar_sub
      simp only [integral_const, smul_eq_mul, MeasureTheory.probReal_univ, one_mul] at hhaar_sub
      linarith
    have hpow_le : (2 : ℝ) ^ S.card / (2 : ℝ) ^ n ≤ ((2 : ℝ) ^ S.card)⁻¹ := by
      have h2S : (2 : ℝ) ^ S.card * (2 : ℝ) ^ S.card ≤ (2 : ℝ) ^ n := by
        rw [← pow_add, show S.card + S.card = 2 * S.card by ring]
        exact pow_le_pow_right₀ (by norm_num) hSn
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n),
        inv_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ S.card)]
      linarith
    have hinv_nn : (0 : ℝ) ≤ ((2 : ℝ) ^ S.card)⁻¹ := by positivity
    linarith
  -- Apply Jensen on `-log₂` (`Real.log x ≤ x - 1`) to `P_i = frobNormSq (reducedState S ...)`.
  let Pbar : ℝ := E.expectReal fun ψ => frobNormSq (reducedState S (Cslib.Quantum.pureState ψ))
  have hP_pos_i : ∀ i : E.Index,
      0 < frobNormSq (reducedState S (Cslib.Quantum.pureState (E.state i))) := fun i => by
    have hdm := isDensityMatrix_reducedState S
      (Cslib.Quantum.isDensityMatrix_pureState (E.norm_eq_one i))
    have hcs := traceNorm_le_sqrt_card_mul_frobNorm
      (reducedState S (Cslib.Quantum.pureState (E.state i)))
    rw [traceNorm_eq_one_of_isDensityMatrix hdm] at hcs
    have hfr_pos : 0 < frobNorm (reducedState S (Cslib.Quantum.pureState (E.state i))) := by
      by_contra hle; push Not at hle
      have h0 : frobNorm (reducedState S (Cslib.Quantum.pureState (E.state i))) = 0 :=
        le_antisymm hle (frobNorm_nonneg _)
      rw [h0, mul_zero] at hcs; linarith
    rw [← frobNorm_sq]; positivity
  have hPbar_pos : 0 < Pbar := by
    dsimp only [Pbar]; rw [StateEnsemble.expectReal_eq]
    by_contra hle; push Not at hle
    have hzero : ∀ i : E.Index, (E.weight i).toReal = 0 := fun i => by
      have h1 : (E.weight i).toReal *
          frobNormSq (reducedState S (Cslib.Quantum.pureState (E.state i))) ≤ 0 :=
        (Finset.single_le_sum (fun j _ => mul_nonneg ENNReal.toReal_nonneg (hP_pos_i j).le)
          (Finset.mem_univ i)).trans hle
      have h2 := mul_nonneg (ENNReal.toReal_nonneg (a := E.weight i)) (hP_pos_i i).le
      have h3 : (E.weight i).toReal *
          frobNormSq (reducedState S (Cslib.Quantum.pureState (E.state i))) = 0 := le_antisymm h1 h2
      exact (mul_eq_zero.mp h3).resolve_right (hP_pos_i i).ne'
    have : ∑ i : E.Index, (E.weight i).toReal = 0 := Finset.sum_eq_zero fun i _ => hzero i
    linarith
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hjensen : -Real.logb 2 Pbar ≤
      E.expectReal (fun ψ => -Real.logb 2 (frobNormSq (reducedState S (Cslib.Quantum.pureState ψ))))
        := by
    have hlog_le : ∑ i : E.Index, (E.weight i).toReal *
        Real.log (frobNormSq (reducedState S (Cslib.Quantum.pureState (E.state i)))) ≤
        Real.log Pbar := by
      have hterm : ∀ i : E.Index, (E.weight i).toReal *
          (Real.log (frobNormSq (reducedState S (Cslib.Quantum.pureState (E.state i)))) -
            Real.log Pbar) ≤
          (E.weight i).toReal *
            (frobNormSq (reducedState S (Cslib.Quantum.pureState (E.state i))) / Pbar - 1) :=
              fun i => by
        have h1 := Real.log_le_sub_one_of_pos (div_pos (hP_pos_i i) hPbar_pos)
        rw [Real.log_div (hP_pos_i i).ne' hPbar_pos.ne'] at h1
        exact mul_le_mul_of_nonneg_left h1 ENNReal.toReal_nonneg
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hterm i
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul,
        ← mul_div_assoc, ← Finset.sum_div] at hsum
      have hPb_eq : ∑ i : E.Index, (E.weight i).toReal *
          frobNormSq (reducedState S (Cslib.Quantum.pureState (E.state i))) = Pbar :=
        (StateEnsemble.expectReal_eq E
          (fun ψ => frobNormSq (reducedState S (Cslib.Quantum.pureState ψ)))).symm
      rw [hPb_eq, div_self hPbar_pos.ne', sub_self] at hsum
      linarith
    rw [StateEnsemble.expectReal_eq]
    simp only [Real.logb, mul_neg, Finset.sum_neg_distrib]
    have hrew : ∑ i : E.Index, (E.weight i).toReal *
          (Real.log (frobNormSq (reducedState S (Cslib.Quantum.pureState (E.state i)))) /
            Real.log 2) =
        (∑ i : E.Index, (E.weight i).toReal *
          Real.log (frobNormSq (reducedState S (Cslib.Quantum.pureState (E.state i))))) /
          Real.log 2 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrew]
    have hdiv := div_le_div_of_nonneg_right hlog_le hlog2.le
    linarith
  have hmon : (S.card : ℝ) - 2 ≤ -Real.logb 2 Pbar := by
    have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hPbar_pos hpur_le
    have hval : Real.logb 2 (4 * ((2 : ℝ) ^ S.card)⁻¹) = 2 - (S.card : ℝ) := by
      rw [Real.logb_mul (by norm_num) (by positivity),
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      ring
    linarith
  have hpt_ent : E.expectReal (fun ψ => -Real.logb 2
      (frobNormSq (reducedState S (Cslib.Quantum.pureState ψ)))) ≤
      E.expectReal (fun ψ => vonNeumannEntropy (reducedState S (Cslib.Quantum.pureState ψ))) := by
    rw [StateEnsemble.expectReal_eq, StateEnsemble.expectReal_eq]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    exact neg_logb_frobNormSq_le_vonNeumannEntropy
      (isDensityMatrix_reducedState S (Cslib.Quantum.isDensityMatrix_pureState (E.norm_eq_one i)))
  linarith

/-- Explicit existence of a `4`-wise independent phase distribution `μf` on `(Fin n → Bool) → Bool`
(namely the uniform distribution over all Boolean functions on `Fin n → Bool`). -/
theorem exists_fourWiseIndependent_phaseDist (n : ℕ) :
    ∃ μf : PMF ((Fin n → Bool) → Bool), Cslib.BitString.IsKWiseIndependent 4 μf :=
  ⟨Cslib.Probability.PMF.uniformOfFintype ((Fin n → Bool) → Bool),
    Cslib.BitString.isKWiseIndependent_uniformOfFintype 4⟩

/-- **Corollary `col:pre`** (`main.tex` L670):
Let `E_sub n := phasedSubspaceEnsemble (hdn n) (μf n)` be the ensemble of `d n`-dimensional random
phased subspace states instantiated with any `4`-wise independent phase distribution `μf n`. Then:
1. If `d n = ω(log n)`, `E_sub` is a **PRS** against single-bit-output `QNC⁰` circuits of any
   constant depth `dQ`.
2. If `d n = log^{ω(1)} n`, `E_sub` is a **PRS** against `AC⁰ ∘ QNC⁰` circuits with `polylog(n)`
   ancillae.
3. For every `n`, every state `|ψ_{S,f}⟩` in the ensemble, and every cut `A ⊆ Fin n`, its von
   Neumann entanglement entropy across `A` is at most `d n`. -/
theorem corollary_pre_phasedSubspace_4wise
    (d : ℕ → ℕ) (hdn : ∀ n, d n ≤ n)
    (μf : (n : ℕ) → PMF ((Fin n → Bool) → Bool))
    (hμf : ∀ n, Cslib.BitString.IsKWiseIndependent 4 (μf n)) :
    let E_sub : (n : ℕ) → StateEnsemble n := fun n => phasedSubspaceEnsemble (hdn n) (μf n)
    ((∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, M * (Nat.log 2 n + 2) ≤ d n) →
      ∀ dQ : ℕ, IsPRS E_sub fun n t =>
        {D : QuantumDistinguisher n t |
          ∃ (m : ℕ) (C : LayeredQNC m dQ) (I O : Finset (Fin m))
            (eI : Fin (t * n) ≃ {i : Fin m // i ∈ I})
            (ρ_anc : Matrix ({i : Fin m // i ∉ I} → Bool) ({i : Fin m // i ∉ I} → Bool) ℂ)
            (h_anc : Cslib.Quantum.IsDensityMatrix ρ_anc),
            O.card = 1 ∧ D = qncDistinguisher C I O eI ρ_anc h_anc}) ∧
    ((∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, (Nat.log 2 n + 2) ^ C ≤ d n) →
      ∀ (dQ dC c_a : ℕ) (s m : ℕ → ℕ),
        Cslib.PolynomiallyBounded s → Cslib.PolynomiallyBounded m →
        IsPRS E_sub (ac0QncDistinguishers dQ dC s m fun n => (Nat.log 2 n + 2) ^ c_a)) ∧
    (∀ (n : ℕ) (S : SubspaceDim n (d n)) (f : (Fin n → Bool) → Bool) (A : Finset (Fin n)),
      vonNeumannEntropy (reducedState A (Cslib.Quantum.pureState (phasedSubspaceState S f))) ≤
        (d n : ℝ)) := by
  intro E_sub
  -- Design error function `ε n := if 2 ≤ d n then 40 / 2^(d n) else 2`.
  let ε : ℕ → ℝ := fun n => if 2 ≤ d n then 40 / (2 : ℝ) ^ (d n) else 2
  have hε_nn : ∀ n, 0 ≤ ε n := fun n => by dsimp only [ε]; split_ifs <;> positivity
  have hdesign : ∀ n, IsApproxStateDesign (E_sub n) 2 (ε n) := fun n => by
    dsimp only [ε, E_sub]
    split_ifs with h2
    · simpa [show (10 : ℝ) * (2 : ℝ) ^ 2 = 40 by norm_num] using
        isApproxStateDesign_phasedSubspace h2 (hdn n) (hμf n)
    · rw [isApproxStateDesign_iff]
      have h1 := Matrix.traceNorm_add_le ((phasedSubspaceEnsemble (hdn n) (μf n)).moment 2)
        (-(haarStateMoment n 2))
      rw [← sub_eq_add_neg, Matrix.traceNorm_neg,
        traceNorm_eq_one_of_isDensityMatrix (isDensityMatrix_moment _ 2),
        traceNorm_eq_one_of_isDensityMatrix (isDensityMatrix_haarStateMoment n 2)] at h1
      linarith
  refine ⟨?_, ?_, fun n S f A => vonNeumannEntropy_phasedSubspaceState_le S f A⟩
  · -- Part 1: `QNC⁰` when `d n = ω(log n)`
    intro hd_wlog dQ
    refine isPRS_of_approxStateDesign_qnc_singleOut E_sub ε hε_nn hdesign (fun _ => dQ) fun c => ?_
    set k : ℕ := 2 ^ dQ
    obtain ⟨N1, hN1⟩ := hd_wlog (4 * (k + 2 * c + 4) + 12)
    refine ⟨max N1 4, fun n hn => ?_⟩
    have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
    have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
    set L : ℕ := Nat.log 2 n + 2
    have hdn_big : (4 * (k + 2 * c + 4) + 12) * L ≤ d n := hN1 n hn1
    have hd2 : 2 ≤ d n := by
      have : 2 ≤ L := by omega
      nlinarith
    have hε_eq : ε n = 40 / (2 : ℝ) ^ (d n) := ite_eq_left hd2
    have hle_n : d n ≤ n := hdn n
    have hsqrt_le : Real.sqrt (ε n + ((2 : ℝ) ^ n)⁻¹) ≤ 8 / (2 : ℝ) ^ (d n / 2) := by
      rw [hε_eq]
      have h1 : ((2 : ℝ) ^ n)⁻¹ ≤ 1 / (2 : ℝ) ^ (d n) := by
        rw [one_div]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hle_n)
      have hsum : 40 / (2 : ℝ) ^ (d n) + ((2 : ℝ) ^ n)⁻¹ ≤ 64 / (2 : ℝ) ^ (2 * (d n / 2)) := by
        have h41 : 40 / (2 : ℝ) ^ (d n) + 1 / (2 : ℝ) ^ (d n) = 41 / (2 : ℝ) ^ (d n) := by ring
        have hdn_le : 2 * (d n / 2) ≤ d n := Nat.mul_div_le (d n) 2
        have hpow : (2 : ℝ) ^ (2 * (d n / 2)) ≤ (2 : ℝ) ^ (d n) :=
          pow_le_pow_right₀ (by norm_num) hdn_le
        calc
          40 / (2 : ℝ) ^ (d n) + ((2 : ℝ) ^ n)⁻¹ ≤ 41 / (2 : ℝ) ^ (d n) := by linarith
          _ ≤ 64 / (2 : ℝ) ^ (d n) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
          _ ≤ 64 / (2 : ℝ) ^ (2 * (d n / 2)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
      refine (Real.sqrt_le_sqrt hsum).trans (le_of_eq ?_)
      rw [Real.sqrt_div (by norm_num), show (64 : ℝ) = 8 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num), mul_comm 2 (d n / 2), pow_mul, Real.sqrt_sq (by positivity)]
    have hn_le_2L : (n : ℝ) ≤ (2 : ℝ) ^ L := by
      have : n ≤ 2 ^ (Nat.log 2 n + 1) := (Nat.lt_pow_succ_log_self (by norm_num) n).le
      exact_mod_cast this.trans (Nat.pow_le_pow_right (by norm_num) (by dsimp only [L]; omega))
    have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    have hL2 : 2 ≤ L := by omega
    have hexp_ok : k * L + 2 * k + 3 + (2 * c + 2) * L ≤ d n / 2 := by
      have h2 : 2 * (k * L + 2 * k + 3 + (2 * c + 2) * L) ≤ d n := by nlinarith
      omega
    have hpos_d2 : (0 : ℝ) < (2 : ℝ) ^ (d n / 2) := by positivity
    have hpos_nc : (0 : ℝ) < (n : ℝ) ^ (2 * c + 2) := by positivity
    calc
      (n : ℝ) ^ k * (k : ℝ) * (2 : ℝ) ^ k * Real.sqrt (ε n + ((2 : ℝ) ^ n)⁻¹)
          ≤ ((2 : ℝ) ^ L) ^ k * (2 : ℝ) ^ k * (2 : ℝ) ^ k * (8 / (2 : ℝ) ^ (d n / 2)) := by
        gcongr
      _ = (2 : ℝ) ^ (k * L + 2 * k + 3) / (2 : ℝ) ^ (d n / 2) := by
        rw [← pow_mul, mul_comm L k, show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, mul_div_assoc',
          ← pow_add, ← pow_add, ← pow_add]; congr 2; ring
      _ ≤ ((2 : ℝ) ^ ((2 * c + 2) * L))⁻¹ := by
        rw [div_le_iff₀ hpos_d2, inv_mul_eq_div, le_div_iff₀ (by positivity :
          (0 : ℝ) < (2 : ℝ) ^ ((2 * c + 2) * L)), ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) hexp_ok
      _ ≤ ((n : ℝ) ^ (2 * c + 2))⁻¹ := by
        refine inv_anti₀ hpos_nc ?_
        calc
          (n : ℝ) ^ (2 * c + 2) ≤ ((2 : ℝ) ^ L) ^ (2 * c + 2) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le_2L _
          _ = (2 : ℝ) ^ ((2 * c + 2) * L) := by rw [← pow_mul, mul_comm]
  · -- Part 2: `AC⁰ ∘ QNC⁰` with `polylog(n)` ancillae when `d n = log^{ω(1)} n`
    intro hd_super dQ dC c_a s m hs hm
    refine isPRS_of_approxStateDesign_ac0_qnc_polylogAncilla E_sub ε hε_nn ?_ hdesign
      dQ dC c_a s m hs hm
    intro C
    obtain ⟨N1, hN1⟩ := hd_super (C + 1)
    refine ⟨max N1 (2 ^ 8), fun n hn => ?_⟩
    have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
    have hn8 : 2 ^ 8 ≤ n := le_trans (le_max_right _ _) hn
    set L : ℕ := Nat.log 2 n + 2
    have hL8 : 10 ≤ L := by
      have : 8 ≤ Nat.log 2 n :=
        (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hn8
      omega
    have hd_ge : L ^ (C + 1) ≤ d n := hN1 n hn1
    have hd_big : L ^ C + 6 ≤ d n := by
      have hLC : 1 ≤ L ^ C := Nat.one_le_pow _ _ (by omega)
      have : L ^ C * 10 ≤ L ^ (C + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hL8
      omega
    have hd2 : 2 ≤ d n := by
      have : 1 ≤ L ^ C := Nat.one_le_pow _ _ (by omega)
      omega
    dsimp only [ε]
    rw [ite_eq_left hd2]
    have h40 : (40 : ℝ) ≤ (2 : ℝ) ^ 6 := by norm_num
    have hpow : (2 : ℝ) ^ (L ^ C) * (2 : ℝ) ^ 6 ≤ (2 : ℝ) ^ (d n) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hd_big
    rw [Real.rpow_neg (by norm_num), ← Nat.cast_pow L C, Real.rpow_natCast,
      div_le_iff₀ (by positivity), inv_mul_eq_div,
      le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (L ^ C))]
    calc
      (40 : ℝ) * (2 : ℝ) ^ (L ^ C) ≤ (2 : ℝ) ^ 6 * (2 : ℝ) ^ (L ^ C) :=
        mul_le_mul_of_nonneg_right h40 (by positivity)
      _ = (2 : ℝ) ^ (L ^ C) * (2 : ℝ) ^ 6 := mul_comm _ _
      _ ≤ (2 : ℝ) ^ (d n) := hpow

/-- Explicit **`DemonstratesPseudoentanglement`** instantiation for **Corollary `col:pre`**:
comparing `d n`-dimensional random phased subspace states `E_low` against full-dimensional
(`n`-dimensional) random phase states `E_high` (both using a `4`-wise independent phase
distribution `μf n`) across any cut `S n` of size `|S n| ≤ n / 2` yields unconditional
pseudoentanglement with gap `d n` vs `|S n| - 2` (for `n ≥ 12`) against both `QNC⁰`
(`d = ω(log n)`) and `AC⁰ ∘ QNC⁰` with `polylog(n)` ancillae (`d = log^{ω(1)} n`). -/
theorem demonstratesPseudoentanglement_phasedSubspace_4wise
    (d : ℕ → ℕ) (hdn : ∀ n, d n ≤ n)
    (μf : (n : ℕ) → PMF ((Fin n → Bool) → Bool))
    (hμf : ∀ n, Cslib.BitString.IsKWiseIndependent 4 (μf n))
    (S : (n : ℕ) → Finset (Fin n)) (hSn : ∀ n, 2 * (S n).card ≤ n) :
    let E_low : (n : ℕ) → StateEnsemble n := fun n => phasedSubspaceEnsemble (hdn n) (μf n)
    let E_high : (n : ℕ) → StateEnsemble n := fun n => phasedSubspaceEnsemble (le_refl n) (μf n)
    let high : ℕ → ℝ := fun n => if 12 ≤ n then ((S n).card : ℝ) - 2 else 0
    ((∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, M * (Nat.log 2 n + 2) ≤ d n) →
      ∀ dQ : ℕ, DemonstratesPseudoentanglement E_low E_high
        (fun n t =>
          {D : QuantumDistinguisher n t |
            ∃ (m : ℕ) (C : LayeredQNC m dQ) (I O : Finset (Fin m))
              (eI : Fin (t * n) ≃ {i : Fin m // i ∈ I})
              (ρ_anc : Matrix ({i : Fin m // i ∉ I} → Bool) ({i : Fin m // i ∉ I} → Bool) ℂ)
              (h_anc : Cslib.Quantum.IsDensityMatrix ρ_anc),
              O.card = 1 ∧ D = qncDistinguisher C I O eI ρ_anc h_anc})
        S (fun n => (d n : ℝ)) high) ∧
    ((∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, (Nat.log 2 n + 2) ^ C ≤ d n) →
      ∀ (dQ dC c_a : ℕ) (s m : ℕ → ℕ),
        Cslib.PolynomiallyBounded s → Cslib.PolynomiallyBounded m →
        DemonstratesPseudoentanglement E_low E_high
          (ac0QncDistinguishers dQ dC s m fun n => (Nat.log 2 n + 2) ^ c_a)
          S (fun n => (d n : ℝ)) high) := by
  intro E_low E_high high
  have hlow_ent : ∀ n, (E_low n).expectReal (fun ψ => vonNeumannEntropy (reducedState (S n)
      (Cslib.Quantum.pureState ψ))) ≤ (d n : ℝ) := fun n => by
    have hsum1 : ∑ i : (E_low n).Index, ((E_low n).weight i).toReal = 1 := by
      have h := (E_low n).weight.tsum_coe; rw [tsum_fintype] at h
      have h' := congrArg ENNReal.toReal h
      rwa [ENNReal.toReal_sum (fun i _ => PMF.apply_ne_top _ i), ENNReal.toReal_one] at h'
    rw [StateEnsemble.expectReal_eq]
    calc
      ∑ i : (E_low n).Index, ((E_low n).weight i).toReal *
          vonNeumannEntropy (reducedState (S n) (Cslib.Quantum.pureState ((E_low n).state i)))
          ≤ ∑ i : (E_low n).Index, ((E_low n).weight i).toReal * (d n : ℝ) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        obtain ⟨S0, f0, hst⟩ := phasedSubspaceEnsemble_state_exists (hdn n) (μf n) i
        rw [hst]
        exact vonNeumannEntropy_phasedSubspaceState_le S0 f0 (S n)
      _ = (d n : ℝ) := by rw [← Finset.sum_mul, hsum1, one_mul]
  have hhigh_ent : ∀ n, high n ≤ (E_high n).expectReal (fun ψ => vonNeumannEntropy
      (reducedState (S n) (Cslib.Quantum.pureState ψ))) := fun n => by
    dsimp only [high]
    split_ifs with hn12
    · have h2n : 2 ≤ n := by omega
      have hdes : IsApproxStateDesign (E_high n) 2 (40 / (2 : ℝ) ^ n) := by
        simpa [show (10 : ℝ) * (2 : ℝ) ^ 2 = 40 by norm_num] using
          isApproxStateDesign_phasedSubspace h2n (le_refl n) (hμf n)
      have hε_le : 40 / (2 : ℝ) ^ n ≤ ((2 : ℝ) ^ (S n).card)⁻¹ := by
        have h40 : (40 : ℝ) ≤ (2 : ℝ) ^ 6 := by norm_num
        have hexp : 6 + (S n).card ≤ n := by have := hSn n; omega
        have hpow : (2 : ℝ) ^ 6 * (2 : ℝ) ^ (S n).card ≤ (2 : ℝ) ^ n := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hexp
        rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
        calc
          (40 : ℝ) * (2 : ℝ) ^ (S n).card ≤ (2 : ℝ) ^ 6 * (2 : ℝ) ^ (S n).card :=
            mul_le_mul_of_nonneg_right h40 (by positivity)
          _ ≤ (2 : ℝ) ^ n := hpow
      exact expect_vonNeumannEntropy_ge_of_approxStateDesign hdes (S n) (hSn n) hε_le
    · rw [StateEnsemble.expectReal_eq]
      refine Finset.sum_nonneg fun i _ => mul_nonneg ENNReal.toReal_nonneg ?_
      have hdm := isDensityMatrix_reducedState (S n)
        (Cslib.Quantum.isDensityMatrix_pureState ((E_high n).norm_eq_one i))
      have hle1 : frobNormSq (reducedState (S n) (Cslib.Quantum.pureState ((E_high n).state i))) ≤
          1 := by
        have hfr := frobNorm_reducedState_ketBra_le_one (S n) ((E_high n).norm_eq_one i)
          ((E_high n).norm_eq_one i)
        rw [ketBra_self] at hfr
        nlinarith [frobNorm_sq (reducedState (S n) (Cslib.Quantum.pureState ((E_high n).state i))),
          frobNorm_nonneg (reducedState (S n) (Cslib.Quantum.pureState ((E_high n).state i)))]
      have hlog_le : Real.logb 2 (frobNormSq (reducedState (S n)
          (Cslib.Quantum.pureState ((E_high n).state i)))) ≤ 0 := by
        have hpos : 0 < frobNormSq (reducedState (S n)
            (Cslib.Quantum.pureState ((E_high n).state i))) := by
          have hcs := traceNorm_le_sqrt_card_mul_frobNorm
            (reducedState (S n) (Cslib.Quantum.pureState ((E_high n).state i)))
          rw [traceNorm_eq_one_of_isDensityMatrix hdm] at hcs
          have hfr_pos : 0 < frobNorm (reducedState (S n)
              (Cslib.Quantum.pureState ((E_high n).state i))) := by
            by_contra hle; push Not at hle
            have h0 := le_antisymm hle (frobNorm_nonneg _)
            rw [h0, mul_zero] at hcs; linarith
          rw [← frobNorm_sq]; positivity
        simpa [Real.logb_one] using Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hle1
      linarith [neg_logb_frobNormSq_le_vonNeumannEntropy hdm]
  have hindist_of_prs : ∀ (𝒞 : (n t : ℕ) → Set (QuantumDistinguisher n t)),
      IsPRS E_low 𝒞 → IsPRS E_high 𝒞 →
      ∀ (t : ℕ → ℕ), Cslib.PolynomiallyBounded t →
        ∀ (C : (n : ℕ) → QuantumDistinguisher n (t n)), (∀ n, C n ∈ 𝒞 n (t n)) →
          Cslib.Crypto.Negligible fun n =>
            ⟨tvDist ((C n).run ((E_low n).moment (t n)) (isDensityMatrix_moment (E_low n) (t n)))
                ((C n).run ((E_high n).moment (t n)) (isDensityMatrix_moment (E_high n) (t n))),
              tvDist_nonneg _ _⟩ := fun 𝒞 hP1 hP2 t ht C hC => by
    have h1 := (Cslib.Crypto.negligible_iff _).mp ((isPRS_iff _ _).mp hP1 t ht C hC)
    have h2 := (Cslib.Crypto.negligible_iff _).mp ((isPRS_iff _ _).mp hP2 t ht C hC)
    refine (Cslib.Crypto.negligible_iff _).mpr fun c γ hγ => ?_
    have hγ2 : (γ / 2 : NNReal) > 0 := div_pos hγ (by norm_num)
    obtain ⟨N1, hN1⟩ := h1 c (γ / 2) hγ2
    obtain ⟨N2, hN2⟩ := h2 c (γ / 2) hγ2
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have htv_tri : tvDist ((C n).run ((E_low n).moment (t n)) (isDensityMatrix_moment _ _))
          ((C n).run ((E_high n).moment (t n)) (isDensityMatrix_moment _ _)) ≤
        tvDist ((C n).run ((E_low n).moment (t n)) (isDensityMatrix_moment _ _))
          ((C n).run (haarStateMoment n (t n)) (isDensityMatrix_haarStateMoment _ _)) +
        tvDist ((C n).run ((E_high n).moment (t n)) (isDensityMatrix_moment _ _))
          ((C n).run (haarStateMoment n (t n)) (isDensityMatrix_haarStateMoment _ _)) := by
      simp only [tvDist_eq_half_sum_abs]
      rw [← mul_add, ← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by norm_num)
      have h := abs_sub_le
        (((C n).run ((E_low n).moment (t n)) (isDensityMatrix_moment _ _)) a).toReal
        (((C n).run (haarStateMoment n (t n)) (isDensityMatrix_haarStateMoment _ _)) a).toReal
        (((C n).run ((E_high n).moment (t n)) (isDensityMatrix_moment _ _)) a).toReal
      rw [abs_sub_comm (((C n).run (haarStateMoment n (t n)) _ a).toReal)] at h
      exact h
    have hb1 : (n : ℝ) ^ c * tvDist ((C n).run ((E_low n).moment (t n))
        (isDensityMatrix_moment (E_low n) (t n)))
        ((C n).run (haarStateMoment n (t n)) (isDensityMatrix_haarStateMoment n (t n))) <
        (γ : ℝ) / 2 :=
      hN1 n (le_trans (le_max_left _ _) hn)
    have hb2 : (n : ℝ) ^ c * tvDist ((C n).run ((E_high n).moment (t n))
        (isDensityMatrix_moment (E_high n) (t n)))
        ((C n).run (haarStateMoment n (t n)) (isDensityMatrix_haarStateMoment n (t n))) <
        (γ : ℝ) / 2 :=
      hN2 n (le_trans (le_max_right _ _) hn)
    change (n : ℝ) ^ c * tvDist _ _ < (γ : ℝ)
    have hmul := mul_le_mul_of_nonneg_left htv_tri (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ c)
    linarith
  have hpre_low := corollary_pre_phasedSubspace_4wise d hdn μf hμf
  have hpre_high := corollary_pre_phasedSubspace_4wise (fun n => n) (fun n => le_refl n) μf hμf
  refine ⟨fun hd_wlog dQ => ?_, fun hd_super dQ dC c_a s m hs hm => ?_⟩
  · rw [demonstratesPseudoentanglement_iff]
    refine ⟨hindist_of_prs _ (hpre_low.1 hd_wlog dQ) (hpre_high.1 ?_ dQ), hlow_ent, hhigh_ent⟩
    intro M
    obtain ⟨N, hN⟩ := polylog_pow_le_self_eventually 2
    refine ⟨max N (2 ^ M), fun n hn => ?_⟩
    have hn1 : N ≤ n := le_trans (le_max_left _ _) hn
    have hnM : 2 ^ M ≤ n := le_trans (le_max_right _ _) hn
    have hM_le : M ≤ Nat.log 2 n + 2 := by
      have h2M : 1 ≤ 2 ^ M := Nat.one_le_two_pow
      have : M ≤ Nat.log 2 n :=
        (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hnM
      omega
    exact (Nat.mul_le_mul_right _ hM_le).trans (by simpa [sq] using hN n hn1)
  · rw [demonstratesPseudoentanglement_iff]
    refine ⟨hindist_of_prs _ (hpre_low.2.1 hd_super dQ dC c_a s m hs hm)
      (hpre_high.2.1 polylog_pow_le_self_eventually dQ dC c_a s m hs hm), hlow_ent, hhigh_ent⟩

end Papers.arxiv_2507_18796
