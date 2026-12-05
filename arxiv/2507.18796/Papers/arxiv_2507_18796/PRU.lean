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

public import Papers.arxiv_2507_18796.Lightcone
public import Papers.arxiv_2507_18796.PRUConcentration
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Parallel-query pseudorandom unitaries against 1D local `QNC` (`thm:qncpru`)

This module combines the subsystem concentration bounds for parallel-query states
(`PRUConcentration.lean`) with backward lightcone contraction (`Lightcone.lean`) to prove
**Theorem `thm:qncpru`** of `arXiv:2507.18796`: an exponentially accurate approximate unitary
`2`-design is a non-adaptive parallel-query PRU against 1D geometrically local `QNC` circuits of
pre-processing depth `o(n)` and post-processing depth `log n - ω(1)`.

## Main definitions

* `Papers.arxiv_2507_18796.parallelQNCOracleDistinguisher`: non-adaptive parallel-query
  distinguisher `C_post · (U^{\otimes t} ⊗ I_anc) · C_pre`.

## Main results

* `Papers.arxiv_2507_18796.tvDist_parallelQNCOracle_approxUnitaryDesign_le`: quantitative TV
  distance bound `≤ 3 * (4^{dPre} + 1) * 2^{2^{dPost} * |O|} * √(ε + 2⁻ⁿ)`.
* `Papers.arxiv_2507_18796.isParallelQueryPRU_of_approxUnitaryDesign_local1D_qnc`:
  **Theorem `thm:qncpru`**.

## References

* S. Ghosh, S. Subramanian, W. Zhan, *Unconditional Pseudorandomness against Shallow Quantum
  Circuits*, arXiv:2507.18796.
-/

public section

namespace Papers.arxiv_2507_18796

open Matrix Finset MeasureTheory
open scoped ComplexOrder MatrixOrder ENNReal BigOperators

/-- A non-adaptive parallel-query distinguisher `C_post · (U^{\otimes t} ⊗ I_anc) · C_pre` acting on
`m` qubits: `C_pre` prepares `|ψ⟩ = C_pre |0^{t n}⟩` on query register `I` (of size `t * n`),
`U^{\otimes t}` acts on `I`, arbitrary ancilla state `ρ_anc` sits on `Iᶜ`, and `C_post` runs on all
`m` qubits before measuring output register `O`. -/
noncomputable def parallelQNCOracleDistinguisher {n t m dPre dPost : ℕ}
    (C_pre : LayeredQNC (t * n) dPre) (C_post : LayeredQNC m dPost)
    (I O : Finset (Fin m)) (eI : Fin (t * n) ≃ {i : Fin m // i ∈ I})
    (ρ_anc : Matrix ({i : Fin m // i ∉ I} → Bool) ({i : Fin m // i ∉ I} → Bool) ℂ)
    (h_anc : Cslib.Quantum.IsDensityMatrix ρ_anc) : ParallelOracleDistinguisher n t where
  Out := {i : Fin m // i ∈ O} → Bool
  runOracle U :=
    let ψ := Cslib.Quantum.unitaryEquiv C_pre.unitary (ketZero (t * n))
    let eIn : (Fin (t * n) → Bool) ≃ ({i : Fin m // i ∈ I} → Bool) :=
      Equiv.arrowCongr eI (Equiv.refl Bool)
    let ρI := Matrix.reindex eIn eIn (parallelQueryState t U ψ)
    have hψ : ‖ψ‖ = 1 := by
      dsimp only [ψ]; rw [(Cslib.Quantum.unitaryEquiv C_pre.unitary).norm_map, norm_ketZero]
    have hρ : Cslib.Quantum.IsDensityMatrix (parallelQueryState t U ψ) := by
      rw [parallelQueryState_eq]
      exact Cslib.Quantum.isDensityMatrix_pureState
        (by rw [(Cslib.Quantum.unitaryEquiv (parallelUnitary t U)).norm_map, hψ])
    have hρI : Cslib.Quantum.IsDensityMatrix ρI :=
      ⟨hρ.posSemidef.submatrix _, (trace_reindex eIn _).trans hρ.trace_eq_one⟩
    qncOutputDist C_post I O ρI ρ_anc hρI h_anc

/-- Quantitative distinguishing advantage bound for any parallel-query distinguisher whose
pre-processing circuit `C_pre` is 1D geometrically local of depth `dPre` and post-processing circuit
`C_post` has depth `dPost` and output register `O`:
the TV distance between an `ε`-approximate unitary `2`-design `E` and Haar random unitaries is at
most `3 * (4^{dPre} + 1) * 2^{2^{dPost} * |O|} * √(ε + 2⁻ⁿ)`. -/
theorem tvDist_parallelQNCOracle_approxUnitaryDesign_le {n t m dPre dPost : ℕ} (ht : 1 ≤ t)
    {E : UnitaryEnsemble n} {ε : ℝ} (hε : 0 ≤ ε) (hE : IsApproxUnitaryDesign E 2 ε)
    (C_pre : LayeredQNC (t * n) dPre) (hloc : C_pre.IsLocal1D)
    (C_post : LayeredQNC m dPost) (I O : Finset (Fin m))
    (eI : Fin (t * n) ≃ {i : Fin m // i ∈ I})
    (ρ_anc : Matrix ({i : Fin m // i ∉ I} → Bool) ({i : Fin m // i ∉ I} → Bool) ℂ)
    (h_anc : Cslib.Quantum.IsDensityMatrix ρ_anc) :
    let D := parallelQNCOracleDistinguisher C_pre C_post I O eI ρ_anc h_anc
    (1 / 2 : ℝ) * ∑ y : D.Out,
        |(E.expectReal fun U => ((D.runOracle U) y).toReal) -
          (∫ U, ((D.runOracle U) y).toReal ∂(haarUnitaryMeasure (Fin n → Bool)))| ≤
      3 * ((4 : ℝ) ^ dPre + 1) * (2 : ℝ) ^ (2 ^ dPost * O.card) *
        Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) := by
  classical
  intro D
  have : CompactSpace (Matrix.unitaryGroup (Fin n → Bool) ℂ) :=
    isCompact_iff_compactSpace.mp (isCompact_unitaryGroup (Fin n → Bool))
  have : IsProbabilityMeasure (haarUnitaryMeasure (Fin n → Bool)) :=
    isProbabilityMeasure_haarUnitary (Fin n → Bool)
  let μ := haarUnitaryMeasure (Fin n → Bool)
  let ψ := Cslib.Quantum.unitaryEquiv C_pre.unitary (ketZero (t * n))
  obtain ⟨r, hr4, _, ⟨RSD⟩⟩ := exists_recursiveSchmidtDecomp ht C_pre hloc
  let eIn : (Fin (t * n) → Bool) ≃ ({i : Fin m // i ∈ I} → Bool) :=
    Equiv.arrowCongr eI (Equiv.refl Bool)
  let A : Finset (Fin (t * n)) :=
    (C_post.backLightcone O ∩ I).preimage (fun w => (eI w).1)
      (fun _ _ _ _ h => eI.injective (Subtype.ext h))
  have hA_card : A.card ≤ 2 ^ dPost * O.card := by
    calc
      A.card ≤ (C_post.backLightcone O ∩ I).card :=
        Finset.card_le_card_of_injOn (fun w => (eI w).1)
          (fun w hw => (Finset.mem_preimage (f := fun w => (eI w).1)).mp hw)
          (fun _ _ _ _ h => eI.injective (Subtype.ext h))
      _ ≤ (C_post.backLightcone O).card := Finset.card_le_card Finset.inter_subset_left
      _ ≤ 2 ^ dPost * O.card := C_post.card_backLightcone_le O
  let pRef : PMF ({i : Fin m // i ∈ O} → Bool) :=
    qncOutputDist C_post I O (maxMixed _) ρ_anc (isDensityMatrix_maxMixed _) h_anc
  have htv_U : ∀ U : Matrix.unitaryGroup (Fin n → Bool) ℂ,
      (1 / 2 : ℝ) * ∑ y : D.Out, |((D.runOracle U) y).toReal - (pRef y).toReal| ≤
        (1 / 2 : ℝ) * (reducedState A (parallelQueryState t U ψ) -
          maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm := fun U => by
    let ρU := Matrix.reindex eIn eIn (parallelQueryState t U ψ)
    have hψ_n : ‖ψ‖ = 1 := by
      dsimp only [ψ]; rw [(Cslib.Quantum.unitaryEquiv C_pre.unitary).norm_map, norm_ketZero]
    have hρ_dm : Cslib.Quantum.IsDensityMatrix (parallelQueryState t U ψ) := by
      rw [parallelQueryState_eq]
      exact Cslib.Quantum.isDensityMatrix_pureState
        (by rw [(Cslib.Quantum.unitaryEquiv (parallelUnitary t U)).norm_map, hψ_n])
    have hρU_dm : Cslib.Quantum.IsDensityMatrix ρU :=
      ⟨hρ_dm.posSemidef.submatrix _, (trace_reindex eIn _).trans hρ_dm.trace_eq_one⟩
    have htv := tvDist_measureDensity_le_traceDistance
      (show Cslib.Quantum.IsDensityMatrix (qncOutputState C_post I O ρU ρ_anc) by
        rw [qncOutputState_eq]
        exact isDensityMatrix_reducedState O
          ((isDensityMatrix_embedInputAncilla I hρU_dm h_anc).conj_unitary C_post.unitary.2))
      (show Cslib.Quantum.IsDensityMatrix (qncOutputState C_post I O (maxMixed _) ρ_anc) by
        rw [qncOutputState_eq]
        exact isDensityMatrix_reducedState O
          ((isDensityMatrix_embedInputAncilla I (isDensityMatrix_maxMixed _) h_anc).conj_unitary
            C_post.unitary.2))
    rw [tvDist_eq_half_sum_abs, Cslib.Quantum.traceDistance] at htv
    have hstep : (qncOutputState C_post I O ρU ρ_anc -
          qncOutputState C_post I O (maxMixed _) ρ_anc).traceNorm ≤
        (reducedState A (parallelQueryState t U ψ) -
          maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm := by
      rw [qncOutputState_eq, qncOutputState_eq]
      have hlin : reducedState O ((C_post.unitary : Matrix _ _ ℂ) *
              embedInputAncilla I ρU ρ_anc * (C_post.unitary : Matrix _ _ ℂ)ᴴ) -
            reducedState O ((C_post.unitary : Matrix _ _ ℂ) *
              embedInputAncilla I (maxMixed _) ρ_anc * (C_post.unitary : Matrix _ _ ℂ)ᴴ) =
          reducedState O ((C_post.unitary : Matrix _ _ ℂ) *
            embedInputAncilla I (ρU - maxMixed _) ρ_anc * (C_post.unitary : Matrix _ _ ℂ)ᴴ) := by
        ext a₁ a₂
        simp only [Matrix.sub_apply, reducedState_apply, Matrix.mul_apply, embedInputAncilla_apply,
          Finset.sum_sub_distrib, sub_mul, mul_sub]
      rw [hlin]
      refine (traceNorm_reducedState_layeredQNC_le C_post O _).trans ?_
      refine (traceNorm_reducedState_embedInputAncilla_le I (C_post.backLightcone O)
        (ρU - maxMixed _) h_anc).trans ?_
      let eA : {i : Fin m // i ∈ C_post.backLightcone O ∩ I} ≃ {w : Fin (t * n) // w ∈ A} :=
        { toFun := fun ⟨i, hi⟩ =>
            ⟨eI.symm ⟨i, (Finset.mem_inter.mp hi).2⟩, Finset.mem_preimage.mpr (by
              have hval : (eI (eI.symm ⟨i, (Finset.mem_inter.mp hi).2⟩)).1 = i :=
                congrArg Subtype.val (eI.apply_symm_apply _)
              rwa [hval])⟩
          invFun := fun ⟨w, hw⟩ =>
            ⟨(eI w).1, (Finset.mem_preimage (f := fun w => (eI w).1)).mp hw⟩
          left_inv := fun ⟨i, hi⟩ => by ext; simp
          right_inv := fun ⟨w, hw⟩ => by ext; simp }
      let eABits : ({i : Fin m // i ∈ C_post.backLightcone O ∩ I} → Bool) ≃
          ({w : Fin (t * n) // w ∈ A} → Bool) := Equiv.arrowCongr eA (Equiv.refl Bool)
      let eC : ({i : Fin m // i ∉ C_post.backLightcone O ∩ I} → Bool) ≃
          ({w : Fin (t * n) // w ∉ A} → Bool) × ({i : Fin m // i ∉ I} → Bool) :=
        { toFun := fun f =>
            (fun ⟨w, hw⟩ => f ⟨(eI w).1, fun h => hw (Finset.mem_preimage.mpr h)⟩,
             fun ⟨i, hi⟩ => f ⟨i, fun h => hi (Finset.mem_inter.mp h).2⟩)
          invFun := fun ⟨u, v⟩ ⟨i, hi⟩ =>
            if h : i ∈ I then
              u ⟨eI.symm ⟨i, h⟩, fun hm => by
                have h1 := (Finset.mem_preimage (f := fun w => (eI w).1)).mp hm
                have hval : (eI (eI.symm ⟨i, h⟩)).1 = i :=
                  congrArg Subtype.val (eI.apply_symm_apply _)
                rw [hval] at h1; exact hi h1⟩
            else v ⟨i, h⟩
          left_inv := fun f => by ext ⟨i, hi⟩; dsimp only; split_ifs <;> simp
          right_inv := fun ⟨u, v⟩ => Prod.ext (funext fun ⟨w, hw⟩ => by simp [(eI w).2])
            (funext fun ⟨i, hi⟩ => by simp [hi]) }
      have hre_eq : Matrix.reindex eABits eABits
          (reducedState (C_post.backLightcone O ∩ I)
            (embedInputAncilla I (ρU - maxMixed _) (maxMixed _))) =
          reducedState A (parallelQueryState t U ψ) -
            maxMixed ({w : Fin (t * n) // w ∈ A} → Bool) := by
        ext a₁ a₂
        simp only [Matrix.reindex_apply, submatrix_apply, reducedState_apply,
          embedInputAncilla_apply, Matrix.sub_apply]
        rw [← eC.symm.sum_comp, Fintype.sum_prod_type]
        have harg : ∀ (a : {w : Fin (t * n) // w ∈ A} → Bool)
            (u : {w : Fin (t * n) // w ∉ A} → Bool) (v : {i : Fin m // i ∉ I} → Bool),
            qubitSplitEquiv I
              ((qubitSplitEquiv (C_post.backLightcone O ∩ I)).symm (eABits.symm a, eC.symm (u,
                v))) =
            (eIn ((qubitSplitEquiv A).symm (a, u)), v) := fun a u v => by
          ext ⟨i, hi⟩
          · by_cases hB : i ∈ C_post.backLightcone O
            · have hmem : i ∈ C_post.backLightcone O ∩ I := Finset.mem_inter.mpr ⟨hB, hi⟩
              have hmemA : eI.symm ⟨i, hi⟩ ∈ A := Finset.mem_preimage.mpr (by
                have hval : (eI (eI.symm ⟨i, hi⟩)).1 = i :=
                  congrArg Subtype.val (eI.apply_symm_apply _)
                rwa [hval])
              simp [eABits, eA, eIn, hmem, hmemA]
            · have hnot : i ∉ C_post.backLightcone O ∩ I := fun h => hB (Finset.mem_inter.mp h).1
              have hnotA : eI.symm ⟨i, hi⟩ ∉ A := fun h => by
                have h1 := (Finset.mem_preimage (f := fun w => (eI w).1)).mp h
                have hval : (eI (eI.symm ⟨i, hi⟩)).1 = i :=
                  congrArg Subtype.val (eI.apply_symm_apply _)
                rw [hval] at h1; exact hnot h1
              simp [eC, eIn, hi, hnot, hnotA]
          · have hnot : i ∉ C_post.backLightcone O ∩ I := fun h => hi (Finset.mem_inter.mp h).2
            simp [eC, hi, hnot]
        simp_rw [harg]
        have htr : ∑ v : {i : Fin m // i ∉ I} → Bool, maxMixed _ v v = 1 :=
          (isDensityMatrix_maxMixed _).trace_eq_one
        have hsum_v : ∀ u, ∑ v : {i : Fin m // i ∉ I} → Bool,
            (ρU (eIn ((qubitSplitEquiv A).symm (a₁, u))) (eIn ((qubitSplitEquiv A).symm (a₂, u))) -
              maxMixed ({i : Fin m // i ∈ I} → Bool)
                (eIn ((qubitSplitEquiv A).symm (a₁, u)))
                (eIn ((qubitSplitEquiv A).symm (a₂, u)))) * maxMixed _ v v =
            (parallelQueryState t U ψ - maxMixed (Fin (t * n) → Bool))
              ((qubitSplitEquiv A).symm (a₁, u)) ((qubitSplitEquiv A).symm (a₂, u)) := fun u => by
          rw [← Finset.mul_sum, htr, mul_one]
          simp only [Matrix.sub_apply, ρU, Matrix.reindex_apply, submatrix_apply,
            Equiv.symm_apply_apply, maxMixed_apply, Fintype.card_congr eIn, eIn.injective.eq_iff]
        simp_rw [hsum_v, Matrix.sub_apply, Finset.sum_sub_distrib]
        congr 1
        have hmx := congrArg (fun M => M a₁ a₂) (reducedState_maxMixed A)
        simpa only [reducedState_apply] using hmx
      rw [← traceNorm_reindex eABits, hre_eq]
    have htv' : (1 / 2 : ℝ) * ∑ y : D.Out, |((D.runOracle U) y).toReal - (pRef y).toReal| ≤
        (1 / 2 : ℝ) * (qncOutputState C_post I O ρU ρ_anc -
          qncOutputState C_post I O (maxMixed _) ρ_anc).traceNorm := by
      change (1 / 2 : ℝ) * ∑ a : {i : Fin m // i ∈ O} → Bool,
          |((qncOutputDist C_post I O ρU ρ_anc hρU_dm h_anc) a).toReal - (pRef a).toReal| ≤
        (1 / 2 : ℝ) * (qncOutputState C_post I O ρU ρ_anc -
          qncOutputState C_post I O (maxMixed _) ρ_anc).traceNorm
      simpa only [pRef, qncOutputDist_eq, div_eq_inv_mul, one_div, mul_one] using htv
    exact htv'.trans (mul_le_mul_of_nonneg_left hstep (by norm_num))
  have hcont_y : ∀ y : D.Out,
      Continuous fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ => ((D.runOracle U) y).toReal := by
    intro (y : {i : Fin m // i ∈ O} → Bool)
    have heq : (fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ => ((D.runOracle U) y).toReal) =
        fun U => (qncOutputState C_post I O
          (Matrix.reindex eIn eIn (parallelQueryState t U ψ)) ρ_anc y y).re := by
      funext U
      change ((qncOutputDist C_post I O
        (Matrix.reindex eIn eIn (parallelQueryState t U ψ)) ρ_anc _ h_anc) y).toReal = _
      rw [qncOutputDist_eq, Cslib.Quantum.POVM.measureDensity_apply]
      have hdm : Cslib.Quantum.IsDensityMatrix
          (qncOutputState C_post I O (Matrix.reindex eIn eIn (parallelQueryState t U ψ)) ρ_anc)
            := by
        rw [qncOutputState_eq]
        have hψ_n : ‖ψ‖ = 1 := by
          dsimp only [ψ]; rw [(Cslib.Quantum.unitaryEquiv C_pre.unitary).norm_map, norm_ketZero]
        have hρ : Cslib.Quantum.IsDensityMatrix (parallelQueryState t U ψ) := by
          rw [parallelQueryState_eq]
          exact Cslib.Quantum.isDensityMatrix_pureState
            (by rw [(Cslib.Quantum.unitaryEquiv (parallelUnitary t U)).norm_map, hψ_n])
        exact isDensityMatrix_reducedState O ((isDensityMatrix_embedInputAncilla I
          ⟨hρ.posSemidef.submatrix _, (trace_reindex eIn _).trans hρ.trace_eq_one⟩
          h_anc).conj_unitary C_post.unitary.2)
      rw [ENNReal.toReal_ofReal (Cslib.Quantum.POVM.basis.densityProb_nonneg hdm.posSemidef y),
        Cslib.Quantum.POVM.densityProb_basis]
    rw [heq]
    refine Complex.continuous_re.comp ?_
    simp_rw [qncOutputState_eq, reducedState_apply, Matrix.mul_apply, embedInputAncilla_apply,
      Matrix.reindex_apply, submatrix_apply, parallelQueryState_eq, Cslib.Quantum.pureState_apply]
    refine continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun w₂ _ =>
      Continuous.mul (continuous_finsetSum _ fun w₁ _ =>
        continuous_const.mul
          (((continuous_parallelUnitary_apply RSD _).mul
            (continuous_star.comp (continuous_parallelUnitary_apply RSD _))).mul continuous_const))
        continuous_const
  have hsum1 : ∑ i : E.Index, (E.weight i).toReal = 1 := by
    have h := E.weight.tsum_coe; rw [tsum_fintype] at h
    have h' := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_sum (fun i _ => PMF.apply_ne_top E.weight i), ENNReal.toReal_one] at h'
  have htri : (1 / 2 : ℝ) * ∑ y : D.Out,
        |(E.expectReal fun U => ((D.runOracle U) y).toReal) -
          (∫ U, ((D.runOracle U) y).toReal ∂μ)| ≤
      (1 / 2 : ℝ) * E.expectReal (fun U =>
        (reducedState A (parallelQueryState t U ψ) -
          maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm) +
      (1 / 2 : ℝ) * ∫ U, (reducedState A (parallelQueryState t U ψ) -
        maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm ∂μ := by
    have hE_part : (1 / 2 : ℝ) * ∑ y : D.Out,
          |(E.expectReal fun U => ((D.runOracle U) y).toReal) - (pRef y).toReal| ≤
        (1 / 2 : ℝ) * E.expectReal (fun U =>
          (reducedState A (parallelQueryState t U ψ) -
            maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm) := by
      calc
        (1 / 2 : ℝ) * ∑ y : D.Out,
            |(E.expectReal fun U => ((D.runOracle U) y).toReal) - (pRef y).toReal|
            = (1 / 2 : ℝ) * ∑ y : D.Out,
                |∑ i : E.Index, (E.weight i).toReal *
                  (((D.runOracle (E.unitary i)) y).toReal - (pRef y).toReal)| := by
          congr 1; refine Finset.sum_congr rfl fun y _ => ?_
          rw [UnitaryEnsemble.expectReal_eq]
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]
        _ ≤ (1 / 2 : ℝ) * ∑ y : D.Out, ∑ i : E.Index, (E.weight i).toReal *
              |((D.runOracle (E.unitary i)) y).toReal - (pRef y).toReal| := by
          gcongr with y _
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        _ = ∑ i : E.Index, (E.weight i).toReal *
              ((1 / 2 : ℝ) * ∑ y : D.Out,
                |((D.runOracle (E.unitary i)) y).toReal - (pRef y).toReal|) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum]; ring
        _ ≤ ∑ i : E.Index, (E.weight i).toReal *
              ((1 / 2 : ℝ) * (reducedState A (parallelQueryState t (E.unitary i) ψ) -
                maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (htv_U (E.unitary i)) ENNReal.toReal_nonneg
        _ = (1 / 2 : ℝ) * E.expectReal (fun U =>
              (reducedState A (parallelQueryState t U ψ) -
                maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm) := by
          rw [UnitaryEnsemble.expectReal_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
    have hH_part : (1 / 2 : ℝ) * ∑ y : D.Out,
          |(∫ U, ((D.runOracle U) y).toReal ∂μ) - (pRef y).toReal| ≤
        (1 / 2 : ℝ) * ∫ U, (reducedState A (parallelQueryState t U ψ) -
          maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm ∂μ := by
      have hint_y : ∀ y : D.Out,
          Integrable (fun U => |((D.runOracle U) y).toReal - (pRef y).toReal|) μ := fun y =>
        ((hcont_y y).sub continuous_const).abs.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint_tn : Integrable (fun U => (reducedState A (parallelQueryState t U ψ) -
          maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm) μ :=
        (continuous_traceNorm_reducedState_parallelQuery RSD A).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      calc
        (1 / 2 : ℝ) * ∑ y : D.Out, |(∫ U, ((D.runOracle U) y).toReal ∂μ) - (pRef y).toReal|
            ≤ (1 / 2 : ℝ) * ∑ y : D.Out, ∫ U, |((D.runOracle U) y).toReal -
              (pRef y).toReal| ∂μ := by
          gcongr with y _
          have hsub : (∫ U, ((D.runOracle U) y).toReal ∂μ) - (pRef y).toReal =
              ∫ U, (((D.runOracle U) y).toReal - (pRef y).toReal) ∂μ := by
            rw [integral_sub ((hcont_y y).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)) (integrable_const _)]
            simp [integral_const]
          rw [hsub]
          exact abs_integral_le_integral_abs
        _ = ∫ U, (1 / 2 : ℝ) * ∑ y : D.Out, |((D.runOracle U) y).toReal - (pRef y).toReal| ∂μ := by
          rw [← integral_finsetSum _ fun y _ => hint_y y, ← integral_const_mul]
        _ ≤ ∫ U, (1 / 2 : ℝ) * (reducedState A (parallelQueryState t U ψ) -
              maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm ∂μ :=
          integral_mono ((integrable_finsetSum _ fun y _ => hint_y y).const_mul _)
            (hint_tn.const_mul _) htv_U
        _ = (1 / 2 : ℝ) * ∫ U, (reducedState A (parallelQueryState t U ψ) -
              maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm ∂μ := integral_const_mul _ _
    have hsplit_abs : ∑ y : D.Out,
          |(E.expectReal fun U => ((D.runOracle U) y).toReal) -
            (∫ U, ((D.runOracle U) y).toReal ∂μ)| ≤
        ∑ y : D.Out, |(E.expectReal fun U => ((D.runOracle U) y).toReal) - (pRef y).toReal| +
        ∑ y : D.Out, |(∫ U, ((D.runOracle U) y).toReal ∂μ) - (pRef y).toReal| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      have := abs_sub_le (E.expectReal fun U => ((D.runOracle U) y).toReal)
        (pRef y).toReal (∫ U, ((D.runOracle U) y).toReal ∂μ)
      rw [abs_sub_comm (pRef y).toReal] at this
      exact this
    linarith
  have hE_bd := expected_traceNorm_reducedState_pru_design_le hε hE RSD A
  have hH_bd := expected_traceNorm_reducedState_pru_haar_le RSD A
  have hsqrt_le : 1 / Real.sqrt ((2 : ℝ) ^ n) ≤ Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) := by
    rw [one_div, ← Real.sqrt_inv]
    exact Real.sqrt_le_sqrt (by linarith)
  have hH_bd' : 3 * ((r : ℝ) + 1) * (2 : ℝ) ^ A.card / Real.sqrt ((2 : ℝ) ^ n) ≤
      3 * ((r : ℝ) + 1) * (2 : ℝ) ^ A.card * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hsqrt_le) (by positivity)
  have hr_le : (r : ℝ) ≤ (4 : ℝ) ^ dPre := by exact_mod_cast hr4
  have hpow_le : (2 : ℝ) ^ A.card ≤ (2 : ℝ) ^ (2 ^ dPost * O.card) :=
    pow_le_pow_right₀ (by norm_num) hA_card
  have hcomb : 3 * ((r : ℝ) + 1) * (2 : ℝ) ^ A.card * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) ≤
      3 * ((4 : ℝ) ^ dPre + 1) * (2 : ℝ) ^ (2 ^ dPost * O.card) *
        Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) := by gcongr
  linarith

/-- **Theorem `thm:qncpru`** (`main.tex` L830):
An `ε`-approximate unitary `2`-design on `n` qubits with `ε n ≤ 2^{-α n}` (`α > 0`) is a
non-adaptive parallel-query **PRU** against 1-dimensional geometrically local `QNC` circuits whose
pre-processing depth satisfies `dPre n = o(n)` and post-processing depth satisfies
`dPost n = log n - ω(1)` (formalized via `M * (dPre n + 2 ^ (dPost n)) ≤ n` eventually for every
`M : ℕ`). -/
theorem isParallelQueryPRU_of_approxUnitaryDesign_local1D_qnc
    (E : (n : ℕ) → UnitaryEnsemble n) (ε : ℕ → ℝ) (α : ℝ) (hα : 0 < α)
    (hε_nonneg : ∀ n, 0 ≤ ε n) (hε_exp : ∀ n, ε n ≤ (2 : ℝ) ^ (-α * (n : ℝ)))
    (hE : ∀ n, IsApproxUnitaryDesign (E n) 2 (ε n))
    (dPre dPost : ℕ → ℕ)
    (hsmall : ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, M * (dPre n + 2 ^ dPost n) ≤ n) :
    IsParallelQueryPRU E fun n t =>
      {D : ParallelOracleDistinguisher n t |
        1 ≤ t ∧ ∃ (m : ℕ) (C_pre : LayeredQNC (t * n) (dPre n)) (_ : C_pre.IsLocal1D)
          (C_post : LayeredQNC m (dPost n)) (I O : Finset (Fin m))
          (eI : Fin (t * n) ≃ {i : Fin m // i ∈ I})
          (ρ_anc : Matrix ({i : Fin m // i ∉ I} → Bool) ({i : Fin m // i ∉ I} → Bool) ℂ)
          (h_anc : Cslib.Quantum.IsDensityMatrix ρ_anc),
          O.card = 1 ∧
          D = parallelQNCOracleDistinguisher C_pre C_post I O eI ρ_anc h_anc} := by
  rw [isParallelQueryPRU_iff]
  intro t _ Cmem hCmem
  have ht1 : ∀ n, 1 ≤ t n := fun n => (hCmem n).1
  have hex : ∀ n, ∃ (m : ℕ) (C_pre : LayeredQNC (t n * n) (dPre n)) (_ : C_pre.IsLocal1D)
      (C_post : LayeredQNC m (dPost n)) (I O : Finset (Fin m))
      (eI : Fin (t n * n) ≃ {i : Fin m // i ∈ I})
      (ρ_anc : Matrix ({i : Fin m // i ∉ I} → Bool) ({i : Fin m // i ∉ I} → Bool) ℂ)
      (h_anc : Cslib.Quantum.IsDensityMatrix ρ_anc),
      O.card = 1 ∧
      Cmem n = parallelQNCOracleDistinguisher C_pre C_post I O eI ρ_anc h_anc :=
    fun n => (hCmem n).2
  choose m C_pre hloc C_post I O eI ρ_anc h_anc hO1 hDeq using hex
  refine (Cslib.Crypto.negligible_iff _).mpr fun c γ hγ => ?_
  set β : ℝ := min α 1
  have hβ_pos : 0 < β := lt_min hα zero_lt_one
  have hβ_le_α : β ≤ α := min_le_left α 1
  have hβ_le_1 : β ≤ 1 := min_le_right α 1
  obtain ⟨M, hM⟩ := exists_nat_gt (16 / β)
  obtain ⟨N1, hN1⟩ := hsmall (max M 1)
  set p : ℕ := c + 2
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := NNReal.coe_pos.mpr hγ
  obtain ⟨N2, hN2⟩ := exists_nat_gt
    (12 * ((p.factorial : ℝ) * (8 / (β * Real.log 2)) ^ p) / (γ : ℝ) + 4)
  refine ⟨max N1 (max N2 4), fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn4 : 4 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hbound0 := tvDist_parallelQNCOracle_approxUnitaryDesign_le (ht1 n) (hε_nonneg n) (hE n)
    (C_pre n) (hloc n) (C_post n) (I n) (O n) (eI n) (ρ_anc n) (h_anc n)
  rw [hO1 n, mul_one] at hbound0
  have hrew : (1 / 2 : ℝ) * ∑ y : (Cmem n).Out,
        |((E n).expectReal fun U => (((Cmem n).runOracle U) y).toReal) -
          (∫ U, (((Cmem n).runOracle U) y).toReal ∂(haarUnitaryMeasure (Fin n → Bool)))| =
      (1 / 2 : ℝ) * ∑ y : (parallelQNCOracleDistinguisher (C_pre n) (C_post n) (I n) (O n)
          (eI n) (ρ_anc n) (h_anc n)).Out,
        |((E n).expectReal fun U =>
            (((parallelQNCOracleDistinguisher (C_pre n) (C_post n) (I n) (O n)
              (eI n) (ρ_anc n) (h_anc n)).runOracle U) y).toReal) -
          (∫ U, (((parallelQNCOracleDistinguisher (C_pre n) (C_post n) (I n) (O n)
              (eI n) (ρ_anc n) (h_anc n)).runOracle U) y).toReal
            ∂(haarUnitaryMeasure (Fin n → Bool)))| := by
    generalize hC : Cmem n = D₀
    rw [hDeq n] at hC
    subst hC
    rfl
  change (n : ℝ) ^ c * ((1 / 2 : ℝ) * ∑ y : (Cmem n).Out, _) < (γ : ℝ)
  rw [hrew]
  have hsmall_n : (max M 1) * (dPre n + 2 ^ dPost n) ≤ n := hN1 n hn1
  have hexp_le : (2 * (dPre n + 2 ^ dPost n) : ℝ) ≤ (β / 8) * (n : ℝ) := by
    have hM_le : 16 / β ≤ (max M 1 : ℝ) := by
      have : (M : ℝ) ≤ (max M 1 : ℝ) := by exact_mod_cast le_max_left M 1
      linarith
    have h1 : (max M 1 : ℝ) * (dPre n + 2 ^ dPost n : ℝ) ≤ (n : ℝ) := by
      have hcast : (((max M 1) * (dPre n + 2 ^ dPost n) : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hsmall_n
      push_cast at hcast; linarith
    have h2 : (16 / β) * (dPre n + 2 ^ dPost n : ℝ) ≤ (n : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right hM_le (by positivity)) h1
    rw [div_mul_eq_mul_div, div_le_iff₀ hβ_pos] at h2
    linarith
  have hfac1 : 3 * ((4 : ℝ) ^ dPre n + 1) * (2 : ℝ) ^ (2 ^ dPost n) ≤
      6 * (2 : ℝ) ^ ((β / 8) * (n : ℝ)) := by
    have h4 : (4 : ℝ) ^ dPre n + 1 ≤ 2 * (2 : ℝ) ^ (2 * dPre n) := by
      have h42 : (4 : ℝ) ^ dPre n = (2 : ℝ) ^ (2 * dPre n) := by
        rw [pow_mul]; norm_num
      have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * dPre n) := one_le_pow₀ (by norm_num)
      linarith
    have h2 : 3 * ((4 : ℝ) ^ dPre n + 1) * (2 : ℝ) ^ (2 ^ dPost n) ≤
        6 * (2 : ℝ) ^ (2 * (dPre n + 2 ^ dPost n)) := by
      have hle : 2 * dPre n + 2 ^ dPost n ≤ 2 * (dPre n + 2 ^ dPost n) := by
        rw [mul_add]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by norm_num)) _
      calc
        3 * ((4 : ℝ) ^ dPre n + 1) * (2 : ℝ) ^ (2 ^ dPost n)
            ≤ 3 * (2 * (2 : ℝ) ^ (2 * dPre n)) * (2 : ℝ) ^ (2 ^ dPost n) := by gcongr
        _ = 6 * (2 : ℝ) ^ (2 * dPre n + 2 ^ dPost n) := by rw [pow_add]; ring
        _ ≤ 6 * (2 : ℝ) ^ (2 * (dPre n + 2 ^ dPost n)) := by gcongr; norm_num
    refine h2.trans ?_
    rw [← Real.rpow_natCast]
    gcongr
    · norm_num
    · exact_mod_cast hexp_le
  have hfac2 : Real.sqrt (ε n + ((2 : ℝ) ^ n)⁻¹) ≤
    Real.sqrt 2 * (2 : ℝ) ^ (-(β / 2) * (n : ℝ)) := by
    have h1 : ε n ≤ (2 : ℝ) ^ (-β * (n : ℝ)) :=
      (hε_exp n).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith))
    have h2 : ((2 : ℝ) ^ n)⁻¹ ≤ (2 : ℝ) ^ (-β * (n : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    refine (Real.sqrt_le_sqrt
      (by linarith : ε n + ((2 : ℝ) ^ n)⁻¹ ≤ 2 * (2 : ℝ) ^ (-β * (n : ℝ)))).trans ?_
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ((2 : ℝ) ^ (-β * (n : ℝ))),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact le_of_eq (by congr 2; ring)
  have hprod : 3 * ((4 : ℝ) ^ dPre n + 1) * (2 : ℝ) ^ (2 ^ dPost n) *
      Real.sqrt (ε n + ((2 : ℝ) ^ n)⁻¹) ≤ 12 * (2 : ℝ) ^ (-(β / 8) * (n : ℝ)) := by
    have hsq2 : Real.sqrt 2 ≤ 2 := by
      have : Real.sqrt 2 ^ 2 ≤ (2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    calc
      3 * ((4 : ℝ) ^ dPre n + 1) * (2 : ℝ) ^ (2 ^ dPost n) * Real.sqrt (ε n + ((2 : ℝ) ^ n)⁻¹)
          ≤ (6 * (2 : ℝ) ^ ((β / 8) * (n : ℝ))) *
              (Real.sqrt 2 * (2 : ℝ) ^ (-(β / 2) * (n : ℝ))) :=
        mul_le_mul hfac1 hfac2 (Real.sqrt_nonneg _) (by positivity)
      _ = (6 * Real.sqrt 2) * ((2 : ℝ) ^ ((β / 8) * (n : ℝ)) * (2 : ℝ) ^ (-(β / 2) * (n : ℝ))) := by
        ring
      _ = (6 * Real.sqrt 2) * (2 : ℝ) ^ (-(3 * β / 8) * (n : ℝ)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 2; ring
      _ ≤ 12 * (2 : ℝ) ^ (-(β / 8) * (n : ℝ)) := by
        refine mul_le_mul (by linarith)
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith))
          (by positivity) (by norm_num)
  set x : ℝ := (β / 8) * Real.log 2 * (n : ℝ)
  have hx_pos : 0 < x := by positivity
  have hexp_eq : (2 : ℝ) ^ ((β / 8) * (n : ℝ)) = Real.exp x := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; dsimp only [x]; ring
  have hpoly : 12 * (n : ℝ) ^ c < (γ : ℝ) * Real.exp x := by
    have hpow_fac := Real.pow_div_factorial_le_exp x hx_pos.le p
    have hn_big : 12 * ((p.factorial : ℝ) * (8 / (β * Real.log 2)) ^ p) / (γ : ℝ) < (n : ℝ) := by
      have : (N2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hfac_pos : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
    have hnp_eq : (n : ℝ) ^ p = (n : ℝ) * (n : ℝ) * (n : ℝ) ^ c := by
      dsimp only [p]; rw [pow_succ', pow_succ']; ring
    have hx_pow : x ^ p = ((β * Real.log 2) / 8) ^ p * (n : ℝ) ^ p := by
      dsimp only [x]; rw [← mul_pow]; congr 1; ring
    have hcancel : ((β * Real.log 2) / 8) ^ p * (8 / (β * Real.log 2)) ^ p = 1 := by
      rw [← mul_pow]
      have hne1 : β * Real.log 2 ≠ 0 := (mul_pos hβ_pos hlog2).ne'
      have h1 : (β * Real.log 2) / 8 * (8 / (β * Real.log 2)) = 1 := by field_simp [hne1]
      rw [h1, one_pow]
    have hpos_coef : 0 < ((β * Real.log 2) / 8) ^ p := by positivity
    have h1 : 12 * (p.factorial : ℝ) / (γ : ℝ) < ((β * Real.log 2) / 8) ^ p * (n : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left hn_big hpos_coef
      have hlhs : ((β * Real.log 2) / 8) ^ p *
          (12 * ((p.factorial : ℝ) * (8 / (β * Real.log 2)) ^ p) / (γ : ℝ)) =
          12 * (p.factorial : ℝ) / (γ : ℝ) := by
        calc
          ((β * Real.log 2) / 8) ^ p *
              (12 * ((p.factorial : ℝ) * (8 / (β * Real.log 2)) ^ p) / (γ : ℝ))
              = (12 * (p.factorial : ℝ) / (γ : ℝ)) *
                  (((β * Real.log 2) / 8) ^ p * (8 / (β * Real.log 2)) ^ p) := by ring
          _ = 12 * (p.factorial : ℝ) / (γ : ℝ) := by rw [hcancel, mul_one]
      rwa [hlhs] at hmul
    have h2 : 12 * (n : ℝ) ^ c < (γ : ℝ) * (x ^ p / (p.factorial : ℝ)) := by
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      have hnc_pos : (0 : ℝ) < (n : ℝ) ^ c := by positivity
      have hmul2 : (12 * (p.factorial : ℝ) / (γ : ℝ)) * ((n : ℝ) * (n : ℝ) ^ c) <
          (((β * Real.log 2) / 8) ^ p * (n : ℝ)) * ((n : ℝ) * (n : ℝ) ^ c) :=
        mul_lt_mul_of_pos_right h1 (by positivity)
      have h12_lt : 12 * (p.factorial : ℝ) / (γ : ℝ) * (n : ℝ) ^ c <
          ((β * Real.log 2) / 8) ^ p * ((n : ℝ) * (n : ℝ) * (n : ℝ) ^ c) := by
        have hstep : 12 * (p.factorial : ℝ) / (γ : ℝ) * (n : ℝ) ^ c ≤
            12 * (p.factorial : ℝ) / (γ : ℝ) * ((n : ℝ) * (n : ℝ) ^ c) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        linarith
      rw [hx_pow, hnp_eq, ← mul_div_assoc, lt_div_iff₀ hfac_pos]
      have h3 := (div_lt_iff₀ hγ_pos).mp (by
        have heq : 12 * (p.factorial : ℝ) * (n : ℝ) ^ c / (γ : ℝ) =
            12 * (p.factorial : ℝ) / (γ : ℝ) * (n : ℝ) ^ c := by ring
        rw [heq]; exact h12_lt)
      linarith
    exact lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_left hpow_fac hγ_pos.le)
  calc
    (n : ℝ) ^ c * _ ≤ (n : ℝ) ^ c * (12 * (2 : ℝ) ^ (-(β / 8) * (n : ℝ))) :=
      mul_le_mul_of_nonneg_left (hbound0.trans hprod) (by positivity)
    _ = 12 * (n : ℝ) ^ c / Real.exp x := by
      rw [show (-(β / 8) * (n : ℝ)) = -((β / 8) * (n : ℝ)) by ring,
        Real.rpow_neg (by norm_num), hexp_eq]
      ring
    _ < (γ : ℝ) := (div_lt_iff₀ (Real.exp_pos x)).mpr hpoly

end Papers.arxiv_2507_18796
