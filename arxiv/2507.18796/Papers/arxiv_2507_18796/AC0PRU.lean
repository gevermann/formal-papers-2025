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

public import Papers.arxiv_2507_18796.AC0Fooling
public import Papers.arxiv_2507_18796.AC0QNC
public import Papers.arxiv_2507_18796.Lightcone
public import Papers.arxiv_2507_18796.PRU
public import Papers.arxiv_2507_18796.PRUConcentration
import CslibFrontier.Probability.SmallBias.AlmostIndependent
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Parallel-query pseudorandom unitaries against `AC⁰ ∘ QNC⁰` (`thm:acqncpru`)

This module proves **Theorem `thm:acqncpru`** of `arXiv:2507.18796`: an `ε`-approximate unitary
`2`-design on `n` qubits with `ε n = 2^{-log^{ω(1)} n}` is a non-adaptive parallel-query
pseudorandom unitary (PRU) against `AC⁰ ∘ QNC⁰` circuits on `t * n` qubits where the oracle
`U^{\otimes t}` acts on all `t * n` qubits (no ancillae in the post-processing `QNC⁰` circuit)
and the pre-processing `QNC⁰` circuit is 1-dimensional geometrically local.

## Main definitions

* `Papers.arxiv_2507_18796.parallelHybridOracleDistinguisher`: non-adaptive parallel-query
  `AC⁰ ∘ QNC⁰` distinguisher `F ∘ C_post · U^{\otimes t} · C_pre` on `t * n` qubits.

## Main results

* `Papers.arxiv_2507_18796.tvDist_parallelHybridOracle_approxUnitaryDesign_le`: quantitative
  distinguishing advantage bound.
* `Papers.arxiv_2507_18796.isParallelQueryPRU_of_approxUnitaryDesign_ac0_qnc`: **Theorem
  `thm:acqncpru`**.

## References

* S. Ghosh, S. Subramanian, W. Zhan, *Unconditional Pseudorandomness against Shallow Quantum
  Circuits*, arXiv:2507.18796.
-/

public section

namespace Papers.arxiv_2507_18796

open Matrix Finset MeasureTheory
open scoped ComplexOrder MatrixOrder ENNReal BigOperators Cslib.Probability.PMF

/-! ### Parallel-query `AC⁰ ∘ QNC⁰` distinguisher and quantitative bound -/

/-- Equivalence identifying `Fin m → Bool` with `{i : Fin m // i ∈ Finset.univ} → Bool`. -/
private def univBitsEquiv (m : ℕ) :
    (Fin m → Bool) ≃ ({i : Fin m // i ∈ (Finset.univ : Finset (Fin m))} → Bool) :=
  Equiv.arrowCongr (Equiv.subtypeUnivEquiv Finset.mem_univ).symm (Equiv.refl Bool)

/-- A non-adaptive parallel-query `AC⁰ ∘ QNC⁰` distinguisher `F ∘ C_post · U^{\otimes t} · C_pre`
acting on `t * n` qubits with no ancillae in the post-processing `QNC⁰` stage (`thm:acqncpru`). -/
noncomputable def parallelHybridOracleDistinguisher {n t dPre dPost : ℕ}
    (C_pre : LayeredQNC (t * n) dPre) (C_post : LayeredQNC (t * n) dPost)
    (ρ_anc : Matrix ({i : Fin (t * n) // i ∉ (Finset.univ : Finset (Fin (t * n)))} → Bool)
      ({i : Fin (t * n) // i ∉ (Finset.univ : Finset (Fin (t * n)))} → Bool) ℂ)
    (h_anc : Cslib.Quantum.IsDensityMatrix ρ_anc)
    (F : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.signature (t * n) 1) :
    ParallelOracleDistinguisher n t where
  Out := Bool
  runOracle U :=
    let ψ := Cslib.Quantum.unitaryEquiv C_pre.unitary (ketZero (t * n))
    let eIn := univBitsEquiv (t * n)
    let ρI := Matrix.reindex eIn eIn (parallelQueryState t U ψ)
    have hψ : ‖ψ‖ = 1 := by
      dsimp only [ψ]; rw [(Cslib.Quantum.unitaryEquiv C_pre.unitary).norm_map, norm_ketZero]
    have hρ : Cslib.Quantum.IsDensityMatrix (parallelQueryState t U ψ) := by
      rw [parallelQueryState_eq]
      exact Cslib.Quantum.isDensityMatrix_pureState
        (by rw [(Cslib.Quantum.unitaryEquiv (parallelUnitary t U)).norm_map, hψ])
    have hρI : Cslib.Quantum.IsDensityMatrix ρI :=
      ⟨hρ.posSemidef.submatrix _, (trace_reindex eIn _).trans hρ.trace_eq_one⟩
    (qncFullOutputDist C_post Finset.univ ρI ρ_anc hρI h_anc).map
      fun x => F.eval Cslib.Circuits.Boolean.Unbounded.interpretation x 0

/-- No-ancilla backward-lightcone trace-norm contraction for `parallelQueryState`. -/
private theorem traceNorm_qncOutputState_parallelQuery_sub_maxMixed_noAncilla_le
    {t n dPost : ℕ} (C_post : LayeredQNC (t * n) dPost) (T : Finset (Fin (t * n)))
    {ρ_anc : Matrix ({i : Fin (t * n) // i ∉ (Finset.univ : Finset (Fin (t * n)))} → Bool)
      ({i : Fin (t * n) // i ∉ (Finset.univ : Finset (Fin (t * n)))} → Bool) ℂ}
    (h_anc : Cslib.Quantum.IsDensityMatrix ρ_anc)
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ : Cslib.Quantum.Qubits (t * n)) :
    let eIn := univBitsEquiv (t * n)
    let ρU := Matrix.reindex eIn eIn (parallelQueryState t U ψ)
    (qncOutputState C_post Finset.univ T ρU ρ_anc -
        qncOutputState C_post Finset.univ T (maxMixed _) ρ_anc).traceNorm ≤
      (reducedState (C_post.backLightcone T) (parallelQueryState t U ψ) -
        maxMixed ({w : Fin (t * n) // w ∈ C_post.backLightcone T} → Bool)).traceNorm := by
  intro eIn ρU
  rw [qncOutputState_eq, qncOutputState_eq]
  have hlin : reducedState T ((C_post.unitary : Matrix _ _ ℂ) *
          embedInputAncilla Finset.univ ρU ρ_anc * (C_post.unitary : Matrix _ _ ℂ)ᴴ) -
        reducedState T ((C_post.unitary : Matrix _ _ ℂ) *
          embedInputAncilla Finset.univ (maxMixed _) ρ_anc * (C_post.unitary : Matrix _ _ ℂ)ᴴ) =
      reducedState T ((C_post.unitary : Matrix _ _ ℂ) *
        embedInputAncilla Finset.univ (ρU - maxMixed _) ρ_anc *
        (C_post.unitary : Matrix _ _ ℂ)ᴴ) := by
    ext a₁ a₂
    simp only [Matrix.sub_apply, reducedState_apply, Matrix.mul_apply, embedInputAncilla_apply,
      Finset.sum_sub_distrib, sub_mul, mul_sub]
  rw [hlin]
  refine (traceNorm_reducedState_layeredQNC_le C_post T _).trans ?_
  refine (traceNorm_reducedState_embedInputAncilla_le Finset.univ (C_post.backLightcone T)
    (ρU - maxMixed _) h_anc).trans ?_
  have hinter : C_post.backLightcone T ∩ Finset.univ = C_post.backLightcone T := Finset.inter_univ _
  rw [hinter]
  have heq : reducedState (C_post.backLightcone T)
      (embedInputAncilla Finset.univ (ρU - maxMixed _) (maxMixed _)) =
      reducedState (C_post.backLightcone T) (parallelQueryState t U ψ) -
        maxMixed ({w : Fin (t * n) // w ∈ C_post.backLightcone T} → Bool) := by
    have huniq : Unique ({i : Fin (t * n) // i ∉ (Finset.univ : Finset (Fin (t * n)))} → Bool) :=
      ⟨⟨fun x => False.elim (x.2 (Finset.mem_univ x.1))⟩,
       fun f => funext fun x => False.elim (x.2 (Finset.mem_univ x.1))⟩
    have hmx1 : ∀ v : {i : Fin (t * n) // i ∉ (Finset.univ : Finset (Fin (t * n)))} → Bool,
        maxMixed ({i : Fin (t * n) // i ∉ (Finset.univ : Finset (Fin (t * n)))} → Bool) v v = 1 :=
      fun v => by rw [maxMixed_apply, Fintype.card_unique]; simp
    have hemb : embedInputAncilla Finset.univ (ρU - maxMixed _) (maxMixed _) =
        parallelQueryState t U ψ - maxMixed (Fin (t * n) → Bool) := by
      ext x y
      simp only [embedInputAncilla_apply, Matrix.sub_apply, ρU, Matrix.reindex_apply,
        submatrix_apply]
      have harg : ∀ z : Fin (t * n) → Bool, (qubitSplitEquiv Finset.univ z).1 = eIn z := fun z => by
        funext ⟨i, hi⟩
        simp [eIn, univBitsEquiv, qubitSplitEquiv_apply_fst]
      have hv_eq : (qubitSplitEquiv Finset.univ x).2 = (qubitSplitEquiv Finset.univ y).2 :=
        Subsingleton.elim _ _
      rw [harg x, harg y, hv_eq, hmx1, mul_one, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      simp only [maxMixed_apply, Fintype.card_congr eIn, eIn.injective.eq_iff]
    rw [hemb]
    ext a₁ a₂
    simp only [reducedState_apply, Matrix.sub_apply, Finset.sum_sub_distrib]
    congr 1
    have hmx := congrArg (fun M => M a₁ a₂) (reducedState_maxMixed (C_post.backLightcone T))
    simpa only [reducedState_apply] using hmx
  rw [heq]

/-- Quantitative distinguishing advantage bound for a parallel-query `AC⁰ ∘ QNC⁰` distinguisher
(`thm:acqncpru`). -/
theorem tvDist_parallelHybridOracle_approxUnitaryDesign_le {n t dPre dPost s dC q : ℕ}
    (ht : 1 ≤ t) {E : UnitaryEnsemble n} {ε : ℝ} (hε : 0 ≤ ε)
    (hE : IsApproxUnitaryDesign E 2 ε)
    (C_pre : LayeredQNC (t * n) dPre) (hloc : C_pre.IsLocal1D)
    (C_post : LayeredQNC (t * n) dPost)
    (ρ_anc : Matrix ({i : Fin (t * n) // i ∉ (Finset.univ : Finset (Fin (t * n)))} → Bool)
      ({i : Fin (t * n) // i ∉ (Finset.univ : Finset (Fin (t * n)))} → Bool) ℂ)
    (h_anc : Cslib.Quantum.IsDensityMatrix ρ_anc)
    (F : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.signature (t * n) 1)
    (hsize : F.size ≤ s) (hfan : F.FanInAtMost s) (hdC : F.depth ≤ dC)
    {δ : ℝ} (hδ : 0 < δ) :
    let D := parallelHybridOracleDistinguisher C_pre C_post ρ_anc h_anc F
    let k := ac0FoolingK s dC 0 q
    let K := 2 ^ dPost * k
    (1 / 2 : ℝ) * ∑ y : D.Out,
        |(E.expectReal fun U => ((D.runOracle U) y).toReal) -
          (∫ U, ((D.runOracle U) y).toReal ∂(haarUnitaryMeasure (Fin n → Bool)))| ≤
      2 / (2 : ℝ) ^ q + 4 * ((t * n : ℕ) : ℝ) ^ k * δ +
      6 * ((t * n : ℕ) : ℝ) ^ K * ((4 : ℝ) ^ dPre + 1) * (2 : ℝ) ^ K *
        Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) / δ := by
  classical
  intro D k K
  have : CompactSpace (Matrix.unitaryGroup (Fin n → Bool) ℂ) :=
    isCompact_iff_compactSpace.mp (isCompact_unitaryGroup (Fin n → Bool))
  have : IsProbabilityMeasure (haarUnitaryMeasure (Fin n → Bool)) :=
    isProbabilityMeasure_haarUnitary (Fin n → Bool)
  let μ := haarUnitaryMeasure (Fin n → Bool)
  let ψ := Cslib.Quantum.unitaryEquiv C_pre.unitary (ketZero (t * n))
  have hψ : ‖ψ‖ = 1 := by
    dsimp only [ψ]; rw [(Cslib.Quantum.unitaryEquiv C_pre.unitary).norm_map, norm_ketZero]
  obtain ⟨r, hr4, _, ⟨RSD⟩⟩ := exists_recursiveSchmidtDecomp ht C_pre hloc
  let eIn := univBitsEquiv (t * n)
  let Ffn : Cslib.BitString (t * n) → Bool :=
    fun x => F.eval Cslib.Circuits.Boolean.Unbounded.interpretation x 0
  let pRef : PMF (Cslib.BitString (t * n)) :=
    qncFullOutputDist C_post Finset.univ (maxMixed _) ρ_anc (isDensityMatrix_maxMixed _) h_anc
  let refVal : ℝ :=
    ∑ x : Cslib.BitString (t * n), (pRef x).toReal * Cslib.BitString.bitVal ℝ (Ffn x)
  let gU (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) : ℝ := ((D.runOracle U) true).toReal
  let UQ : Matrix (Fin (t * n) → Bool) (Fin (t * n) → Bool) ℂ := C_post.unitary
  -- Continuity of `gU`.
  have hgU_eq : ∀ U : Matrix.unitaryGroup (Fin n → Bool) ℂ,
      gU U = ∑ x : Fin (t * n) → Bool,
        ((UQ * embedInputAncilla Finset.univ (Matrix.reindex eIn eIn (parallelQueryState t U ψ))
          ρ_anc * UQᴴ) x x).re * Cslib.BitString.bitVal ℝ (Ffn x) :=
            fun U => by
    dsimp only [gU]
    have hρ : Cslib.Quantum.IsDensityMatrix (parallelQueryState t U ψ) := by
      rw [parallelQueryState_eq]
      exact Cslib.Quantum.isDensityMatrix_pureState
        (by rw [(Cslib.Quantum.unitaryEquiv (parallelUnitary t U)).norm_map, hψ])
    have hρI : Cslib.Quantum.IsDensityMatrix (Matrix.reindex eIn eIn (parallelQueryState t U ψ)) :=
      ⟨hρ.posSemidef.submatrix _, (trace_reindex eIn _).trans hρ.trace_eq_one⟩
    have hσ_dm := (isDensityMatrix_embedInputAncilla Finset.univ hρI h_anc).conj_unitary
      C_post.unitary.2
    change (((qncFullOutputDist C_post Finset.univ
        (Matrix.reindex eIn eIn (parallelQueryState t U ψ)) ρ_anc hρI h_anc).map Ffn) true).toReal =
          _
    rw [toReal_map_true_eq_sum_bitVal]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    rw [qncFullOutputDist_eq, Cslib.Quantum.POVM.measureDensity_apply,
      ENNReal.toReal_ofReal (Cslib.Quantum.POVM.basis.densityProb_nonneg hσ_dm.posSemidef x),
      Cslib.Quantum.POVM.densityProb_basis]
  have hgU_cont : Continuous gU := by
    have heq : gU = fun U => ∑ x : Fin (t * n) → Bool,
        ((UQ * embedInputAncilla Finset.univ (Matrix.reindex eIn eIn (parallelQueryState t U ψ))
          ρ_anc * UQᴴ) x x).re * Cslib.BitString.bitVal ℝ (Ffn x) :=
      funext hgU_eq
    rw [heq]
    refine continuous_finsetSum _ fun x _ => Continuous.mul (Complex.continuous_re.comp ?_)
      continuous_const
    simp_rw [Matrix.mul_apply, embedInputAncilla_apply, Matrix.reindex_apply, submatrix_apply,
      parallelQueryState_eq, Cslib.Quantum.pureState_apply]
    refine continuous_finsetSum _ fun w₂ _ => Continuous.mul (continuous_finsetSum _ fun w₁ _ =>
      continuous_const.mul
        (((continuous_parallelUnitary_apply RSD _).mul
          (continuous_star.comp (continuous_parallelUnitary_apply RSD _))).mul continuous_const))
      continuous_const
  -- Rewrite LHS TV distance on `Bool` as `|E[gU] - ∫ gU ∂μ|`.
  have hsum1 : ∑ i : E.Index, (E.weight i).toReal = 1 := by
    have h := E.weight.tsum_coe; rw [tsum_fintype] at h
    have h' := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_sum (fun i _ => PMF.apply_ne_top E.weight i), ENNReal.toReal_one] at h'
  have hlhs_eq : (1 / 2 : ℝ) * ∑ y : D.Out,
        |(E.expectReal fun U => ((D.runOracle U) y).toReal) -
          (∫ U, ((D.runOracle U) y).toReal ∂μ)| =
      |(E.expectReal gU) - (∫ U, gU U ∂μ)| := by
    change (1 / 2 : ℝ) * ∑ y : Bool,
        |(E.expectReal fun U => ((D.runOracle U) y).toReal) -
          (∫ U, ((D.runOracle U) y).toReal ∂μ)| = _
    rw [Fintype.sum_bool]
    have hfalse_U : ∀ U : Matrix.unitaryGroup (Fin n → Bool) ℂ,
        ((D.runOracle U) false).toReal = 1 - gU U := fun U => by
      let p : PMF Bool := D.runOracle U
      have h : ∑ b : Bool, p b = 1 := by
        simpa [tsum_fintype] using p.tsum_coe
      have h' : (p true).toReal + (p false).toReal = 1 := by
        have hb : p true + p false = 1 := by simpa [Fintype.sum_bool] using h
        have hr := congrArg ENNReal.toReal hb
        rwa [ENNReal.toReal_add (PMF.apply_ne_top p true) (PMF.apply_ne_top p false),
          ENNReal.toReal_one] at hr
      change (p false).toReal = 1 - (p true).toReal
      linarith
    have hE_false : (E.expectReal fun U => ((D.runOracle U) false).toReal) =
        1 - E.expectReal gU := by
      simp_rw [UnitaryEnsemble.expectReal_eq, hfalse_U, mul_sub, mul_one, Finset.sum_sub_distrib,
        hsum1]
    have hH_false : (∫ U, ((D.runOracle U) false).toReal ∂μ) = 1 - ∫ U, gU U ∂μ := by
      simp_rw [hfalse_U]
      rw [integral_sub (integrable_const _) (hgU_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
      simp [integral_const]
    rw [hE_false, hH_false]
    have hneg : |(1 - E.expectReal gU) - (1 - ∫ U, gU U ∂μ)| =
        |E.expectReal gU - ∫ U, gU U ∂μ| := by
      rw [show (1 - E.expectReal gU) - (1 - ∫ U, gU U ∂μ) =
        -(E.expectReal gU - ∫ U, gU U ∂μ) by ring, abs_neg]
    rw [hneg]; dsimp only [gU]; ring
  -- Pointwise bound `|gU U - refVal| ≤ 1` for all `U`.
  have hbit0 (x : Fin (t * n) → Bool) : 0 ≤ Cslib.BitString.bitVal ℝ (Ffn x) := by
    cases Ffn x <;> norm_num
  have hbit1 (x : Fin (t * n) → Bool) : Cslib.BitString.bitVal ℝ (Ffn x) ≤ 1 := by
    cases Ffn x <;> norm_num
  have href_bd : 0 ≤ refVal ∧ refVal ≤ 1 := by
    refine ⟨Finset.sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg (hbit0 x), ?_⟩
    have hsp : ∑ x : Fin (t * n) → Bool, (pRef x).toReal = 1 := by
      have h := pRef.tsum_coe; rw [tsum_fintype] at h
      have h' := congrArg ENNReal.toReal h
      rwa [ENNReal.toReal_sum (fun x _ => PMF.apply_ne_top _ x), ENNReal.toReal_one] at h'
    calc
      refVal ≤ ∑ x, (pRef x).toReal * 1 :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hbit1 x) ENNReal.toReal_nonneg
      _ = 1 := by simp [hsp]
  have hU_bd : ∀ U : Matrix.unitaryGroup (Fin n → Bool) ℂ, |gU U - refVal| ≤ 1 := fun U => by
    have h0 : 0 ≤ gU U := ENNReal.toReal_nonneg
    have h1 : gU U ≤ 1 := by
      have hle : (D.runOracle U) true ≤ 1 := PMF.coe_le_one (D.runOracle U) true
      exact (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) ENNReal.one_ne_top).mpr hle
    rw [abs_le]; constructor <;> linarith [href_bd.1, href_bd.2]
  -- Define `smallA`: nonempty subsets of `Fin (t * n)` of size `≤ K` (`#smallA ≤ (t * n)^K`).
  let smallA : Finset (Finset (Fin (t * n))) :=
    Finset.univ.filter fun A => A.Nonempty ∧ A.card ≤ K
  have hsmallA_card : (smallA.card : ℝ) ≤ ((t * n : ℕ) : ℝ) ^ K := by
    have h := Cslib.BitString.card_filter_nonempty_card_le_pow (ι := Fin (t * n)) K
    simpa [smallA] using (show (smallA.card : ℝ) ≤ ((Fintype.card (Fin (t * n)) ^ K : ℕ) : ℝ) by
      exact_mod_cast h)
  -- Good-unitary bound via `lma:fool2` with `r = 0`!
  have hgood_U : ∀ U : Matrix.unitaryGroup (Fin n → Bool) ℂ,
      (∀ A ∈ smallA, (reducedState A (parallelQueryState t U ψ) -
        maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm ≤ δ) →
      |gU U - refVal| ≤ 1 / (2 : ℝ) ^ q + 2 * ((t * n : ℕ) : ℝ) ^ k * δ := fun U hgood => by
    have hρ : Cslib.Quantum.IsDensityMatrix (parallelQueryState t U ψ) := by
      rw [parallelQueryState_eq]
      exact Cslib.Quantum.isDensityMatrix_pureState
        (by rw [(Cslib.Quantum.unitaryEquiv (parallelUnitary t U)).norm_map, hψ])
    have hρI : Cslib.Quantum.IsDensityMatrix (Matrix.reindex eIn eIn (parallelQueryState t U ψ)) :=
      ⟨hρ.posSemidef.submatrix _, (trace_reindex eIn _).trans hρ.trace_eq_one⟩
    let DU : PMF (Cslib.BitString (t * n)) :=
      qncFullOutputDist C_post Finset.univ (Matrix.reindex eIn eIn (parallelQueryState t U ψ))
        ρ_anc hρI h_anc
    have hgU_sum : gU U = ∑ x, (DU x).toReal * Cslib.BitString.bitVal ℝ (Ffn x) := by
      change (((DU.map Ffn) true).toReal) = _
      exact toReal_map_true_eq_sum_bitVal DU Ffn
    have hmarg : ∀ T : Finset (Fin (t * n)), #T ≤ k →
        dist (pRef.map T.restrict) (DU.map T.restrict) ≤ δ := fun T hTk => by
      rw [qncFullOutputDist_map_restrict, qncFullOutputDist_map_restrict, dist_eq_tvDist,
        qncOutputDist_eq, qncOutputDist_eq]
      have htv := tvDist_measureDensity_le_traceDistance
        (show Cslib.Quantum.IsDensityMatrix (qncOutputState C_post Finset.univ T (maxMixed _)
            ρ_anc) by
          rw [qncOutputState_eq]
          exact isDensityMatrix_reducedState T
            ((isDensityMatrix_embedInputAncilla Finset.univ (isDensityMatrix_maxMixed _)
              h_anc).conj_unitary C_post.unitary.2))
        (show Cslib.Quantum.IsDensityMatrix (qncOutputState C_post Finset.univ T
            (Matrix.reindex eIn eIn (parallelQueryState t U ψ)) ρ_anc) by
          rw [qncOutputState_eq]
          exact isDensityMatrix_reducedState T
            ((isDensityMatrix_embedInputAncilla Finset.univ hρI h_anc).conj_unitary
              C_post.unitary.2))
      rw [Cslib.Quantum.traceDistance] at htv
      have hneg : (qncOutputState C_post Finset.univ T (maxMixed _) ρ_anc -
            qncOutputState C_post Finset.univ T
              (Matrix.reindex eIn eIn (parallelQueryState t U ψ)) ρ_anc).traceNorm =
          (qncOutputState C_post Finset.univ T
              (Matrix.reindex eIn eIn (parallelQueryState t U ψ)) ρ_anc -
            qncOutputState C_post Finset.univ T (maxMixed _) ρ_anc).traceNorm := by
        rw [← neg_sub (qncOutputState C_post Finset.univ T
            (Matrix.reindex eIn eIn (parallelQueryState t U ψ)) ρ_anc),
          Matrix.traceNorm_neg]
      have hlc :=
        traceNorm_qncOutputState_parallelQuery_sub_maxMixed_noAncilla_le C_post T h_anc U ψ
      have hAT_le : (reducedState (C_post.backLightcone T) (parallelQueryState t U ψ) -
          maxMixed ({w : Fin (t * n) // w ∈ C_post.backLightcone T} → Bool)).traceNorm ≤ δ := by
        rcases (C_post.backLightcone T).eq_empty_or_nonempty with hemp | hne
        · have huniq : Unique ({w : Fin (t * n) // w ∈ C_post.backLightcone T} → Bool) :=
            ⟨⟨fun x => False.elim (Finset.notMem_empty x.1 (hemp ▸ x.2))⟩,
             fun f => funext fun x => False.elim (Finset.notMem_empty x.1 (hemp ▸ x.2))⟩
          have hdm := isDensityMatrix_reducedState (C_post.backLightcone T) hρ
          have heq : reducedState (C_post.backLightcone T) (parallelQueryState t U ψ) =
              maxMixed ({w : Fin (t * n) // w ∈ C_post.backLightcone T} → Bool) := by
            ext a b
            obtain rfl : a = default := Subsingleton.elim a default
            obtain rfl : b = default := Subsingleton.elim b default
            have htr := hdm.trace_eq_one
            rw [Matrix.trace, Fintype.sum_unique] at htr
            rw [maxMixed_apply, Fintype.card_unique]
            simp only [↓reduceIte, Nat.cast_one, inv_one]
            have hd_eq : @default ({w : Fin (t * n) // w ∈ C_post.backLightcone T} → Bool)
                Pi.instInhabited =
                @default ({w : Fin (t * n) // w ∈ C_post.backLightcone T} → Bool)
                  Unique.instInhabited := Subsingleton.elim _ _
            rw [hd_eq]; simpa only [Matrix.diag_apply] using htr
          rw [heq, sub_self, Matrix.traceNorm_zero]; exact hδ.le
        · have hcard : (C_post.backLightcone T).card ≤ K :=
            (C_post.card_backLightcone_le T).trans (Nat.mul_le_mul_left _ hTk)
          exact hgood (C_post.backLightcone T) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne,
            hcard⟩)
      calc
        tvDist _ _ ≤ (qncOutputState C_post Finset.univ T (maxMixed _) ρ_anc -
            qncOutputState C_post Finset.univ T _ ρ_anc).traceNorm / 2 := htv
        _ ≤ δ / 2 := by rw [hneg]; linarith
        _ ≤ δ := by linarith
    have hminH : ∀ x : Cslib.BitString (t * n), (pRef x).toReal ≤
      (2 : ℝ) ^ 0 / (2 : ℝ) ^ (t * n) := by
      intro x
      have h0 : (C_post.fwdLightcone (Finset.univ : Finset (Fin (t * n)))ᶜ).card = 0 := by
        have h := C_post.card_fwdLightcone_le (Finset.univ : Finset (Fin (t * n)))ᶜ
        simp only [Finset.compl_univ, Finset.card_empty, mul_zero, Nat.le_zero] at h
        simpa [Finset.compl_univ] using h
      have hle := qncFullOutputDist_maxMixed_apply_le C_post Finset.univ h_anc x
      rwa [h0] at hle
    have hfool := ac0_fools_almostKWiseIndistinguishable_of_minEntropy F hsize hfan hdC
      le_rfl hmarg hminH
    rw [hgU_sum, abs_sub_comm]
    exact hfool
  -- Union bound over `smallA` for `E` and `Haar`.
  let badI (A : Finset (Fin (t * n))) : Finset E.Index := Finset.univ.filter fun i =>
    δ < (reducedState A (parallelQueryState t (E.unitary i) ψ) -
      maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm
  have hE_part : |E.expectReal gU - refVal| ≤
      1 / (2 : ℝ) ^ q + 2 * ((t * n : ℕ) : ℝ) ^ k * δ +
      3 * ((t * n : ℕ) : ℝ) ^ K * ((4 : ℝ) ^ dPre + 1) * (2 : ℝ) ^ K *
        Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) / δ := by
    rw [UnitaryEnsemble.expectReal_eq]
    have hsub : (∑ i : E.Index, (E.weight i).toReal * gU (E.unitary i)) - refVal =
        ∑ i : E.Index, (E.weight i).toReal * (gU (E.unitary i) - refVal) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]
    rw [hsub]
    have htri : |∑ i : E.Index, (E.weight i).toReal * (gU (E.unitary i) - refVal)| ≤
        ∑ i : E.Index, (E.weight i).toReal * |gU (E.unitary i) - refVal| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    refine htri.trans ?_
    let allBad := smallA.biUnion badI
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : E.Index => i ∈ allBad)]
    have hbiUnion_le : ∀ (s : Finset (Finset (Fin (t * n)))),
        ∑ i ∈ s.biUnion badI, (E.weight i).toReal ≤
          ∑ A ∈ s, ∑ i ∈ badI A, (E.weight i).toReal := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hu := Finset.sum_union_inter (s₁ := badI a) (s₂ := s.biUnion badI)
          (f := fun i => (E.weight i).toReal)
        have hnn : 0 ≤ ∑ i ∈ badI a ∩ s.biUnion badI, (E.weight i).toReal :=
          Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
        linarith
    have hbad_sum : ∑ i ∈ Finset.univ.filter (fun i => i ∈ allBad),
          (E.weight i).toReal * |gU (E.unitary i) - refVal| ≤
        3 * ((t * n : ℕ) : ℝ) ^ K * ((4 : ℝ) ^ dPre + 1) * (2 : ℝ) ^ K *
          Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) / δ := by
      have hr_le : (r : ℝ) ≤ (4 : ℝ) ^ dPre := by exact_mod_cast hr4
      calc
        ∑ i ∈ Finset.univ.filter (fun i => i ∈ allBad),
            (E.weight i).toReal * |gU (E.unitary i) - refVal|
            ≤ ∑ i ∈ allBad, (E.weight i).toReal * 1 := by
          rw [show Finset.univ.filter (fun i => i ∈ allBad) = allBad by ext i; simp]
          exact Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hU_bd (E.unitary i)) ENNReal.toReal_nonneg
        _ = ∑ i ∈ smallA.biUnion badI, (E.weight i).toReal := by simp [allBad]
        _ ≤ ∑ A ∈ smallA, ∑ i ∈ badI A, (E.weight i).toReal := hbiUnion_le smallA
        _ ≤ ∑ _A ∈ smallA, (3 * ((4 : ℝ) ^ dPre + 1) * (2 : ℝ) ^ K *
              Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) / δ) := by
          refine Finset.sum_le_sum fun A hA => ?_
          have hAK : A.card ≤ K := (Finset.mem_filter.mp hA).2.2
          have h1 := prob_bad_reducedState_pru_design_le hε hE RSD A hδ
          have h2 : (2 : ℝ) ^ A.card ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hAK
          exact h1.trans (by gcongr)
        _ = (smallA.card : ℝ) * (3 * ((4 : ℝ) ^ dPre + 1) * (2 : ℝ) ^ K *
              Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) / δ) := by simp
        _ ≤ ((t * n : ℕ) : ℝ) ^ K * (3 * ((4 : ℝ) ^ dPre + 1) * (2 : ℝ) ^ K *
              Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) / δ) := by gcongr
        _ = 3 * ((t * n : ℕ) : ℝ) ^ K * ((4 : ℝ) ^ dPre + 1) * (2 : ℝ) ^ K *
              Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) / δ := by ring
    have hgood_sum : ∑ i ∈ Finset.univ.filter (fun i => i ∉ allBad),
          (E.weight i).toReal * |gU (E.unitary i) - refVal| ≤
        1 / (2 : ℝ) ^ q + 2 * ((t * n : ℕ) : ℝ) ^ k * δ := by
      calc
        ∑ i ∈ Finset.univ.filter (fun i => i ∉ allBad),
            (E.weight i).toReal * |gU (E.unitary i) - refVal|
            ≤ ∑ i ∈ Finset.univ.filter (fun i => i ∉ allBad),
                (E.weight i).toReal * (1 / (2 : ℝ) ^ q + 2 * ((t * n : ℕ) : ℝ) ^ k * δ) := by
          refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          refine hgood_U (E.unitary i) fun A hA => ?_
          have hnot : i ∉ allBad := (Finset.mem_filter.mp hi).2
          by_contra hgt; push Not at hgt
          exact hnot (Finset.mem_biUnion.mpr ⟨A, hA, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hgt⟩⟩)
        _ = (∑ i ∈ Finset.univ.filter (fun i => i ∉ allBad), (E.weight i).toReal) *
              (1 / (2 : ℝ) ^ q + 2 * ((t * n : ℕ) : ℝ) ^ k * δ) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (1 / (2 : ℝ) ^ q + 2 * ((t * n : ℕ) : ℝ) ^ k * δ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [← hsum1]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
        _ = 1 / (2 : ℝ) ^ q + 2 * ((t * n : ℕ) : ℝ) ^ k * δ := one_mul _
    linarith
  let badU_A (A : Finset (Fin (t * n))) : Set (Matrix.unitaryGroup (Fin n → Bool) ℂ) :=
    {U | δ < (reducedState A (parallelQueryState t U ψ) -
      maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm}
  let badU : Set (Matrix.unitaryGroup (Fin n → Bool) ℂ) := ⋃ A ∈ smallA, badU_A A
  have hbadU_meas : MeasurableSet badU :=
    Finset.measurableSet_biUnion smallA fun A _ =>
      (isOpen_lt continuous_const
        (continuous_traceNorm_reducedState_parallelQuery RSD A)).measurableSet
  have hH_part : |(∫ U, gU U ∂μ) - refVal| ≤
      1 / (2 : ℝ) ^ q + 2 * ((t * n : ℕ) : ℝ) ^ k * δ +
      3 * ((t * n : ℕ) : ℝ) ^ K * ((4 : ℝ) ^ dPre + 1) * (2 : ℝ) ^ K *
        Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) / δ := by
    have hint_g : Integrable gU μ :=
      hgU_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsub : (∫ U, gU U ∂μ) - refVal = ∫ U, (gU U - refVal) ∂μ := by
      rw [integral_sub hint_g (integrable_const _)]; simp [integral_const]
    rw [hsub]
    refine abs_integral_le_integral_abs.trans ?_
    have hint_abs : Integrable (fun U => |gU U - refVal|) μ :=
      (hgU_cont.sub continuous_const).abs.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hpt : ∀ U, |gU U - refVal| ≤
        (1 / (2 : ℝ) ^ q + 2 * ((t * n : ℕ) : ℝ) ^ k * δ) +
          badU.indicator (fun _ => (1 : ℝ)) U := fun U => by
      by_cases hU : U ∈ badU
      · rw [Set.indicator_of_mem hU]
        have h1 := hU_bd U
        have hnn : 0 ≤ 1 / (2 : ℝ) ^ q + 2 * ((t * n : ℕ) : ℝ) ^ k * δ := by positivity
        linarith
      · rw [Set.indicator_of_notMem hU, add_zero]
        refine hgood_U U fun A hA => ?_
        by_contra hgt; push Not at hgt
        exact hU (Set.mem_biUnion hA hgt)
    have hint_le : ∫ U, |gU U - refVal| ∂μ ≤
        (1 / (2 : ℝ) ^ q + 2 * ((t * n : ℕ) : ℝ) ^ k * δ) + μ.real badU := by
      calc
        ∫ U, |gU U - refVal| ∂μ ≤ ∫ U, ((1 / (2 : ℝ) ^ q + 2 * ((t * n : ℕ) : ℝ) ^ k * δ) +
            badU.indicator (fun _ => (1 : ℝ)) U) ∂μ :=
          integral_mono hint_abs
            ((integrable_const _).add ((integrable_const _).indicator hbadU_meas)) hpt
        _ = (1 / (2 : ℝ) ^ q + 2 * ((t * n : ℕ) : ℝ) ^ k * δ) + μ.real badU := by
          rw [integral_add (integrable_const _) ((integrable_const _).indicator hbadU_meas),
            integral_const, integral_indicator_const _ hbadU_meas]
          simp [MeasureTheory.probReal_univ]
    have hsqrt_le : 1 / Real.sqrt ((2 : ℝ) ^ n) ≤ Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) := by
      rw [one_div, ← Real.sqrt_inv]
      exact Real.sqrt_le_sqrt (by linarith)
    have hr_le : (r : ℝ) ≤ (4 : ℝ) ^ dPre := by exact_mod_cast hr4
    have hmeas_le : μ.real badU ≤
        3 * ((t * n : ℕ) : ℝ) ^ K * ((4 : ℝ) ^ dPre + 1) * (2 : ℝ) ^ K *
          Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) / δ := by
      calc
        μ.real badU ≤ ∑ A ∈ smallA, μ.real (badU_A A) := measureReal_biUnion_finset_le smallA badU_A
        _ ≤ ∑ _A ∈ smallA, (3 * ((4 : ℝ) ^ dPre + 1) * (2 : ℝ) ^ K *
              Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) / δ) := by
          refine Finset.sum_le_sum fun A hA => ?_
          have hAK : A.card ≤ K := (Finset.mem_filter.mp hA).2.2
          have h1 := measure_bad_reducedState_pru_haar_le RSD A hδ
          have h2 : (2 : ℝ) ^ A.card ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hAK
          have h3 : 3 * ((r : ℝ) + 1) * (2 : ℝ) ^ A.card / (Real.sqrt ((2 : ℝ) ^ n) * δ) ≤
              3 * ((4 : ℝ) ^ dPre + 1) * (2 : ℝ) ^ K * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) / δ := by
            rw [show 3 * ((r : ℝ) + 1) * (2 : ℝ) ^ A.card / (Real.sqrt ((2 : ℝ) ^ n) * δ) =
                (3 * ((r : ℝ) + 1) * (2 : ℝ) ^ A.card / δ) * (1 / Real.sqrt ((2 : ℝ) ^ n)) by ring,
              show 3 * ((4 : ℝ) ^ dPre + 1) * (2 : ℝ) ^ K * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) / δ =
                (3 * ((4 : ℝ) ^ dPre + 1) * (2 : ℝ) ^ K / δ) * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) by
                ring]
            exact mul_le_mul (by gcongr) hsqrt_le (by positivity) (by positivity)
          exact h1.trans h3
        _ = (smallA.card : ℝ) * (3 * ((4 : ℝ) ^ dPre + 1) * (2 : ℝ) ^ K *
              Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) / δ) := by simp
        _ ≤ ((t * n : ℕ) : ℝ) ^ K * (3 * ((4 : ℝ) ^ dPre + 1) * (2 : ℝ) ^ K *
              Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) / δ) := by gcongr
        _ = 3 * ((t * n : ℕ) : ℝ) ^ K * ((4 : ℝ) ^ dPre + 1) * (2 : ℝ) ^ K *
              Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) / δ := by ring
    linarith
  rw [hlhs_eq]
  have htri_fin := abs_sub_le (E.expectReal gU) refVal (∫ U, gU U ∂μ)
  rw [abs_sub_comm refVal] at htri_fin
  have hsum : (1 / (2 : ℝ) ^ q + 2 * ((t * n : ℕ) : ℝ) ^ k * δ +
        3 * ((t * n : ℕ) : ℝ) ^ K * ((4 : ℝ) ^ dPre + 1) * (2 : ℝ) ^ K *
          Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) / δ) +
      (1 / (2 : ℝ) ^ q + 2 * ((t * n : ℕ) : ℝ) ^ k * δ +
        3 * ((t * n : ℕ) : ℝ) ^ K * ((4 : ℝ) ^ dPre + 1) * (2 : ℝ) ^ K *
          Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) / δ) =
      2 / (2 : ℝ) ^ q + 4 * ((t * n : ℕ) : ℝ) ^ k * δ +
      6 * ((t * n : ℕ) : ℝ) ^ K * ((4 : ℝ) ^ dPre + 1) * (2 : ℝ) ^ K *
        Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) / δ := by ring
  linarith

/-! ### Theorem `thm:acqncpru` -/

/-- **Theorem `thm:acqncpru`** (`main.tex` L839):
An `ε`-approximate unitary `2`-design on `n` qubits with `ε n = 2^{-log^{ω(1)} n}` is a
non-adaptive parallel-query **PRU** against `AC⁰ ∘ QNC⁰` circuits on `t * n` qubits where `U` is
applied in parallel over all qubits (no ancillae in the post-processing stage) and the
pre-processing `QNC⁰` circuit is 1-dimensional geometrically local. -/
theorem isParallelQueryPRU_of_approxUnitaryDesign_ac0_qnc
    (E : (n : ℕ) → UnitaryEnsemble n) (ε : ℕ → ℝ) (hε_nonneg : ∀ n, 0 ≤ ε n)
    (hε_super : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, ε n ≤ (2 : ℝ) ^ (-(((Nat.log 2 n + 2 : ℕ) : ℝ) ^ C)))
    (hE : ∀ n, IsApproxUnitaryDesign (E n) 2 (ε n))
    (dPre dPost dC : ℕ) (s : ℕ → ℕ) (hs : Cslib.PolynomiallyBounded s) :
    IsParallelQueryPRU E fun n t =>
      {D : ParallelOracleDistinguisher n t |
        1 ≤ t ∧
        ∃ (C_pre : LayeredQNC (t * n) dPre) (_ : C_pre.IsLocal1D)
          (C_post : LayeredQNC (t * n) dPost)
          (ρ_anc : Matrix ({i : Fin (t * n) // i ∉ (Finset.univ : Finset (Fin (t * n)))} → Bool)
            ({i : Fin (t * n) // i ∉ (Finset.univ : Finset (Fin (t * n)))} → Bool) ℂ)
          (h_anc : Cslib.Quantum.IsDensityMatrix ρ_anc)
          (F : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.signature (t * n) 1),
          F.size ≤ s n ∧ F.FanInAtMost (s n) ∧ F.depth ≤ dC ∧
          D = parallelHybridOracleDistinguisher C_pre C_post ρ_anc h_anc F} := by
  rw [isParallelQueryPRU_iff]
  intro t ht Cmem hCmem
  obtain ⟨cs, ds, hsb⟩ := Cslib.polynomiallyBounded_iff_le.mp hs
  obtain ⟨ct, dt, htb⟩ := Cslib.polynomiallyBounded_iff_le.mp ht
  have ht1 : ∀ n, 1 ≤ t n := fun n => (hCmem n).1
  have hex : ∀ n, ∃ (C_pre : LayeredQNC (t n * n) dPre) (_ : C_pre.IsLocal1D)
      (C_post : LayeredQNC (t n * n) dPost)
      (ρ_anc : Matrix ({i : Fin (t n * n) // i ∉ (Finset.univ : Finset (Fin (t n * n)))} → Bool)
        ({i : Fin (t n * n) // i ∉ (Finset.univ : Finset (Fin (t n * n)))} → Bool) ℂ)
      (h_anc : Cslib.Quantum.IsDensityMatrix ρ_anc)
      (F : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.signature (t n * n) 1),
      F.size ≤ s n ∧ F.FanInAtMost (s n) ∧ F.depth ≤ dC ∧
      Cmem n = parallelHybridOracleDistinguisher C_pre C_post ρ_anc h_anc F :=
    fun n => (hCmem n).2
  choose C_pre hloc C_post ρ_anc h_anc F hsize hfan hdC hDeq using hex
  refine (Cslib.Crypto.negligible_iff _).mpr fun c γ hγ => ?_
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := NNReal.coe_pos.mpr hγ
  let D_K : ℕ := 1 + (3 * dC + 8)
  obtain ⟨P, hP⟩ : ∃ x : ℕ, x = (2048 * (cs + ds + 4)) ^ (3 * dC + 8) := ⟨_, rfl⟩
  have hP_pos : 1 ≤ P := by rw [hP]; exact Nat.one_le_pow _ _ (by omega)
  obtain ⟨C_K, hC_K⟩ : ∃ x : ℕ, x = 2 ^ dPost * (c + 12) * P := ⟨_, rfl⟩
  let B_m : ℕ := ct + (dt + 1) + 4
  obtain ⟨C_tot, hC_tot⟩ : ∃ x : ℕ, x = C_K * (2 * B_m + 3) + 2 * dPre + (c + 3) + 6 := ⟨_, rfl⟩
  obtain ⟨N_eps, hN_eps⟩ := hε_super (D_K + 2)
  obtain ⟨N_n, hN_n⟩ := polylog_pow_le_self_eventually (D_K + 2)
  obtain ⟨N_gam, hN_gam⟩ := exists_nat_gt (18 / (γ : ℝ) + 4)
  obtain ⟨N_L, hN_L⟩ : ∃ x : ℕ, x = 2 ^ (4 * C_tot + 8) := ⟨_, rfl⟩
  refine ⟨max N_eps (max N_n (max N_gam N_L)), fun n hn => ?_⟩
  have hn_eps : N_eps ≤ n := le_trans (le_max_left _ _) hn
  have hn_n : N_n ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn_gam : N_gam ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hn_L : N_L ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  set L : ℕ := Nat.log 2 n + 2
  have hL_ge : 4 * C_tot + 8 ≤ L := by
    have hNL : 1 ≤ N_L := by rw [hN_L]; exact Nat.one_le_two_pow
    have hlog : 4 * C_tot + 8 ≤ Nat.log 2 n :=
      (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (hN_L ▸ hn_L)
    omega
  have hn_ge4 : 4 ≤ n := by
    have h4 : 4 ≤ N_L := by
      rw [hN_L]
      have : 2 ^ 2 ≤ 2 ^ (4 * C_tot + 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this
    omega
  set q : ℕ := (c + 3) * L
  set k : ℕ := ac0FoolingK (s n) dC 0 q
  set K : ℕ := 2 ^ dPost * k
  set E_δ : ℕ := k * B_m * L + q
  set δ : ℝ := ((2 : ℝ) ^ E_δ)⁻¹
  have hδ_pos : 0 < δ := by positivity
  -- Bound `t n * n ≤ 2 ^ (B_m * L)`.
  have htn_le : ((t n * n : ℕ) : ℝ) ≤ (2 : ℝ) ^ (B_m * L) := by
    have h1 : t n * n ≤ ct * (n + 1) ^ (dt + 1) := by
      rw [pow_succ]
      calc
        t n * n ≤ (ct * (n + 1) ^ dt) * (n + 1) := Nat.mul_le_mul (htb n) (Nat.le_succ n)
        _ = ct * ((n + 1) ^ dt * (n + 1)) := by ring
    have h2 : n + 1 ≤ 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h3 : ct ≤ 2 ^ ct := (Nat.lt_two_pow_self (n := ct)).le
    have hbm : ct + (dt + 1) * (Nat.log 2 n + 1) ≤ B_m * L := by
      dsimp only [B_m, L]
      calc
        ct + (dt + 1) * (Nat.log 2 n + 1)
            ≤ ct * (Nat.log 2 n + 2) + (dt + 1) * (Nat.log 2 n + 2) :=
          Nat.add_le_add (Nat.le_mul_of_pos_right ct (by omega))
            (Nat.mul_le_mul_left (dt + 1) (by omega))
        _ = (ct + (dt + 1)) * (Nat.log 2 n + 2) := (add_mul _ _ _).symm
        _ ≤ (ct + (dt + 1) + 4) * (Nat.log 2 n + 2) := Nat.mul_le_mul_right _ (by omega)
    have hnat : t n * n ≤ 2 ^ (B_m * L) := by
      calc
        t n * n ≤ 2 ^ ct * (2 ^ (Nat.log 2 n + 1)) ^ (dt + 1) :=
          h1.trans (Nat.mul_le_mul h3 (Nat.pow_le_pow_left h2 _))
        _ = 2 ^ (ct + (dt + 1) * (Nat.log 2 n + 1)) := by
            rw [← pow_mul, ← pow_add, mul_comm (dt + 1)]
        _ ≤ 2 ^ (B_m * L) := Nat.pow_le_pow_right (by norm_num) hbm
    exact_mod_cast hnat
  -- Bound `K ≤ C_K * L^{D_K}`.
  have hclog : Nat.clog 2 (s n + 2) + 1 ≤ (cs + ds + 4) * L :=
    clog_add_two_le_of_poly_bound (hsb n)
  have hK_le : K ≤ C_K * L ^ D_K := by
    have hbase : 2048 * (Nat.clog 2 (s n + 2) + 1) ≤ (2048 * (cs + ds + 4)) * L := by
      have := Nat.mul_le_mul_left 2048 hclog; linarith
    have hpow : (2048 * (Nat.clog 2 (s n + 2) + 1)) ^ (3 * dC + 8) ≤ P * L ^ (3 * dC + 8) := by
      rw [hP, ← mul_pow]; exact Nat.pow_le_pow_left hbase _
    have hq7 : 0 + q + 7 ≤ (c + 12) * L := by
      calc
        0 + q + 7 = (c + 3) * L + 7 := by dsimp only [q]; omega
        _ ≤ (c + 3) * L + 9 * L :=
          Nat.add_le_add_left (le_trans (by omega) (Nat.le_mul_of_pos_right 9 (by omega))) _
        _ = (c + 12) * L := by ring
    calc
      K = 2 ^ dPost * ((0 + q + 7) * (2048 * (Nat.clog 2 (s n + 2) + 1)) ^ (3 * dC + 8)) := rfl
      _ ≤ 2 ^ dPost * (((c + 12) * L) * (P * L ^ (3 * dC + 8))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hq7 hpow)
      _ = C_K * (L * L ^ (3 * dC + 8)) := by rw [hC_K]; ring
      _ = C_K * L ^ D_K := by dsimp only [D_K]; rw [add_comm 1, ← pow_succ']
  -- Term 2: `4 * (t n * n)^k * δ ≤ 4 / 2^q`.
  have hterm2 : 4 * ((t n * n : ℕ) : ℝ) ^ k * δ ≤ 4 / (2 : ℝ) ^ q := by
    have hmk : ((t n * n : ℕ) : ℝ) ^ k ≤ (2 : ℝ) ^ (k * B_m * L) := by
      calc
        ((t n * n : ℕ) : ℝ) ^ k ≤ ((2 : ℝ) ^ (B_m * L)) ^ k :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) htn_le k
        _ = (2 : ℝ) ^ (k * B_m * L) := by rw [← pow_mul]; congr 1; ring
    have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (k * B_m * L) := by positivity
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
    calc
      4 * ((t n * n : ℕ) : ℝ) ^ k * δ ≤ 4 * (2 : ℝ) ^ (k * B_m * L) * ((2 : ℝ) ^ E_δ)⁻¹ := by gcongr
      _ = 4 / (2 : ℝ) ^ q := by
        dsimp only [E_δ]; rw [pow_add]; field_simp [hpos1.ne', hpos2.ne']
  -- Term 3: `6 * (t n * n)^K * (4^dPre + 1) * 2^K * √(ε + 2⁻ⁿ) / δ ≤ 12 / 2^q`.
  have hterm3 : 6 * ((t n * n : ℕ) : ℝ) ^ K * ((4 : ℝ) ^ dPre + 1) * (2 : ℝ) ^ K *
      Real.sqrt (ε n + ((2 : ℝ) ^ n)⁻¹) / δ ≤ 12 / (2 : ℝ) ^ q := by
    have h4 : (4 : ℝ) ^ dPre + 1 ≤ (2 : ℝ) ^ (2 * dPre + 1) := by
      rw [pow_succ, show (4 : ℝ) ^ dPre = (2 : ℝ) ^ (2 * dPre) by rw [pow_mul]; norm_num]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * dPre) := one_le_pow₀ (by norm_num)
      linarith
    have hnum_le : ((t n * n : ℕ) : ℝ) ^ K * ((4 : ℝ) ^ dPre + 1) * (2 : ℝ) ^ K / δ ≤
        (2 : ℝ) ^ (K * (2 * B_m + 1) * L + (2 * dPre + 1) + q) := by
      have hk_le_K : k ≤ K := Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero (by positivity))
      have hexp : K * B_m * L + (2 * dPre + 1) + K + E_δ ≤
          K * (2 * B_m + 1) * L + (2 * dPre + 1) + q := by
        have hkB : k * B_m * L ≤ K * B_m * L :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk_le_K)
        have hKL : K ≤ K * L := Nat.le_mul_of_pos_right K (by omega)
        calc
          K * B_m * L + (2 * dPre + 1) + K + E_δ
              = K * B_m * L + (2 * dPre + 1) + K + (k * B_m * L + q) := rfl
          _ ≤ K * B_m * L + (2 * dPre + 1) + K * L + (K * B_m * L + q) :=
            Nat.add_le_add (Nat.add_le_add le_rfl hKL) (Nat.add_le_add_right hkB q)
          _ = K * (2 * B_m + 1) * L + (2 * dPre + 1) + q := by ring
      calc
        ((t n * n : ℕ) : ℝ) ^ K * ((4 : ℝ) ^ dPre + 1) * (2 : ℝ) ^ K / δ
            = ((t n * n : ℕ) : ℝ) ^ K * ((4 : ℝ) ^ dPre + 1) * (2 : ℝ) ^ K * (2 : ℝ) ^ E_δ := by
              dsimp only [δ]; rw [div_inv_eq_mul]
        _ ≤ ((2 : ℝ) ^ (B_m * L)) ^ K * (2 : ℝ) ^ (2 * dPre + 1) * (2 : ℝ) ^ K * (2 : ℝ) ^ E_δ := by
              gcongr
        _ = (2 : ℝ) ^ (K * B_m * L + (2 * dPre + 1) + K + E_δ) := by
              rw [← pow_mul, show B_m * L * K = K * B_m * L by ring,
                ← pow_add, ← pow_add, ← pow_add]
        _ ≤ (2 : ℝ) ^ (K * (2 * B_m + 1) * L + (2 * dPre + 1) + q) :=
              pow_le_pow_right₀ (by norm_num) hexp
    have hexp_big : 2 * (K * (2 * B_m + 1) * L + (2 * dPre + 1) + 2 * q) ≤ L ^ (D_K + 2) := by
      have h1 : K * (2 * B_m + 1) * L + (2 * dPre + 1) + 2 * q ≤ C_tot * L ^ (D_K + 1) := by
        have hL1 : L ≤ L ^ (D_K + 1) := by
          simpa using Nat.pow_le_pow_right (by omega : 1 ≤ L) (Nat.succ_pos D_K)
        have h1_le : 1 ≤ L ^ (D_K + 1) := Nat.one_le_pow _ _ (by omega)
        have h1a : K * (2 * B_m + 1) * L ≤ C_K * (2 * B_m + 1) * L ^ (D_K + 1) := by
          calc
            K * (2 * B_m + 1) * L ≤ (C_K * L ^ D_K) * (2 * B_m + 1) * L :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK_le)
            _ = C_K * (2 * B_m + 1) * (L ^ D_K * L) := by ring
            _ = C_K * (2 * B_m + 1) * L ^ (D_K + 1) := by rw [pow_succ]
        have h1b : 2 * dPre + 1 ≤ (2 * dPre + 1) * L ^ (D_K + 1) :=
          Nat.le_mul_of_pos_right _ h1_le
        have h1c : 2 * q ≤ (2 * C_K + (c + 3) + 5) * L ^ (D_K + 1) := by
          have hCK : c + 3 ≤ C_K := by
            have h1p : 1 ≤ 2 ^ dPost := Nat.one_le_two_pow
            rw [hC_K]
            calc
              c + 3 ≤ 1 * (c + 12) * 1 := by omega
              _ ≤ 2 ^ dPost * (c + 12) * P :=
                Nat.mul_le_mul (Nat.mul_le_mul h1p le_rfl) hP_pos
          have h2q : 2 * q ≤ 2 * (c + 3) * L ^ (D_K + 1) := by
            dsimp only [q]; rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hL1
          exact h2q.trans (Nat.mul_le_mul_right _ (by omega))
        calc
          K * (2 * B_m + 1) * L + (2 * dPre + 1) + 2 * q
              ≤ C_K * (2 * B_m + 1) * L ^ (D_K + 1) + (2 * dPre + 1) * L ^ (D_K + 1) +
                  (2 * C_K + (c + 3) + 5) * L ^ (D_K + 1) :=
            Nat.add_le_add (Nat.add_le_add h1a h1b) h1c
          _ = C_tot * L ^ (D_K + 1) := by rw [hC_tot]; ring
      calc
        2 * (K * (2 * B_m + 1) * L + (2 * dPre + 1) + 2 * q) ≤ 2 * (C_tot * L ^ (D_K + 1)) :=
          Nat.mul_le_mul_left 2 h1
        _ = (2 * C_tot) * L ^ (D_K + 1) := by ring
        _ ≤ L * L ^ (D_K + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = L ^ (D_K + 2) := by rw [← pow_succ']
    have hsqrt_bd : Real.sqrt (ε n + ((2 : ℝ) ^ n)⁻¹) ≤
        Real.sqrt 2 * (2 : ℝ) ^ (-(((L : ℝ) ^ (D_K + 2)) / 2)) := by
      have h1 : ε n ≤ (2 : ℝ) ^ (-((L : ℝ) ^ (D_K + 2))) := hN_eps n hn_eps
      have h2 : ((2 : ℝ) ^ n)⁻¹ ≤ (2 : ℝ) ^ (-((L : ℝ) ^ (D_K + 2))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hLn : (L : ℝ) ^ (D_K + 2) ≤ (n : ℝ) := by exact_mod_cast hN_n n hn_n
        linarith
      refine (Real.sqrt_le_sqrt (by linarith :
        ε n + ((2 : ℝ) ^ n)⁻¹ ≤ 2 * (2 : ℝ) ^ (-((L : ℝ) ^ (D_K + 2))))).trans ?_
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ((2 : ℝ) ^ _),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact le_of_eq (by congr 2; ring)
    have hsq2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hprod : (2 : ℝ) ^ (K * (2 * B_m + 1) * L + (2 * dPre + 1) + q) *
        (2 : ℝ) ^ (-(((L : ℝ) ^ (D_K + 2)) / 2)) ≤ 1 / (2 : ℝ) ^ q := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        one_div, ← Real.rpow_natCast 2 q, ← Real.rpow_neg (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hcast : ((2 * (K * (2 * B_m + 1) * L + (2 * dPre + 1) + 2 * q) : ℕ) : ℝ) ≤
          ((L ^ (D_K + 2) : ℕ) : ℝ) := by exact_mod_cast hexp_big
      push_cast at hcast ⊢; linarith
    calc
      6 * ((t n * n : ℕ) : ℝ) ^ K * ((4 : ℝ) ^ dPre + 1) * (2 : ℝ) ^ K *
          Real.sqrt (ε n + ((2 : ℝ) ^ n)⁻¹) / δ
          = 6 * ((((t n * n : ℕ) : ℝ) ^ K * ((4 : ℝ) ^ dPre + 1) * (2 : ℝ) ^ K / δ) *
              Real.sqrt (ε n + ((2 : ℝ) ^ n)⁻¹)) := by ring
      _ ≤ 6 * ((2 : ℝ) ^ (K * (2 * B_m + 1) * L + (2 * dPre + 1) + q) *
            (Real.sqrt 2 * (2 : ℝ) ^ (-(((L : ℝ) ^ (D_K + 2)) / 2)))) := by gcongr
      _ = (6 * Real.sqrt 2) *
            ((2 : ℝ) ^ (K * (2 * B_m + 1) * L + (2 * dPre + 1) + q) *
              (2 : ℝ) ^ (-(((L : ℝ) ^ (D_K + 2)) / 2))) := by ring
      _ ≤ 12 * (1 / (2 : ℝ) ^ q) := mul_le_mul (by linarith) hprod (by positivity) (by norm_num)
      _ = 12 / (2 : ℝ) ^ q := by ring
  -- Combine all 3 terms: total `≤ 18 / 2^q < γ / n^c`.
  have hbound := tvDist_parallelHybridOracle_approxUnitaryDesign_le (q := q) (ht1 n) (hε_nonneg n)
    (hE n) (C_pre n) (hloc n) (C_post n) (ρ_anc n) (h_anc n) (F n) (hsize n) (hfan n) (hdC n)
    hδ_pos
  have hrew : (1 / 2 : ℝ) * ∑ y : (Cmem n).Out,
        |((E n).expectReal fun U => (((Cmem n).runOracle U) y).toReal) -
          (∫ U, (((Cmem n).runOracle U) y).toReal ∂(haarUnitaryMeasure (Fin n → Bool)))| =
      (1 / 2 : ℝ) * ∑ y : (parallelHybridOracleDistinguisher (C_pre n) (C_post n)
          (ρ_anc n) (h_anc n) (F n)).Out,
        |((E n).expectReal fun U =>
            (((parallelHybridOracleDistinguisher (C_pre n) (C_post n) (ρ_anc n) (h_anc n)
              (F n)).runOracle U) y).toReal) -
          (∫ U, (((parallelHybridOracleDistinguisher (C_pre n) (C_post n) (ρ_anc n) (h_anc n)
              (F n)).runOracle U) y).toReal
            ∂(haarUnitaryMeasure (Fin n → Bool)))| := by
    generalize hC : Cmem n = D₀
    rw [hDeq n] at hC
    subst hC
    rfl
  change (n : ℝ) ^ c * ((1 / 2 : ℝ) * ∑ y : (Cmem n).Out, _) < (γ : ℝ)
  rw [hrew]
  have htot : (1 / 2 : ℝ) * ∑ y : (parallelHybridOracleDistinguisher (C_pre n) (C_post n)
          (ρ_anc n) (h_anc n) (F n)).Out,
        |((E n).expectReal fun U =>
            (((parallelHybridOracleDistinguisher (C_pre n) (C_post n) (ρ_anc n) (h_anc n)
              (F n)).runOracle U) y).toReal) -
          (∫ U, (((parallelHybridOracleDistinguisher (C_pre n) (C_post n) (ρ_anc n) (h_anc n)
              (F n)).runOracle U) y).toReal
            ∂(haarUnitaryMeasure (Fin n → Bool)))| ≤ 18 / (2 : ℝ) ^ q := by
    have hsum : 2 / (2 : ℝ) ^ q + 4 / (2 : ℝ) ^ q + 12 / (2 : ℝ) ^ q = 18 / (2 : ℝ) ^ q := by ring
    linarith
  have h2q_ge : (n : ℝ) ^ (c + 1) * (n : ℝ) ≤ (2 : ℝ) ^ q := by
    have hn_le_2L : n ≤ 2 ^ L :=
      (Nat.lt_pow_succ_log_self (by norm_num) n).le.trans
        (Nat.pow_le_pow_right (by norm_num) (by dsimp only [L]; omega))
    have hnat : n ^ (c + 1) * n ≤ 2 ^ q := by
      calc
        n ^ (c + 1) * n = n ^ (c + 2) := by rw [← pow_succ]
        _ ≤ (2 ^ L) ^ (c + 2) := Nat.pow_le_pow_left hn_le_2L _
        _ = 2 ^ ((c + 2) * L) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right L (by omega))
    exact_mod_cast hnat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h18_lt : 18 / (n : ℝ) < (γ : ℝ) := by
    have hn_gt : 18 / (γ : ℝ) < (n : ℝ) := by
      have : (N_gam : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_gam
      linarith
    rw [div_lt_iff₀ hn_pos]
    have h1 := (div_lt_iff₀ hγ_pos).mp hn_gt
    linarith
  calc
    (n : ℝ) ^ c * _ ≤ (n : ℝ) ^ c * (18 / (2 : ℝ) ^ q) :=
      mul_le_mul_of_nonneg_left htot (by positivity)
    _ ≤ (n : ℝ) ^ c * (18 / ((n : ℝ) ^ (c + 1) * (n : ℝ))) := by gcongr
    _ = 18 / ((n : ℝ) ^ 2) := by rw [pow_succ, sq]; field_simp [hn_pos.ne']
    _ ≤ 18 / (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      refine div_le_div_of_nonneg_left (by norm_num) hn_pos
        (by rw [sq]; exact le_mul_of_one_le_left hn_pos.le hn1)
    _ < (γ : ℝ) := h18_lt

end Papers.arxiv_2507_18796
