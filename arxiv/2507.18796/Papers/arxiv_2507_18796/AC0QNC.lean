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

public import CslibFrontier.Probability.PMF
public import CslibFrontier.Probability.StatisticalDistance
public import Papers.arxiv_2507_18796.AC0Fooling
public import Papers.arxiv_2507_18796.Lightcone
public import Papers.arxiv_2507_18796.PageConcentration
public import Papers.arxiv_2507_18796.QNCPRS
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Unconditional pseudorandom states against `AC⁰ ∘ QNC⁰`

This module combines the high-min-entropy AC⁰ fooling theorem (`AC0Fooling.lean`, Lemma `lma:fool2`)
with reduced-state concentration (`PageConcentration.lean`, Corollaries `col:page_haar` and
`col:page_design`) and forward/backward lightcone bounds (`Lightcone.lean`) to prove:

* **Theorem `thm:acqnc`** (`isPRS_of_approxStateDesign_ac0_qnc_noAncilla`): `2^{-log^{ω(1)} n}`-
  approximate state `2`-designs are PRS against `AC⁰ ∘ QNC⁰` with no ancillae.
* **Theorem `thm:acqnc2`** (`isPRS_of_approxStateDesign_ac0_qnc_polylogAncilla`):
  `2^{-log^{ω(1)} n}`-approximate state `2`-designs are PRS against `AC⁰ ∘ QNC⁰` with `polylog(n)`
  ancillae.
* **Corollary `col:acqnc`** (`isPRS_of_exactStateDesign_ac0_qnc_sublinearAncilla`): exact state
  `2`-designs are PRS against `AC⁰ ∘ QNC⁰` with `n / log^{ω(1)} n` ancillae.

## Main definitions

* `Papers.arxiv_2507_18796.hybridDistinguisher`: `QuantumDistinguisher n t` running a
  `HybridCircuit m dQ` (`F ∘ C`).
* `Papers.arxiv_2507_18796.ac0QncDistinguishers`: set of `AC⁰ ∘ QNC⁰` hybrid distinguishers with
  bounded quantum depth, classical depth, classical size/fan-in, total qubit count, and ancilla
  count.

## Main results

* `Papers.arxiv_2507_18796.tvDist_hybridDistinguisher_approxStateDesign_le`: quantitative master
  distinguishing bound.
* `Papers.arxiv_2507_18796.isPRS_of_approxStateDesign_ac0_qnc_polylogAncilla`: **Theorem
  `thm:acqnc2`**.
* `Papers.arxiv_2507_18796.isPRS_of_approxStateDesign_ac0_qnc_noAncilla`: **Theorem `thm:acqnc`**.
* `Papers.arxiv_2507_18796.isPRS_of_exactStateDesign_ac0_qnc_sublinearAncilla`: **Corollary
  `col:acqnc`**.
* `Papers.arxiv_2507_18796.demonstratesPseudoentanglement_phasedSubspace_4wise`: explicit
  `DemonstratesPseudoentanglement` instantiation for **Corollary `col:pre`**.

## References

* S. Ghosh, S. Subramanian, W. Zhan, *Unconditional Pseudorandomness against Shallow Quantum
  Circuits*, arXiv:2507.18796.
-/

public section

namespace Papers.arxiv_2507_18796

open Matrix Finset MeasureTheory
open scoped ComplexOrder MatrixOrder ENNReal BigOperators Cslib.Probability.PMF

/-! ### Measurement marginals, `dist` vs `tvDist`, and hybrid distinguishers -/

/-- `PMF` metric distance in `CslibFrontier` equals `tvDist`. -/
theorem dist_eq_tvDist {α : Type*} [Fintype α] (p q : PMF α) : dist p q = tvDist p q := by
  rw [Cslib.Probability.PMF.dist_eq, tvDist_eq_half_sum_abs]
  ring

/-- For Boolean `PMF`s, total variation distance equals `|p(true) - q(true)|`. -/
theorem tvDist_bool_eq_abs_true (p q : PMF Bool) :
    tvDist p q = |(p true).toReal - (q true).toReal| := by
  have hp : (p true).toReal + (p false).toReal = 1 := by
    have h := p.tsum_coe; rw [tsum_fintype, Fintype.sum_bool] at h
    have h' := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_add (PMF.apply_ne_top p true) (PMF.apply_ne_top p false),
      ENNReal.toReal_one] at h'
  have hq : (q true).toReal + (q false).toReal = 1 := by
    have h := q.tsum_coe; rw [tsum_fintype, Fintype.sum_bool] at h
    have h' := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_add (PMF.apply_ne_top q true) (PMF.apply_ne_top q false),
      ENNReal.toReal_one] at h'
  rw [tvDist_eq_half_sum_abs, Fintype.sum_bool]
  have hfalse : |(p false).toReal - (q false).toReal| = |(p true).toReal - (q true).toReal| := by
    have hsub : (p false).toReal - (q false).toReal = -((p true).toReal - (q true).toReal) := by
      linarith
    rw [hsub, abs_neg]
  rw [hfalse]
  ring

/-- Probability that `D.map F` outputs `true` equals `∑ x, (D x).toReal * bitVal ℝ (F x)`. -/
theorem toReal_map_true_eq_sum_bitVal {α : Type*} [Fintype α] (D : PMF α) (F : α → Bool) :
    ((D.map F) true).toReal = ∑ x : α, (D x).toReal * Cslib.BitString.bitVal ℝ (F x) := by
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun x _ => by split_ifs <;> simp [PMF.apply_ne_top])]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases hFx : F x <;> simp

/-- Marginalizing the full-register computational-basis measurement `qncFullOutputDist` to a subset
`T` yields the reduced-state measurement distribution `qncOutputDist` on `T`. -/
theorem qncFullOutputDist_map_restrict {m d : ℕ} (C : LayeredQNC m d) (I T : Finset (Fin m))
    (ρ_in : Matrix ({i : Fin m // i ∈ I} → Bool) ({i : Fin m // i ∈ I} → Bool) ℂ)
    (ρ_anc : Matrix ({i : Fin m // i ∉ I} → Bool) ({i : Fin m // i ∉ I} → Bool) ℂ)
    (h_in : Cslib.Quantum.IsDensityMatrix ρ_in)
    (h_anc : Cslib.Quantum.IsDensityMatrix ρ_anc) :
    (qncFullOutputDist C I ρ_in ρ_anc h_in h_anc).map T.restrict =
      qncOutputDist C I T ρ_in ρ_anc h_in h_anc := by
  classical
  ext a
  let σ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
    (C.unitary : Matrix _ _ ℂ) * embedInputAncilla I ρ_in ρ_anc * (C.unitary : Matrix _ _ ℂ)ᴴ
  have hσ_dm : Cslib.Quantum.IsDensityMatrix σ :=
    (isDensityMatrix_embedInputAncilla I h_in h_anc).conj_unitary C.unitary.2
  have hred_dm : Cslib.Quantum.IsDensityMatrix (reducedState T σ) :=
    isDensityMatrix_reducedState T hσ_dm
  have htoReal : (((qncFullOutputDist C I ρ_in ρ_anc h_in h_anc).map T.restrict) a).toReal =
      ((qncOutputDist C I T ρ_in ρ_anc h_in h_anc) a).toReal := by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun x _ => by split_ifs <;> simp [PMF.apply_ne_top])]
    trans (∑ x : Fin m → Bool, if a = T.restrict x then (σ x x).re else 0)
    · refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : a = T.restrict x
      · simp only [hx, ↓reduceIte]
        rw [qncFullOutputDist_eq, Cslib.Quantum.POVM.measureDensity_apply,
          ENNReal.toReal_ofReal (Cslib.Quantum.POVM.basis.densityProb_nonneg hσ_dm.posSemidef x),
          Cslib.Quantum.POVM.densityProb_basis]
      · simp only [hx, ↓reduceIte, ENNReal.toReal_zero]
    rw [← (qubitSplitEquiv T).symm.sum_comp, Fintype.sum_prod_type]
    have hres : ∀ (u : {i : Fin m // i ∈ T} → Bool) (b : {i : Fin m // i ∉ T} → Bool),
        T.restrict ((qubitSplitEquiv T).symm (u, b)) = u := fun u b => by
      funext ⟨i, hi⟩
      change (qubitSplitEquiv T).symm (u, b) i = u ⟨i, hi⟩
      exact qubitSplitEquiv_symm_apply_of_mem T u b hi
    simp_rw [hres]
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte]
      rw [← Complex.re_sum, ← reducedState_apply]
      rw [qncOutputDist_eq, Cslib.Quantum.POVM.measureDensity_apply,
        ENNReal.toReal_ofReal (Cslib.Quantum.POVM.basis.densityProb_nonneg
          (by simpa [qncOutputState_eq] using hred_dm.posSemidef) a),
        Cslib.Quantum.POVM.densityProb_basis, qncOutputState_eq]
    · intro u _ hu; simp [Ne.symm hu]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 htoReal

/-- Backward-lightcone trace-norm contraction from a `t`-copy pure state `|ψ⟩⟨ψ|^{⊗ t}` through a
`LayeredQNC` circuit `C` to any output subsystem `O`. -/
private theorem traceNorm_qncOutputState_copyPureState_sub_maxMixed_le {n t m d : ℕ}
    (C : LayeredQNC m d) (I O : Finset (Fin m)) (eI : Fin (t * n) ≃ {i : Fin m // i ∈ I})
    {ρ_anc : Matrix ({i : Fin m // i ∉ I} → Bool) ({i : Fin m // i ∉ I} → Bool) ℂ}
    (h_anc : Cslib.Quantum.IsDensityMatrix ρ_anc) (ψ : Cslib.Quantum.Qubits n) :
    let eBits : (Fin t → Fin n → Bool) ≃ ({i : Fin m // i ∈ I} → Bool) :=
      (copyQubitsEquiv t n).trans (Equiv.arrowCongr eI (Equiv.refl Bool))
    let ρψ := Matrix.reindex eBits eBits (tensorPowMatrix t (Cslib.Quantum.pureState ψ))
    let A : Finset (Fin (t * n)) :=
      (C.backLightcone O ∩ I).preimage (fun w => (eI w).1)
        (fun _ _ _ _ h => eI.injective (Subtype.ext h))
    (qncOutputState C I O ρψ ρ_anc - qncOutputState C I O (maxMixed _) ρ_anc).traceNorm ≤
      (reducedState A (copyPureState t n ψ) -
        maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm := by
  intro eBits ρψ A
  let eIn : (Fin (t * n) → Bool) ≃ ({i : Fin m // i ∈ I} → Bool) :=
    Equiv.arrowCongr eI (Equiv.refl Bool)
  rw [qncOutputState_eq, qncOutputState_eq]
  have hlin : reducedState O ((C.unitary : Matrix _ _ ℂ) * embedInputAncilla I ρψ ρ_anc *
        (C.unitary : Matrix _ _ ℂ)ᴴ) -
      reducedState O ((C.unitary : Matrix _ _ ℂ) * embedInputAncilla I (maxMixed _) ρ_anc *
        (C.unitary : Matrix _ _ ℂ)ᴴ) =
      reducedState O ((C.unitary : Matrix _ _ ℂ) *
        embedInputAncilla I (ρψ - maxMixed _) ρ_anc * (C.unitary : Matrix _ _ ℂ)ᴴ) := by
    ext a₁ a₂
    simp only [Matrix.sub_apply, reducedState_apply, Matrix.mul_apply, embedInputAncilla_apply,
      Finset.sum_sub_distrib, sub_mul, mul_sub]
  rw [hlin]
  refine (traceNorm_reducedState_layeredQNC_le C O _).trans ?_
  refine (traceNorm_reducedState_embedInputAncilla_le I (C.backLightcone O) (ρψ - maxMixed _)
    h_anc).trans ?_
  let eA : {i : Fin m // i ∈ C.backLightcone O ∩ I} ≃ {w : Fin (t * n) // w ∈ A} :=
    { toFun := fun ⟨i, hi⟩ =>
        ⟨eI.symm ⟨i, (Finset.mem_inter.mp hi).2⟩, Finset.mem_preimage.mpr (by
          have hval : (eI (eI.symm ⟨i, (Finset.mem_inter.mp hi).2⟩)).1 = i :=
            congrArg Subtype.val (eI.apply_symm_apply _)
          rwa [hval])⟩
      invFun := fun ⟨w, hw⟩ =>
        ⟨(eI w).1, (Finset.mem_preimage (f := fun w => (eI w).1)).mp hw⟩
      left_inv := fun ⟨i, hi⟩ => by ext; simp
      right_inv := fun ⟨w, hw⟩ => by ext; simp }
  let eABits : ({i : Fin m // i ∈ C.backLightcone O ∩ I} → Bool) ≃
      ({w : Fin (t * n) // w ∈ A} → Bool) := Equiv.arrowCongr eA (Equiv.refl Bool)
  let eC : ({i : Fin m // i ∉ C.backLightcone O ∩ I} → Bool) ≃
      ({w : Fin (t * n) // w ∉ A} → Bool) × ({i : Fin m // i ∉ I} → Bool) :=
    { toFun := fun f =>
        (fun ⟨w, hw⟩ => f ⟨(eI w).1, fun h => hw (Finset.mem_preimage.mpr h)⟩,
         fun ⟨i, hi⟩ => f ⟨i, fun h => hi (Finset.mem_inter.mp h).2⟩)
      invFun := fun ⟨u, v⟩ ⟨i, hi⟩ =>
        if h : i ∈ I then
          u ⟨eI.symm ⟨i, h⟩, fun hm => by
            have h1 := (Finset.mem_preimage (f := fun w => (eI w).1)).mp hm
            have hval : (eI (eI.symm ⟨i, h⟩)).1 = i := congrArg Subtype.val (eI.apply_symm_apply _)
            rw [hval] at h1; exact hi h1⟩
        else v ⟨i, h⟩
      left_inv := fun f => by ext ⟨i, hi⟩; dsimp only; split_ifs <;> simp
      right_inv := fun ⟨u, v⟩ => Prod.ext (funext fun ⟨w, hw⟩ => by simp [(eI w).2])
        (funext fun ⟨i, hi⟩ => by simp [hi]) }
  have hre_eq : Matrix.reindex eABits eABits
      (reducedState (C.backLightcone O ∩ I)
        (embedInputAncilla I (ρψ - maxMixed _) (maxMixed _))) =
      reducedState A (copyPureState t n ψ) - maxMixed ({w : Fin (t * n) // w ∈ A} → Bool) := by
    ext a₁ a₂
    simp only [Matrix.reindex_apply, submatrix_apply, reducedState_apply, embedInputAncilla_apply,
      Matrix.sub_apply]
    rw [← eC.symm.sum_comp, Fintype.sum_prod_type]
    have harg : ∀ (a : {w : Fin (t * n) // w ∈ A} → Bool)
        (u : {w : Fin (t * n) // w ∉ A} → Bool) (v : {i : Fin m // i ∉ I} → Bool),
        qubitSplitEquiv I
          ((qubitSplitEquiv (C.backLightcone O ∩ I)).symm (eABits.symm a, eC.symm (u, v))) =
        (eIn ((qubitSplitEquiv A).symm (a, u)), v) := fun a u v => by
      ext ⟨i, hi⟩
      · by_cases hB : i ∈ C.backLightcone O
        · have hmem : i ∈ C.backLightcone O ∩ I := Finset.mem_inter.mpr ⟨hB, hi⟩
          have hmemA : eI.symm ⟨i, hi⟩ ∈ A := Finset.mem_preimage.mpr (by
            have hval : (eI (eI.symm ⟨i, hi⟩)).1 = i := congrArg Subtype.val (eI.apply_symm_apply _)
            rwa [hval])
          simp [eABits, eA, eIn, hmem, hmemA]
        · have hnot : i ∉ C.backLightcone O ∩ I := fun h => hB (Finset.mem_inter.mp h).1
          have hnotA : eI.symm ⟨i, hi⟩ ∉ A := fun h => by
            have h1 := (Finset.mem_preimage (f := fun w => (eI w).1)).mp h
            have hval : (eI (eI.symm ⟨i, hi⟩)).1 = i := congrArg Subtype.val (eI.apply_symm_apply _)
            rw [hval] at h1; exact hnot h1
          simp [eC, eIn, hi, hnot, hnotA]
      · have hnot : i ∉ C.backLightcone O ∩ I := fun h => hi (Finset.mem_inter.mp h).2
        simp [eC, hi, hnot]
    simp_rw [harg]
    have htr : ∑ v : {i : Fin m // i ∉ I} → Bool, maxMixed _ v v = 1 :=
      (isDensityMatrix_maxMixed _).trace_eq_one
    have hsum_v : ∀ u, ∑ v : {i : Fin m // i ∉ I} → Bool,
        (ρψ (eIn ((qubitSplitEquiv A).symm (a₁, u))) (eIn ((qubitSplitEquiv A).symm (a₂, u))) -
          maxMixed ({i : Fin m // i ∈ I} → Bool)
            (eIn ((qubitSplitEquiv A).symm (a₁, u)))
            (eIn ((qubitSplitEquiv A).symm (a₂, u)))) * maxMixed _ v v =
        (copyPureState t n ψ - maxMixed (Fin (t * n) → Bool))
          ((qubitSplitEquiv A).symm (a₁, u)) ((qubitSplitEquiv A).symm (a₂, u)) := fun u => by
      rw [← Finset.mul_sum, htr, mul_one]
      simp only [Matrix.sub_apply, maxMixed_apply, Fintype.card_congr eIn, eIn.injective.eq_iff]
      congr 1
      have hinv : ∀ z, eBits.symm (eIn z) = (copyQubitsEquiv t n).symm z := fun z => by
        dsimp only [eBits, eIn]
        rw [Equiv.symm_trans_apply, Equiv.symm_apply_apply]
      simp only [ρψ, copyPureState_apply, Matrix.reindex_apply, submatrix_apply, hinv,
        tensorPowMatrix_apply]
      refine Finset.prod_congr rfl fun c _ => ?_
      congr 1 <;> funext j <;> exact copyQubitsEquiv_symm_apply t n _ c j
    simp_rw [hsum_v, Matrix.sub_apply, Finset.sum_sub_distrib]
    congr 1
    have hmx := congrArg (fun M => M a₁ a₂) (reducedState_maxMixed A)
    simpa only [reducedState_apply] using hmx
  rw [← traceNorm_reindex eABits, hre_eq]

/-- A hybrid `AC⁰ ∘ QNC⁰` distinguisher (`F ∘ C`) packaged as a `QuantumDistinguisher n t` with
Boolean output. -/
noncomputable def hybridDistinguisher {n t m dQ : ℕ} (H : HybridCircuit m dQ)
    (eI : Fin (t * n) ≃ {i : Fin m // i ∈ H.inputReg}) : QuantumDistinguisher n t where
  Out := Bool
  run ρ hρ :=
    let eBits : (Fin t → Fin n → Bool) ≃ ({i : Fin m // i ∈ H.inputReg} → Bool) :=
      (copyQubitsEquiv t n).trans (Equiv.arrowCongr eI (Equiv.refl Bool))
    let ρI := Matrix.reindex eBits eBits ρ
    have hρI : Cslib.Quantum.IsDensityMatrix ρI :=
      ⟨hρ.posSemidef.submatrix _, by rw [trace_reindex, hρ.trace_eq_one]⟩
    (qncFullOutputDist H.quantum H.inputReg ρI H.ancillaState hρI H.ancilla_isDensity).map
      fun x => H.classical.eval Cslib.Circuits.Boolean.Unbounded.interpretation x 0

/-- The class of `AC⁰ ∘ QNC⁰` hybrid distinguishers with quantum depth `dQ`, classical depth `≤ dC`,
classical size and fan-in `≤ s n`, total qubit count `≤ m n`, and ancilla count `≤ a n`. -/
def ac0QncDistinguishers (dQ dC : ℕ) (s m a : ℕ → ℕ) (n t : ℕ) :
    Set (QuantumDistinguisher n t) :=
  {D : QuantumDistinguisher n t |
    ∃ (m₀ : ℕ) (H : HybridCircuit m₀ dQ) (eI : Fin (t * n) ≃ {i : Fin m₀ // i ∈ H.inputReg}),
      m₀ ≤ m n ∧
      H.inputRegᶜ.card ≤ a n ∧
      H.classical.size ≤ s n ∧
      H.classical.FanInAtMost (s n) ∧
      H.classical.depth ≤ dC ∧
      D = hybridDistinguisher H eI}

/-! ### Master quantitative distinguishing bound for `AC⁰ ∘ QNC⁰` -/

private theorem continuous_tensorPow_pureState_entry (n t : ℕ)
    (x y : Fin t → Fin n → Bool) :
    Continuous fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
      tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U)) x y := by
  have hc : ∀ z : Fin n → Bool,
      Continuous fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ => (haarState n U).ofLp z := fun z =>
    by
      have heq : (fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ => (haarState n U).ofLp z) =
          fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
            (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) z (bitZero n) := by
        funext U; simp [haarState_eq, Matrix.mulVec, dotProduct]
      rw [heq]
      have h1 : Continuous (fun M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ => M z (bitZero n)) :=
        (continuous_apply (bitZero n)).comp (continuous_apply z)
      exact h1.comp continuous_subtype_val
  simp_rw [tensorPowMatrix_apply, Cslib.Quantum.pureState_apply]
  exact continuous_finsetProd _ fun i _ => (hc (x i)).mul (continuous_star.comp (hc (y i)))

/-- Quantitative distinguishing advantage bound for any hybrid circuit `H = F ∘ C` between an
`ε`-approximate state `2`-design `E` and Haar random states:
letting `r = 2^{dQ} · |Iᶜ|`, `k = ac0FoolingK s dC r q`, and `K = 2^{dQ} · k`, for every `δ > 0`,
`tvDist(H(E^{(t)}), H(Haar^{(t)})) ≤ 2 / 2^q + 4 · m^k · δ + 2 · n^K · K · 2^K · √(ε + 2⁻ⁿ) / δ`.
-/
theorem tvDist_hybridDistinguisher_approxStateDesign_le {n t m dQ s dC q : ℕ}
    {E : StateEnsemble n} {ε : ℝ} (hε : 0 ≤ ε) (hE : IsApproxStateDesign E 2 ε)
    (H : HybridCircuit m dQ) (hsize : H.classical.size ≤ s) (hfan : H.classical.FanInAtMost s)
    (hdC : H.classical.depth ≤ dC) (eI : Fin (t * n) ≃ {i : Fin m // i ∈ H.inputReg})
    {δ : ℝ} (hδ : 0 < δ) :
    let D := hybridDistinguisher H eI
    let r := 2 ^ dQ * H.inputRegᶜ.card
    let k := ac0FoolingK s dC r q
    let K := 2 ^ dQ * k
    tvDist (D.run (E.moment t) (isDensityMatrix_moment E t))
        (D.run (haarStateMoment n t) (isDensityMatrix_haarStateMoment n t)) ≤
      2 / (2 : ℝ) ^ q + 4 * (m : ℝ) ^ k * δ +
      2 * ((n : ℝ) ^ K * (K : ℝ) * (2 : ℝ) ^ K * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) / δ) := by
  classical
  intro D r k K
  have : CompactSpace (Matrix.unitaryGroup (Fin n → Bool) ℂ) :=
    isCompact_iff_compactSpace.mp (isCompact_unitaryGroup (Fin n → Bool))
  have : IsProbabilityMeasure (haarUnitaryMeasure (Fin n → Bool)) :=
    isProbabilityMeasure_haarUnitary (Fin n → Bool)
  let μ := haarUnitaryMeasure (Fin n → Bool)
  let eBits : (Fin t → Fin n → Bool) ≃ ({i : Fin m // i ∈ H.inputReg} → Bool) :=
    (copyQubitsEquiv t n).trans (Equiv.arrowCongr eI (Equiv.refl Bool))
  let F : Cslib.BitString m → Bool :=
    fun x => H.classical.eval Cslib.Circuits.Boolean.Unbounded.interpretation x 0
  let pRef : PMF (Cslib.BitString m) :=
    qncFullOutputDist H.quantum H.inputReg (maxMixed _) H.ancillaState
      (isDensityMatrix_maxMixed _) H.ancilla_isDensity
  let refVal : ℝ := ∑ x : Cslib.BitString m, (pRef x).toReal * Cslib.BitString.bitVal ℝ (F x)
  let UQ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ := H.quantum.unitary
  let valMat (ρ : Matrix (Fin t → Fin n → Bool) (Fin t → Fin n → Bool) ℂ) : ℝ :=
    ∑ x : Fin m → Bool,
      ((UQ * embedInputAncilla H.inputReg (Matrix.reindex eBits eBits ρ) H.ancillaState *
        UQᴴ) x x).re * Cslib.BitString.bitVal ℝ (F x)
  have hval_dm : ∀ (ρ : Matrix (Fin t → Fin n → Bool) (Fin t → Fin n → Bool) ℂ)
      (hρ : Cslib.Quantum.IsDensityMatrix ρ),
      ((D.run ρ hρ) true).toReal = valMat ρ := fun ρ hρ => by
    change (((qncFullOutputDist H.quantum H.inputReg (Matrix.reindex eBits eBits ρ) H.ancillaState
      ⟨hρ.posSemidef.submatrix _, by rw [trace_reindex, hρ.trace_eq_one]⟩ H.ancilla_isDensity).map
        F) true).toReal = valMat ρ
    rw [toReal_map_true_eq_sum_bitVal]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    have hρI : Cslib.Quantum.IsDensityMatrix (Matrix.reindex eBits eBits ρ) :=
      ⟨hρ.posSemidef.submatrix _, by rw [trace_reindex, hρ.trace_eq_one]⟩
    have hσ_dm :=
      (isDensityMatrix_embedInputAncilla H.inputReg hρI H.ancilla_isDensity).conj_unitary
        H.quantum.unitary.2
    rw [qncFullOutputDist_eq, Cslib.Quantum.POVM.measureDensity_apply,
      ENNReal.toReal_ofReal (Cslib.Quantum.POVM.basis.densityProb_nonneg hσ_dm.posSemidef x),
      Cslib.Quantum.POVM.densityProb_basis]
  -- Pointwise bound: `0 ≤ valMat(ψ^⊗t) ≤ 1` and `0 ≤ refVal ≤ 1`, so `|valMat - refVal| ≤ 1`.
  have hbit0 (x : Fin m → Bool) : 0 ≤ Cslib.BitString.bitVal ℝ (F x) := by cases F x <;> norm_num
  have hbit1 (x : Fin m → Bool) : Cslib.BitString.bitVal ℝ (F x) ≤ 1 := by cases F x <;> norm_num
  have hpmf_bd : ∀ p : PMF (Fin m → Bool),
      0 ≤ ∑ x, (p x).toReal * Cslib.BitString.bitVal ℝ (F x) ∧
      ∑ x, (p x).toReal * Cslib.BitString.bitVal ℝ (F x) ≤ 1 := fun p => by
    refine ⟨Finset.sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg (hbit0 x), ?_⟩
    have hsum1 : ∑ x : Fin m → Bool, (p x).toReal = 1 := by
      have h := p.tsum_coe; rw [tsum_fintype] at h
      have h' := congrArg ENNReal.toReal h
      rwa [ENNReal.toReal_sum (fun x _ => PMF.apply_ne_top p x), ENNReal.toReal_one] at h'
    calc
      ∑ x, (p x).toReal * Cslib.BitString.bitVal ℝ (F x)
          ≤ ∑ x, (p x).toReal * 1 :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hbit1 x) ENNReal.toReal_nonneg
      _ = 1 := by simp [hsum1]
  have href_bd := hpmf_bd pRef
  have hpsi_bd : ∀ ψ : Cslib.Quantum.Qubits n, ‖ψ‖ = 1 →
      |valMat (tensorPowMatrix t (Cslib.Quantum.pureState ψ)) - refVal| ≤ 1 := fun ψ hψ => by
    have hdm : Cslib.Quantum.IsDensityMatrix (tensorPowMatrix t (Cslib.Quantum.pureState ψ)) := by
      rw [← pureState_tensorPowState]
      exact Cslib.Quantum.isDensityMatrix_pureState (by rw [norm_tensorPowState, hψ, one_pow])
    have hρI : Cslib.Quantum.IsDensityMatrix
        (Matrix.reindex eBits eBits (tensorPowMatrix t (Cslib.Quantum.pureState ψ))) :=
      ⟨hdm.posSemidef.submatrix _, by rw [trace_reindex, hdm.trace_eq_one]⟩
    let Dψ := qncFullOutputDist H.quantum H.inputReg
      (Matrix.reindex eBits eBits (tensorPowMatrix t (Cslib.Quantum.pureState ψ))) H.ancillaState
      hρI H.ancilla_isDensity
    have hval_eq : valMat (tensorPowMatrix t (Cslib.Quantum.pureState ψ)) =
        ∑ x, (Dψ x).toReal * Cslib.BitString.bitVal ℝ (F x) := by
      rw [← toReal_map_true_eq_sum_bitVal, ← hval_dm _ hdm]; rfl
    rw [hval_eq, abs_le]
    have hDψ := hpmf_bd Dψ
    constructor <;> linarith [hDψ.1, hDψ.2, href_bd.1, href_bd.2]
  -- Good-state fooling bound via Lemma `lma:fool2`!
  have hgood_bd : ∀ ψ : Cslib.Quantum.Qubits n, ‖ψ‖ = 1 →
      (∀ A : Finset (Fin (t * n)), A.card ≤ K →
        (reducedState A (copyPureState t n ψ) -
          maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm ≤ δ) →
      |valMat (tensorPowMatrix t (Cslib.Quantum.pureState ψ)) - refVal| ≤
        1 / (2 : ℝ) ^ q + 2 * (m : ℝ) ^ k * δ := fun ψ hψ hgood => by
    have hdm : Cslib.Quantum.IsDensityMatrix (tensorPowMatrix t (Cslib.Quantum.pureState ψ)) := by
      rw [← pureState_tensorPowState]
      exact Cslib.Quantum.isDensityMatrix_pureState (by rw [norm_tensorPowState, hψ, one_pow])
    have hρI : Cslib.Quantum.IsDensityMatrix
        (Matrix.reindex eBits eBits (tensorPowMatrix t (Cslib.Quantum.pureState ψ))) :=
      ⟨hdm.posSemidef.submatrix _, by rw [trace_reindex, hdm.trace_eq_one]⟩
    let Dψ : PMF (Cslib.BitString m) := qncFullOutputDist H.quantum H.inputReg
      (Matrix.reindex eBits eBits (tensorPowMatrix t (Cslib.Quantum.pureState ψ))) H.ancillaState
      hρI H.ancilla_isDensity
    have hval_eq : valMat (tensorPowMatrix t (Cslib.Quantum.pureState ψ)) =
        ∑ x, (Dψ x).toReal * Cslib.BitString.bitVal ℝ (F x) := by
      rw [← toReal_map_true_eq_sum_bitVal, ← hval_dm _ hdm]; rfl
    have hmarg : ∀ T : Finset (Fin m), #T ≤ k →
        dist (pRef.map T.restrict) (Dψ.map T.restrict) ≤ δ := fun T hTk => by
      rw [qncFullOutputDist_map_restrict, qncFullOutputDist_map_restrict, dist_eq_tvDist,
        qncOutputDist_eq, qncOutputDist_eq]
      have htv := tvDist_measureDensity_le_traceDistance
        (show Cslib.Quantum.IsDensityMatrix (qncOutputState H.quantum H.inputReg T (maxMixed _)
            H.ancillaState) by
          rw [qncOutputState_eq]
          exact isDensityMatrix_reducedState T
            ((isDensityMatrix_embedInputAncilla H.inputReg (isDensityMatrix_maxMixed _)
              H.ancilla_isDensity).conj_unitary H.quantum.unitary.2))
        (show Cslib.Quantum.IsDensityMatrix (qncOutputState H.quantum H.inputReg T
            (Matrix.reindex eBits eBits (tensorPowMatrix t (Cslib.Quantum.pureState ψ)))
            H.ancillaState) by
          rw [qncOutputState_eq]
          exact isDensityMatrix_reducedState T
            ((isDensityMatrix_embedInputAncilla H.inputReg hρI H.ancilla_isDensity).conj_unitary
              H.quantum.unitary.2))
      rw [Cslib.Quantum.traceDistance] at htv
      have hneg : (qncOutputState H.quantum H.inputReg T (maxMixed _) H.ancillaState -
            qncOutputState H.quantum H.inputReg T
              (Matrix.reindex eBits eBits (tensorPowMatrix t (Cslib.Quantum.pureState ψ)))
              H.ancillaState).traceNorm =
          (qncOutputState H.quantum H.inputReg T
              (Matrix.reindex eBits eBits (tensorPowMatrix t (Cslib.Quantum.pureState ψ)))
              H.ancillaState -
            qncOutputState H.quantum H.inputReg T (maxMixed _) H.ancillaState).traceNorm := by
        rw [← neg_sub (qncOutputState H.quantum H.inputReg T
            (Matrix.reindex eBits eBits (tensorPowMatrix t (Cslib.Quantum.pureState ψ)))
            H.ancillaState),
          Matrix.traceNorm_neg]
      let AT : Finset (Fin (t * n)) :=
        (H.quantum.backLightcone T ∩ H.inputReg).preimage (fun w => (eI w).1)
          (fun _ _ _ _ h => eI.injective (Subtype.ext h))
      have hAT_card : AT.card ≤ K := by
        calc
          AT.card ≤ (H.quantum.backLightcone T ∩ H.inputReg).card :=
            Finset.card_le_card_of_injOn (fun w => (eI w).1)
              (fun w hw => (Finset.mem_preimage (f := fun w => (eI w).1)).mp hw)
              (fun _ _ _ _ h => eI.injective (Subtype.ext h))
          _ ≤ (H.quantum.backLightcone T).card := Finset.card_le_card Finset.inter_subset_left
          _ ≤ 2 ^ dQ * T.card := H.quantum.card_backLightcone_le T
          _ ≤ 2 ^ dQ * k := Nat.mul_le_mul_left _ hTk
      have hlc := traceNorm_qncOutputState_copyPureState_sub_maxMixed_le H.quantum H.inputReg T
        eI H.ancilla_isDensity ψ
      have htr_le : (reducedState AT (copyPureState t n ψ) -
          maxMixed ({w : Fin (t * n) // w ∈ AT} → Bool)).traceNorm ≤ δ := hgood AT hAT_card
      calc
        tvDist _ _ ≤ (qncOutputState H.quantum H.inputReg T (maxMixed _) H.ancillaState -
            qncOutputState H.quantum H.inputReg T _ H.ancillaState).traceNorm / 2 := htv
        _ ≤ δ / 2 := by rw [hneg]; linarith
        _ ≤ δ := by linarith
    have hminH : ∀ x : Cslib.BitString m, (pRef x).toReal ≤ (2 : ℝ) ^ r / (2 : ℝ) ^ m := fun x => by
      refine (qncFullOutputDist_maxMixed_apply_le H.quantum H.inputReg
        H.ancilla_isDensity x).trans ?_
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (H.quantum.card_fwdLightcone_le H.inputRegᶜ)
    have hfool := ac0_fools_almostKWiseIndistinguishable_of_minEntropy H.classical hsize hfan hdC
      le_rfl hmarg hminH
    rw [hval_eq, abs_sub_comm]
    exact hfool
  -- Rewrite design and Haar true probabilities using `valMat`.
  have hsum1 : ∑ i : E.Index, (E.weight i).toReal = 1 := by
    have h := E.weight.tsum_coe; rw [tsum_fintype] at h
    have h' := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_sum (fun i _ => PMF.apply_ne_top E.weight i), ENNReal.toReal_one] at h'
  have hE_eq : ((D.run (E.moment t) (isDensityMatrix_moment E t)) true).toReal =
      E.expectReal (fun ψ => valMat (tensorPowMatrix t (Cslib.Quantum.pureState ψ))) := by
    rw [hval_dm, StateEnsemble.expectReal_eq]
    simp only [valMat]
    have hlin_x : ∀ x : Fin m → Bool,
        ((UQ * embedInputAncilla H.inputReg (Matrix.reindex eBits eBits (E.moment t))
            H.ancillaState * UQᴴ) x x).re =
          ∑ i : E.Index, (E.weight i).toReal *
            ((UQ * embedInputAncilla H.inputReg
                (Matrix.reindex eBits eBits
                  (tensorPowMatrix t (Cslib.Quantum.pureState (E.state i))))
                H.ancillaState * UQᴴ) x x).re := fun x => by
      have hmat : UQ * embedInputAncilla H.inputReg (Matrix.reindex eBits eBits (E.moment t))
            H.ancillaState * UQᴴ =
          ∑ i : E.Index, ((E.weight i).toReal : ℂ) •
            (UQ * embedInputAncilla H.inputReg
                (Matrix.reindex eBits eBits
                  (tensorPowMatrix t (Cslib.Quantum.pureState (E.state i))))
                H.ancillaState * UQᴴ) := by
        ext a b
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
          embedInputAncilla_apply, Matrix.reindex_apply, submatrix_apply, StateEnsemble.moment_eq,
          Finset.sum_mul, Finset.mul_sum]
        have hswap1 : ∀ w₂ : Fin m → Bool,
            ∑ w₁ : Fin m → Bool, ∑ i : E.Index,
              UQ a w₁ * (((E.weight i).toReal : ℂ) *
                tensorPowMatrix t (Cslib.Quantum.pureState (E.state i))
                  (eBits.symm (qubitSplitEquiv H.inputReg w₁).1)
                  (eBits.symm (qubitSplitEquiv H.inputReg w₂).1) *
                H.ancillaState (qubitSplitEquiv H.inputReg w₁).2
                  (qubitSplitEquiv H.inputReg w₂).2) * UQᴴ w₂ b =
            ∑ i : E.Index, ∑ w₁ : Fin m → Bool,
              ((E.weight i).toReal : ℂ) * (UQ a w₁ *
                (tensorPowMatrix t (Cslib.Quantum.pureState (E.state i))
                  (eBits.symm (qubitSplitEquiv H.inputReg w₁).1)
                  (eBits.symm (qubitSplitEquiv H.inputReg w₂).1) *
                H.ancillaState (qubitSplitEquiv H.inputReg w₁).2
                  (qubitSplitEquiv H.inputReg w₂).2) * UQᴴ w₂ b) := fun w₂ => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w₁ _ => by ring
        simp_rw [hswap1]
        rw [Finset.sum_comm]
      have hxx := congrArg (fun M => (M x x).re) hmat
      simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.re_sum,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using hxx
    simp_rw [hlin_x, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  have hcont_val : Continuous fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
      valMat (tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U))) := by
    refine continuous_finsetSum _ fun x _ => Continuous.mul ?_ continuous_const
    refine Complex.continuous_re.comp ?_
    simp_rw [Matrix.mul_apply, embedInputAncilla_apply, Matrix.reindex_apply, submatrix_apply]
    refine continuous_finsetSum _ fun w₂ _ => Continuous.mul (continuous_finsetSum _ fun w₁ _ =>
      continuous_const.mul ((continuous_tensorPow_pureState_entry n t _ _).mul continuous_const))
      continuous_const
  have hH_eq : ((D.run (haarStateMoment n t) (isDensityMatrix_haarStateMoment n t)) true).toReal =
      ∫ U, valMat (tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U))) ∂μ := by
    rw [hval_dm]
    have hlin_x : ∀ x : Fin m → Bool,
        ((UQ * embedInputAncilla H.inputReg (Matrix.reindex eBits eBits (haarStateMoment n t))
            H.ancillaState * UQᴴ) x x).re =
          ∫ U, ((UQ * embedInputAncilla H.inputReg
              (Matrix.reindex eBits eBits
                (tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U))))
              H.ancillaState * UQᴴ) x x).re ∂μ := fun x => by
      have hint_e : ∀ a b, Integrable (fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
            tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U)) a b) μ := fun a b =>
        (continuous_tensorPow_pureState_entry n t a b).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hmat : (UQ * embedInputAncilla H.inputReg
            (Matrix.reindex eBits eBits (haarStateMoment n t)) H.ancillaState * UQᴴ) x x =
          ∫ U, (UQ * embedInputAncilla H.inputReg
              (Matrix.reindex eBits eBits
                (tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U))))
              H.ancillaState * UQᴴ) x x ∂μ := by
        simp only [Matrix.mul_apply, embedInputAncilla_apply, Matrix.reindex_apply, submatrix_apply]
        have h1 : ∀ w₂ w₁,
            UQ x w₁ *
              ((haarStateMoment n t (eBits.symm (qubitSplitEquiv H.inputReg w₁).1)
                  (eBits.symm (qubitSplitEquiv H.inputReg w₂).1)) *
                H.ancillaState (qubitSplitEquiv H.inputReg w₁).2
                  (qubitSplitEquiv H.inputReg w₂).2) * UQᴴ w₂ x =
            ∫ U, UQ x w₁ *
              ((tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U))
                  (eBits.symm (qubitSplitEquiv H.inputReg w₁).1)
                  (eBits.symm (qubitSplitEquiv H.inputReg w₂).1)) *
                H.ancillaState (qubitSplitEquiv H.inputReg w₁).2
                  (qubitSplitEquiv H.inputReg w₂).2) * UQᴴ w₂ x ∂μ := fun w₂ w₁ => by
          rw [haarStateMoment_apply, ← integral_mul_const, ← integral_const_mul,
            ← integral_mul_const]
        simp_rw [Finset.sum_mul, h1]
        have hinner : ∀ w₂ : Fin m → Bool,
            ∑ w₁ : Fin m → Bool, ∫ U,
              UQ x w₁ *
                ((tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U))
                    (eBits.symm (qubitSplitEquiv H.inputReg w₁).1)
                    (eBits.symm (qubitSplitEquiv H.inputReg w₂).1)) *
                  H.ancillaState (qubitSplitEquiv H.inputReg w₁).2
                    (qubitSplitEquiv H.inputReg w₂).2) * UQᴴ w₂ x ∂μ =
            ∫ U, ∑ w₁ : Fin m → Bool,
              UQ x w₁ *
                ((tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U))
                    (eBits.symm (qubitSplitEquiv H.inputReg w₁).1)
                    (eBits.symm (qubitSplitEquiv H.inputReg w₂).1)) *
                  H.ancillaState (qubitSplitEquiv H.inputReg w₁).2
                    (qubitSplitEquiv H.inputReg w₂).2) * UQᴴ w₂ x ∂μ := fun w₂ =>
          (integral_finsetSum _ fun w₁ _ =>
            (((hint_e _ _).mul_const _).const_mul _).mul_const _).symm
        simp_rw [hinner]
        exact (integral_finsetSum _ fun w₂ _ => integrable_finsetSum _ fun w₁ _ =>
          (((hint_e _ _).mul_const _).const_mul _).mul_const _).symm
      have hint_xx : Integrable (fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
            (UQ * embedInputAncilla H.inputReg
                (Matrix.reindex eBits eBits
                  (tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U))))
                H.ancillaState * UQᴴ) x x) μ := by
        simp only [Matrix.mul_apply, embedInputAncilla_apply, Matrix.reindex_apply, submatrix_apply,
          Finset.sum_mul]
        exact integrable_finsetSum _ fun w₂ _ => integrable_finsetSum _ fun w₁ _ =>
          (((hint_e _ _).mul_const _).const_mul _).mul_const _
      rw [hmat]
      exact (Complex.reCLM.integral_comp_comm hint_xx).symm
    have hcont_re : ∀ x : Fin m → Bool,
        Continuous fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
          ((UQ * embedInputAncilla H.inputReg
              (Matrix.reindex eBits eBits
                (tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U))))
              H.ancillaState * UQᴴ) x x).re *
          Cslib.BitString.bitVal ℝ (F x) := fun x => by
      refine Continuous.mul (Complex.continuous_re.comp ?_) continuous_const
      simp_rw [Matrix.mul_apply, embedInputAncilla_apply, Matrix.reindex_apply, submatrix_apply]
      refine continuous_finsetSum _ fun w₂ _ => Continuous.mul (continuous_finsetSum _ fun w₁ _ =>
        continuous_const.mul ((continuous_tensorPow_pureState_entry n t _ _).mul continuous_const))
        continuous_const
    dsimp only [valMat]
    rw [integral_finsetSum _ fun x _ =>
      (hcont_re x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hlin_x x, integral_mul_const]
  -- Bound `|E_prob - refVal|` and `|Haar_prob - refVal|`.
  let badI : Finset E.Index := Finset.univ.filter fun i =>
    ∃ A : Finset (Fin (t * n)), A.card ≤ K ∧
      δ < (reducedState A (copyPureState t n (E.state i)) -
        maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm
  have hE_part : |((D.run (E.moment t) (isDensityMatrix_moment E t)) true).toReal - refVal| ≤
      1 / (2 : ℝ) ^ q + 2 * (m : ℝ) ^ k * δ +
      (n : ℝ) ^ K * (K : ℝ) * (2 : ℝ) ^ K * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) / δ := by
    rw [hE_eq, StateEnsemble.expectReal_eq]
    have hsub : (∑ i : E.Index, (E.weight i).toReal *
          valMat (tensorPowMatrix t (Cslib.Quantum.pureState (E.state i)))) - refVal =
        ∑ i : E.Index, (E.weight i).toReal *
          (valMat (tensorPowMatrix t (Cslib.Quantum.pureState (E.state i))) - refVal) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]
    rw [hsub]
    have htri : |∑ i : E.Index, (E.weight i).toReal *
          (valMat (tensorPowMatrix t (Cslib.Quantum.pureState (E.state i))) - refVal)| ≤
        ∑ i : E.Index, (E.weight i).toReal *
          |valMat (tensorPowMatrix t (Cslib.Quantum.pureState (E.state i))) - refVal| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    refine htri.trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : E.Index => i ∈ badI)]
    have hbad_sum : ∑ i ∈ Finset.univ.filter (fun i => i ∈ badI), (E.weight i).toReal *
          |valMat (tensorPowMatrix t (Cslib.Quantum.pureState (E.state i))) - refVal| ≤
        (n : ℝ) ^ K * (K : ℝ) * (2 : ℝ) ^ K * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) / δ := by
      calc
        ∑ i ∈ Finset.univ.filter (fun i => i ∈ badI), (E.weight i).toReal *
            |valMat (tensorPowMatrix t (Cslib.Quantum.pureState (E.state i))) - refVal|
            ≤ ∑ i ∈ badI, (E.weight i).toReal * 1 := by
          rw [show Finset.univ.filter (fun i => i ∈ badI) = badI by ext i; simp]
          exact Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hpsi_bd (E.state i) (E.norm_eq_one i)) ENNReal.toReal_nonneg
        _ = ∑ i ∈ badI, (E.weight i).toReal := by simp
        _ ≤ (n : ℝ) ^ K * (K : ℝ) * (2 : ℝ) ^ K * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) / δ :=
          prob_bad_reducedState_design_le hε hE t K hδ
    have hgood_sum : ∑ i ∈ Finset.univ.filter (fun i => i ∉ badI), (E.weight i).toReal *
          |valMat (tensorPowMatrix t (Cslib.Quantum.pureState (E.state i))) - refVal| ≤
        1 / (2 : ℝ) ^ q + 2 * (m : ℝ) ^ k * δ := by
      calc
        ∑ i ∈ Finset.univ.filter (fun i => i ∉ badI), (E.weight i).toReal *
            |valMat (tensorPowMatrix t (Cslib.Quantum.pureState (E.state i))) - refVal|
            ≤ ∑ i ∈ Finset.univ.filter (fun i => i ∉ badI),
                (E.weight i).toReal * (1 / (2 : ℝ) ^ q + 2 * (m : ℝ) ^ k * δ) := by
          refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          refine hgood_bd (E.state i) (E.norm_eq_one i) fun A hAK => ?_
          have hnot : i ∉ badI := (Finset.mem_filter.mp hi).2
          by_contra hgt
          push Not at hgt
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, hAK, hgt⟩)
        _ = (∑ i ∈ Finset.univ.filter (fun i => i ∉ badI), (E.weight i).toReal) *
              (1 / (2 : ℝ) ^ q + 2 * (m : ℝ) ^ k * δ) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (1 / (2 : ℝ) ^ q + 2 * (m : ℝ) ^ k * δ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [← hsum1]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
        _ = 1 / (2 : ℝ) ^ q + 2 * (m : ℝ) ^ k * δ := one_mul _
    linarith
  let badU : Set (Matrix.unitaryGroup (Fin n → Bool) ℂ) :=
    {U | ∃ A : Finset (Fin (t * n)), A.card ≤ K ∧
      δ < (reducedState A (copyPureState t n (haarState n U)) -
        maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm}
  have hbadU_meas : MeasurableSet badU := by
    have hcont_A : ∀ A : Finset (Fin (t * n)),
        Continuous fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
          (reducedState A (copyPureState t n (haarState n U)) -
            maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm := fun A => by
      have hredA : ∀ a₁ a₂, Continuous fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
          reducedState A (copyPureState t n (haarState n U)) a₁ a₂ := fun a₁ a₂ => by
        simp_rw [reducedState_apply, copyPureState_apply]
        refine continuous_finsetSum _ fun b _ => ?_
        have hrew : (fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
            ∏ c : Fin t, Cslib.Quantum.pureState (haarState n U)
              (fun j => (qubitSplitEquiv A).symm (a₁, b) (copyWireEquiv t n (c, j)))
              (fun j => (qubitSplitEquiv A).symm (a₂, b) (copyWireEquiv t n (c, j)))) =
            fun U => tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U))
              (fun c j => (qubitSplitEquiv A).symm (a₁, b) (copyWireEquiv t n (c, j)))
              (fun c j => (qubitSplitEquiv A).symm (a₂, b) (copyWireEquiv t n (c, j))) := by
          funext U; rw [tensorPowMatrix_apply]
        rw [hrew]
        exact continuous_tensorPow_pureState_entry n t _ _
      rw [continuous_iff_continuousAt]
      intro U
      rw [Metric.continuousAt_iff']
      intro ε' hε'
      let dA := Fintype.card ({w : Fin (t * n) // w ∈ A} → Bool)
      have hd_pos : 0 < Real.sqrt (dA : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
      have hcf : Continuous fun V : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
          frobNorm (reducedState A (copyPureState t n (haarState n V)) -
            reducedState A (copyPureState t n (haarState n U))) := by
        have hfr : ∀ X : Matrix ({w : Fin (t * n) // w ∈ A} → Bool)
            ({w : Fin (t * n) // w ∈ A} → Bool) ℂ, frobNorm X = Real.sqrt (frobNormSq X) := fun X =>
          by rw [← frobNorm_sq, Real.sqrt_sq (frobNorm_nonneg X)]
        simp_rw [hfr]
        refine Real.continuous_sqrt.comp ?_
        simp_rw [frobNormSq_eq_sum_norm_sq, Matrix.sub_apply]
        exact continuous_finsetSum _ fun a₁ _ => continuous_finsetSum _ fun a₂ _ =>
          ((hredA a₁ a₂).sub continuous_const).norm.pow 2
      have h0 : frobNorm (reducedState A (copyPureState t n (haarState n U)) -
          reducedState A (copyPureState t n (haarState n U))) = 0 := by rw [sub_self, frobNorm_zero]
      have hb := Metric.continuousAt_iff'.mp (hcf.continuousAt (x := U))
        (ε' / Real.sqrt dA) (div_pos hε' hd_pos)
      refine hb.mono fun V hfb => ?_
      rw [h0, Real.dist_eq, sub_zero, abs_of_nonneg (frobNorm_nonneg _)] at hfb
      let P := reducedState A (copyPureState t n (haarState n V)) - maxMixed _
      let Q := reducedState A (copyPureState t n (haarState n U)) - maxMixed _
      have hPQ : P - Q = reducedState A (copyPureState t n (haarState n V)) -
          reducedState A (copyPureState t n (haarState n U)) := by dsimp only [P, Q]; abel
      have ht1 : P.traceNorm - Q.traceNorm ≤ (P - Q).traceNorm := by
        have := Matrix.traceNorm_add_le (P - Q) Q; rw [sub_add_cancel] at this; linarith
      have ht2 : Q.traceNorm - P.traceNorm ≤ (P - Q).traceNorm := by
        have := Matrix.traceNorm_add_le (Q - P) P; rw [sub_add_cancel] at this
        rw [show Q - P = -(P - Q) by abel, Matrix.traceNorm_neg] at this; linarith
      rw [Real.dist_eq]
      calc
        |P.traceNorm - Q.traceNorm| ≤ (P - Q).traceNorm := abs_le.mpr ⟨by linarith, ht1⟩
        _ ≤ Real.sqrt dA * frobNorm (P - Q) := traceNorm_le_sqrt_card_mul_frobNorm (P - Q)
        _ < Real.sqrt dA * (ε' / Real.sqrt dA) := by
          rw [hPQ]; exact mul_lt_mul_of_pos_left hfb hd_pos
        _ = ε' := mul_div_cancel₀ ε' hd_pos.ne'
    have heq : badU = ⋃ A ∈ Finset.univ.filter (fun A : Finset (Fin (t * n)) => A.card ≤ K),
        {U | δ < (reducedState A (copyPureState t n (haarState n U)) -
          maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm} := by
      ext U; simp [badU]
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun A _ =>
      (isOpen_lt continuous_const (hcont_A A)).measurableSet
  have hH_part :
      |((D.run (haarStateMoment n t) (isDensityMatrix_haarStateMoment n t)) true).toReal -
        refVal| ≤
      1 / (2 : ℝ) ^ q + 2 * (m : ℝ) ^ k * δ +
      (n : ℝ) ^ K * (K : ℝ) * (2 : ℝ) ^ K * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) / δ := by
    rw [hH_eq]
    have hint_v : Integrable (fun U =>
        valMat (tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U)))) μ :=
      hcont_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsub : (∫ U, valMat (tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U))) ∂μ) -
        refVal =
        ∫ U, (valMat (tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U))) -
          refVal) ∂μ := by
      rw [integral_sub hint_v (integrable_const _)]; simp [integral_const]
    rw [hsub]
    have htri : |∫ U, (valMat (tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U))) -
          refVal) ∂μ| ≤
        ∫ U, |valMat (tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U))) - refVal| ∂μ :=
      abs_integral_le_integral_abs
    refine htri.trans ?_
    let fU : Matrix.unitaryGroup (Fin n → Bool) ℂ → ℝ := fun U =>
      |valMat (tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U))) - refVal|
    have hint_f : Integrable fU μ :=
      (hcont_val.sub continuous_const).abs.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hpt : ∀ U, fU U ≤ (1 / (2 : ℝ) ^ q + 2 * (m : ℝ) ^ k * δ) +
        badU.indicator (fun _ => (1 : ℝ)) U := fun U => by
      by_cases hU : U ∈ badU
      · rw [Set.indicator_of_mem hU]
        have h1 := hpsi_bd (haarState n U) (norm_haarState n U)
        have hnn : 0 ≤ 1 / (2 : ℝ) ^ q + 2 * (m : ℝ) ^ k * δ := by positivity
        linarith
      · rw [Set.indicator_of_notMem hU, add_zero]
        refine hgood_bd (haarState n U) (norm_haarState n U) fun A hAK => ?_
        by_contra hgt; push Not at hgt; exact hU ⟨A, hAK, hgt⟩
    have hbound_int : ∫ U, fU U ∂μ ≤
        (1 / (2 : ℝ) ^ q + 2 * (m : ℝ) ^ k * δ) + μ.real badU := by
      calc
        ∫ U, fU U ∂μ ≤ ∫ U, ((1 / (2 : ℝ) ^ q + 2 * (m : ℝ) ^ k * δ) +
            badU.indicator (fun _ => (1 : ℝ)) U) ∂μ :=
          integral_mono hint_f
            ((integrable_const _).add ((integrable_const _).indicator hbadU_meas)) hpt
        _ = (1 / (2 : ℝ) ^ q + 2 * (m : ℝ) ^ k * δ) + μ.real badU := by
          rw [integral_add (integrable_const _) ((integrable_const _).indicator hbadU_meas),
            integral_const, integral_indicator_const _ hbadU_meas]
          simp [MeasureTheory.probReal_univ]
    have hmeas_bd := measure_bad_reducedState_haar_le n t K hδ
    have hsqrt_le : 1 / Real.sqrt ((2 : ℝ) ^ n) ≤ Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) := by
      rw [one_div, ← Real.sqrt_inv]
      exact Real.sqrt_le_sqrt (by linarith)
    have hmeas_bd' : (n : ℝ) ^ K * (K : ℝ) * (2 : ℝ) ^ K / (Real.sqrt ((2 : ℝ) ^ n) * δ) ≤
        (n : ℝ) ^ K * (K : ℝ) * (2 : ℝ) ^ K * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) / δ := by
      rw [show (n : ℝ) ^ K * (K : ℝ) * (2 : ℝ) ^ K / (Real.sqrt ((2 : ℝ) ^ n) * δ) =
          ((n : ℝ) ^ K * (K : ℝ) * (2 : ℝ) ^ K / δ) * (1 / Real.sqrt ((2 : ℝ) ^ n)) by ring,
        show (n : ℝ) ^ K * (K : ℝ) * (2 : ℝ) ^ K * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) / δ =
          ((n : ℝ) ^ K * (K : ℝ) * (2 : ℝ) ^ K / δ) * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) by ring]
      exact mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    linarith [hbound_int, hmeas_bd, hmeas_bd']
  -- Combine via triangle inequality for `tvDist` on `Bool`.
  have hD_tv : tvDist (D.run (E.moment t) (isDensityMatrix_moment E t))
        (D.run (haarStateMoment n t) (isDensityMatrix_haarStateMoment n t)) =
      |((D.run (E.moment t) (isDensityMatrix_moment E t)) true).toReal -
        ((D.run (haarStateMoment n t) (isDensityMatrix_haarStateMoment n t)) true).toReal| :=
    tvDist_bool_eq_abs_true _ _
  rw [hD_tv]
  have htri_fin := abs_sub_le
    ((D.run (E.moment t) (isDensityMatrix_moment E t)) true).toReal
    refVal
    ((D.run (haarStateMoment n t) (isDensityMatrix_haarStateMoment n t)) true).toReal
  rw [abs_sub_comm refVal] at htri_fin
  have hsum : (1 / (2 : ℝ) ^ q + 2 * (m : ℝ) ^ k * δ +
        (n : ℝ) ^ K * (K : ℝ) * (2 : ℝ) ^ K * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) / δ) +
      (1 / (2 : ℝ) ^ q + 2 * (m : ℝ) ^ k * δ +
        (n : ℝ) ^ K * (K : ℝ) * (2 : ℝ) ^ K * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) / δ) =
      2 / (2 : ℝ) ^ q + 4 * (m : ℝ) ^ k * δ +
      2 * ((n : ℝ) ^ K * (K : ℝ) * (2 : ℝ) ^ K * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) / δ) := by ring
  linarith

/-! ### Asymptotic helpers for `polylog(n)` and `2^{-log^{ω(1)} n}` -/

/-- For every exponent `B : ℕ`, `(Nat.log 2 n + 2) ^ B ≤ n` holds for all sufficiently large `n`. -/
theorem polylog_pow_le_self_eventually (B : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, (Nat.log 2 n + 2) ^ B ≤ n := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let p : ℕ := B + 1
  obtain ⟨L0, hL0⟩ := exists_nat_gt
    (2 * (2 : ℝ) ^ B * (p.factorial : ℝ) * (1 / Real.log 2) ^ p + 4)
  refine ⟨2 ^ (max L0 4), fun n hn => ?_⟩
  have hL_ge : max L0 4 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by norm_num) (by
    have : 1 ≤ 2 ^ max L0 4 := Nat.one_le_two_pow; omega)).mpr hn
  set L := Nat.log 2 n
  have hL4 : 4 ≤ L := le_trans (le_max_right L0 4) hL_ge
  have hL0' : L0 ≤ L := le_trans (le_max_left L0 4) hL_ge
  have h2L_le_n : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by
    have : 1 ≤ 2 ^ max L0 4 := Nat.one_le_two_pow; omega)
  suffices h : ((L + 2 : ℕ) : ℝ) ^ B ≤ (2 : ℝ) ^ L by
    have hnat : (L + 2) ^ B ≤ 2 ^ L := by exact_mod_cast h
    exact hnat.trans h2L_le_n
  have hL2 : ((L + 2 : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by
    push_cast; linarith [show (4 : ℝ) ≤ (L : ℝ) by exact_mod_cast hL4]
  have hpow_fac := Real.pow_div_factorial_le_exp ((L : ℝ) * Real.log 2) (by positivity) p
  have hexp_eq : (2 : ℝ) ^ L = Real.exp ((L : ℝ) * Real.log 2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; ring_nf
  rw [hexp_eq]
  have hL_big : (2 : ℝ) ^ B * (p.factorial : ℝ) * (1 / Real.log 2) ^ p ≤ (L : ℝ) := by
    have : (L0 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL0'
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ B * (p.factorial : ℝ) * (1 / Real.log 2) ^ p := by positivity
    linarith
  have hcancel : (Real.log 2) ^ p * (1 / Real.log 2) ^ p = 1 := by
    rw [← mul_pow, mul_one_div_cancel hlog2.ne', one_pow]
  have hfac_pos : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
  have h1 : (2 : ℝ) ^ B * (L : ℝ) ^ B ≤ ((L : ℝ) * Real.log 2) ^ p / (p.factorial : ℝ) := by
    rw [le_div_iff₀ hfac_pos, mul_pow, show (L : ℝ) ^ p = (L : ℝ) ^ B * (L : ℝ) by
      dsimp only [p]; rw [pow_succ]]
    have hmul := mul_le_mul_of_nonneg_left hL_big (by positivity : (0 : ℝ) ≤ (Real.log 2) ^ p)
    have hlhs : (Real.log 2) ^ p * ((2 : ℝ) ^ B * (p.factorial : ℝ) * (1 / Real.log 2) ^ p) =
        (2 : ℝ) ^ B * (p.factorial : ℝ) := by
      calc
        (Real.log 2) ^ p * ((2 : ℝ) ^ B * (p.factorial : ℝ) * (1 / Real.log 2) ^ p)
            = (2 : ℝ) ^ B * (p.factorial : ℝ) * ((Real.log 2) ^ p * (1 / Real.log 2) ^ p) := by ring
        _ = (2 : ℝ) ^ B * (p.factorial : ℝ) := by rw [hcancel, mul_one]
    rw [hlhs] at hmul
    have hmul2 := mul_le_mul_of_nonneg_right hmul (pow_nonneg (Nat.cast_nonneg L) B)
    linarith
  calc
    ((L + 2 : ℕ) : ℝ) ^ B ≤ (2 * (L : ℝ)) ^ B := pow_le_pow_left₀ (by positivity) hL2 B
    _ = (2 : ℝ) ^ B * (L : ℝ) ^ B := mul_pow _ _ _
    _ ≤ ((L : ℝ) * Real.log 2) ^ p / (p.factorial : ℝ) := h1
    _ ≤ Real.exp ((L : ℝ) * Real.log 2) := hpow_fac

/-- Upper bound `Nat.clog 2 (s + 2) + 1 ≤ (c + d + 4) * (Nat.log 2 n + 2)` when
`s ≤ c * (n + 1) ^ d`. -/
theorem clog_add_two_le_of_poly_bound {s c d n : ℕ} (hs : s ≤ c * (n + 1) ^ d) :
    Nat.clog 2 (s + 2) + 1 ≤ (c + d + 4) * (Nat.log 2 n + 2) := by
  have hn1 : n + 1 ≤ 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hc : c ≤ 2 ^ c := (Nat.lt_two_pow_self (n := c)).le
  have hs_le : s + 2 ≤ 2 ^ ((c + d + 3) * (Nat.log 2 n + 2)) := by
    have h1 : c * (n + 1) ^ d ≤ 2 ^ c * (2 ^ (Nat.log 2 n + 1)) ^ d :=
      Nat.mul_le_mul hc (Nat.pow_le_pow_left hn1 d)
    have h2 : 2 ^ c * (2 ^ (Nat.log 2 n + 1)) ^ d = 2 ^ (c + d * (Nat.log 2 n + 1)) := by
      rw [← pow_mul, ← pow_add, mul_comm d]
    have h3 : c + d * (Nat.log 2 n + 1) + 2 ≤ (c + d + 3) * (Nat.log 2 n + 2) := by nlinarith
    have h4 : s + 2 ≤ 2 ^ (c + d * (Nat.log 2 n + 1) + 2) := by
      have hs' : s ≤ 2 ^ (c + d * (Nat.log 2 n + 1)) := (hs.trans h1).trans_eq h2
      have h1le : 1 ≤ 2 ^ (c + d * (Nat.log 2 n + 1)) := Nat.one_le_two_pow
      have hpow : 2 ^ (c + d * (Nat.log 2 n + 1) + 2) = 4 * 2 ^ (c + d * (Nat.log 2 n + 1)) := by
        rw [pow_succ, pow_succ]; ring
      omega
    exact h4.trans (Nat.pow_le_pow_right (by norm_num) h3)
  have hcl : Nat.clog 2 (s + 2) ≤ (c + d + 3) * (Nat.log 2 n + 2) :=
    (Nat.clog_le_iff_le_pow (by norm_num)).mpr hs_le
  nlinarith

/-! ### Theorems `thm:acqnc2`, `thm:acqnc`, and Corollary `col:acqnc` -/

/-- **Theorem `thm:acqnc2`** (`main.tex` L630):
Let `E` be an `ε`-approximate state `2`-design on `n` qubits with `ε n = 2^{-log^{ω(1)} n}`
(formalized as `∀ C, ∃ N, ∀ n ≥ N, ε n ≤ 2 ^ (-((Nat.log 2 n + 2) ^ C))`).
Then `E` is a **PRS** against `AC⁰ ∘ QNC⁰` circuits with `a = polylog(n)` ancillae (any constant
quantum depth `dQ`, constant classical depth `dC`, polynomially bounded size `s` and qubit count
`m`, and `a n ≤ (Nat.log 2 n + 2) ^ c_a` ancillae). -/
theorem isPRS_of_approxStateDesign_ac0_qnc_polylogAncilla
    (E : (n : ℕ) → StateEnsemble n) (ε : ℕ → ℝ) (hε_nonneg : ∀ n, 0 ≤ ε n)
    (hε_super : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, ε n ≤ (2 : ℝ) ^ (-(((Nat.log 2 n + 2 : ℕ) : ℝ) ^ C)))
    (hE : ∀ n, IsApproxStateDesign (E n) 2 (ε n))
    (dQ dC c_a : ℕ) (s m : ℕ → ℕ)
    (hs : Cslib.PolynomiallyBounded s) (hm : Cslib.PolynomiallyBounded m) :
    IsPRS E (ac0QncDistinguishers dQ dC s m fun n => (Nat.log 2 n + 2) ^ c_a) := by
  rw [isPRS_iff]
  intro t _ Cmem hCmem
  obtain ⟨cs, ds, hsb⟩ := Cslib.polynomiallyBounded_iff_le.mp hs
  obtain ⟨cm, dm, hmb⟩ := Cslib.polynomiallyBounded_iff_le.mp hm
  choose m₀ H eI hm₀ ha_le hsize hfan hdC hDeq using hCmem
  refine (Cslib.Crypto.negligible_iff _).mpr fun c γ hγ => ?_
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := NNReal.coe_pos.mpr hγ
  -- Degree constants for `K n`: `K n ≤ C_K * L^{D_K}` where `L = Nat.log 2 n + 2`.
  let D_K : ℕ := max c_a 1 + (3 * dC + 8)
  obtain ⟨P, hP⟩ : ∃ x : ℕ, x = (2048 * (cs + ds + 4)) ^ (3 * dC + 8) := ⟨_, rfl⟩
  have hP_pos : 1 ≤ P := by rw [hP]; exact Nat.one_le_pow _ _ (by omega)
  obtain ⟨C_K, hC_K⟩ : ∃ x : ℕ, x = 2 ^ dQ * (2 ^ dQ + c + 12) * P := ⟨_, rfl⟩
  let B_m : ℕ := cm + dm + 4
  obtain ⟨C_tot, hC_tot⟩ : ∃ x : ℕ, x = C_K * (B_m + 4) + (c + 3) + 2 := ⟨_, rfl⟩
  obtain ⟨N_eps, hN_eps⟩ := hε_super (D_K + 2)
  obtain ⟨N_n, hN_n⟩ := polylog_pow_le_self_eventually (D_K + 2)
  obtain ⟨N_gam, hN_gam⟩ := exists_nat_gt (12 / (γ : ℝ) + 4)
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
  -- Choose `q = (c + 3) * L` and `δ = 2 ^ (-(k * B_m * L + q))`.
  set q : ℕ := (c + 3) * L
  set r : ℕ := 2 ^ dQ * (H n).inputRegᶜ.card
  set k : ℕ := ac0FoolingK (s n) dC r q
  set K : ℕ := 2 ^ dQ * k
  set E_δ : ℕ := k * B_m * L + q
  set δ : ℝ := ((2 : ℝ) ^ E_δ)⁻¹
  have hδ_pos : 0 < δ := by positivity
  -- Bound `K ≤ C_K * L^{D_K}`.
  have hclog : Nat.clog 2 (s n + 2) + 1 ≤ (cs + ds + 4) * L :=
    clog_add_two_le_of_poly_bound (hsb n)
  have hrq_le : r + q + 7 ≤ (2 ^ dQ + c + 12) * L ^ max c_a 1 := by
    have hL2 : 2 ≤ L := by omega
    have ha1 : L ^ c_a ≤ L ^ max c_a 1 := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hL1 : L ≤ L ^ max c_a 1 := by
      simpa using Nat.pow_le_pow_right (by omega : 1 ≤ L) (le_max_right c_a 1)
    have h1le : 1 ≤ L ^ max c_a 1 := Nat.one_le_pow _ _ (by omega)
    have hr_le : r ≤ 2 ^ dQ * L ^ max c_a 1 :=
      (Nat.mul_le_mul_left _ (ha_le n)).trans (Nat.mul_le_mul_left _ ha1)
    have hq_le : q ≤ (c + 3) * L ^ max c_a 1 := Nat.mul_le_mul_left _ hL1
    have h7_le : 7 ≤ 9 * L ^ max c_a 1 :=
      le_trans (by omega) (Nat.le_mul_of_pos_right 9 h1le)
    calc
      r + q + 7 ≤ 2 ^ dQ * L ^ max c_a 1 + (c + 3) * L ^ max c_a 1 + 9 * L ^ max c_a 1 :=
        Nat.add_le_add (Nat.add_le_add hr_le hq_le) h7_le
      _ = (2 ^ dQ + c + 12) * L ^ max c_a 1 := by ring
  have hK_le : K ≤ C_K * L ^ D_K := by
    have hbase : 2048 * (Nat.clog 2 (s n + 2) + 1) ≤ (2048 * (cs + ds + 4)) * L := by
      have := Nat.mul_le_mul_left 2048 hclog; linarith
    have hpow : (2048 * (Nat.clog 2 (s n + 2) + 1)) ^ (3 * dC + 8) ≤ P * L ^ (3 * dC + 8) := by
      rw [hP, ← mul_pow]; exact Nat.pow_le_pow_left hbase _
    have hk_le : k ≤ (2 ^ dQ + c + 12) * P * L ^ D_K := by
      calc
        k = (r + q + 7) * (2048 * (Nat.clog 2 (s n + 2) + 1)) ^ (3 * dC + 8) := rfl
        _ ≤ ((2 ^ dQ + c + 12) * L ^ max c_a 1) * (P * L ^ (3 * dC + 8)) :=
          Nat.mul_le_mul hrq_le hpow
        _ = (2 ^ dQ + c + 12) * P * (L ^ max c_a 1 * L ^ (3 * dC + 8)) := by ring
        _ = (2 ^ dQ + c + 12) * P * L ^ D_K := by rw [← pow_add]
    calc
      K = 2 ^ dQ * k := rfl
      _ ≤ 2 ^ dQ * ((2 ^ dQ + c + 12) * P * L ^ D_K) := Nat.mul_le_mul_left _ hk_le
      _ = C_K * L ^ D_K := by rw [hC_K]; ring
  -- Bound `m₀ n ≤ 2 ^ (B_m * L)`.
  have hm₀_le : (m₀ n : ℝ) ≤ (2 : ℝ) ^ (B_m * L) := by
    have h1 : m₀ n ≤ cm * (n + 1) ^ dm := (hm₀ n).trans (hmb n)
    have h2 : n + 1 ≤ 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h3 : cm ≤ 2 ^ cm := (Nat.lt_two_pow_self (n := cm)).le
    have hbm : cm + dm * (Nat.log 2 n + 1) ≤ B_m * L := by
      dsimp only [B_m, L]
      calc
        cm + dm * (Nat.log 2 n + 1)
            ≤ cm * (Nat.log 2 n + 2) + dm * (Nat.log 2 n + 2) :=
          Nat.add_le_add (Nat.le_mul_of_pos_right cm (by omega))
            (Nat.mul_le_mul_left dm (by omega))
        _ = (cm + dm) * (Nat.log 2 n + 2) := (add_mul _ _ _).symm
        _ ≤ (cm + dm + 4) * (Nat.log 2 n + 2) := Nat.mul_le_mul_right _ (by omega)
    have hnat : m₀ n ≤ 2 ^ (B_m * L) := by
      calc
        m₀ n ≤ 2 ^ cm * (2 ^ (Nat.log 2 n + 1)) ^ dm :=
          h1.trans (Nat.mul_le_mul h3 (Nat.pow_le_pow_left h2 dm))
        _ = 2 ^ (cm + dm * (Nat.log 2 n + 1)) := by rw [← pow_mul, ← pow_add, mul_comm dm]
        _ ≤ 2 ^ (B_m * L) := Nat.pow_le_pow_right (by norm_num) hbm
    exact_mod_cast hnat
  -- Term 2: `4 * (m₀ n)^k * δ ≤ 4 / 2^q`.
  have hterm2 : 4 * (m₀ n : ℝ) ^ k * δ ≤ 4 / (2 : ℝ) ^ q := by
    have hmk : (m₀ n : ℝ) ^ k ≤ (2 : ℝ) ^ (k * B_m * L) := by
      calc
        (m₀ n : ℝ) ^ k ≤ ((2 : ℝ) ^ (B_m * L)) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hm₀_le k
        _ = (2 : ℝ) ^ (k * B_m * L) := by rw [← pow_mul]; congr 1; ring
    have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (k * B_m * L) := by positivity
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
    calc
      4 * (m₀ n : ℝ) ^ k * δ ≤ 4 * (2 : ℝ) ^ (k * B_m * L) * ((2 : ℝ) ^ E_δ)⁻¹ := by gcongr
      _ = 4 / (2 : ℝ) ^ q := by
        dsimp only [E_δ]; rw [pow_add]; field_simp [hpos1.ne', hpos2.ne']
  -- Term 3: `2 * n^K * K * 2^K * √(ε + 2⁻ⁿ) / δ ≤ 4 / 2^q`.
  have hterm3 : 2 * ((n : ℝ) ^ K * (K : ℝ) * (2 : ℝ) ^ K *
      Real.sqrt (ε n + ((2 : ℝ) ^ n)⁻¹) / δ) ≤ 4 / (2 : ℝ) ^ q := by
    have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ L := by
      have : n ≤ 2 ^ (Nat.log 2 n + 1) := (Nat.lt_pow_succ_log_self (by norm_num) n).le
      exact_mod_cast this.trans (Nat.pow_le_pow_right (by norm_num) (by dsimp only [L]; omega))
    have hK2 : (K : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast (Nat.lt_two_pow_self (n := K)).le
    have hnum_le : (n : ℝ) ^ K * (K : ℝ) * (2 : ℝ) ^ K / δ ≤
        (2 : ℝ) ^ (K * (B_m + 3) * L + q) := by
      have hk_le_K : k ≤ K := Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero (by positivity))
      have hexp : K * L + K + K + E_δ ≤ K * (B_m + 3) * L + q := by
        have hkB : k * B_m * L ≤ K * B_m * L :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk_le_K)
        have hKL : K ≤ K * L := Nat.le_mul_of_pos_right K (by omega)
        calc
          K * L + K + K + E_δ
              = K * L + K + K + (k * B_m * L + q) := rfl
          _ ≤ K * L + K * L + K * L + (K * B_m * L + q) :=
            Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl hKL) hKL)
              (Nat.add_le_add_right hkB q)
          _ = K * (B_m + 3) * L + q := by ring
      calc
        (n : ℝ) ^ K * (K : ℝ) * (2 : ℝ) ^ K / δ
            = (n : ℝ) ^ K * (K : ℝ) * (2 : ℝ) ^ K * (2 : ℝ) ^ E_δ := by
              dsimp only [δ]; rw [div_inv_eq_mul]
        _ ≤ ((2 : ℝ) ^ L) ^ K * (2 : ℝ) ^ K * (2 : ℝ) ^ K * (2 : ℝ) ^ E_δ := by gcongr
        _ = (2 : ℝ) ^ (K * L + K + K + E_δ) := by
          rw [← pow_mul, mul_comm L K, ← pow_add, ← pow_add, ← pow_add]
        _ ≤ (2 : ℝ) ^ (K * (B_m + 3) * L + q) := pow_le_pow_right₀ (by norm_num) hexp
    -- Exponent comparison: `K * (B_m + 3) * L + 2 * q ≤ (1/2) * L^(D_K + 2)`.
    have hexp_big : 2 * (K * (B_m + 3) * L + 2 * q) ≤ L ^ (D_K + 2) := by
      have h1 : K * (B_m + 3) * L + 2 * q ≤ C_tot * L ^ (D_K + 1) := by
        have hL1 : L ≤ L ^ (D_K + 1) := by
          simpa using Nat.pow_le_pow_right (by omega : 1 ≤ L) (Nat.succ_pos D_K)
        have h1a : K * (B_m + 3) * L ≤ C_K * (B_m + 3) * L ^ (D_K + 1) := by
          calc
            K * (B_m + 3) * L ≤ (C_K * L ^ D_K) * (B_m + 3) * L :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK_le)
            _ = C_K * (B_m + 3) * (L ^ D_K * L) := by ring
            _ = C_K * (B_m + 3) * L ^ (D_K + 1) := by rw [pow_succ]
        have h1b : 2 * q ≤ 2 * (c + 3) * L ^ (D_K + 1) := by
          dsimp only [q]; rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hL1
        have h2q : 2 * q ≤ (C_K + (c + 3) + 2) * L ^ (D_K + 1) := by
          have hCK1 : c + 3 ≤ C_K := by
            have h1p : 1 ≤ 2 ^ dQ := Nat.one_le_two_pow
            rw [hC_K]
            calc
              c + 3 ≤ 1 * (2 ^ dQ + c + 12) * 1 := by omega
              _ ≤ 2 ^ dQ * (2 ^ dQ + c + 12) * P :=
                Nat.mul_le_mul (Nat.mul_le_mul h1p le_rfl) hP_pos
          have : 2 * (c + 3) ≤ C_K + (c + 3) + 2 := by omega
          exact h1b.trans (Nat.mul_le_mul_right _ this)
        calc
          K * (B_m + 3) * L + 2 * q
              ≤ C_K * (B_m + 3) * L ^ (D_K + 1) + (C_K + (c + 3) + 2) * L ^ (D_K + 1) :=
            Nat.add_le_add h1a h2q
          _ = C_tot * L ^ (D_K + 1) := by rw [hC_tot]; ring
      calc
        2 * (K * (B_m + 3) * L + 2 * q) ≤ 2 * (C_tot * L ^ (D_K + 1)) := Nat.mul_le_mul_left 2 h1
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
    have hprod : (2 : ℝ) ^ (K * (B_m + 3) * L + q) *
        (2 : ℝ) ^ (-(((L : ℝ) ^ (D_K + 2)) / 2)) ≤ 1 / (2 : ℝ) ^ q := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        one_div, ← Real.rpow_natCast 2 q, ← Real.rpow_neg (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hexpR : (2 : ℝ) * (((K * (B_m + 3) * L + q : ℕ) : ℝ) + (q : ℝ)) ≤
        (L : ℝ) ^ (D_K + 2) := by
        have hcast : ((2 * (K * (B_m + 3) * L + 2 * q) : ℕ) : ℝ) ≤ ((L ^ (D_K + 2) : ℕ) : ℝ) := by
          exact_mod_cast hexp_big
        push_cast at hcast ⊢; linarith
      linarith
    calc
      2 * ((n : ℝ) ^ K * (K : ℝ) * (2 : ℝ) ^ K * Real.sqrt (ε n + ((2 : ℝ) ^ n)⁻¹) / δ)
          = 2 * (((n : ℝ) ^ K * (K : ℝ) * (2 : ℝ) ^ K / δ) *
              Real.sqrt (ε n + ((2 : ℝ) ^ n)⁻¹)) := by ring
      _ ≤ 2 * ((2 : ℝ) ^ (K * (B_m + 3) * L + q) *
            (Real.sqrt 2 * (2 : ℝ) ^ (-(((L : ℝ) ^ (D_K + 2)) / 2)))) := by
          gcongr
      _ = (2 * Real.sqrt 2) *
            ((2 : ℝ) ^ (K * (B_m + 3) * L + q) * (2 : ℝ) ^ (-(((L : ℝ) ^ (D_K + 2)) / 2))) := by
          ring
      _ ≤ 4 * (1 / (2 : ℝ) ^ q) := mul_le_mul (by linarith) hprod (by positivity) (by norm_num)
      _ = 4 / (2 : ℝ) ^ q := by ring
  -- Combine all 3 terms: total `≤ 10 / 2^q < γ / n^c`.
  have hbound := tvDist_hybridDistinguisher_approxStateDesign_le (q := q) (hε_nonneg n) (hE n) (H n)
    (hsize n) (hfan n) (hdC n) (eI n) hδ_pos
  have hrew : tvDist ((Cmem n).run ((E n).moment (t n)) (isDensityMatrix_moment (E n) (t n)))
        ((Cmem n).run (haarStateMoment n (t n)) (isDensityMatrix_haarStateMoment n (t n))) =
      tvDist ((hybridDistinguisher (H n) (eI n)).run ((E n).moment (t n))
          (isDensityMatrix_moment (E n) (t n)))
        ((hybridDistinguisher (H n) (eI n)).run (haarStateMoment n (t n))
          (isDensityMatrix_haarStateMoment n (t n))) := by
    generalize hC : Cmem n = D₀
    rw [hDeq n] at hC
    subst hC
    rfl
  change (n : ℝ) ^ c * tvDist _ _ < (γ : ℝ)
  rw [hrew]
  have htot : tvDist ((hybridDistinguisher (H n) (eI n)).run ((E n).moment (t n))
        (isDensityMatrix_moment (E n) (t n)))
      ((hybridDistinguisher (H n) (eI n)).run (haarStateMoment n (t n))
        (isDensityMatrix_haarStateMoment n (t n))) ≤ 10 / (2 : ℝ) ^ q := by
    have hsum : 2 / (2 : ℝ) ^ q + 4 / (2 : ℝ) ^ q + 4 / (2 : ℝ) ^ q = 10 / (2 : ℝ) ^ q := by ring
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
  have h10_lt : 10 / (n : ℝ) < (γ : ℝ) := by
    have hn_gt : 12 / (γ : ℝ) < (n : ℝ) := by
      have : (N_gam : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_gam
      linarith
    rw [div_lt_iff₀ hn_pos]
    have h1 := (div_lt_iff₀ hγ_pos).mp hn_gt
    linarith
  calc
    (n : ℝ) ^ c * tvDist _ _ ≤ (n : ℝ) ^ c * (10 / (2 : ℝ) ^ q) :=
      mul_le_mul_of_nonneg_left htot (by positivity)
    _ ≤ (n : ℝ) ^ c * (10 / ((n : ℝ) ^ (c + 1) * (n : ℝ))) := by
      gcongr
    _ = 10 / ((n : ℝ) ^ 2) := by
      rw [pow_succ, sq]; field_simp [hn_pos.ne']
    _ ≤ 10 / (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      refine div_le_div_of_nonneg_left (by norm_num) hn_pos
        (by rw [sq]; exact le_mul_of_one_le_left hn_pos.le hn1)
    _ < (γ : ℝ) := h10_lt

/-- **Theorem `thm:acqnc`** (`main.tex` L595):
An `ε`-approximate state `2`-design on `n` qubits with `ε n = 2^{-log^{ω(1)} n}` is a **PRS**
against `AC⁰ ∘ QNC⁰` circuits with no ancillae (`H.inputReg = Finset.univ`). -/
theorem isPRS_of_approxStateDesign_ac0_qnc_noAncilla
    (E : (n : ℕ) → StateEnsemble n) (ε : ℕ → ℝ) (hε_nonneg : ∀ n, 0 ≤ ε n)
    (hε_super : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, ε n ≤ (2 : ℝ) ^ (-(((Nat.log 2 n + 2 : ℕ) : ℝ) ^ C)))
    (hE : ∀ n, IsApproxStateDesign (E n) 2 (ε n))
    (dQ dC : ℕ) (s m : ℕ → ℕ)
    (hs : Cslib.PolynomiallyBounded s) (hm : Cslib.PolynomiallyBounded m) :
    IsPRS E fun n t =>
      {D : QuantumDistinguisher n t |
        ∃ (m₀ : ℕ) (H : HybridCircuit m₀ dQ) (eI : Fin (t * n) ≃ {i : Fin m₀ // i ∈ H.inputReg}),
          m₀ ≤ m n ∧
          H.inputReg = Finset.univ ∧
          H.classical.size ≤ s n ∧
          H.classical.FanInAtMost (s n) ∧
          H.classical.depth ≤ dC ∧
          D = hybridDistinguisher H eI} := by
  have hmain := isPRS_of_approxStateDesign_ac0_qnc_polylogAncilla E ε hε_nonneg hε_super hE
    dQ dC 0 s m hs hm
  rw [isPRS_iff] at hmain ⊢
  intro t ht Cmem hCmem
  refine hmain t ht Cmem fun n => ?_
  obtain ⟨m₀, H, eI, hm₀, huniv, hsize, hfan, hdC, hDeq⟩ := hCmem n
  refine ⟨m₀, H, eI, hm₀, ?_, hsize, hfan, hdC, hDeq⟩
  simp [huniv]

/-- **Corollary `col:acqnc`** (`main.tex` L660):
An exact state `2`-design (`ε = 0`) on `n` qubits is a **PRS** against `AC⁰ ∘ QNC⁰` circuits with
`a n = n / log^{ω(1)} n` ancillae (formalized as
`∀ B, ∃ N, ∀ n ≥ N, a n * (Nat.log 2 n + 2) ^ B ≤ n`). -/
theorem isPRS_of_exactStateDesign_ac0_qnc_sublinearAncilla
    (E : (n : ℕ) → StateEnsemble n) (hE : ∀ n, IsApproxStateDesign (E n) 2 0)
    (dQ dC : ℕ) (s m a : ℕ → ℕ)
    (hs : Cslib.PolynomiallyBounded s) (hm : Cslib.PolynomiallyBounded m)
    (ha_sub : ∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, a n * (Nat.log 2 n + 2) ^ B ≤ n) :
    IsPRS E (ac0QncDistinguishers dQ dC s m a) := by
  rw [isPRS_iff]
  intro t _ Cmem hCmem
  obtain ⟨cs, ds, hsb⟩ := Cslib.polynomiallyBounded_iff_le.mp hs
  obtain ⟨cm, dm, hmb⟩ := Cslib.polynomiallyBounded_iff_le.mp hm
  choose m₀ H eI hm₀ ha_le hsize hfan hdC hDeq using hCmem
  refine (Cslib.Crypto.negligible_iff _).mpr fun c γ hγ => ?_
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := NNReal.coe_pos.mpr hγ
  let B_m : ℕ := cm + dm + 4
  obtain ⟨P, hP⟩ : ∃ x : ℕ, x = (2048 * (cs + ds + 4)) ^ (3 * dC + 8) := ⟨_, rfl⟩
  have hP_pos : 1 ≤ P := by rw [hP]; exact Nat.one_le_pow _ _ (by omega)
  obtain ⟨C_1, hC_1⟩ : ∃ x : ℕ, x = 2 ^ dQ * P * (B_m + 4) := ⟨_, rfl⟩
  let B_a : ℕ := 3 * dC + 10
  obtain ⟨N_a, hN_a⟩ := ha_sub B_a
  obtain ⟨N_log, hN_log⟩ := polylog_pow_le_self_eventually (B_a + 2)
  obtain ⟨N_gam, hN_gam⟩ := exists_nat_gt (12 / (γ : ℝ) + 4)
  obtain ⟨N_L, hN_L⟩ : ∃ x : ℕ, x = 2 ^ (16 * C_1 * (2 ^ dQ + 2 * c + 16) + 16) := ⟨_, rfl⟩
  refine ⟨max N_a (max N_log (max N_gam N_L)), fun n hn => ?_⟩
  have hn_a : N_a ≤ n := le_trans (le_max_left _ _) hn
  have hn_log : N_log ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn_gam : N_gam ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hn_L : N_L ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  set L : ℕ := Nat.log 2 n + 2
  have hL_ge : 16 * C_1 * (2 ^ dQ + 2 * c + 16) + 16 ≤ L := by
    have hNL : 1 ≤ N_L := by rw [hN_L]; exact Nat.one_le_two_pow
    have hlog : 16 * C_1 * (2 ^ dQ + 2 * c + 16) + 16 ≤ Nat.log 2 n :=
      (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (hN_L ▸ hn_L)
    omega
  set q : ℕ := (c + 3) * L
  set r : ℕ := 2 ^ dQ * (H n).inputRegᶜ.card
  set k : ℕ := ac0FoolingK (s n) dC r q
  set K : ℕ := 2 ^ dQ * k
  set δ : ℝ := ((2 : ℝ) ^ (n / 4))⁻¹
  have hδ_pos : 0 < δ := by positivity
  -- Show `K * (B_m + 3) * L + q ≤ n / 8`!
  have hclog : Nat.clog 2 (s n + 2) + 1 ≤ (cs + ds + 4) * L :=
    clog_add_two_le_of_poly_bound (hsb n)
  have hKL_le : K * (B_m + 3) * L + q ≤ n / 8 := by
    have hbase : 2048 * (Nat.clog 2 (s n + 2) + 1) ≤ (2048 * (cs + ds + 4)) * L := by
      have := Nat.mul_le_mul_left 2048 hclog; linarith
    have hpow : (2048 * (Nat.clog 2 (s n + 2) + 1)) ^ (3 * dC + 8) ≤ P * L ^ (3 * dC + 8) := by
      rw [hP, ← mul_pow]; exact Nat.pow_le_pow_left hbase _
    have hKL1 : K * (B_m + 3) * L ≤ C_1 * (r + q + 7) * L ^ (3 * dC + 9) := by
      have hK_bd : K ≤ 2 ^ dQ * (r + q + 7) * (P * L ^ (3 * dC + 8)) := by
        calc
          K = 2 ^ dQ * ((r + q + 7) * (2048 * (Nat.clog 2 (s n + 2) + 1)) ^ (3 * dC + 8)) := rfl
          _ ≤ 2 ^ dQ * ((r + q + 7) * (P * L ^ (3 * dC + 8))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)
          _ = 2 ^ dQ * (r + q + 7) * (P * L ^ (3 * dC + 8)) := by ring
      calc
        K * (B_m + 3) * L
            ≤ (2 ^ dQ * (r + q + 7) * (P * L ^ (3 * dC + 8))) * (B_m + 4) * L :=
          Nat.mul_le_mul_right L (Nat.mul_le_mul hK_bd (by omega))
        _ = C_1 * (r + q + 7) * (L ^ (3 * dC + 8) * L) := by rw [hC_1]; ring
        _ = C_1 * (r + q + 7) * L ^ (3 * dC + 9) := by rw [← pow_succ]
    have h16_a : 16 * (C_1 * r * L ^ (3 * dC + 9)) ≤ n := by
      have h2d : 16 * C_1 * 2 ^ dQ ≤ L :=
        le_trans (Nat.mul_le_mul_left (16 * C_1) (by omega : 2 ^ dQ ≤ 2 ^ dQ + 2 * c + 16))
          (by omega)
      calc
        16 * (C_1 * r * L ^ (3 * dC + 9))
            ≤ 16 * (C_1 * (2 ^ dQ * a n) * L ^ (3 * dC + 9)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
            (Nat.mul_le_mul_left _ (ha_le n))))
        _ = a n * ((16 * C_1 * 2 ^ dQ) * L ^ (3 * dC + 9)) := by ring
        _ ≤ a n * (L * L ^ (3 * dC + 9)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2d)
        _ = a n * L ^ B_a := by dsimp only [B_a]; rw [← pow_succ']
        _ ≤ n := hN_a n hn_a
    have h16_q : 16 * (C_1 * (q + 7) * L ^ (3 * dC + 9) + q) ≤ n := by
      have hL_pos : 1 ≤ L ^ (3 * dC + 9) := Nat.one_le_pow _ _ (by omega)
      have hq7 : q + 7 ≤ (c + 10) * L := by
        calc
          q + 7 = (c + 3) * L + 7 := rfl
          _ ≤ (c + 3) * L + 7 * L := Nat.add_le_add_left (Nat.le_mul_of_pos_right 7 (by omega)) _
          _ = (c + 10) * L := by ring
      have hC1_pos : 1 ≤ C_1 := by
        rw [hC_1]
        have h1 : 1 ≤ 2 ^ dQ := Nat.one_le_two_pow
        have h3 : 1 ≤ B_m + 4 := by omega
        exact Nat.mul_pos (Nat.mul_pos h1 hP_pos) h3
      have hcoeff : 16 * (C_1 * (c + 10) + (c + 3)) ≤ L := by
        have h3 : c + 3 ≤ C_1 * (c + 3) := Nat.le_mul_of_pos_left _ hC1_pos
        have h1 : C_1 * (c + 10) + (c + 3) ≤ C_1 * (2 ^ dQ + 2 * c + 16) := by
          calc
            C_1 * (c + 10) + (c + 3) ≤ C_1 * (c + 10) + C_1 * (c + 3) := Nat.add_le_add_left h3 _
            _ = C_1 * (2 * c + 13) := by ring
            _ ≤ C_1 * (2 ^ dQ + 2 * c + 16) := Nat.mul_le_mul_left _
              (Nat.le_trans (by omega : 2 * c + 13 ≤ 2 * c + 16)
                (by rw [add_assoc]; exact Nat.le_add_left _ _))
        have h16 := Nat.mul_le_mul_left 16 h1
        rw [← mul_assoc] at h16
        omega
      calc
        16 * (C_1 * (q + 7) * L ^ (3 * dC + 9) + q)
            ≤ 16 * (C_1 * ((c + 10) * L) * L ^ (3 * dC + 9) + (c + 3) * L * L ^ (3 * dC + 9)) := by
          refine Nat.mul_le_mul_left 16 (Nat.add_le_add
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq7))
            (by dsimp only [q]; exact Nat.le_mul_of_pos_right _ hL_pos))
        _ = (16 * (C_1 * (c + 10) + (c + 3))) * (L * L ^ (3 * dC + 9)) := by ring
        _ ≤ L * (L * L ^ (3 * dC + 9)) := Nat.mul_le_mul_right _ hcoeff
        _ ≤ L ^ (B_a + 2) := by
          have : L * (L * L ^ (3 * dC + 9)) = L ^ (B_a + 1) := by
            dsimp only [B_a]; rw [← pow_succ', ← pow_succ']
          rw [this]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ n := hN_log n hn_log
    have h16_tot : 16 * (K * (B_m + 3) * L + q) ≤ 2 * n := by
      have h1 := Nat.mul_le_mul_left 16 (Nat.add_le_add_right hKL1 q)
      have h2 : 16 * (C_1 * (r + q + 7) * L ^ (3 * dC + 9) + q) =
          16 * (C_1 * r * L ^ (3 * dC + 9)) + 16 * (C_1 * (q + 7) * L ^ (3 * dC + 9) + q) := by
        ring
      omega
    omega
  -- Bound `m₀ n ≤ 2 ^ (B_m * L)`.
  have hm₀_le : (m₀ n : ℝ) ≤ (2 : ℝ) ^ (B_m * L) := by
    have h1 : m₀ n ≤ cm * (n + 1) ^ dm := (hm₀ n).trans (hmb n)
    have h2 : n + 1 ≤ 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h3 : cm ≤ 2 ^ cm := (Nat.lt_two_pow_self (n := cm)).le
    have hbm : cm + dm * (Nat.log 2 n + 1) ≤ B_m * L := by
      dsimp only [B_m, L]
      calc
        cm + dm * (Nat.log 2 n + 1)
            ≤ cm * (Nat.log 2 n + 2) + dm * (Nat.log 2 n + 2) :=
          Nat.add_le_add (Nat.le_mul_of_pos_right cm (by omega))
            (Nat.mul_le_mul_left dm (by omega))
        _ = (cm + dm) * (Nat.log 2 n + 2) := (add_mul _ _ _).symm
        _ ≤ (cm + dm + 4) * (Nat.log 2 n + 2) := Nat.mul_le_mul_right _ (by omega)
    have hnat : m₀ n ≤ 2 ^ (B_m * L) := by
      calc
        m₀ n ≤ 2 ^ cm * (2 ^ (Nat.log 2 n + 1)) ^ dm :=
          h1.trans (Nat.mul_le_mul h3 (Nat.pow_le_pow_left h2 dm))
        _ = 2 ^ (cm + dm * (Nat.log 2 n + 1)) := by rw [← pow_mul, ← pow_add, mul_comm dm]
        _ ≤ 2 ^ (B_m * L) := Nat.pow_le_pow_right (by norm_num) hbm
    exact_mod_cast hnat
  have hn_ge32 : 32 ≤ n := by
    have h32 : 32 ≤ N_L := by
      rw [hN_L]
      have : 2 ^ 5 ≤ 2 ^ (16 * C_1 * (2 ^ dQ + 2 * c + 16) + 16) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this
    omega
  have hterm2 : 4 * (m₀ n : ℝ) ^ k * δ ≤ 4 / (2 : ℝ) ^ q := by
    have hk_le_K : k ≤ K := Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero (by positivity))
    have hexp : k * B_m * L + q ≤ n / 4 := by
      have : k * B_m * L ≤ K * (B_m + 3) * L :=
        Nat.mul_le_mul_right L (Nat.mul_le_mul hk_le_K (by omega))
      omega
    have hmk : (m₀ n : ℝ) ^ k ≤ (2 : ℝ) ^ (k * B_m * L) := by
      calc
        (m₀ n : ℝ) ^ k ≤ ((2 : ℝ) ^ (B_m * L)) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hm₀_le k
        _ = (2 : ℝ) ^ (k * B_m * L) := by rw [← pow_mul]; congr 1; ring
    have hpos1 : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (n / 4) := by positivity
    have hpow_le : (2 : ℝ) ^ (k * B_m * L) * (2 : ℝ) ^ q ≤ (2 : ℝ) ^ (n / 4) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hexp
    calc
      4 * (m₀ n : ℝ) ^ k * δ ≤ 4 * (2 : ℝ) ^ (k * B_m * L) * ((2 : ℝ) ^ (n / 4))⁻¹ := by gcongr
      _ ≤ 4 / (2 : ℝ) ^ q := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ hpos2 hpos1]
        have h4 := mul_le_mul_of_nonneg_left hpow_le (by norm_num : (0 : ℝ) ≤ 4)
        linarith
  have hterm3 : 2 * ((n : ℝ) ^ K * (K : ℝ) * (2 : ℝ) ^ K *
      Real.sqrt (0 + ((2 : ℝ) ^ n)⁻¹) / δ) ≤ 4 / (2 : ℝ) ^ q := by
    have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ L := by
      have : n ≤ 2 ^ (Nat.log 2 n + 1) := (Nat.lt_pow_succ_log_self (by norm_num) n).le
      exact_mod_cast this.trans (Nat.pow_le_pow_right (by norm_num) (by dsimp only [L]; omega))
    have hK2 : (K : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast (Nat.lt_two_pow_self (n := K)).le
    have hsqrt_le : Real.sqrt (0 + ((2 : ℝ) ^ n)⁻¹) ≤ ((2 : ℝ) ^ (n / 2))⁻¹ := by
      rw [zero_add, Real.sqrt_inv]
      refine inv_anti₀ (by positivity) ?_
      have hsq : ((2 : ℝ) ^ (n / 2)) ^ 2 ≤ (2 : ℝ) ^ n := by
        rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      exact Real.le_sqrt_of_sq_le hsq
    have hexp : K * L + K + K + n / 4 + q ≤ n / 2 := by
      have hKL : K ≤ K * L := Nat.le_mul_of_pos_right K (by omega)
      have h1 : K * L + K + K ≤ K * (B_m + 3) * L := by
        calc
          K * L + K + K ≤ K * L + K * L + K * L :=
            Nat.add_le_add (Nat.add_le_add le_rfl hKL) hKL
          _ = K * 3 * L := by ring
          _ ≤ K * (B_m + 3) * L := Nat.mul_le_mul_right L (Nat.mul_le_mul_left K (by omega))
      omega
    have hpos_n2 : (0 : ℝ) < (2 : ℝ) ^ (n / 2) := by positivity
    have hpos_q : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
    have hpow_le : (2 : ℝ) ^ (K * L + K + K + n / 4) * (2 : ℝ) ^ q ≤ (2 : ℝ) ^ (n / 2) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hexp
    calc
      2 * ((n : ℝ) ^ K * (K : ℝ) * (2 : ℝ) ^ K * Real.sqrt (0 + ((2 : ℝ) ^ n)⁻¹) / δ)
          = 2 * ((n : ℝ) ^ K * (K : ℝ) * (2 : ℝ) ^ K * (2 : ℝ) ^ (n / 4) *
              Real.sqrt (0 + ((2 : ℝ) ^ n)⁻¹)) := by
            dsimp only [δ]; rw [div_inv_eq_mul]; ring
      _ ≤ 2 * (((2 : ℝ) ^ L) ^ K * (2 : ℝ) ^ K * (2 : ℝ) ^ K * (2 : ℝ) ^ (n / 4) *
            ((2 : ℝ) ^ (n / 2))⁻¹) := by gcongr
      _ = 2 * ((2 : ℝ) ^ (K * L + K + K + n / 4) / (2 : ℝ) ^ (n / 2)) := by
          rw [← pow_mul, mul_comm L K, ← pow_add, ← pow_add, ← pow_add, div_eq_mul_inv]
      _ ≤ 2 * (1 / (2 : ℝ) ^ q) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [div_le_div_iff₀ hpos_n2 hpos_q, one_mul]; exact hpow_le
      _ ≤ 4 / (2 : ℝ) ^ q := by
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right (by norm_num) hpos_q.le
  have hbound := tvDist_hybridDistinguisher_approxStateDesign_le (q := q) (le_refl 0) (hE n) (H n)
    (hsize n) (hfan n) (hdC n) (eI n) hδ_pos
  have hrew : tvDist ((Cmem n).run ((E n).moment (t n)) (isDensityMatrix_moment (E n) (t n)))
        ((Cmem n).run (haarStateMoment n (t n)) (isDensityMatrix_haarStateMoment n (t n))) =
      tvDist ((hybridDistinguisher (H n) (eI n)).run ((E n).moment (t n))
          (isDensityMatrix_moment (E n) (t n)))
        ((hybridDistinguisher (H n) (eI n)).run (haarStateMoment n (t n))
          (isDensityMatrix_haarStateMoment n (t n))) := by
    generalize hC : Cmem n = D₀
    rw [hDeq n] at hC
    subst hC
    rfl
  change (n : ℝ) ^ c * tvDist _ _ < (γ : ℝ)
  rw [hrew]
  have htot : tvDist ((hybridDistinguisher (H n) (eI n)).run ((E n).moment (t n))
        (isDensityMatrix_moment (E n) (t n)))
      ((hybridDistinguisher (H n) (eI n)).run (haarStateMoment n (t n))
        (isDensityMatrix_haarStateMoment n (t n))) ≤ 10 / (2 : ℝ) ^ q := by
    have hsum : 2 / (2 : ℝ) ^ q + 4 / (2 : ℝ) ^ q + 4 / (2 : ℝ) ^ q = 10 / (2 : ℝ) ^ q := by ring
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
  have h10_lt : 10 / (n : ℝ) < (γ : ℝ) := by
    have hn_gt : 12 / (γ : ℝ) < (n : ℝ) := by
      have : (N_gam : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_gam
      linarith
    rw [div_lt_iff₀ hn_pos]
    have h1 := (div_lt_iff₀ hγ_pos).mp hn_gt
    linarith
  calc
    (n : ℝ) ^ c * tvDist _ _ ≤ (n : ℝ) ^ c * (10 / (2 : ℝ) ^ q) :=
      mul_le_mul_of_nonneg_left htot (by positivity)
    _ ≤ (n : ℝ) ^ c * (10 / ((n : ℝ) ^ (c + 1) * (n : ℝ))) := by gcongr
    _ = 10 / ((n : ℝ) ^ 2) := by rw [pow_succ, sq]; field_simp [hn_pos.ne']
    _ ≤ 10 / (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      refine div_le_div_of_nonneg_left (by norm_num) hn_pos
        (by rw [sq]; exact le_mul_of_one_le_left hn_pos.le hn1)
    _ < (γ : ℝ) := h10_lt

end Papers.arxiv_2507_18796
