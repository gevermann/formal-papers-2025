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
public import Papers.arxiv_2507_18796.PageConcentration
import CslibFrontier.Probability.SmallBias.AlmostIndependent
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Unconditional pseudorandom states against `QNC` circuits (`thm:prs`, `thm:qnc_multiout`)

This module combines reduced-state concentration (`PageConcentration.lean`) with backward
lightcone contraction (`Lightcone.lean`) to prove **Theorem `thm:prs`** (single-bit output `QNC`
distinguishers) and **Corollary `thm:qnc_multiout`** (multi-bit output `QNC` distinguishers) of
`arXiv:2507.18796`.

## Main definitions

* `Papers.arxiv_2507_18796.qncDistinguisher`: `QNC` distinguishing channel on `t` copies of an
  `n`-qubit state with arbitrary ancillae and output qubit subset `O`.

## Main results

* `Papers.arxiv_2507_18796.tvDist_qncDistinguisher_approxStateDesign_le`: quantitative TV bound.
* `Papers.arxiv_2507_18796.isPRS_of_approxStateDesign_qnc_singleOut`: **Theorem `thm:prs`**.
* `Papers.arxiv_2507_18796.isPRS_of_approxStateDesign_qnc_multiOut`:
  **Corollary `thm:qnc_multiout`**.

## References

* S. Ghosh, S. Subramanian, W. Zhan, *Unconditional Pseudorandomness against Shallow Quantum
  Circuits*, arXiv:2507.18796.
-/

public section

namespace Papers.arxiv_2507_18796

open Matrix Finset MeasureTheory
open scoped Kronecker ComplexOrder MatrixOrder ENNReal BigOperators

/-! ### `QNC` distinguishers and Theorems `thm:prs` & `thm:qnc_multiout` -/

private theorem isDensityMatrix_reindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) {ρ : Matrix α α ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    Cslib.Quantum.IsDensityMatrix (Matrix.reindex e e ρ) :=
  ⟨hρ.posSemidef.submatrix _, (trace_reindex e ρ).trans hρ.trace_eq_one⟩

private theorem isDensityMatrix_qncOutputState {m d : ℕ} (C : LayeredQNC m d)
    (I O : Finset (Fin m))
    {ρ_in : Matrix ({i : Fin m // i ∈ I} → Bool) ({i : Fin m // i ∈ I} → Bool) ℂ}
    {ρ_anc : Matrix ({i : Fin m // i ∉ I} → Bool) ({i : Fin m // i ∉ I} → Bool) ℂ}
    (h_in : Cslib.Quantum.IsDensityMatrix ρ_in)
    (h_anc : Cslib.Quantum.IsDensityMatrix ρ_anc) :
    Cslib.Quantum.IsDensityMatrix (qncOutputState C I O ρ_in ρ_anc) := by
  rw [qncOutputState_eq]
  exact isDensityMatrix_reducedState O
    ((isDensityMatrix_embedInputAncilla I h_in h_anc).conj_unitary C.unitary.2)

/-- A layered `QNC` circuit `C` of depth `d` on `m` qubits reading `t` copies of an `n`-qubit state
on register `I` (of size `t * n`), initialized with ancilla state `ρ_anc` on `Iᶜ`, and measuring
output register `O`. -/
noncomputable def qncDistinguisher {n t m d : ℕ} (C : LayeredQNC m d)
    (I O : Finset (Fin m)) (eI : Fin (t * n) ≃ {i : Fin m // i ∈ I})
    (ρ_anc : Matrix ({i : Fin m // i ∉ I} → Bool) ({i : Fin m // i ∉ I} → Bool) ℂ)
    (h_anc : Cslib.Quantum.IsDensityMatrix ρ_anc) : QuantumDistinguisher n t where
  Out := {i : Fin m // i ∈ O} → Bool
  run ρ hρ :=
    let eBits : (Fin t → Fin n → Bool) ≃ ({i : Fin m // i ∈ I} → Bool) :=
      (copyQubitsEquiv t n).trans (Equiv.arrowCongr eI (Equiv.refl Bool))
    let ρI := Matrix.reindex eBits eBits ρ
    have hρI : Cslib.Quantum.IsDensityMatrix ρI :=
      ⟨hρ.posSemidef.submatrix _, by rw [trace_reindex, hρ.trace_eq_one]⟩
    qncOutputDist C I O ρI ρ_anc hρI h_anc

/-- Quantitative distinguishing bound for any `LayeredQNC` distinguisher of depth `d` and `|O|`
output qubits between an `ε`-approximate state `2`-design `E` and Haar random states:
for every `δ > 0`, letting `k = 2^d · |O|`,
`tvDist(C(E^{(t)}), C(Haar^{(t)})) ≤ δ + 2 · n^k · k · 2^k · √(ε + 2⁻ⁿ) / δ`. -/
theorem tvDist_qncDistinguisher_approxStateDesign_le {n t m d : ℕ}
    {E : StateEnsemble n} {ε : ℝ} (hε : 0 ≤ ε) (hE : IsApproxStateDesign E 2 ε)
    (C : LayeredQNC m d) (I O : Finset (Fin m)) (eI : Fin (t * n) ≃ {i : Fin m // i ∈ I})
    (ρ_anc : Matrix ({i : Fin m // i ∉ I} → Bool) ({i : Fin m // i ∉ I} → Bool) ℂ)
    (h_anc : Cslib.Quantum.IsDensityMatrix ρ_anc) {δ : ℝ} (hδ : 0 < δ) :
    let D := qncDistinguisher C I O eI ρ_anc h_anc
    let k := 2 ^ d * O.card
    tvDist (D.run (E.moment t) (isDensityMatrix_moment E t))
        (D.run (haarStateMoment n t) (isDensityMatrix_haarStateMoment n t)) ≤
      δ + 2 * ((n : ℝ) ^ k * (k : ℝ) * (2 : ℝ) ^ k * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) / δ) := by
  classical
  intro D k
  let eBits : (Fin t → Fin n → Bool) ≃ ({i : Fin m // i ∈ I} → Bool) :=
    (copyQubitsEquiv t n).trans (Equiv.arrowCongr eI (Equiv.refl Bool))
  let eIn : (Fin (t * n) → Bool) ≃ ({i : Fin m // i ∈ I} → Bool) :=
    Equiv.arrowCongr eI (Equiv.refl Bool)
  -- Key output state difference via triangle inequality through maximally mixed input `maxMixed`.
  have hstep_single : ∀ (ψ : Cslib.Quantum.Qubits n), ‖ψ‖ = 1 →
      let ρψ := Matrix.reindex eBits eBits (tensorPowMatrix t (Cslib.Quantum.pureState ψ))
      (qncOutputState C I O ρψ ρ_anc -
        qncOutputState C I O (maxMixed _) ρ_anc).traceNorm ≤
      (reducedState ((C.backLightcone O ∩ I).preimage (fun w => (eI w).1)
          (fun _ _ _ _ h => eI.injective (Subtype.ext h)))
        (copyPureState t n ψ) -
        maxMixed _).traceNorm := by
    intro ψ hψ ρψ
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
    -- Identify `reducedState (backLightcone O ∩ I) (embedInputAncilla I (ρψ - maxMixed) maxMixed)`
    -- with `reducedState A (copyPureState t n ψ) - maxMixed` via `eI`.
    let A : Finset (Fin (t * n)) :=
      (C.backLightcone O ∩ I).preimage (fun w => (eI w).1)
        (fun _ _ _ _ h => eI.injective (Subtype.ext h))
    let eA : {i : Fin m // i ∈ C.backLightcone O ∩ I} ≃ {w : Fin (t * n) // w ∈ A} :=
      { toFun := fun ⟨i, hi⟩ =>
          ⟨eI.symm ⟨i, (Finset.mem_inter.mp hi).2⟩,
            Finset.mem_preimage.mpr (by
              have hval : (eI (eI.symm ⟨i, (Finset.mem_inter.mp hi).2⟩)).1 = i :=
                congrArg Subtype.val (eI.apply_symm_apply _)
              rwa [hval])⟩
        invFun := fun ⟨w, hw⟩ =>
          ⟨(eI w).1, (Finset.mem_preimage (f := fun w => (eI w).1)).mp hw⟩
        left_inv := fun ⟨i, hi⟩ => by ext; simp
        right_inv := fun ⟨w, hw⟩ => by ext; simp }
    let eABits : ({i : Fin m // i ∈ C.backLightcone O ∩ I} → Bool) ≃
        ({w : Fin (t * n) // w ∈ A} → Bool) :=
      Equiv.arrowCongr eA (Equiv.refl Bool)
    have hre_eq : Matrix.reindex eABits eABits
        (reducedState (C.backLightcone O ∩ I)
          (embedInputAncilla I (ρψ - maxMixed _) (maxMixed _))) =
        reducedState A (copyPureState t n ψ) - maxMixed ({w : Fin (t * n) // w ∈ A} → Bool) := by
      let eC : ({i : Fin m // i ∉ C.backLightcone O ∩ I} → Bool) ≃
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
                rw [hval] at h1
                exact hi h1⟩
            else v ⟨i, h⟩
          left_inv := fun f => by
            ext ⟨i, hi⟩
            dsimp only
            split_ifs with h
            · simp
            · rfl
          right_inv := fun ⟨u, v⟩ => by
            ext ⟨w, hw⟩
            · simp [(eI w).2]
            · simp [hw] }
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
            have hmemA : eI.symm ⟨i, hi⟩ ∈ A :=
              Finset.mem_preimage.mpr (by
                have hval : (eI (eI.symm ⟨i, hi⟩)).1 = i :=
                  congrArg Subtype.val (eI.apply_symm_apply _)
                rwa [hval])
            simp [eABits, eA, eIn, hmem, hmemA]
          · have hnot : i ∉ C.backLightcone O ∩ I := fun h => hB (Finset.mem_inter.mp h).1
            have hnotA : eI.symm ⟨i, hi⟩ ∉ A := fun h => by
              have h1 := (Finset.mem_preimage (f := fun w => (eI w).1)).mp h
              have hval : (eI (eI.symm ⟨i, hi⟩)).1 = i :=
                congrArg Subtype.val (eI.apply_symm_apply _)
              rw [hval] at h1
              exact hnot h1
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
  -- Now bound `‖qncOutputState(E.moment) - qncOutputState(maxMixed)‖₁` and same for Haar.
  have hA_card : ((C.backLightcone O ∩ I).preimage (fun w => (eI w).1)
      (fun _ _ _ _ h => eI.injective (Subtype.ext h))).card ≤ k := by
    calc
      ((C.backLightcone O ∩ I).preimage (fun w => (eI w).1)
          (fun _ _ _ _ h => eI.injective (Subtype.ext h))).card
          ≤ (C.backLightcone O ∩ I).card :=
        Finset.card_le_card_of_injOn (fun w => (eI w).1)
          (fun w hw => (Finset.mem_preimage (f := fun w => (eI w).1)).mp hw)
          (fun _ _ _ _ h => eI.injective (Subtype.ext h))
      _ ≤ (C.backLightcone O).card := Finset.card_le_card Finset.inter_subset_left
      _ ≤ 2 ^ d * O.card := C.card_backLightcone_le O
  let A0 : Finset (Fin (t * n)) :=
    (C.backLightcone O ∩ I).preimage (fun w => (eI w).1)
      (fun _ _ _ _ h => eI.injective (Subtype.ext h))
  have htv_le : tvDist (D.run (E.moment t) (isDensityMatrix_moment E t))
        (D.run (haarStateMoment n t) (isDensityMatrix_haarStateMoment n t)) ≤
      (1 / 2 : ℝ) * (qncOutputState C I O (Matrix.reindex eBits eBits (E.moment t)) ρ_anc -
        qncOutputState C I O (maxMixed _) ρ_anc).traceNorm +
      (1 / 2 : ℝ) * (qncOutputState C I O (Matrix.reindex eBits eBits (haarStateMoment n t)) ρ_anc -
        qncOutputState C I O (maxMixed _) ρ_anc).traceNorm := by
    simp only [D, qncDistinguisher, qncOutputDist_eq]
    have h1 := tvDist_measureDensity_le_traceDistance
      (isDensityMatrix_qncOutputState C I O
        (isDensityMatrix_reindex eBits (isDensityMatrix_moment E t)) h_anc)
      (isDensityMatrix_qncOutputState C I O
        (isDensityMatrix_reindex eBits (isDensityMatrix_haarStateMoment n t)) h_anc)
    refine h1.trans ?_
    rw [Cslib.Quantum.traceDistance]
    have hsub : qncOutputState C I O (Matrix.reindex eBits eBits (E.moment t)) ρ_anc -
        qncOutputState C I O (Matrix.reindex eBits eBits (haarStateMoment n t)) ρ_anc =
        (qncOutputState C I O (Matrix.reindex eBits eBits (E.moment t)) ρ_anc -
          qncOutputState C I O (maxMixed _) ρ_anc) +
        (qncOutputState C I O (maxMixed _) ρ_anc -
          qncOutputState C I O (Matrix.reindex eBits eBits (haarStateMoment n t)) ρ_anc) := by abel
    rw [hsub]
    have htri := Matrix.traceNorm_add_le
      (qncOutputState C I O (Matrix.reindex eBits eBits (E.moment t)) ρ_anc -
        qncOutputState C I O (maxMixed _) ρ_anc)
      (qncOutputState C I O (maxMixed _) ρ_anc -
        qncOutputState C I O (Matrix.reindex eBits eBits (haarStateMoment n t)) ρ_anc)
    have hneg : (qncOutputState C I O (maxMixed _) ρ_anc -
          qncOutputState C I O (Matrix.reindex eBits eBits (haarStateMoment n t)) ρ_anc).traceNorm =
        (qncOutputState C I O (Matrix.reindex eBits eBits (haarStateMoment n t)) ρ_anc -
          qncOutputState C I O (maxMixed _) ρ_anc).traceNorm := by
      have h : qncOutputState C I O (maxMixed _) ρ_anc -
          qncOutputState C I O (Matrix.reindex eBits eBits (haarStateMoment n t)) ρ_anc =
          (-1 : ℂ) • (qncOutputState C I O
              (Matrix.reindex eBits eBits (haarStateMoment n t)) ρ_anc -
            qncOutputState C I O (maxMixed _) ρ_anc) := by ext i j; simp
      rw [h, Matrix.traceNorm_smul]; simp
    linarith
  -- Bound the design part by `δ + 2 * prob_bad_design` via convexity of trace norm.
  have hsum1 : ∑ i : E.Index, (E.weight i).toReal = 1 := by
    have h := E.weight.tsum_coe; rw [tsum_fintype] at h
    have h' := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_sum (fun i _ => PMF.apply_ne_top E.weight i), ENNReal.toReal_one] at h'
  have hdesign_part : (qncOutputState C I O (Matrix.reindex eBits eBits (E.moment t)) ρ_anc -
        qncOutputState C I O (maxMixed _) ρ_anc).traceNorm ≤
      δ + 2 * ((n : ℝ) ^ k * (k : ℝ) * (2 : ℝ) ^ k * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) / δ) := by
    have hlin : qncOutputState C I O (Matrix.reindex eBits eBits (E.moment t)) ρ_anc -
        qncOutputState C I O (maxMixed _) ρ_anc =
        ∑ i : E.Index, ((E.weight i).toReal : ℂ) •
          (qncOutputState C I O
            (Matrix.reindex eBits eBits (tensorPowMatrix t (Cslib.Quantum.pureState (E.state i))))
            ρ_anc - qncOutputState C I O (maxMixed _) ρ_anc) := by
      ext a₁ a₂
      simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_sub,
        Finset.sum_sub_distrib, qncOutputState_eq, reducedState_apply, Matrix.mul_apply,
        embedInputAncilla_apply, Matrix.reindex_apply, submatrix_apply, StateEnsemble.moment_eq]
      have h1 : (∑ i : E.Index, ((E.weight i).toReal : ℂ)) = 1 := by exact_mod_cast hsum1
      rw [← Finset.sum_mul, h1, one_mul]
      congr 1
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp_rw [Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hlin]
    have htri : (∑ i : E.Index, ((E.weight i).toReal : ℂ) •
          (qncOutputState C I O
            (Matrix.reindex eBits eBits (tensorPowMatrix t (Cslib.Quantum.pureState (E.state i))))
            ρ_anc - qncOutputState C I O (maxMixed _) ρ_anc)).traceNorm ≤
        ∑ i : E.Index, (E.weight i).toReal *
          (qncOutputState C I O
            (Matrix.reindex eBits eBits (tensorPowMatrix t (Cslib.Quantum.pureState (E.state i))))
            ρ_anc - qncOutputState C I O (maxMixed _) ρ_anc).traceNorm := by
      refine (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    refine htri.trans ?_
    let bad := Finset.univ.filter fun i : E.Index =>
      ∃ A : Finset (Fin (t * n)), A.card ≤ k ∧
        δ < (reducedState A (copyPureState t n (E.state i)) -
          maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm
    have hterm : ∀ i : E.Index,
        (E.weight i).toReal *
          (qncOutputState C I O
            (Matrix.reindex eBits eBits (tensorPowMatrix t (Cslib.Quantum.pureState (E.state i))))
            ρ_anc - qncOutputState C I O (maxMixed _) ρ_anc).traceNorm ≤
        (E.weight i).toReal * δ + if i ∈ bad then 2 * (E.weight i).toReal else 0 := fun i => by
      by_cases hi : i ∈ bad
      · simp only [hi, ↓reduceIte]
        have hdm1 : Cslib.Quantum.IsDensityMatrix
            (qncOutputState C I O
              (Matrix.reindex eBits eBits (tensorPowMatrix t (Cslib.Quantum.pureState (E.state i))))
              ρ_anc) := by
          have hdm0 := Cslib.Quantum.isDensityMatrix_pureState (E.norm_eq_one i)
          have hpow : Cslib.Quantum.IsDensityMatrix
              (tensorPowMatrix t (Cslib.Quantum.pureState (E.state i))) := by
            rw [← pureState_tensorPowState]
            refine Cslib.Quantum.isDensityMatrix_pureState ?_
            have hsq : ‖tensorPowState t (E.state i)‖ ^ 2 = 1 := by
              rw [EuclideanSpace.norm_sq_eq]
              simp_rw [tensorPowState_apply, norm_prod, ← Finset.prod_pow]
              rw [← Fintype.prod_sum fun (_ : Fin t) (y : Fin n → Bool) =>
                ‖(E.state i).ofLp y‖ ^ 2]
              refine Finset.prod_eq_one fun _ _ => ?_
              rw [← EuclideanSpace.norm_sq_eq, E.norm_eq_one i, one_pow]
            nlinarith [norm_nonneg (tensorPowState t (E.state i))]
          exact isDensityMatrix_qncOutputState C I O (isDensityMatrix_reindex eBits hpow) h_anc
        have hdm2 : Cslib.Quantum.IsDensityMatrix
            (qncOutputState C I O (maxMixed _) ρ_anc) :=
          isDensityMatrix_qncOutputState C I O (isDensityMatrix_maxMixed _) h_anc
        have hle2 : (qncOutputState C I O
              (Matrix.reindex eBits eBits (tensorPowMatrix t (Cslib.Quantum.pureState (E.state i))))
              ρ_anc - qncOutputState C I O (maxMixed _) ρ_anc).traceNorm ≤ 2 := by
          have hsub' : qncOutputState C I O
              (Matrix.reindex eBits eBits (tensorPowMatrix t (Cslib.Quantum.pureState (E.state i))))
              ρ_anc - qncOutputState C I O (maxMixed _) ρ_anc =
            qncOutputState C I O
              (Matrix.reindex eBits eBits (tensorPowMatrix t (Cslib.Quantum.pureState (E.state i))))
              ρ_anc + (-1 : ℂ) • qncOutputState C I O (maxMixed _) ρ_anc := by
            simp [sub_eq_add_neg]
          rw [hsub']
          refine (Matrix.traceNorm_add_le _ _).trans ?_
          rw [Matrix.traceNorm_smul, norm_neg, norm_one, one_mul,
            traceNorm_eq_one_of_isDensityMatrix hdm1, traceNorm_eq_one_of_isDensityMatrix hdm2]
          norm_num
        have hnon : 0 ≤ (E.weight i).toReal * δ := mul_nonneg ENNReal.toReal_nonneg hδ.le
        nlinarith [mul_le_mul_of_nonneg_left hle2 (ENNReal.toReal_nonneg (a := E.weight i))]
      · simp only [hi, ↓reduceIte, add_zero]
        have hnot : ¬ ∃ A : Finset (Fin (t * n)), A.card ≤ k ∧
            δ < (reducedState A (copyPureState t n (E.state i)) -
              maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm := by
          simpa [bad] using hi
        push Not at hnot
        have hleδ := (hstep_single (E.state i) (E.norm_eq_one i)).trans (hnot A0 hA_card)
        exact mul_le_mul_of_nonneg_left hleδ ENNReal.toReal_nonneg
    calc
      ∑ i : E.Index, (E.weight i).toReal *
          (qncOutputState C I O
            (Matrix.reindex eBits eBits (tensorPowMatrix t (Cslib.Quantum.pureState (E.state i))))
            ρ_anc - qncOutputState C I O (maxMixed _) ρ_anc).traceNorm
          ≤ ∑ i : E.Index, ((E.weight i).toReal * δ +
              if i ∈ bad then 2 * (E.weight i).toReal else 0) :=
        Finset.sum_le_sum fun i _ => hterm i
      _ = δ + 2 * ∑ i ∈ bad, (E.weight i).toReal := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
      _ ≤ δ + 2 * ((n : ℝ) ^ k * (k : ℝ) * (2 : ℝ) ^ k *
            Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) / δ) := by
        gcongr
        exact prob_bad_reducedState_design_le hε hE t k hδ
  -- Similarly bound the Haar part by `δ + 2 * measure_bad_haar ≤ δ + 2 * (same bound)`.
  have hhaar_part : (qncOutputState C I O (Matrix.reindex eBits eBits (haarStateMoment n t)) ρ_anc -
        qncOutputState C I O (maxMixed _) ρ_anc).traceNorm ≤
      δ + 2 * ((n : ℝ) ^ k * (k : ℝ) * (2 : ℝ) ^ k * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) / δ) := by
    have : CompactSpace (Matrix.unitaryGroup (Fin n → Bool) ℂ) :=
      isCompact_iff_compactSpace.mp (isCompact_unitaryGroup (Fin n → Bool))
    have : IsProbabilityMeasure (haarUnitaryMeasure (Fin n → Bool)) :=
      isProbabilityMeasure_haarUnitary (Fin n → Bool)
    let μ := haarUnitaryMeasure (Fin n → Bool)
    let Φ : Matrix.unitaryGroup (Fin n → Bool) ℂ →
        Matrix ({i : Fin m // i ∈ O} → Bool) ({i : Fin m // i ∈ O} → Bool) ℂ := fun U =>
      qncOutputState C I O
        (Matrix.reindex eBits eBits (tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U))))
        ρ_anc - qncOutputState C I O (maxMixed _) ρ_anc
    let M : Matrix ({i : Fin m // i ∈ O} → Bool) ({i : Fin m // i ∈ O} → Bool) ℂ :=
      qncOutputState C I O (Matrix.reindex eBits eBits (haarStateMoment n t)) ρ_anc -
        qncOutputState C I O (maxMixed _) ρ_anc
    -- `M` is the entrywise Haar integral of `Φ U`, so by unitary duality of trace norm
    -- (`M.traceNorm = (Wᴴ * M).trace.re`), `M.traceNorm ≤ ∫ U, (Φ U).traceNorm ∂μ`.
    have hΦ_cont : ∀ a₁ a₂, Continuous fun U => Φ U a₁ a₂ := fun a₁ a₂ => by
      have hc : ∀ z : Fin n → Bool,
          Continuous fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ => (haarState n U).ofLp z := by
        intro z
        have heq : (fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ => (haarState n U).ofLp z) =
            fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
              (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) z (bitZero n) := by
          funext U; simp [haarState_eq, Matrix.mulVec, dotProduct]
        rw [heq]
        exact ((continuous_apply (bitZero n)).comp
          (continuous_apply (A := fun _ : Fin n → Bool => (Fin n → Bool) → ℂ) z)).comp
          continuous_subtype_val
      have hpow : ∀ x y, Continuous fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
          tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U)) x y := fun x y => by
        simp_rw [tensorPowMatrix_apply, Cslib.Quantum.pureState_apply]
        exact continuous_finsetProd _ fun j _ => (hc _).mul (continuous_star.comp (hc _))
      dsimp only [Φ]
      simp only [Matrix.sub_apply, qncOutputState_eq, reducedState_apply, Matrix.mul_apply,
        embedInputAncilla_apply, Matrix.reindex_apply, submatrix_apply]
      refine Continuous.sub ?_ continuous_const
      refine continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun y _ => ?_
      refine Continuous.mul ?_ continuous_const
      refine continuous_finsetSum _ fun x _ => ?_
      exact continuous_const.mul ((hpow _ _).mul continuous_const)
    have hM_eq : ∀ a₁ a₂, M a₁ a₂ = ∫ U, Φ U a₁ a₂ ∂μ := fun a₁ a₂ => by
      have hint_pow : ∀ x y, Integrable (fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
          tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U)) x y) μ := fun x y => by
        have hc : ∀ z : Fin n → Bool,
            Continuous fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ => (haarState n U).ofLp z := by
          intro z
          have heq : (fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ => (haarState n U).ofLp z) =
              fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
                (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) z (bitZero n) := by
            funext U; simp [haarState_eq, Matrix.mulVec, dotProduct]
          rw [heq]
          exact ((continuous_apply (bitZero n)).comp
            (continuous_apply (A := fun _ : Fin n → Bool => (Fin n → Bool) → ℂ) z)).comp
            continuous_subtype_val
        have hcont : Continuous fun U =>
            tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U)) x y := by
          simp_rw [tensorPowMatrix_apply, Cslib.Quantum.pureState_apply]
          exact continuous_finsetProd _ fun j _ => (hc _).mul (continuous_star.comp (hc _))
        exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      dsimp only [M, Φ]
      simp only [Matrix.sub_apply, qncOutputState_eq, reducedState_apply, Matrix.mul_apply,
        embedInputAncilla_apply, Matrix.reindex_apply, submatrix_apply]
      have hint1 : Integrable (fun U =>
          ∑ b, ∑ y, (∑ x, (C.unitary : Matrix _ _ ℂ) ((qubitSplitEquiv O).symm (a₁, b)) x *
            (tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U))
                (eBits.symm (qubitSplitEquiv I x).1) (eBits.symm (qubitSplitEquiv I y).1) *
              ρ_anc (qubitSplitEquiv I x).2 (qubitSplitEquiv I y).2)) *
            (C.unitary : Matrix _ _ ℂ)ᴴ y ((qubitSplitEquiv O).symm (a₂, b))) μ :=
        integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun y _ =>
          (integrable_finsetSum _ fun x _ =>
            ((hint_pow _ _).mul_const _).const_mul _).mul_const _
      rw [integral_sub hint1 (integrable_const _)]
      simp only [integral_const, MeasureTheory.probReal_univ, one_smul]
      congr 1
      rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun y _ =>
        (integrable_finsetSum _ fun x _ => ((hint_pow _ _).mul_const _).const_mul _).mul_const _]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_finsetSum _ fun y _ =>
        (integrable_finsetSum _ fun x _ => ((hint_pow _ _).mul_const _).const_mul _).mul_const _]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [integral_mul_const,
        integral_finsetSum _ fun x _ => ((hint_pow _ _).mul_const _).const_mul _]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [integral_const_mul, integral_mul_const, haarStateMoment_apply]
    -- Use `M.traceNorm = (Wᴴ * M).trace.re` for a unitary `W` (polar decomposition / SVD).
    -- Since `M` is Hermitian, `M = U D Uᴴ`, and `W = U diag(sign D) Uᴴ` is unitary with
    -- `(Wᴴ * M).trace.re = M.traceNorm`.
    have hM_herm : M.IsHermitian := by
      have h1 := (isDensityMatrix_qncOutputState C I O
        (isDensityMatrix_reindex eBits (isDensityMatrix_haarStateMoment n t))
        h_anc).posSemidef.isHermitian
      have h2 := (isDensityMatrix_qncOutputState C I O
        (isDensityMatrix_maxMixed _) h_anc).posSemidef.isHermitian
      exact h1.sub h2
    let Ueig := hM_herm.eigenvectorUnitary
    let Umat : Matrix ({i : Fin m // i ∈ O} → Bool) ({i : Fin m // i ∈ O} → Bool) ℂ := Ueig
    have hU'U : Umatᴴ * Umat = 1 := by
      simpa [Umat, star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp Ueig.2
    have hUU' : Umat * Umatᴴ = 1 := by
      simpa [Umat, star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp Ueig.2
    let sgn : ({i : Fin m // i ∈ O} → Bool) → ℂ := fun a =>
      if 0 ≤ hM_herm.eigenvalues a then 1 else -1
    let W : Matrix ({i : Fin m // i ∈ O} → Bool) ({i : Fin m // i ∈ O} → Bool) ℂ :=
      Umat * diagonal sgn * Umatᴴ
    have hW_unit : W ∈ Matrix.unitaryGroup _ ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose]
      have hdiag : (diagonal sgn)ᴴ * diagonal sgn = 1 := by
        ext a b
        simp only [Matrix.mul_apply, conjTranspose_apply, diagonal_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single a]
        · by_cases hab : a = b
          · subst hab; dsimp only [sgn]; split_ifs <;> simp
          · simp [hab]
        · intro c _ hc; simp [hc]
        · intro h; exact absurd (Finset.mem_univ _) h
      dsimp only [W]
      calc
        (Umat * diagonal sgn * Umatᴴ)ᴴ * (Umat * diagonal sgn * Umatᴴ)
            = Umat * ((diagonal sgn)ᴴ * ((Umatᴴ * Umat) * (diagonal sgn * Umatᴴ))) := by
              rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
              simp only [Matrix.mul_assoc]
        _ = Umat * (((diagonal sgn)ᴴ * diagonal sgn) * Umatᴴ) := by
              rw [hU'U, Matrix.one_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hdiag, Matrix.one_mul, hUU']
    have hM_tn : M.traceNorm = (Wᴴ * M).trace.re := by
      have hM_spec : M = Umat *
          diagonal (fun a => (hM_herm.eigenvalues a : ℂ)) * Umatᴴ := by
        have h : Umatᴴ * M * Umat = diagonal (fun a => (hM_herm.eigenvalues a : ℂ)) := by
          simpa [Umat, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
            hM_herm.conjStarAlgAut_star_eigenvectorUnitary
        calc
          M = (Umat * Umatᴴ) * M * (Umat * Umatᴴ) := by
                rw [hUU', Matrix.one_mul, Matrix.mul_one]
          _ = Umat * (Umatᴴ * M * Umat) * Umatᴴ := by simp only [Matrix.mul_assoc]
          _ = Umat * diagonal (fun a => (hM_herm.eigenvalues a : ℂ)) * Umatᴴ := by rw [h]
      have hWM : (Wᴴ * M).trace.re = ∑ a, |hM_herm.eigenvalues a| := by
        have h1 : Wᴴ * M = Umat *
            ((diagonal sgn)ᴴ * diagonal (fun a => (hM_herm.eigenvalues a : ℂ))) * Umatᴴ := by
          dsimp only [W]
          nth_rw 1 [hM_spec]
          calc
            (Umat * diagonal sgn * Umatᴴ)ᴴ *
                (Umat * diagonal (fun a => (hM_herm.eigenvalues a : ℂ)) * Umatᴴ)
                = Umat * ((diagonal sgn)ᴴ * ((Umatᴴ * Umat) *
                    (diagonal (fun a => (hM_herm.eigenvalues a : ℂ)) * Umatᴴ))) := by
                  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
                  simp only [Matrix.mul_assoc]
            _ = Umat * ((diagonal sgn)ᴴ * diagonal (fun a => (hM_herm.eigenvalues a : ℂ))) *
                  Umatᴴ := by
                  rw [hU'U, Matrix.one_mul]
                  simp only [Matrix.mul_assoc]
        rw [h1, Matrix.trace_mul_cycle, hU'U, Matrix.one_mul,
          Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
          Complex.re_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp only [sgn]
        rw [Pi.star_apply]
        split_ifs with hpos
        · simp [abs_of_nonneg hpos]
        · push Not at hpos; simp [abs_of_neg hpos]
      have hM_abs : M.traceNorm = ∑ a, |hM_herm.eigenvalues a| :=
        hM_herm.traceNorm_eq_sum_abs_eigenvalues
      rw [hM_abs, hWM]
    have hM_le_int : M.traceNorm ≤ ∫ U, (Wᴴ * Φ U).trace.re ∂μ := by
      rw [hM_tn]
      have hint_term : ∀ a b, Integrable (fun U => Wᴴ a b * Φ U b a) μ := fun a b =>
        ((hΦ_cont b a).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).const_mul _
      have hint_tr : Integrable (fun U => (Wᴴ * Φ U).trace) μ := by
        simp only [Matrix.trace, diag_apply, Matrix.mul_apply]
        exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint_term a b
      change Complex.reCLM (Wᴴ * M).trace ≤ ∫ U, Complex.reCLM (Wᴴ * Φ U).trace ∂μ
      rw [Complex.reCLM.integral_comp_comm hint_tr]
      refine le_of_eq ?_
      congr 1
      simp only [Matrix.trace, diag_apply, Matrix.mul_apply]
      rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint_term a b]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum _ fun b _ => hint_term a b]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_const_mul, hM_eq b a]
    -- Bound `(Wᴴ * Φ U).trace.re ≤ (Φ U).traceNorm ≤ δ + 2 * 1_{U ∈ bad}`.
    let bad : Set (Matrix.unitaryGroup (Fin n → Bool) ℂ) :=
      {U | ∃ A : Finset (Fin (t * n)), A.card ≤ k ∧
        δ < (reducedState A (copyPureState t n (haarState n U)) -
          maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm}
    have hbad_meas : MeasurableSet bad := by
      -- `bad` is a finite union of open sets!
      have hopen : IsOpen bad := by
        have heq : bad = ⋃ (A : {A : Finset (Fin (t * n)) // A.card ≤ k}),
            {U | δ < (reducedState A.1 (copyPureState t n (haarState n U)) -
              maxMixed ({w : Fin (t * n) // w ∈ A.1} → Bool)).traceNorm} := by
          ext U
          simp only [bad, Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
          exact ⟨fun ⟨A, hA, h⟩ => ⟨A, hA, h⟩, fun ⟨A, hA, h⟩ => ⟨A, hA, h⟩⟩
        rw [heq]
        refine isOpen_iUnion fun ⟨A, _⟩ => ?_
        -- Reuse Lipschitz continuity of `traceNorm` on `copyPureState`.
        have hcontA : Continuous fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
            (reducedState A (copyPureState t n (haarState n U)) -
              maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm := by
          have hc : ∀ z : Fin n → Bool,
              Continuous fun U : Matrix.unitaryGroup (Fin n →
                Bool) ℂ => (haarState n U).ofLp z := by
            intro z
            have heq' : (fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ => (haarState n U).ofLp z) =
                fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
                  (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) z (bitZero n) := by
              funext U; simp [haarState_eq, Matrix.mulVec, dotProduct]
            rw [heq']
            exact ((continuous_apply (bitZero n)).comp
              (continuous_apply (A := fun _ : Fin n → Bool => (Fin n → Bool) → ℂ) z)).comp
              continuous_subtype_val
          have hredA : ∀ a₁ a₂, Continuous fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
              reducedState A (copyPureState t n (haarState n U)) a₁ a₂ := fun a₁ a₂ => by
            simp_rw [reducedState_apply, copyPureState_apply, Cslib.Quantum.pureState_apply]
            exact continuous_finsetSum _ fun b _ => continuous_finsetProd _ fun j _ =>
              (hc _).mul (continuous_star.comp (hc _))
          rw [continuous_iff_continuousAt]
          intro U
          rw [Metric.continuousAt_iff']
          intro ε' hε'
          let dA := Fintype.card ({w : Fin (t * n) // w ∈ A} → Bool)
          have hd_pos : 0 < Real.sqrt (dA : ℝ) :=
            Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
          have hcf : Continuous fun V : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
              frobNorm (reducedState A (copyPureState t n (haarState n V)) -
                reducedState A (copyPureState t n (haarState n U))) := by
            have hfr : ∀ X : Matrix ({w : Fin (t * n) // w ∈ A} → Bool)
                ({w : Fin (t * n) // w ∈ A} → Bool) ℂ,
                frobNorm X = Real.sqrt (frobNormSq X) := fun X => by
              rw [← frobNorm_sq, Real.sqrt_sq (frobNorm_nonneg X)]
            simp_rw [hfr]
            refine Real.continuous_sqrt.comp ?_
            simp_rw [frobNormSq_eq_sum_norm_sq, Matrix.sub_apply]
            exact continuous_finsetSum _ fun a₁ _ => continuous_finsetSum _ fun a₂ _ =>
              ((hredA a₁ a₂).sub continuous_const).norm.pow 2
          have h0 : frobNorm (reducedState A (copyPureState t n (haarState n U)) -
              reducedState A (copyPureState t n (haarState n U))) = 0 := by
            rw [sub_self, frobNorm_zero]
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
            have hn : (Q - P).traceNorm = (P - Q).traceNorm := by
              have : Q - P = (-1 : ℂ) • (P - Q) := by ext i j; simp
              rw [this, Matrix.traceNorm_smul]; simp
            linarith
          rw [Real.dist_eq]
          calc
            |P.traceNorm - Q.traceNorm| ≤ (P - Q).traceNorm := abs_le.mpr ⟨by linarith, ht1⟩
            _ ≤ Real.sqrt dA * frobNorm (P - Q) := traceNorm_le_sqrt_card_mul_frobNorm (P - Q)
            _ < Real.sqrt dA * (ε' / Real.sqrt dA) := by
              rw [hPQ]; exact mul_lt_mul_of_pos_left hfb hd_pos
            _ = ε' := mul_div_cancel₀ ε' hd_pos.ne'
        exact isOpen_lt continuous_const hcontA
      exact hopen.measurableSet
    have hpt_le : ∀ U : Matrix.unitaryGroup (Fin n → Bool) ℂ,
        (Wᴴ * Φ U).trace.re ≤ δ + bad.indicator (fun _ => (2 : ℝ)) U := fun U => by
      have h1 := Matrix.re_trace_conjTranspose_mul_le_traceNorm (Φ U) W hW_unit
      by_cases hU : U ∈ bad
      · rw [Set.indicator_of_mem hU]
        have hpow : Cslib.Quantum.IsDensityMatrix
            (tensorPowMatrix t (Cslib.Quantum.pureState (haarState n U))) := by
          rw [← pureState_tensorPowState]
          refine Cslib.Quantum.isDensityMatrix_pureState ?_
          have hsq : ‖tensorPowState t (haarState n U)‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp_rw [tensorPowState_apply, norm_prod, ← Finset.prod_pow]
            rw [← Fintype.prod_sum fun (_ : Fin t) (y : Fin n → Bool) =>
              ‖(haarState n U).ofLp y‖ ^ 2]
            refine Finset.prod_eq_one fun _ _ => ?_
            rw [← EuclideanSpace.norm_sq_eq, norm_haarState n U, one_pow]
          nlinarith [norm_nonneg (tensorPowState t (haarState n U))]
        have hdm1 : Cslib.Quantum.IsDensityMatrix
            (qncOutputState C I O
              (Matrix.reindex eBits eBits (tensorPowMatrix t
                (Cslib.Quantum.pureState (haarState n U)))) ρ_anc) :=
          isDensityMatrix_qncOutputState C I O (isDensityMatrix_reindex eBits hpow) h_anc
        have hdm2 : Cslib.Quantum.IsDensityMatrix (qncOutputState C I O (maxMixed _) ρ_anc) :=
          isDensityMatrix_qncOutputState C I O (isDensityMatrix_maxMixed _) h_anc
        have hle2 : (Φ U).traceNorm ≤ 2 := by
          have hsub' : Φ U = qncOutputState C I O
              (Matrix.reindex eBits eBits (tensorPowMatrix t
                (Cslib.Quantum.pureState (haarState n U)))) ρ_anc +
              (-1 : ℂ) • qncOutputState C I O (maxMixed _) ρ_anc := by
            simp [Φ, sub_eq_add_neg]
          rw [hsub']
          refine (Matrix.traceNorm_add_le _ _).trans ?_
          rw [Matrix.traceNorm_smul, norm_neg, norm_one, one_mul,
            traceNorm_eq_one_of_isDensityMatrix hdm1, traceNorm_eq_one_of_isDensityMatrix hdm2]
          norm_num
        linarith
      · rw [Set.indicator_of_notMem hU, add_zero]
        have hnot : ¬ ∃ A : Finset (Fin (t * n)), A.card ≤ k ∧
            δ < (reducedState A (copyPureState t n (haarState n U)) -
              maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm := hU
        push Not at hnot
        exact h1.trans ((hstep_single (haarState n U) (norm_haarState n U)).trans (hnot A0 hA_card))
    have hint_lhs : Integrable (fun U => (Wᴴ * Φ U).trace.re) μ := by
      have hcont : Continuous fun U => (Wᴴ * Φ U).trace.re := by
        refine Complex.continuous_re.comp ?_
        simp only [Matrix.trace, diag_apply, Matrix.mul_apply]
        exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
          continuous_const.mul (hΦ_cont b a)
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_ind : Integrable (bad.indicator fun _ => (2 : ℝ)) μ :=
      (integrable_const (2 : ℝ)).indicator hbad_meas
    have hsqrt_le : 1 / Real.sqrt ((2 : ℝ) ^ n) ≤ Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) := by
      rw [one_div, ← Real.sqrt_inv]
      exact Real.sqrt_le_sqrt (by linarith)
    calc
      M.traceNorm ≤ ∫ U, (Wᴴ * Φ U).trace.re ∂μ := hM_le_int
      _ ≤ ∫ U, (δ + bad.indicator (fun _ => (2 : ℝ)) U) ∂μ :=
        integral_mono hint_lhs ((integrable_const δ).add hint_ind) hpt_le
      _ = δ + 2 * μ.real bad := by
        rw [integral_add (integrable_const δ) hint_ind, integral_const,
          integral_indicator_const _ hbad_meas]
        simp only [smul_eq_mul, MeasureTheory.probReal_univ]
        ring
      _ ≤ δ + 2 * ((n : ℝ) ^ k * (k : ℝ) * (2 : ℝ) ^ k / (Real.sqrt ((2 : ℝ) ^ n) * δ)) := by
        gcongr; exact measure_bad_reducedState_haar_le n t k hδ
      _ ≤ δ + 2 * ((n : ℝ) ^ k * (k : ℝ) * (2 : ℝ) ^ k * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) / δ) := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        have hrew : (n : ℝ) ^ k * (k : ℝ) * (2 : ℝ) ^ k / (Real.sqrt ((2 : ℝ) ^ n) * δ) =
            (n : ℝ) ^ k * (k : ℝ) * (2 : ℝ) ^ k * (1 / Real.sqrt ((2 : ℝ) ^ n)) / δ := by ring
        rw [hrew]
        gcongr
  linarith

/-- **Corollary `thm:qnc_multiout` and Theorem `thm:prs` (unified PRS security against `QNC`)**
(`main.tex` L538 & L558):
Let `E n` be an `ε n`-approximate state `2`-design on `n` qubits (`ε n ≥ 0`). Suppose a family of
depth-`d n` `QNC` distinguishers on `m n` qubits with `O n` output qubits has backward lightcone
bound `k n = 2 ^ (d n) * (O n).card` satisfying
`∀ c : ℕ, ∃ N, ∀ n ≥ N, (n : ℝ) ^ (k n) * (k n : ℝ) * (2 : ℝ) ^ (k n) * √(ε n + 2⁻ⁿ)`
`≤ 1 / (n : ℝ) ^ (2 * c + 2)`
(which holds in particular whenever `k n = o(min(log(1/ε n), n) / log n)` — i.e.
`d n ≤ min(log log(1/ε n), log n) - log log n - ω(1)` for single-bit output (`thm:prs`) and
`|(O n)| ≤ 2^{-(d n)} · o(n / log n)` for multi-bit output when `ε n = 2^{-Ω(n)}`
(`thm:qnc_multiout`)). Then the distinguishing advantage between `E n` and Haar random states is
negligible! -/
theorem negligible_tvDist_qncDistinguisher_of_approxStateDesign
    (E : (n : ℕ) → StateEnsemble n) (ε : ℕ → ℝ) (hε_nonneg : ∀ n, 0 ≤ ε n)
    (hE : ∀ n, IsApproxStateDesign (E n) 2 (ε n))
    (t m d : ℕ → ℕ) (C : (n : ℕ) → LayeredQNC (m n) (d n))
    (I O : (n : ℕ) → Finset (Fin (m n)))
    (eI : (n : ℕ) → Fin (t n * n) ≃ {i : Fin (m n) // i ∈ I n})
    (ρ_anc : (n : ℕ) → Matrix ({i : Fin (m n) // i ∉ I n} → Bool)
      ({i : Fin (m n) // i ∉ I n} → Bool) ℂ)
    (h_anc : ∀ n, Cslib.Quantum.IsDensityMatrix (ρ_anc n))
    (hdecay : ∀ c : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      let k := 2 ^ d n * (O n).card
      (n : ℝ) ^ k * (k : ℝ) * (2 : ℝ) ^ k * Real.sqrt (ε n + ((2 : ℝ) ^ n)⁻¹) ≤
        ((n : ℝ) ^ (2 * c + 2))⁻¹) :
    Cslib.Crypto.Negligible fun n =>
      let D := qncDistinguisher (C n) (I n) (O n) (eI n) (ρ_anc n) (h_anc n)
      (⟨tvDist (D.run ((E n).moment (t n)) (isDensityMatrix_moment (E n) (t n)))
          (D.run (haarStateMoment n (t n)) (isDensityMatrix_haarStateMoment n (t n))),
        tvDist_nonneg _ _⟩ : NNReal) := by
  refine (Cslib.Crypto.negligible_iff _).mpr fun c γ hγ => ?_
  obtain ⟨N0, hN0⟩ := hdecay (c + 1)
  obtain ⟨M, hM⟩ := exists_nat_gt ((γ : ℝ)⁻¹)
  refine ⟨max N0 (max (max M 1) 4), fun n hn => ?_⟩
  have hnN0 : N0 ≤ n := le_trans (le_max_left _ _) hn
  have hnM1 : max M 1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let δ : ℝ := (1 / 3 : ℝ) * ((n : ℝ) ^ (c + 1))⁻¹
  have hδ_pos : 0 < δ := by positivity
  have hbound := tvDist_qncDistinguisher_approxStateDesign_le (hε_nonneg n) (hE n)
    (C n) (I n) (O n) (eI n) (ρ_anc n) (h_anc n) hδ_pos
  have hdec := hN0 n hnN0
  set k := 2 ^ d n * (O n).card
  set B := (n : ℝ) ^ k * (k : ℝ) * (2 : ℝ) ^ k * Real.sqrt (ε n + ((2 : ℝ) ^ n)⁻¹)
  have hstrict : 2 * (B / δ) < (2 / 3 : ℝ) * ((n : ℝ) ^ (c + 1))⁻¹ := by
    have hpow : (n : ℝ) ^ (2 * (c + 1) + 2) =
        (n : ℝ) ^ (c + 1) * (n : ℝ) ^ (c + 1) * (n : ℝ) ^ 2 := by
      rw [pow_add, pow_mul, sq, mul_pow]
    have hdiv : B / δ ≤ 3 * (n : ℝ) ^ (c + 1) / (n : ℝ) ^ (2 * (c + 1) + 2) := by
      have h1 : B / δ = 3 * (n : ℝ) ^ (c + 1) * B := by
        dsimp only [δ]
        field_simp [hn_pos.ne']
      rw [h1, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hdec (by positivity)
    have h3lt : 3 * (n : ℝ) ^ (c + 1) / (n : ℝ) ^ (2 * (c + 1) + 2) <
        (1 / 3 : ℝ) * ((n : ℝ) ^ (c + 1))⁻¹ := by
      rw [hpow]
      have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      have hnc_pos : (0 : ℝ) < (n : ℝ) ^ (c + 1) := by positivity
      have hn2_ge16 : (16 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      rw [div_lt_iff₀ (by positivity :
        (0 : ℝ) < (n : ℝ) ^ (c + 1) * (n : ℝ) ^ (c + 1) * (n : ℝ) ^ 2)]
      have hmul : (1 / 3 : ℝ) * ((n : ℝ) ^ (c + 1))⁻¹ *
          ((n : ℝ) ^ (c + 1) * (n : ℝ) ^ (c + 1) * (n : ℝ) ^ 2) =
          (1 / 3 : ℝ) * (n : ℝ) ^ (c + 1) * (n : ℝ) ^ 2 := by
        field_simp [hnc_pos.ne']
      rw [hmul]
      nlinarith
    linarith
  have htv_lt : tvDist ((qncDistinguisher (C n) (I n) (O n) (eI n) (ρ_anc n) (h_anc n)).run
        ((E n).moment (t n)) (isDensityMatrix_moment (E n) (t n)))
      ((qncDistinguisher (C n) (I n) (O n) (eI n) (ρ_anc n) (h_anc n)).run
        (haarStateMoment n (t n)) (isDensityMatrix_haarStateMoment n (t n))) <
      ((n : ℝ) ^ (c + 1))⁻¹ := by
    calc
      tvDist _ _ ≤ δ + 2 * (B / δ) := hbound
      _ < ((n : ℝ) ^ (c + 1))⁻¹ := by dsimp only [δ] at hstrict ⊢; linarith
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := NNReal.coe_pos.mpr hγ
  have hinv_lt : ((n : ℝ))⁻¹ < (γ : ℝ) := by
    have hMn : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left M 1) hnM1
    have hlt : (γ : ℝ)⁻¹ < (n : ℝ) := lt_of_lt_of_le hM hMn
    exact (inv_lt_comm₀ hγ_pos hn_pos).mp hlt
  change (n : ℝ) ^ c * tvDist _ _ < (γ : ℝ)
  calc
    (n : ℝ) ^ c * tvDist _ _ < (n : ℝ) ^ c * ((n : ℝ) ^ (c + 1))⁻¹ :=
      mul_lt_mul_of_pos_left htv_lt (by positivity)
    _ = ((n : ℝ))⁻¹ := by rw [pow_succ]; field_simp [hn_pos.ne']
    _ < (γ : ℝ) := hinv_lt

/-- **Theorem `thm:prs`** (`main.tex` L538):
An `ε`-approximate state `2`-design with `ε n = 2^{-Ω(n)}` (or more generally with
`(n : ℝ) ^ (2 ^ d n) * 2 ^ (2 ^ d n) * √(ε n + 2⁻ⁿ)` super-polynomially small, i.e.,
`d n ≤ min(log log(1/ε n), log n) - log log n - ω(1)`) is a **PRS** against single-bit-output
`QNC` circuits of depth `d n`. -/
theorem isPRS_of_approxStateDesign_qnc_singleOut
    (E : (n : ℕ) → StateEnsemble n) (ε : ℕ → ℝ) (hε_nonneg : ∀ n, 0 ≤ ε n)
    (hE : ∀ n, IsApproxStateDesign (E n) 2 (ε n))
    (d : ℕ → ℕ)
    (hdecay : ∀ c : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      (n : ℝ) ^ (2 ^ d n) * ((2 ^ d n : ℕ) : ℝ) * (2 : ℝ) ^ (2 ^ d n) *
        Real.sqrt (ε n + ((2 : ℝ) ^ n)⁻¹) ≤ ((n : ℝ) ^ (2 * c + 2))⁻¹) :
    IsPRS E fun n t =>
      {D : QuantumDistinguisher n t |
        ∃ (m : ℕ) (C : LayeredQNC m (d n)) (I O : Finset (Fin m))
          (eI : Fin (t * n) ≃ {i : Fin m // i ∈ I})
          (ρ_anc : Matrix ({i : Fin m // i ∉ I} → Bool) ({i : Fin m // i ∉ I} → Bool) ℂ)
          (h_anc : Cslib.Quantum.IsDensityMatrix ρ_anc),
          O.card = 1 ∧ D = qncDistinguisher C I O eI ρ_anc h_anc} := by
  rw [isPRS_iff]
  intro t _ Cmem hCmem
  choose m C I O eI ρ_anc h_anc hO1 hDeq using hCmem
  have hrew : (fun n =>
      (⟨tvDist ((Cmem n).run ((E n).moment (t n)) (isDensityMatrix_moment (E n) (t n)))
          ((Cmem n).run (haarStateMoment n (t n)) (isDensityMatrix_haarStateMoment n (t n))),
        tvDist_nonneg _ _⟩ : NNReal)) =
      fun n =>
        let D := qncDistinguisher (C n) (I n) (O n) (eI n) (ρ_anc n) (h_anc n)
        ⟨tvDist (D.run ((E n).moment (t n)) (isDensityMatrix_moment (E n) (t n)))
            (D.run (haarStateMoment n (t n)) (isDensityMatrix_haarStateMoment n (t n))),
          tvDist_nonneg _ _⟩ := by
    funext n
    generalize hC : Cmem n = D₀
    rw [hDeq n] at hC
    subst hC
    rfl
  rw [hrew]
  refine negligible_tvDist_qncDistinguisher_of_approxStateDesign E ε hε_nonneg hE t m d C I O eI
    ρ_anc h_anc fun c => ?_
  obtain ⟨N, hN⟩ := hdecay c
  refine ⟨N, fun n hn => ?_⟩
  simpa [hO1 n] using hN n hn

/-- **Corollary `thm:qnc_multiout`** (`main.tex` L558):
An `ε`-approximate state `2`-design with `ε n ≤ 2^{-α n}` (`α > 0`) is a **PRS** against
multi-output `QNC` circuits of depth `d n` and `k_out n` output qubits whenever
`2^{d n} * k_out n = o(n / log n)` (formalized via
`M * (2^{d n} * k_out n) * (Nat.log 2 n + 3) ≤ n` eventually for every `M`). -/
theorem isPRS_of_approxStateDesign_qnc_multiOut
    (E : (n : ℕ) → StateEnsemble n) (ε : ℕ → ℝ) (α : ℝ) (hα : 0 < α)
    (hε_nonneg : ∀ n, 0 ≤ ε n) (hε_exp : ∀ n, ε n ≤ (2 : ℝ) ^ (-α * (n : ℝ)))
    (hE : ∀ n, IsApproxStateDesign (E n) 2 (ε n))
    (d k_out : ℕ → ℕ)
    (hsmall : ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      M * (2 ^ d n * k_out n) * (Nat.log 2 n + 3) ≤ n) :
    IsPRS E fun n t =>
      {D : QuantumDistinguisher n t |
        ∃ (m : ℕ) (C : LayeredQNC m (d n)) (I O : Finset (Fin m))
          (eI : Fin (t * n) ≃ {i : Fin m // i ∈ I})
          (ρ_anc : Matrix ({i : Fin m // i ∉ I} → Bool) ({i : Fin m // i ∉ I} → Bool) ℂ)
          (h_anc : Cslib.Quantum.IsDensityMatrix ρ_anc),
          O.card ≤ k_out n ∧ D = qncDistinguisher C I O eI ρ_anc h_anc} := by
  rw [isPRS_iff]
  intro t _ Cmem hCmem
  choose m C I O eI ρ_anc h_anc hOk hDeq using hCmem
  have hrew : (fun n =>
      (⟨tvDist ((Cmem n).run ((E n).moment (t n)) (isDensityMatrix_moment (E n) (t n)))
          ((Cmem n).run (haarStateMoment n (t n)) (isDensityMatrix_haarStateMoment n (t n))),
        tvDist_nonneg _ _⟩ : NNReal)) =
      fun n =>
        let D := qncDistinguisher (C n) (I n) (O n) (eI n) (ρ_anc n) (h_anc n)
        ⟨tvDist (D.run ((E n).moment (t n)) (isDensityMatrix_moment (E n) (t n)))
            (D.run (haarStateMoment n (t n)) (isDensityMatrix_haarStateMoment n (t n))),
          tvDist_nonneg _ _⟩ := by
    funext n
    generalize hC : Cmem n = D₀
    rw [hDeq n] at hC
    subst hC
    rfl
  rw [hrew]
  refine negligible_tvDist_qncDistinguisher_of_approxStateDesign E ε hε_nonneg hE t m d C I O eI
    ρ_anc h_anc fun c => ?_
  -- Choose `β = min α 1 > 0` and integer `M ≥ 8 / β`.
  set β : ℝ := min α 1
  have hβ_pos : 0 < β := lt_min hα zero_lt_one
  have hβ_le_α : β ≤ α := min_le_left α 1
  have hβ_le_1 : β ≤ 1 := min_le_right α 1
  obtain ⟨M, hM⟩ := exists_nat_gt (8 / β)
  obtain ⟨N1, hN1⟩ := hsmall (max M 1)
  -- Choose `N2` so that for `n ≥ N2`, `(2c + 2) * (Nat.log 2 n + 1) + 2 ≤ (β / 4) * n`.
  -- Wait: for `n ≥ 2^r`, `Nat.log 2 n + 1 ≤ 2 * √n` or simply use `n` vs `log n` via
  -- `Real.log` or elementary `(Nat.log 2 n + 1) ^ 2 ≤ 4 * n`? Even simpler:
  -- For all `k ≥ 1`, `k ≤ 2 ^ (k / 2)`? No, `2 ^ m ≥ m` so `m ≤ 2^m`, and `2 ^ (2 * m) ≥ m ^ 2`...
  -- Actually `n ^ (2 c + 2) ≤ 2 ^ (β * n / 4)` for large `n`:
  -- Wait: `(2 : ℝ) ^ (t : ℝ) ≥ t ^ p / p!` for `t = β n / 4 * log 2`!
  -- Using `Real.pow_div_factorial_le_exp` gives `x ^ p / p! ≤ exp x` for ALL `x ≥ 0`!
  set p : ℕ := 2 * c + 3
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨N2, hN2⟩ := exists_nat_gt
    (2 * (((p.factorial : ℝ) * (8 / (β * Real.log 2)) ^ p) + 1) + 4)
  refine ⟨max N1 (max N2 4), fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn4 : 4 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  set k := 2 ^ d n * (O n).card
  have hk_le : k ≤ 2 ^ d n * k_out n := Nat.mul_le_mul_left _ (hOk n)
  have hsmall_n : (max M 1) * k * (Nat.log 2 n + 3) ≤ n := by
    calc
      (max M 1) * k * (Nat.log 2 n + 3)
          ≤ (max M 1) * (2 ^ d n * k_out n) * (Nat.log 2 n + 3) := by gcongr
      _ ≤ n := hN1 n hn1
  -- Bound `n^k * k * 2^k ≤ 2 ^ (k * (Nat.log 2 n + 3)) ≤ 2 ^ (β * n / 8)`.
  have hn_lt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hnk_le : (n : ℝ) ^ k * (k : ℝ) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k * (Nat.log 2 n + 3)) := by
    have hk2 : (k : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast hn_lt.le
    calc
      (n : ℝ) ^ k * (k : ℝ) * (2 : ℝ) ^ k
          ≤ ((2 : ℝ) ^ (Nat.log 2 n + 1)) ^ k * (2 : ℝ) ^ k * (2 : ℝ) ^ k := by gcongr
      _ = (2 : ℝ) ^ (k * (Nat.log 2 n + 3)) := by
        rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  have hk_exp_le : (k * (Nat.log 2 n + 3) : ℝ) ≤ (β / 8) * (n : ℝ) := by
    have hM_le : 8 / β ≤ (max M 1 : ℝ) := by
      have : (M : ℝ) ≤ (max M 1 : ℝ) := by exact_mod_cast le_max_left M 1
      linarith
    have h1 : (max M 1 : ℝ) * (k * (Nat.log 2 n + 3) : ℝ) ≤ (n : ℝ) := by
      have hcast : (((max M 1) * k * (Nat.log 2 n + 3) : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hsmall_n
      push_cast at hcast
      linarith
    have h2 : (8 / β) * (k * (Nat.log 2 n + 3) : ℝ) ≤ (n : ℝ) := by
      refine le_trans (mul_le_mul_of_nonneg_right hM_le (by positivity)) h1
    have h8 : (0 : ℝ) < 8 := by norm_num
    rw [div_mul_eq_mul_div, div_le_iff₀ hβ_pos] at h2
    linarith
  have hfactor1 : (n : ℝ) ^ k * (k : ℝ) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ ((β / 8) * (n : ℝ)) := by
    refine hnk_le.trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hk_exp_le)
  -- Bound `√(ε n + 2⁻ⁿ) ≤ √(2 * 2^(-β n)) = √2 * 2^(-β n / 2)`.
  have hfactor2 : Real.sqrt (ε n + ((2 : ℝ) ^ n)⁻¹) ≤
      Real.sqrt 2 * (2 : ℝ) ^ (-(β / 2) * (n : ℝ)) := by
    have h1 : ε n ≤ (2 : ℝ) ^ (-β * (n : ℝ)) :=
      (hε_exp n).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith))
    have h2 : ((2 : ℝ) ^ n)⁻¹ ≤ (2 : ℝ) ^ (-β * (n : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    have hsum : ε n + ((2 : ℝ) ^ n)⁻¹ ≤ 2 * (2 : ℝ) ^ (-β * (n : ℝ)) := by linarith
    refine (Real.sqrt_le_sqrt hsum).trans ?_
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ((2 : ℝ) ^ (-β * (n : ℝ))),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact le_of_eq (by congr 2; ring)
  -- Combine: product `≤ √2 * 2^(-3β n / 8) ≤ 2 * 2^(-β n / 4) ≤ 1 / n^(2c + 2)`.
  have hprod : (n : ℝ) ^ k * (k : ℝ) * (2 : ℝ) ^ k * Real.sqrt (ε n + ((2 : ℝ) ^ n)⁻¹) ≤
      2 * (2 : ℝ) ^ (-(β / 8) * (n : ℝ)) := by
    calc
      (n : ℝ) ^ k * (k : ℝ) * (2 : ℝ) ^ k * Real.sqrt (ε n + ((2 : ℝ) ^ n)⁻¹)
          ≤ (2 : ℝ) ^ ((β / 8) * (n : ℝ)) * (Real.sqrt 2 * (2 : ℝ) ^ (-(β / 2) * (n : ℝ))) :=
        mul_le_mul hfactor1 hfactor2 (Real.sqrt_nonneg _) (by positivity)
      _ = Real.sqrt 2 * ((2 : ℝ) ^ ((β / 8) * (n : ℝ)) * (2 : ℝ) ^ (-(β / 2) * (n : ℝ))) := by ring
      _ = Real.sqrt 2 * (2 : ℝ) ^ (-(3 * β / 8) * (n : ℝ)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 2; ring
      _ ≤ 2 * (2 : ℝ) ^ (-(β / 8) * (n : ℝ)) := by
        refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith))
          (by positivity) (by norm_num)
        have : Real.sqrt 2 ^ 2 ≤ (2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 2]
  -- Show `2 * n^(2c + 2) ≤ 2 ^ ((β / 8) * n)` via `x^p / p! ≤ exp x` with `x = (β / 8) * log 2 *
  -- n`.
  set x : ℝ := (β / 8) * Real.log 2 * (n : ℝ)
  have hx_pos : 0 < x := by positivity
  have hexp_eq : (2 : ℝ) ^ ((β / 8) * (n : ℝ)) = Real.exp x := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; dsimp only [x]; ring
  have hpoly : 2 * (n : ℝ) ^ (2 * c + 2) ≤ Real.exp x := by
    have hpow_fac := Real.pow_div_factorial_le_exp x hx_pos.le p
    have hn_big : 2 * ((p.factorial : ℝ) * (8 / (β * Real.log 2)) ^ p) ≤ (n : ℝ) := by
      have : (N2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hnp_eq : (n : ℝ) ^ p = (n : ℝ) * (n : ℝ) ^ (2 * c + 2) := by
      dsimp only [p]; rw [pow_succ']
    have hx_pow : x ^ p = ((β * Real.log 2) / 8) ^ p * (n : ℝ) ^ p := by
      dsimp only [x]; rw [← mul_pow]; congr 1; ring
    have hcancel : ((β * Real.log 2) / 8) ^ p * (8 / (β * Real.log 2)) ^ p = 1 := by
      rw [← mul_pow]
      have hne1 : β * Real.log 2 ≠ 0 := (mul_pos hβ_pos hlog2).ne'
      have h1 : (β * Real.log 2) / 8 * (8 / (β * Real.log 2)) = 1 := by field_simp [hne1]
      rw [h1, one_pow]
    have hfac_pos : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
    have hle1 : 2 * (n : ℝ) ^ (2 * c + 2) ≤ x ^ p / (p.factorial : ℝ) := by
      rw [le_div_iff₀ hfac_pos, hx_pow, hnp_eq]
      have hpos_coef : 0 < ((β * Real.log 2) / 8) ^ p := by positivity
      have hmul := mul_le_mul_of_nonneg_left hn_big hpos_coef.le
      have hlhs : ((β * Real.log 2) / 8) ^ p *
          (2 * ((p.factorial : ℝ) * (8 / (β * Real.log 2)) ^ p)) = 2 * (p.factorial : ℝ) := by
        calc
          ((β * Real.log 2) / 8) ^ p * (2 * ((p.factorial : ℝ) * (8 / (β * Real.log 2)) ^ p))
              = 2 * (p.factorial : ℝ) *
                  (((β * Real.log 2) / 8) ^ p * (8 / (β * Real.log 2)) ^ p) := by ring
          _ = 2 * (p.factorial : ℝ) := by rw [hcancel, mul_one]
      rw [hlhs] at hmul
      have hmul2 := mul_le_mul_of_nonneg_right hmul (pow_nonneg (Nat.cast_nonneg n) (2 * c + 2))
      linarith
    exact hle1.trans hpow_fac
  refine hprod.trans ?_
  rw [show (-(β / 8) * (n : ℝ)) = -((β / 8) * (n : ℝ)) by ring, Real.rpow_neg (by norm_num),
    hexp_eq, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos x)]
  have hnc_pos : (0 : ℝ) < (n : ℝ) ^ (2 * c + 2) := by positivity
  rw [inv_mul_eq_div, le_div_iff₀ hnc_pos]
  linarith

end Papers.arxiv_2507_18796
