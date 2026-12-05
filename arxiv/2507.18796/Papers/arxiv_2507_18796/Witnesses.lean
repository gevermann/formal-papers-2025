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

public import Papers.arxiv_2507_18796.AC0PRU
public import Papers.arxiv_2507_18796.PRU
public import Papers.arxiv_2507_18796.Pseudoentanglement
public import Papers.arxiv_2507_18796.SubspaceSeparation
import Mathlib.Data.Nat.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Non-degenerate joint non-vacuity witnesses for `arXiv:2507.18796`

This module provides unconditional, non-degenerate intended-domain witnesses demonstrating that
the main definitions and theorem hypotheses of the formalization are jointly inhabited on concrete
nontrivial objects (`n ≥ 2`, non-identity 1D-local `QNC⁰` circuits, non-constant unbounded-fan-in
`AC⁰` circuits, nontrivial subspace/unitary ensembles, and genuine `√n` vs `n / 2 - 2`
pseudoentanglement gaps).

## Main results

* `Papers.arxiv_2507_18796.witness_local1D_qnc_recursiveSchmidtDecomp`: nontrivial 1D-local
  depth-1 `QNC⁰` circuit on 4 qubits (`C.unitary ≠ 1`) instantiating
  `exists_recursiveSchmidtDecomp`.
* `Papers.arxiv_2507_18796.witness_ac0_or_and_hybrid`: non-constant depth-1 fan-in-4 `AC⁰` OR
  circuit and nontrivial `HybridCircuit 4 1`, instantiating `ac0_fools_almostKWiseIndependent` and
  `ac0_fools_almostKWiseIndistinguishable_of_minEntropy`.
* `Papers.arxiv_2507_18796.witness_phasedSubspace_n8_d6`: nontrivial random phased subspace
  ensemble at `n = 8, d = 6` simultaneously achieving design error `5 / 8 < 1`, computational-basis
  separation `tvDist ≥ 86 / 256 > 0`, and entanglement entropy `≤ 6`.
* `Papers.arxiv_2507_18796.witness_corollary_pre_and_pseudoentanglement_sqrt`: concrete `√n` vs
  `n / 2 - 2` pseudoentanglement family instantiating both `corollary_pre_phasedSubspace_4wise` and
  `demonstratesPseudoentanglement_phasedSubspace_4wise` against `QNC⁰` and `AC⁰ ∘ QNC⁰`.
* `Papers.arxiv_2507_18796.witness_nontrivial_unitaryEnsemble_and_pru_bounds`: nontrivial
  2-element unitary ensemble `{1, CNOT}` on 2 qubits instantiating both parallel-query PRU bounds.

## References

* S. Ghosh, S. Subramanian, W. Zhan, *Unconditional Pseudorandomness against Shallow Quantum
  Circuits*, arXiv:2507.18796.
-/

public section

namespace Papers.arxiv_2507_18796

open Matrix Finset
open scoped BigOperators ENNReal Cslib.Probability.PMF

/-! ### 1. Nontrivial 1D-local `QNC⁰` circuit and Recursive Schmidt Decomposition -/

/-- A placed CNOT gate acting on adjacent wires `0` and `1` of a `4`-qubit register. -/
noncomputable def witnessCnotGate4 : Cslib.Quantum.PlacedGate 4 where
  arity := 2
  gate := Cslib.Quantum.Gate.cnot
  wires := ⟨fun i => ⟨i.val, by omega⟩, fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩

/-- A nontrivial depth-1 1D-local `LayeredQNC` circuit on `4` qubits consisting of a single
CNOT gate on qubits `(0, 1)`. -/
noncomputable def witnessLocal1DCircuit4 : LayeredQNC 4 1 :=
  fun _ =>
    { gates := [witnessCnotGate4]
      arity_le_two := fun g hg => by
        rw [List.mem_singleton.mp hg]; rfl
      disjoint_wires := List.pairwise_singleton _ _ }

/-- `witnessLocal1DCircuit4` is 1-dimensional geometrically local, has non-identity unitary, and
instantiates **Lemma `lma:RSD`** (`exists_recursiveSchmidtDecomp`) at `t = 2, n = 2, d = 1`. -/
theorem witness_local1D_qnc_recursiveSchmidtDecomp :
    witnessLocal1DCircuit4.IsLocal1D ∧
    witnessLocal1DCircuit4.unitary ≠ 1 ∧
    ∃ r : ℕ, r ≤ 4 ^ 1 ∧ 1 ≤ r ∧
      Nonempty (RecursiveSchmidtDecomp 2 2 r
        (Cslib.Quantum.unitaryEquiv witnessLocal1DCircuit4.unitary (ketZero (2 * 2)))) := by
  have hloc : witnessLocal1DCircuit4.IsLocal1D := by
    rw [LayeredQNC.isLocal1D_iff]
    intro l g hg i j
    have hgeq : g = witnessCnotGate4 := List.mem_singleton.mp hg
    subst hgeq
    fin_cases i <;> fin_cases j <;> decide
  have hne : witnessLocal1DCircuit4.unitary ≠ 1 := by
    intro h1
    let x : Fin 4 → Bool := fun i => decide (i.val = 0)
    have hev : Cslib.Quantum.unitaryEquiv witnessLocal1DCircuit4.unitary (Cslib.Quantum.ket x) =
        Cslib.Quantum.ket x := by
      rw [h1, Cslib.Quantum.unitaryEquiv_one]
    have hflat : witnessLocal1DCircuit4.toCircuit = [witnessCnotGate4] := by
      rw [LayeredQNC.toCircuit_succ, LayeredQNC.toCircuit_zero, List.nil_append]; rfl
    have hmat : witnessLocal1DCircuit4.unitary = witnessCnotGate4.matrix := by
      rw [LayeredQNC.unitary_eq, hflat, Cslib.Quantum.Circuit.matrix_cons,
        Cslib.Quantum.Circuit.matrix_nil, one_mul]
    have hact : Cslib.Quantum.unitaryEquiv witnessLocal1DCircuit4.unitary (Cslib.Quantum.ket x) =
        witnessCnotGate4.eval (Cslib.Quantum.ket x) := by
      rw [hmat]; rfl
    have hval := congrArg (fun v : Cslib.Quantum.Qubits 4 => v.ofLp x) (hact.symm.trans hev)
    dsimp only [witnessCnotGate4] at hval
    rw [Cslib.Quantum.PlacedGate.eval_ket_apply, Cslib.Quantum.ket_apply,
      Cslib.Quantum.PlacedGate.matrix_apply] at hval
    simp only [↓reduceIte, implies_true] at hval
    have hne_cnot : (fun i : Fin 2 => decide (i.val = 0)) ≠
        Function.update (fun i : Fin 2 => decide (i.val = 0)) 1
          (decide ((1 : Fin 2).val = 0) ^^ decide ((0 : Fin 2).val = 0)) := by
      intro h; have h1 := congrFun h 1; simp at h1
    have hzero : (Cslib.Quantum.Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
        (fun i : Fin 2 => decide (i.val = 0)) (fun i : Fin 2 => decide (i.val = 0)) = 0 := by
      dsimp only [Cslib.Quantum.Gate.cnot, Cslib.Quantum.Gate.ofInvolutive]
      rw [Cslib.Quantum.Gate.ofPerm_apply]
      change (if (fun i : Fin 2 => decide (i.val = 0)) =
          Function.update (fun i : Fin 2 => decide (i.val = 0)) 1
            (decide ((1 : Fin 2).val = 0) ^^ decide ((0 : Fin 2).val = 0))
          then (1 : ℂ) else 0) = 0
      simp only [hne_cnot, ↓reduceIte]
    have hx_on : (x ∘ fun i : Fin 2 => (⟨i.val, by omega⟩ : Fin 4)) =
        fun i : Fin 2 => decide (i.val = 0) := by
      funext i; fin_cases i <;> rfl
    change (Cslib.Quantum.Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
      (x ∘ fun i : Fin 2 => (⟨i.val, by omega⟩ : Fin 4))
      (x ∘ fun i : Fin 2 => (⟨i.val, by omega⟩ : Fin 4)) = 1 at hval
    rw [hx_on, hzero] at hval
    exact zero_ne_one hval
  exact ⟨hloc, hne, exists_recursiveSchmidtDecomp (t := 2) (n := 2) (d := 1)
    (by omega) witnessLocal1DCircuit4 hloc⟩

/-! ### 2. Nontrivial `AC⁰` OR circuit, `HybridCircuit`, and Lemmas `lma:fool` / `lma:fool2` -/

/-- A concrete non-constant depth-1, size-1, fan-in-4 unbounded-fan-in `AC⁰` circuit computing the
4-bit OR function. -/
def witnessOrCircuit4 :
    Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.signature 4 1 where
  size := 1
  program := Cslib.Circuits.Program.empty.gate
    ⟨Cslib.Circuits.Boolean.Unbounded.Op.or 4, Cslib.Circuits.Wire.input⟩
  outputs := fun _ => Cslib.Circuits.Wire.gate 0

/-- A concrete nontrivial `HybridCircuit 4 1` combining the 1D-local CNOT quantum layer with the
4-bit unbounded-fan-in OR circuit (3 input qubits + 1 ancilla qubit). -/
noncomputable def witnessHybridCircuit4 : HybridCircuit 4 1 where
  quantum := witnessLocal1DCircuit4
  inputReg := {0, 1, 2}
  ancillaState := maxMixed ({i : Fin 4 // i ∉ ({0, 1, 2} : Finset (Fin 4))} → Bool)
  ancilla_isDensity := isDensityMatrix_maxMixed _
  classical := witnessOrCircuit4

/-- `witnessOrCircuit4` has size `1`, fan-in `≤ 4`, depth `≤ 1`, is non-constant, and jointly
instantiates **Lemma `lma:fool`** (`ac0_fools_almostKWiseIndependent`) and **Lemma `lma:fool2`**
(`ac0_fools_almostKWiseIndistinguishable_of_minEntropy`) on the 4-bit uniform distribution. -/
theorem witness_ac0_or_and_hybrid :
    witnessOrCircuit4.size = 1 ∧
    witnessOrCircuit4.FanInAtMost 4 ∧
    witnessOrCircuit4.depth ≤ 1 ∧
    witnessOrCircuit4.eval Cslib.Circuits.Boolean.Unbounded.interpretation (fun _ => false) 0 =
      false ∧
    witnessOrCircuit4.eval Cslib.Circuits.Boolean.Unbounded.interpretation (fun _ => true) 0 =
      true ∧
    witnessHybridCircuit4.quantum.unitary ≠ 1 ∧
    Cslib.BitString.Fools (Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString 4))
      (1 / (2 : ℝ) ^ 1 + 2 * (4 : ℝ) ^ (ac0FoolingK 4 1 0 1) * 0)
      (fun x => Cslib.BitString.bitVal ℝ
        (witnessOrCircuit4.eval Cslib.Circuits.Boolean.Unbounded.interpretation x 0)) := by
  have hfan : witnessOrCircuit4.FanInAtMost 4 := ⟨trivial, le_rfl⟩
  have hdepth : witnessOrCircuit4.depth ≤ 1 := by
    refine (Cslib.Circuits.Circuit.depth_le_program_depth _).trans ?_
    exact Cslib.Circuits.Program.depth_le_gateCount _
  have hev0 : witnessOrCircuit4.eval Cslib.Circuits.Boolean.Unbounded.interpretation
      (fun _ => false) 0 = false := by
    decide
  have hev1 : witnessOrCircuit4.eval Cslib.Circuits.Boolean.Unbounded.interpretation
      (fun _ => true) 0 = true := by
    decide
  have hfools : Cslib.BitString.Fools
      (Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString 4))
      (1 / (2 : ℝ) ^ 1 + 2 * (4 : ℝ) ^ (ac0FoolingK 4 1 0 1) * 0)
      (fun x => Cslib.BitString.bitVal ℝ
        (witnessOrCircuit4.eval Cslib.Circuits.Boolean.Unbounded.interpretation x 0)) := by
    refine ac0_fools_almostKWiseIndependent witnessOrCircuit4 (by decide) hfan hdepth le_rfl
      fun T _ => ?_
    have hmap : (Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString 4)).map T.restrict =
        Cslib.Probability.PMF.uniformOfFintype (T → Bool) := by
      ext u
      let U := Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString 4)
      let e : Cslib.BitString 4 ≃ (T → Bool) × ({i : Fin 4 // i ∉ T} → Bool) :=
        { toFun := fun x => (T.restrict x, fun i => x i.1)
          invFun := fun p i => if h : i ∈ T then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
          left_inv := fun x => by funext i; dsimp only; split_ifs <;> rfl
          right_inv := fun ⟨a, b⟩ => Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi])
            (funext fun ⟨i, hi⟩ => by simp [hi]) }
      have htoReal : ((U.map T.restrict) u).toReal =
          ((Cslib.Probability.PMF.uniformOfFintype (T → Bool)) u).toReal := by
        rw [PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum (fun x _ => by split_ifs <;> simp [PMF.apply_ne_top])]
        trans (∑ x : Cslib.BitString 4, if u = T.restrict x then ((2 : ℝ) ^ 4)⁻¹ else 0)
        · refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : u = T.restrict x
          · simp only [hx, ↓reduceIte, U, Cslib.Probability.PMF.uniformOfFintype_apply,
              ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin]
            norm_cast
          · simp only [hx, ↓reduceIte, ENNReal.toReal_zero]
        · rw [← e.symm.sum_comp, Fintype.sum_prod_type]
          have hres (a : T → Bool) (b : {i : Fin 4 // i ∉ T} → Bool) :
              T.restrict (e.symm (a, b)) = a := funext fun ⟨i, hi⟩ => by simp [e, hi]
          simp_rw [hres]
          rw [Finset.sum_eq_single u]
          · simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
              Fintype.card_bool, nsmul_eq_mul, Cslib.Probability.PMF.uniformOfFintype_apply,
              ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_coe]
            have hcomp : Fintype.card {i : Fin 4 // i ∉ T} = 4 - #T := by
              have := Fintype.card_subtype_compl (fun i : Fin 4 => i ∈ T)
              simp only [Fintype.card_fin, Fintype.card_coe] at this; omega
            have hle : #T ≤ 4 := (Finset.card_le_univ T).trans (by simp)
            have hpow : (2 : ℝ) ^ (4 - #T) * (2 : ℝ) ^ #T = (2 : ℝ) ^ 4 := by
              rw [← pow_add, Nat.sub_add_cancel hle]
            rw [hcomp]; push_cast
            have h1 : (0 : ℝ) < (2 : ℝ) ^ 4 := by positivity
            have h2 : (0 : ℝ) < (2 : ℝ) ^ #T := by positivity
            field_simp [h1.ne', h2.ne']; linarith
          · intro a _ ha; simp [Ne.symm ha]
          · intro h; exact absurd (Finset.mem_univ _) h
      exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _)).1 htoReal
    rw [hmap, dist_self]
  exact ⟨rfl, hfan, hdepth, hev0, hev1, witness_local1D_qnc_recursiveSchmidtDecomp.2.1, hfools⟩

/-! ### 3. Nontrivial random phased subspace state witness (`n = 8, d = 6`, `thm:qnc0cte`) -/

/-- At `n = 8, d = 6` with the uniform (hence `4`-wise independent) phase distribution, the random
phased subspace ensemble simultaneously achieves:
1. approximate state `2`-design error `10 * 2^2 / 2^6 = 5 / 8 < 1`
   (`isApproxStateDesign_phasedSubspace`),
2. computational-basis total variation distance at least `86 / 256 > 0` from Haar on `7` copies
   (`tvDist_compBasis_phasedSubspace_haar_ge`), and
3. von Neumann entanglement entropy at most `6` across every cut `A ⊆ Fin 8`. -/
theorem witness_phasedSubspace_n8_d6 :
    let μf : PMF ((Fin 8 → Bool) → Bool) :=
      Cslib.Probability.PMF.uniformOfFintype ((Fin 8 → Bool) → Bool)
    let E : StateEnsemble 8 := phasedSubspaceEnsemble (by omega : 6 ≤ 8) μf
    IsApproxStateDesign E 2 (5 / 8) ∧
    (86 / 256 : ℝ) ≤ tvDist
      (compBasisCopyDist (E.moment 7) (isDensityMatrix_moment E 7))
      (compBasisCopyDist (haarStateMoment 8 7) (isDensityMatrix_haarStateMoment 8 7)) ∧
    ∀ (S : SubspaceDim 8 6) (f : (Fin 8 → Bool) → Bool) (A : Finset (Fin 8)),
      vonNeumannEntropy (reducedState A (Cslib.Quantum.pureState (phasedSubspaceState S f))) ≤
        (6 : ℝ) := by
  intro μf E
  have h4 : Cslib.BitString.IsKWiseIndependent 4 μf :=
    Cslib.BitString.isKWiseIndependent_uniformOfFintype 4
  have hdes : IsApproxStateDesign E 2 (5 / 8) := by
    have h := isApproxStateDesign_phasedSubspace (n := 8) (d := 6) (t := 2)
      (by omega) (by omega) h4
    simpa [E, show (10 : ℝ) * (2 : ℝ) ^ 2 / (2 : ℝ) ^ 6 = 5 / 8 by norm_num] using h
  have hsep : (86 / 256 : ℝ) ≤ tvDist
      (compBasisCopyDist (E.moment 7) (isDensityMatrix_moment E 7))
      (compBasisCopyDist (haarStateMoment 8 7) (isDensityMatrix_haarStateMoment 8 7)) := by
    have h := tvDist_compBasis_phasedSubspace_haar_ge (n := 8) (d := 6) (by omega) μf
    have hnum : (86 / 256 : ℝ) =
        1 - (2 : ℝ) ^ (6 + 1) / (2 : ℝ) ^ 8 - ((6 * (6 + 1) : ℕ) : ℝ) / (2 : ℝ) ^ 8 := by
      norm_num
    rw [hnum]
    exact h
  exact ⟨hdes, hsep, fun S f A => vonNeumannEntropy_phasedSubspaceState_le S f A⟩

/-! ### 4. Joint `col:pre` & `DemonstratesPseudoentanglement` witness (`√n` vs `n / 2 - 2`) -/

/-- Super-polylogarithmic growth of `Nat.sqrt n`: for every `C`, `(Nat.log 2 n + 2) ^ C ≤ √n` for
all sufficiently large `n`. -/
private theorem polylog_pow_le_sqrt_eventually (C : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, (Nat.log 2 n + 2) ^ C ≤ Nat.sqrt n := by
  obtain ⟨N, hN⟩ := polylog_pow_le_self_eventually (2 * C)
  refine ⟨N, fun n hn => Nat.le_sqrt.mpr ?_⟩
  have h := hN n hn
  rwa [show 2 * C = C + C by omega, pow_add] at h

/-- Super-logarithmic growth of `Nat.sqrt n`: for every `M`, `M * (Nat.log 2 n + 2) ≤ √n` for all
sufficiently large `n`. -/
private theorem linear_log_le_sqrt_eventually (M : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, M * (Nat.log 2 n + 2) ≤ Nat.sqrt n := by
  obtain ⟨N, hN⟩ := polylog_pow_le_sqrt_eventually 2
  refine ⟨max N (2 ^ M), fun n hn => ?_⟩
  have hn1 : N ≤ n := le_trans (le_max_left _ _) hn
  have hnM : 2 ^ M ≤ n := le_trans (le_max_right _ _) hn
  have hM_le : M ≤ Nat.log 2 n + 2 := by
    have h1 : 1 ≤ 2 ^ M := Nat.one_le_two_pow
    have h2 : M ≤ Nat.log 2 n :=
      (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hnM
    omega
  exact (Nat.mul_le_mul_right _ hM_le).trans (by simpa [sq] using hN n hn1)

/-- Concrete unconditional non-degenerate witness for **Corollary `col:pre`** and
`DemonstratesPseudoentanglement`: with `d n = ⌊√n⌋`, uniform phase distributions `μf n`, and the
half-register cut `S n = {i : Fin n | i < n / 2}`, the `d n`-dimensional random phased subspace
states are simultaneously a PRS and demonstrate unconditional pseudoentanglement (`√n` vs
`n / 2 - 2`) against both `QNC⁰` (any constant depth `dQ`) and `AC⁰ ∘ QNC⁰` with `polylog(n)`
ancillae. -/
theorem witness_corollary_pre_and_pseudoentanglement_sqrt :
    let d : ℕ → ℕ := Nat.sqrt
    let hdn : ∀ n, d n ≤ n := Nat.sqrt_le_self
    let μf : (n : ℕ) → PMF ((Fin n → Bool) → Bool) :=
      fun n => Cslib.Probability.PMF.uniformOfFintype ((Fin n → Bool) → Bool)
    let S : (n : ℕ) → Finset (Fin n) := fun n => Finset.univ.filter fun i : Fin n => i.val < n / 2
    let E_low : (n : ℕ) → StateEnsemble n := fun n => phasedSubspaceEnsemble (hdn n) (μf n)
    let E_high : (n : ℕ) → StateEnsemble n := fun n => phasedSubspaceEnsemble (le_refl n) (μf n)
    let high : ℕ → ℝ := fun n => if 12 ≤ n then ((S n).card : ℝ) - 2 else 0
    (∀ dQ : ℕ, IsPRS E_low fun n t =>
        {D : QuantumDistinguisher n t |
          ∃ (m : ℕ) (C : LayeredQNC m dQ) (I O : Finset (Fin m))
            (eI : Fin (t * n) ≃ {i : Fin m // i ∈ I})
            (ρ_anc : Matrix ({i : Fin m // i ∉ I} → Bool) ({i : Fin m // i ∉ I} → Bool) ℂ)
            (h_anc : Cslib.Quantum.IsDensityMatrix ρ_anc),
            O.card = 1 ∧ D = qncDistinguisher C I O eI ρ_anc h_anc}) ∧
    (∀ (dQ dC c_a : ℕ) (s m : ℕ → ℕ),
      Cslib.PolynomiallyBounded s → Cslib.PolynomiallyBounded m →
      IsPRS E_low (ac0QncDistinguishers dQ dC s m fun n => (Nat.log 2 n + 2) ^ c_a)) ∧
    (∀ dQ : ℕ, DemonstratesPseudoentanglement E_low E_high
      (fun n t =>
        {D : QuantumDistinguisher n t |
          ∃ (m : ℕ) (C : LayeredQNC m dQ) (I O : Finset (Fin m))
            (eI : Fin (t * n) ≃ {i : Fin m // i ∈ I})
            (ρ_anc : Matrix ({i : Fin m // i ∉ I} → Bool) ({i : Fin m // i ∉ I} → Bool) ℂ)
            (h_anc : Cslib.Quantum.IsDensityMatrix ρ_anc),
            O.card = 1 ∧ D = qncDistinguisher C I O eI ρ_anc h_anc})
      S (fun n => (d n : ℝ)) high) ∧
    (∀ (dQ dC c_a : ℕ) (s m : ℕ → ℕ),
      Cslib.PolynomiallyBounded s → Cslib.PolynomiallyBounded m →
      DemonstratesPseudoentanglement E_low E_high
        (ac0QncDistinguishers dQ dC s m fun n => (Nat.log 2 n + 2) ^ c_a)
        S (fun n => (d n : ℝ)) high) := by
  intro d hdn μf S E_low E_high high
  have hμf : ∀ n, Cslib.BitString.IsKWiseIndependent 4 (μf n) :=
    fun n => Cslib.BitString.isKWiseIndependent_uniformOfFintype 4
  have hSn : ∀ n, 2 * (S n).card ≤ n := fun n => by
    have hcard : (S n).card ≤ n / 2 := by
      have hinj : Function.Injective (fun x : {i : Fin n // i ∈ S n} =>
          (⟨x.1.val, (Finset.mem_filter.mp x.2).2⟩ : Fin (n / 2))) := by
        intro a b h
        exact Subtype.ext (Fin.ext (congrArg (fun z : Fin (n / 2) => z.val) h))
      have hle := Fintype.card_le_of_injective _ hinj
      simpa [Fintype.card_coe, Fintype.card_fin] using hle
    omega
  have hpre := corollary_pre_phasedSubspace_4wise d hdn μf hμf
  have hpe := demonstratesPseudoentanglement_phasedSubspace_4wise d hdn μf hμf S hSn
  exact ⟨hpre.1 linear_log_le_sqrt_eventually,
    hpre.2.1 polylog_pow_le_sqrt_eventually,
    hpe.1 linear_log_le_sqrt_eventually,
    hpe.2 polylog_pow_le_sqrt_eventually⟩

/-! ### 5. Nontrivial `UnitaryEnsemble` and parallel-query PRU bound witnesses -/

/-- A concrete nontrivial `2`-element unitary ensemble `{I, CNOT}` on `2` qubits. -/
noncomputable def witnessUnitaryEnsemble2 : UnitaryEnsemble 2 where
  Index := Bool
  weight := Cslib.Probability.PMF.uniformOfFintype Bool
  unitary := fun b => if b then Cslib.Quantum.Gate.cnot else 1

/-- `witnessUnitaryEnsemble2` is non-constant, satisfies `IsApproxUnitaryDesign E 2 2`, and jointly
inhabits both quantitative parallel-query PRU bounds
(`tvDist_parallelQNCOracle_approxUnitaryDesign_le` and
`tvDist_parallelHybridOracle_approxUnitaryDesign_le`) on the nontrivial circuits
`witnessLocal1DCircuit4` and `witnessOrCircuit4` at `n = 2, t = 2`. -/
theorem witness_nontrivial_unitaryEnsemble_and_pru_bounds :
    (∃ i j : witnessUnitaryEnsemble2.Index,
      witnessUnitaryEnsemble2.unitary i ≠ witnessUnitaryEnsemble2.unitary j) ∧
    IsApproxUnitaryDesign witnessUnitaryEnsemble2 2 2 ∧
    (let I : Finset (Fin 4) := Finset.univ
     let O : Finset (Fin 4) := {0}
     let eI : Fin (2 * 2) ≃ {i : Fin 4 // i ∈ I} := (Equiv.subtypeUnivEquiv Finset.mem_univ).symm
     let ρ_anc := maxMixed ({i : Fin 4 // i ∉ I} → Bool)
     let h_anc := isDensityMatrix_maxMixed ({i : Fin 4 // i ∉ I} → Bool)
     let D_qnc := parallelQNCOracleDistinguisher (n := 2) (t := 2)
       witnessLocal1DCircuit4 witnessLocal1DCircuit4 I O eI ρ_anc h_anc
     let D_hyb := parallelHybridOracleDistinguisher (n := 2) (t := 2)
       witnessLocal1DCircuit4 witnessLocal1DCircuit4 ρ_anc h_anc witnessOrCircuit4
     (1 / 2 : ℝ) * ∑ y : D_qnc.Out,
         |(witnessUnitaryEnsemble2.expectReal fun U => ((D_qnc.runOracle U) y).toReal) -
           (∫ U, ((D_qnc.runOracle U) y).toReal ∂(haarUnitaryMeasure (Fin 2 → Bool)))| ≤
       3 * ((4 : ℝ) ^ 1 + 1) * (2 : ℝ) ^ (2 ^ 1 * O.card) *
         Real.sqrt (2 + ((2 : ℝ) ^ 2)⁻¹) ∧
     (1 / 2 : ℝ) * ∑ y : D_hyb.Out,
         |(witnessUnitaryEnsemble2.expectReal fun U => ((D_hyb.runOracle U) y).toReal) -
           (∫ U, ((D_hyb.runOracle U) y).toReal ∂(haarUnitaryMeasure (Fin 2 → Bool)))| ≤
       2 / (2 : ℝ) ^ 1 + 4 * ((2 * 2 : ℕ) : ℝ) ^ (ac0FoolingK 4 1 0 1) * 1 +
       6 * ((2 * 2 : ℕ) : ℝ) ^ (2 ^ 1 * ac0FoolingK 4 1 0 1) * ((4 : ℝ) ^ 1 + 1) *
         (2 : ℝ) ^ (2 ^ 1 * ac0FoolingK 4 1 0 1) * Real.sqrt (2 + ((2 : ℝ) ^ 2)⁻¹) / 1) := by
  have hne : ∃ i j : witnessUnitaryEnsemble2.Index,
      witnessUnitaryEnsemble2.unitary i ≠ witnessUnitaryEnsemble2.unitary j := by
    dsimp only [witnessUnitaryEnsemble2]
    refine ⟨true, false, ?_⟩
    intro h
    have hval := congrArg (fun U : Matrix.unitaryGroup (Fin 2 → Bool) ℂ =>
      (U : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
        (fun i => decide (i.val = 0)) (fun i => decide (i.val = 0))) h
    have hne_cnot : (fun i : Fin 2 => decide (i.val = 0)) ≠
        Function.update (fun i : Fin 2 => decide (i.val = 0)) 1
          (decide ((1 : Fin 2).val = 0) ^^ decide ((0 : Fin 2).val = 0)) := by
      intro heq; have h1 := congrFun heq 1; simp at h1
    have hlhs : (Cslib.Quantum.Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
        (fun i => decide (i.val = 0)) (fun i => decide (i.val = 0)) = 0 := by
      dsimp only [Cslib.Quantum.Gate.cnot, Cslib.Quantum.Gate.ofInvolutive]
      rw [Cslib.Quantum.Gate.ofPerm_apply]
      change (if (fun i : Fin 2 => decide (i.val = 0)) =
          Function.update (fun i : Fin 2 => decide (i.val = 0)) 1
            (decide ((1 : Fin 2).val = 0) ^^ decide ((0 : Fin 2).val = 0))
          then (1 : ℂ) else 0) = 0
      simp only [hne_cnot, ↓reduceIte]
    have hrhs : ((1 : Matrix.unitaryGroup (Fin 2 → Bool) ℂ) :
        Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
        (fun i => decide (i.val = 0)) (fun i => decide (i.val = 0)) = 1 := by
      simp
    change (Cslib.Quantum.Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) _ _ =
      ((1 : Matrix.unitaryGroup (Fin 2 → Bool) ℂ) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) _ _
      at hval
    rw [hlhs, hrhs] at hval
    exact zero_ne_one hval
  have hdes : IsApproxUnitaryDesign witnessUnitaryEnsemble2 2 2 := by
    rw [isApproxUnitaryDesign_iff]
    intro ρ hρ
    have htri := Matrix.traceNorm_add_le
      (witnessUnitaryEnsemble2.momentChannel 2 ρ) (-(haarUnitaryChannel 2 2 ρ))
    rw [← sub_eq_add_neg, Matrix.traceNorm_neg] at htri
    have hconj : ∀ U : Matrix.unitaryGroup (Fin 2 → Bool) ℂ,
        (tensorPowMatrix 2 (U : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) * ρ *
          (tensorPowMatrix 2 (U : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ))ᴴ).traceNorm =
        ρ.traceNorm := fun U => by
      have hu : tensorPowMatrix 2 (U : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) ∈
          Matrix.unitaryGroup (Fin 2 → Fin 2 → Bool) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, tensorPowMatrix_conjTranspose,
          ← tensorPowMatrix_mul, ← star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp U.2,
          tensorPowMatrix_one]
      simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
        Matrix.traceNorm_conjStarAlgAut ⟨tensorPowMatrix 2 (U : Matrix _ _ ℂ), hu⟩ ρ
    have h1 : (witnessUnitaryEnsemble2.momentChannel 2 ρ).traceNorm ≤ 1 := by
      rw [UnitaryEnsemble.momentChannel_eq]
      dsimp only [witnessUnitaryEnsemble2]
      have hsum_le : (∑ i : Bool,
          ((Cslib.Probability.PMF.uniformOfFintype Bool i).toReal : ℂ) •
            (tensorPowMatrix 2
                ((if i then Cslib.Quantum.Gate.cnot else 1 :
                  Matrix.unitaryGroup (Fin 2 → Bool) ℂ) : Matrix _ _ ℂ) * ρ *
              (tensorPowMatrix 2
                ((if i then Cslib.Quantum.Gate.cnot else 1 :
                  Matrix.unitaryGroup (Fin 2 → Bool) ℂ) : Matrix _ _ ℂ))ᴴ)).traceNorm ≤
          ∑ i : Bool,
            (((Cslib.Probability.PMF.uniformOfFintype Bool i).toReal : ℂ) •
              (tensorPowMatrix 2
                  ((if i then Cslib.Quantum.Gate.cnot else 1 :
                    Matrix.unitaryGroup (Fin 2 → Bool) ℂ) : Matrix _ _ ℂ) * ρ *
                (tensorPowMatrix 2
                  ((if i then Cslib.Quantum.Gate.cnot else 1 :
                    Matrix.unitaryGroup (Fin 2 → Bool) ℂ) : Matrix _ _ ℂ))ᴴ)).traceNorm := by
        rw [Fintype.sum_bool, Fintype.sum_bool]
        exact Matrix.traceNorm_add_le _ _
      refine hsum_le.trans ?_
      have hterm : ∀ i : Bool,
          (((Cslib.Probability.PMF.uniformOfFintype Bool i).toReal : ℂ) •
            (tensorPowMatrix 2
                ((if i then Cslib.Quantum.Gate.cnot else 1 :
                  Matrix.unitaryGroup (Fin 2 → Bool) ℂ) : Matrix _ _ ℂ) * ρ *
              (tensorPowMatrix 2
                ((if i then Cslib.Quantum.Gate.cnot else 1 :
                  Matrix.unitaryGroup (Fin 2 → Bool) ℂ) : Matrix _ _ ℂ))ᴴ)).traceNorm ≤
          (Cslib.Probability.PMF.uniformOfFintype Bool i).toReal := fun i => by
        rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
        let U : Matrix.unitaryGroup (Fin 2 → Bool) ℂ := if i then Cslib.Quantum.Gate.cnot else 1
        change (Cslib.Probability.PMF.uniformOfFintype Bool i).toReal *
            (tensorPowMatrix 2 (U : Matrix _ _ ℂ) * ρ *
              (tensorPowMatrix 2 (U : Matrix _ _ ℂ))ᴴ).traceNorm ≤ _
        rw [hconj U]
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg hρ
      calc
        ∑ i : Bool, _ ≤ ∑ i : Bool, (Cslib.Probability.PMF.uniformOfFintype Bool i).toReal :=
          Finset.sum_le_sum fun i _ => hterm i
        _ = 1 := Cslib.Probability.PMF.sum_toReal _
    have h2 : (haarUnitaryChannel 2 2 ρ).traceNorm ≤ 1 := by
      have : CompactSpace (Matrix.unitaryGroup (Fin 2 → Bool) ℂ) :=
        isCompact_iff_compactSpace.mp (isCompact_unitaryGroup (Fin 2 → Bool))
      have : MeasureTheory.IsProbabilityMeasure (haarUnitaryMeasure (Fin 2 → Bool)) :=
        isProbabilityMeasure_haarUnitary (Fin 2 → Bool)
      obtain ⟨V, hVmem, hV, _⟩ := Matrix.traceNorm_eq_max_re_trace (haarUnitaryChannel 2 2 ρ)
      rw [← hV]
      let F : Matrix.unitaryGroup (Fin 2 → Bool) ℂ →
          Matrix (Fin 2 → Fin 2 → Bool) (Fin 2 → Fin 2 → Bool) ℂ := fun U =>
        tensorPowMatrix 2 (U : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) * ρ *
          (tensorPowMatrix 2 (U : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ))ᴴ
      have hcontF : ∀ x y, Continuous fun U : Matrix.unitaryGroup (Fin 2 → Bool) ℂ => F U x y :=
        fun x y => by
          dsimp only [F]
          have hhc : ∀ a b, Continuous fun U : Matrix.unitaryGroup (Fin 2 → Bool) ℂ =>
              tensorPowMatrix 2 (U : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) a b := fun a b => by
            simp_rw [tensorPowMatrix_apply]
            refine continuous_finsetProd _ fun c _ => ?_
            exact ((continuous_apply (b c)).comp
              (continuous_apply (A := fun _ : Fin 2 → Bool => (Fin 2 → Bool) → ℂ) (a c))).comp
              continuous_subtype_val
          simp_rw [Matrix.mul_apply, conjTranspose_apply]
          exact continuous_finsetSum _ fun z _ =>
            (continuous_finsetSum _ fun w _ =>
              (hhc x w).mul continuous_const).mul (continuous_star.comp (hhc y z))
      have hintF : ∀ x y, MeasureTheory.Integrable
          (fun U : Matrix.unitaryGroup (Fin 2 → Bool) ℂ => F U x y)
          (haarUnitaryMeasure (Fin 2 → Bool)) := fun x y =>
        (hcontF x y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have htr_eq : (Vᴴ * haarUnitaryChannel 2 2 ρ).trace.re =
          ∫ U, (F U * Vᴴ).trace.re ∂(haarUnitaryMeasure (Fin 2 → Bool)) := by
        rw [Matrix.trace_mul_comm Vᴴ]
        have htrC : (haarUnitaryChannel 2 2 ρ * Vᴴ).trace =
            ∫ U, (F U * Vᴴ).trace ∂(haarUnitaryMeasure (Fin 2 → Bool)) := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
          trans (∑ x, ∫ U, (∑ y, F U x y * Vᴴ y x) ∂(haarUnitaryMeasure (Fin 2 → Bool)))
          · refine Finset.sum_congr rfl fun x _ => ?_
            rw [MeasureTheory.integral_finsetSum Finset.univ fun y _ =>
              (hintF x y).mul_const (Vᴴ y x)]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [haarUnitaryChannel_apply, MeasureTheory.integral_mul_const]
          · rw [← MeasureTheory.integral_finsetSum Finset.univ fun x _ =>
              MeasureTheory.integrable_finsetSum Finset.univ fun y _ =>
                (hintF x y).mul_const (Vᴴ y x)]
        have hintTr : MeasureTheory.Integrable (fun U : Matrix.unitaryGroup (Fin 2 → Bool) ℂ =>
            (F U * Vᴴ).trace) (haarUnitaryMeasure (Fin 2 → Bool)) := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
          exact MeasureTheory.integrable_finsetSum Finset.univ fun x _ =>
            MeasureTheory.integrable_finsetSum Finset.univ fun y _ =>
              (hintF x y).mul_const (Vᴴ y x)
        rw [htrC]
        simpa [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm hintTr).symm
      rw [htr_eq]
      have hpt : ∀ U : Matrix.unitaryGroup (Fin 2 → Bool) ℂ,
          (F U * Vᴴ).trace.re ≤ 1 := fun U => by
        rw [Matrix.trace_mul_comm]
        have hub := Matrix.re_trace_conjTranspose_mul_le_traceNorm (F U) V hVmem
        have hFU : (F U).traceNorm = ρ.traceNorm := hconj U
        linarith
      have hcont : Continuous fun U : Matrix.unitaryGroup (Fin 2 → Bool) ℂ =>
          (F U * Vᴴ).trace.re := by
        refine Complex.continuous_re.comp (continuous_finsetSum _ fun x _ => ?_)
        simp only [Matrix.diag_apply, Matrix.mul_apply]
        exact continuous_finsetSum _ fun y _ => (hcontF x y).mul continuous_const
      have hint : MeasureTheory.Integrable (fun U : Matrix.unitaryGroup (Fin 2 → Bool) ℂ =>
          (F U * Vᴴ).trace.re) (haarUnitaryMeasure (Fin 2 → Bool)) :=
        hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      calc
        ∫ U, (F U * Vᴴ).trace.re ∂(haarUnitaryMeasure (Fin 2 → Bool))
            ≤ ∫ _ : Matrix.unitaryGroup (Fin 2 → Bool) ℂ, (1 : ℝ)
                ∂(haarUnitaryMeasure (Fin 2 → Bool)) :=
          MeasureTheory.integral_mono hint (MeasureTheory.integrable_const 1) hpt
        _ = 1 := by simp [MeasureTheory.integral_const, MeasureTheory.probReal_univ]
    linarith
  refine ⟨hne, hdes, ?_⟩
  intro I O eI ρ_anc h_anc D_qnc D_hyb
  have hloc := witness_local1D_qnc_recursiveSchmidtDecomp.1
  have hqnc := tvDist_parallelQNCOracle_approxUnitaryDesign_le (n := 2) (t := 2) (m := 4)
    (dPre := 1) (dPost := 1) (by omega) (by norm_num) hdes
    witnessLocal1DCircuit4 hloc witnessLocal1DCircuit4 I O eI ρ_anc h_anc
  have hhyb := tvDist_parallelHybridOracle_approxUnitaryDesign_le (n := 2) (t := 2)
    (dPre := 1) (dPost := 1) (s := 4) (dC := 1) (q := 1) (by omega) (by norm_num) hdes
    witnessLocal1DCircuit4 hloc witnessLocal1DCircuit4 ρ_anc h_anc witnessOrCircuit4
    (by decide) witness_ac0_or_and_hybrid.2.1 witness_ac0_or_and_hybrid.2.2.1
    (δ := 1) (by norm_num)
  exact ⟨hqnc, hhyb⟩

end Papers.arxiv_2507_18796
