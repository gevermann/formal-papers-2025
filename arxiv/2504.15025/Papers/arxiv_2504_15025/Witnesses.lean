module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex B. Grilo, Álvaro Yángüez, "Quantum
   pseudoresources imply cryptography", arXiv:2504.15025, https://arxiv.org/abs/2504.15025, DOI:
   https://doi.org/10.62056/ahbngyl7s. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15025.LockedEntanglement
public import Papers.arxiv_2504_15025.Pseudoentanglement

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Non-Degenerate Intended-Domain Witnesses (`arXiv:2504.15025`)

This module provides unconditional, non-degenerate, intended-domain witnesses (proved under standard
Lean axioms) for the core carriers, resource theories, quantum state generators, distinguishers,
interactive LOCC circuits, canonical commitments, and asymptotic entanglement chains formalized in
`Papers.arxiv_2504_15025`:
* `witness_entangled_vs_separable`: `Φ⁺ = eprState 1` vs `|00⟩⟨00|` (non-separability, exact
  `E_{A/B}(Φ⁺) = E_R(Φ⁺) = 1`, `E_R(|00⟩⟨00|) = 0`, positive trace distance).
* `separableResourceTheory` & `witness_quantumResourceTheory_nondegenerate`: concrete closed,
  convex, full-rank `QuantumResourceTheory` of bipartite separable states with a genuinely
  non-free entangled state of resource `R_rel = 1 > 0` and a non-trivial LOCC free operation.
* `bellStateGenerator`, `keyedBellOrZeroGenerator`, &
  `witness_qptStateGenerators_and_distinguisher`: genuinely entangling Hadamard+CNOT
  `QPTStateGenerator` and 1-bit `KeyedQPTStateGenerator`, paired with a
  `NonUniformQPTDistinguisher` separating `|Φ⁺⟩` (accept prob `1`) from `|00⟩` (`1 / 2`).
* `bitCanonicalCommitment` & `witness_canonicalQuantumCommitment_binding`: concrete non-degenerate
  `CanonicalQuantumCommitment` (`|0⟩` vs `|1⟩`) satisfying `HonestStatisticalBinding`.
* `interactiveOneRoundLOCC` & `witness_asymptotic_entanglement_chain`: concrete 1-round interactive
  `LOCCCircuit` (`rounds = 1, c = 1, gateCount = 5`) and exact extremality tightness
  `E_D^∞(Φ⁺) = E_R^∞(Φ⁺) = E_C^∞(Φ⁺) = 1` vs `E_R^∞(|00⟩⟨00|) = 0`.
-/

public section

namespace Papers.arxiv_2504_15025

open Matrix Finset Cslib.Quantum Cslib.Crypto Turing.MultiTapeTM Filter
open scoped MatrixOrder ComplexOrder Kronecker NNReal Topology

section NonDegenerateWitnesses

/-! ### 1. Entangled Bell state `Φ⁺` vs separable product state `|00⟩⟨00|` -/

/-- The 2-qubit separable product state `|00⟩⟨00|` on `(Fin 1 → Bool) × (Fin 1 → Bool)`. -/
@[expose] noncomputable def zeroTwoQubit :
    Matrix ((Fin 1 → Bool) × (Fin 1 → Bool)) ((Fin 1 → Bool) × (Fin 1 → Bool)) ℂ :=
  pureState (ket (fun _ : Fin 1 => false)) ⊗ₖ pureState (ket (fun _ : Fin 1 => false))

theorem isDensityMatrix_zeroTwoQubit : IsDensityMatrix zeroTwoQubit :=
  isDensityMatrix_kronecker (isDensityMatrix_pureState (by simp))
    (isDensityMatrix_pureState (by simp))

theorem isSeparable_zeroTwoQubit : IsSeparable zeroTwoQubit :=
  isSeparable_kronecker (isDensityMatrix_pureState (by simp))
    (isDensityMatrix_pureState (by simp))

theorem entanglementEntropy_eprState_one : entanglementEntropy (eprState 1) = 1 := by
  rw [eprState_eq, entanglementEntropy_eq, partialTraceRight_pureState_maxEntangled,
    vonNeumannEntropy_maximallyMixed]
  simp

theorem fidelity_zeroTwoQubit_eprState_one : fidelity zeroTwoQubit (eprState 1) = 1 / 2 := by
  rw [eprState_eq, fidelity_pureState_right isDensityMatrix_zeroTwoQubit.posSemidef
    norm_maxEntangled, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, zeroTwoQubit, kroneckerMap_apply,
    pureState_apply, ket_apply, maxEntangled_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (fun _ : Fin 1 => false)]
  · rw [Finset.sum_eq_single (fun _ : Fin 1 => false)]
    · rw [Finset.sum_eq_single (fun _ : Fin 1 => false)]
      · rw [Finset.sum_eq_single (fun _ : Fin 1 => false)]
        · simp only [↓reduceIte, mul_one, star_one, one_mul, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, pow_one, Nat.cast_ofNat, Complex.star_def, Complex.conj_ofReal,
            ← Complex.ofReal_mul, Complex.ofReal_re, ← mul_inv]
          rw [Real.mul_self_sqrt (by norm_num)]
          norm_num
        · intro b₂ _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro a₂ _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro b₁ _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro a₁ _ hne; simp [hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Non-degenerate 2-qubit witness separating `Φ⁺ = eprState 1` from `|00⟩⟨00|`. -/
theorem witness_entangled_vs_separable :
    IsDensityMatrix (eprState 1) ∧
    IsDensityMatrix zeroTwoQubit ∧
    entanglementEntropy (eprState 1) = 1 ∧
    relativeEntropyOfEntanglement (eprState 1) = 1 ∧
    ¬ IsSeparable (eprState 1) ∧
    IsSeparable zeroTwoQubit ∧
    relativeEntropyOfEntanglement zeroTwoQubit = 0 ∧
    0 < traceDistance (eprState 1) zeroTwoQubit := by
  have hER1 : relativeEntropyOfEntanglement (eprState 1) = 1 := by
    simpa using relativeEntropyOfEntanglement_eprState 1
  have hnotSep : ¬ IsSeparable (eprState 1) := fun hsep => by
    have h0 := relativeEntropyOfEntanglement_eq_zero_of_isSeparable hsep
    linarith
  have hER0 : relativeEntropyOfEntanglement zeroTwoQubit = 0 :=
    relativeEntropyOfEntanglement_eq_zero_of_isSeparable isSeparable_zeroTwoQubit
  have htd : 0 < traceDistance (eprState 1) zeroTwoQubit := by
    have hdiff := fidelity_pureState_sub_le_traceDistance (isDensityMatrix_eprState 1)
      isDensityMatrix_zeroTwoQubit (norm_maxEntangled (ι := Fin 1 → Bool))
    rw [← eprState_eq, fidelity_self (isDensityMatrix_eprState 1),
      fidelity_zeroTwoQubit_eprState_one] at hdiff
    linarith
  exact ⟨isDensityMatrix_eprState 1, isDensityMatrix_zeroTwoQubit,
    entanglementEntropy_eprState_one, hER1, hnotSep, isSeparable_zeroTwoQubit, hER0, htd⟩

/-! ### 2. Compactness of separable states & non-degenerate `QuantumResourceTheory` -/

private theorem densityMatrix_entry_norm_le_one {α : Type*} [Fintype α]
    {ρ : Matrix α α ℂ} (hρ : IsDensityMatrix ρ) (i j : α) : ‖ρ i j‖ ≤ 1 := by
  classical
  have hdiag_nn : ∀ k : α, 0 ≤ (ρ k k).re := fun k =>
    (Complex.nonneg_iff.mp (hρ.posSemidef.diag_nonneg (i := k))).1
  have hdiag_im : ∀ k : α, (ρ k k).im = 0 := fun k =>
    (Complex.nonneg_iff.mp (hρ.posSemidef.diag_nonneg (i := k))).2.symm
  have htr_re : ∑ k : α, (ρ k k).re = 1 := by
    simpa [Matrix.trace, Complex.re_sum] using congrArg Complex.re hρ.trace_eq_one
  by_cases hij : i = j
  · subst hij
    have hle : (ρ i i).re ≤ 1 := by
      rw [← htr_re]
      exact Finset.single_le_sum (fun k _ => hdiag_nn k) (Finset.mem_univ i)
    have hnorm : ‖ρ i i‖ = (ρ i i).re := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, hdiag_im i]
      simp [Real.sqrt_sq (hdiag_nn i)]
    linarith
  · by_cases h0 : ρ i j = 0
    · simp [h0]
    · let c : ℂ := -(star (ρ i j) / (‖ρ i j‖ : ℂ))
      let x : α → ℂ := fun k => if k = i then 1 else if k = j then c else 0
      have hquad := hρ.posSemidef.dotProduct_mulVec_nonneg x
      have hne_ji : j ≠ i := Ne.symm hij
      have hmx : ∀ k : α, (ρ *ᵥ x) k = ρ k i + ρ k j * c := fun k => by
        change ∑ l : α, ρ k l * x l = _
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne_ji, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase _ _ hj_mem]
        have hrest : ∑ l ∈ (Finset.univ.erase i).erase j, ρ k l * x l = 0 :=
          Finset.sum_eq_zero fun l hl => by
            have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
            have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
            simp [x, hli, hlj]
        rw [hrest, add_zero]
        simp only [x, ↓reduceIte, mul_one, hne_ji]
      have hval : star x ⬝ᵥ (ρ *ᵥ x) =
          ρ i i + ρ i j * c + star c * ρ j i + star c * c * ρ j j := by
        change ∑ l : α, star (x l) * (ρ *ᵥ x) l = _
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne_ji, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase _ _ hj_mem]
        have hrest : ∑ l ∈ (Finset.univ.erase i).erase j, star (x l) * (ρ *ᵥ x) l = 0 :=
          Finset.sum_eq_zero fun l hl => by
            have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
            have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
            simp [x, hli, hlj]
        rw [hrest, add_zero, hmx i, hmx j]
        simp only [x, ↓reduceIte, star_one, one_mul, hne_ji]
        ring
      have hnorm_pos : (0 : ℝ) < ‖ρ i j‖ := norm_pos_iff.mpr h0
      have hmul_c : ρ i j * c = -((‖ρ i j‖ : ℝ) : ℂ) := by
        dsimp only [c]
        have hne : ((‖ρ i j‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
        have hcc : ρ i j * (starRingEnd ℂ) (ρ i j) = ((‖ρ i j‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj', Complex.ofReal_pow]
        rw [mul_neg, mul_div_assoc', Complex.star_def, hcc, Complex.ofReal_pow, sq]
        field_simp [hne]
      have hji : ρ j i = star (ρ i j) := by
        have hh := congrFun (congrFun hρ.posSemidef.isHermitian.eq j) i
        simpa [conjTranspose_apply] using hh.symm
      have hstar_mul : star c * ρ j i = -((‖ρ i j‖ : ℝ) : ℂ) := by
        rw [hji, ← star_mul', mul_comm, hmul_c, Complex.star_def, map_neg, Complex.conj_ofReal]
      have hc_norm : star c * c = 1 := by
        dsimp only [c]
        have hne : ((‖ρ i j‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
        rw [star_neg, neg_mul_neg, star_div₀, star_star, Complex.star_def, Complex.conj_ofReal,
          div_mul_div_comm, Complex.mul_conj', sq]
        field_simp [hne]
      rw [hval, hmul_c, hstar_mul, hc_norm, one_mul] at hquad
      have hre : 0 ≤ (ρ i i).re - 2 * ‖ρ i j‖ + (ρ j j).re := by
        have h := (Complex.nonneg_iff.mp hquad).1
        simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re] at h
        linarith
      have hsum_ij : (ρ i i).re + (ρ j j).re ≤ 1 := by
        rw [← htr_re]
        have hsub : ({i, j} : Finset α) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hdiag_nn k
        rw [Finset.sum_pair hij] at hle
        exact hle
      linarith

private theorem isCompact_densityMatrices (α : Type*) [Fintype α] :
    IsCompact {ρ : Matrix α α ℂ | IsDensityMatrix ρ} := by
  let box : Set (Matrix α α ℂ) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  have hsub : {ρ : Matrix α α ℂ | IsDensityMatrix ρ} ⊆ box := fun ρ hρ i _ j _ => by
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact densityMatrix_entry_norm_le_one hρ i j
  have hclosed : IsClosed {ρ : Matrix α α ℂ | IsDensityMatrix ρ} := by
    have heq : {ρ : Matrix α α ℂ | IsDensityMatrix ρ} =
        ({ρ : Matrix α α ℂ | ρ.IsHermitian} ∩
          ⋂ x : α → ℂ, {ρ : Matrix α α ℂ | (0 : ℂ) ≤ star x ⬝ᵥ (ρ *ᵥ x)}) ∩
          {ρ : Matrix α α ℂ | ρ.trace = 1} := by
      ext ρ
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · intro h
        exact ⟨⟨h.posSemidef.isHermitian, fun x => h.posSemidef.dotProduct_mulVec_nonneg x⟩,
          h.trace_eq_one⟩
      · rintro ⟨⟨hh, hnn⟩, htr⟩
        exact ⟨posSemidef_iff_dotProduct_mulVec.mpr ⟨hh, hnn⟩, htr⟩
    rw [heq]
    have h1 : IsClosed {ρ : Matrix α α ℂ | ρ.IsHermitian} := by
      have hset : {ρ : Matrix α α ℂ | ρ.IsHermitian} =
          ⋂ i : α, ⋂ j : α, {ρ : Matrix α α ℂ | star (ρ j i) = ρ i j} := by
        ext ρ
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, IsHermitian, ← Matrix.ext_iff,
          conjTranspose_apply]
      rw [hset]
      refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq ?_ ?_
      · exact continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
      · exact (continuous_apply j).comp (continuous_apply i)
    have hsum_cont : ∀ (s : Finset α) (f : α → Matrix α α ℂ → ℂ),
        (∀ a ∈ s, Continuous (f a)) → Continuous fun ρ => ∑ a ∈ s, f a ρ := by
      intro s f hf
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hf a (Finset.mem_insert_self a s)).add
          (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
    have hentry : ∀ i j : α, Continuous fun ρ : Matrix α α ℂ => ρ i j := fun i j =>
      (continuous_apply j).comp (continuous_apply i)
    have h2 : IsClosed (⋂ x : α → ℂ, {ρ : Matrix α α ℂ | (0 : ℂ) ≤ star x ⬝ᵥ (ρ *ᵥ x)}) := by
      refine isClosed_iInter fun x => ?_
      have hcont : Continuous (fun ρ : Matrix α α ℂ => star x ⬝ᵥ (ρ *ᵥ x)) := by
        change Continuous fun ρ : Matrix α α ℂ => ∑ i : α, star (x i) * ∑ j : α, ρ i j * x j
        refine hsum_cont _ _ fun i _ => continuous_const.mul ?_
        refine hsum_cont _ _ fun j _ => (hentry i j).mul continuous_const
      have hset : {ρ : Matrix α α ℂ | (0 : ℂ) ≤ star x ⬝ᵥ (ρ *ᵥ x)} =
          {ρ : Matrix α α ℂ | 0 ≤ (star x ⬝ᵥ (ρ *ᵥ x)).re} ∩
          {ρ : Matrix α α ℂ | (star x ⬝ᵥ (ρ *ᵥ x)).im = 0} := by
        ext ρ
        change ((0 : ℂ) ≤ star x ⬝ᵥ (ρ *ᵥ x)) ↔
          0 ≤ (star x ⬝ᵥ (ρ *ᵥ x)).re ∧ (star x ⬝ᵥ (ρ *ᵥ x)).im = 0
        rw [Complex.nonneg_iff, eq_comm]
      rw [hset]
      exact (isClosed_le continuous_const (Complex.continuous_re.comp hcont)).inter
        (isClosed_eq (Complex.continuous_im.comp hcont) continuous_const)
    have h3 : IsClosed {ρ : Matrix α α ℂ | ρ.trace = 1} := by
      refine isClosed_eq ?_ continuous_const
      change Continuous fun ρ : Matrix α α ℂ => ∑ i : α, ρ i i
      exact hsum_cont _ _ fun i _ => hentry i i
    exact (h1.inter h2).inter h3
  exact hbox.of_isClosed_subset hclosed hsub

theorem isCompact_separableStates (ι κ : Type*) [Fintype ι] [Fintype κ] :
    IsCompact (separableStates ι κ) := by
  have hprod : IsCompact {ρ : Matrix (ι × κ) (ι × κ) ℂ | IsProductState ρ} := by
    have heq : {ρ : Matrix (ι × κ) (ι × κ) ℂ | IsProductState ρ} =
        (fun p : Matrix ι ι ℂ × Matrix κ κ ℂ => p.1 ⊗ₖ p.2) ''
          ({ρA | IsDensityMatrix ρA} ×ˢ {ρB | IsDensityMatrix ρB}) := by
      ext ρ; simp [isProductState_iff, eq_comm]
    rw [heq]
    refine ((isCompact_densityMatrices ι).prod (isCompact_densityMatrices κ)).image ?_
    change Continuous fun (p : Matrix ι ι ℂ × Matrix κ κ ℂ) =>
      fun (a b : ι × κ) => p.1 a.1 b.1 * p.2 a.2 b.2
    refine continuous_pi fun a => continuous_pi fun b => ?_
    have h1 : Continuous fun p : Matrix ι ι ℂ × Matrix κ κ ℂ => p.1 a.1 b.1 :=
      (continuous_apply b.1).comp ((continuous_apply a.1).comp continuous_fst)
    have h2 : Continuous fun p : Matrix ι ι ℂ × Matrix κ κ ℂ => p.2 a.2 b.2 :=
      (continuous_apply b.2).comp ((continuous_apply a.2).comp continuous_snd)
    exact h1.mul h2
  rw [separableStates_eq_convexHull]
  exact hprod.convexHull

theorem isClosed_separableStates (ι κ : Type*) [Fintype ι] [Fintype κ] :
    IsClosed (separableStates ι κ) :=
  (isCompact_separableStates ι κ).isClosed

/-- Canonical bipartite separable-state `QuantumResourceTheory` on `2 n(λ)` qubits. -/
noncomputable def separableResourceTheory (n : ℕ → ℕ) :
    QuantumResourceTheory (fun lam => n lam + n lam) where
  freeStates lam :=
    flattenBipartite (n lam) (n lam) '' separableStates (Fin (n lam) → Bool) (Fin (n lam) → Bool)
  isDensity lam := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact isDensityMatrix_reindex _ (isDensityMatrix_of_mem_separableStates hσ)
  isClosed lam := by
    have hcont : Continuous (flattenBipartite (n lam) (n lam)) := by
      change Continuous fun (A : Matrix ((Fin (n lam) → Bool) × (Fin (n lam) → Bool))
          ((Fin (n lam) → Bool) × (Fin (n lam) → Bool)) ℂ) =>
        fun x y => A ((bitAppendEquiv (n lam) (n lam)).symm x)
          ((bitAppendEquiv (n lam) (n lam)).symm y)
      exact continuous_pi fun x => continuous_pi fun y =>
        (continuous_apply ((bitAppendEquiv (n lam) (n lam)).symm y)).comp
          (continuous_apply ((bitAppendEquiv (n lam) (n lam)).symm x))
    exact ((isCompact_separableStates _ _).image hcont).isClosed
  convex lam := by
    rintro _ ⟨σ₁, h₁, rfl⟩ _ ⟨σ₂, h₂, rfl⟩ a b ha hb hab
    refine ⟨a • σ₁ + b • σ₂, convex_separableStates h₁ h₂ ha hb hab, ?_⟩
    ext x y
    simp [flattenBipartite_apply]
  hasFullRank lam := by
    obtain ⟨σ₀, hσ₀, hpos⟩ := exists_posDef_separable
      (ι := Fin (n lam) → Bool) (κ := Fin (n lam) → Bool)
    refine ⟨flattenBipartite (n lam) (n lam) σ₀, ⟨σ₀, hσ₀, rfl⟩, ?_⟩
    exact hpos.submatrix (bitAppendEquiv (n lam) (n lam)).symm.injective

/-- Non-degenerate witness for `QuantumResourceTheory` and `IsFreeOperation`:
`separableResourceTheory` contains `|00⟩⟨00|`, excludes `Φ⁺`, assigns `R_rel(Φ⁺) = 1 > 0`, and
every LOCC map is a free operation. -/
theorem witness_quantumResourceTheory_nondegenerate (lam : ℕ) :
    let R := separableResourceTheory (fun _ => 1)
    flattenBipartite 1 1 zeroTwoQubit ∈ R.freeStates lam ∧
    flattenBipartite 1 1 (eprState 1) ∉ R.freeStates lam ∧
    relativeEntropyOfResource (R.freeStates lam) (flattenBipartite 1 1 (eprState 1)) = 1 ∧
    R.IsFreeOperation lam lam
      (fun ρ => flattenBipartite 1 1 ((LOCCMap.id _ _).apply (unflattenBipartite 1 1 ρ))) := by
  intro R
  have hmem : flattenBipartite 1 1 zeroTwoQubit ∈ R.freeStates lam :=
    ⟨zeroTwoQubit, isSeparable_iff_mem_separableStates.mp isSeparable_zeroTwoQubit, rfl⟩
  have hnotmem : flattenBipartite 1 1 (eprState 1) ∉ R.freeStates lam := by
    rintro ⟨σ, hσ, heq⟩
    have hEq : σ = eprState 1 := by
      have h := congrArg (unflattenBipartite 1 1) heq
      simpa [unflattenBipartite_flattenBipartite] using h
    rw [hEq] at hσ
    exact witness_entangled_vs_separable.2.2.2.2.1 (isSeparable_iff_mem_separableStates.mpr hσ)
  have hRrel : relativeEntropyOfResource (R.freeStates lam) (flattenBipartite 1 1 (eprState 1)) =
      1 := by
    have hset :
        {r : ℝ | ∃ σ ∈ R.freeStates lam,
            relativeEntropyBits (flattenBipartite 1 1 (eprState 1)) σ = (r : WithTop ℝ)} =
        {r : ℝ | ∃ σ ∈ separableStates (Fin 1 → Bool) (Fin 1 → Bool),
            relativeEntropyBits (eprState 1) σ = (r : WithTop ℝ)} := by
      ext r
      constructor
      · rintro ⟨_, ⟨σ, hσ, rfl⟩, hr⟩
        refine ⟨σ, hσ, ?_⟩
        rw [flattenBipartite_eq_reindex, flattenBipartite_eq_reindex] at hr
        rw [relativeEntropyBits_reindex (bitAppendEquiv 1 1)
          (isDensityMatrix_eprState 1).posSemidef.isHermitian
          (isDensityMatrix_of_mem_separableStates hσ).posSemidef] at hr
        exact hr
      · rintro ⟨σ, hσ, hr⟩
        refine ⟨flattenBipartite 1 1 σ, ⟨σ, hσ, rfl⟩, ?_⟩
        rw [flattenBipartite_eq_reindex, flattenBipartite_eq_reindex]
        rw [relativeEntropyBits_reindex (bitAppendEquiv 1 1)
          (isDensityMatrix_eprState 1).posSemidef.isHermitian
          (isDensityMatrix_of_mem_separableStates hσ).posSemidef]
        exact hr
    rw [relativeEntropyOfResource_eq, hset, ← relativeEntropyOfResource_eq,
      ← relativeEntropyOfEntanglement_eq]
    simpa using relativeEntropyOfEntanglement_eprState 1
  have hfree : R.IsFreeOperation lam lam
      (fun ρ => flattenBipartite 1 1 ((LOCCMap.id _ _).apply (unflattenBipartite 1 1 ρ))) := by
    rintro _ ⟨σ, hσ, rfl⟩
    dsimp only [R, separableResourceTheory]
    rw [unflattenBipartite_flattenBipartite]
    exact ⟨_, isSeparable_iff_mem_separableStates.mp
      ((LOCCMap.id _ _).isSeparable_apply (isSeparable_iff_mem_separableStates.mpr hσ)), rfl⟩
  exact ⟨hmem, hnotmem, hRrel, hfree⟩

/-! ### 3. Genuinely entangling `QPTStateGenerator`, keyed generator, and distinguisher -/

/-- A genuinely entangling 2-qubit uniform QPT state generator implementing `H_0` followed by
`CNOT_{0 → 1}` to prepare the Bell state `|Φ⁺⟩`. -/
@[expose] def bellStateGenerator : QPTStateGenerator where
  outQubits := fun _ => 1 + 1
  ancQubits := fun _ => 0
  gates := fun _ => [(true, 0, []), (false, 1, [0])]
  computable_out := ComputableInPolyTime.const 2
  computable_anc := ComputableInPolyTime.const 0
  computable_gates := ComputableInPolyTime.const [(true, 0, []), (false, 1, [0])]
  wf := fun _ g hg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact ⟨by omega, rfl⟩
    · refine ⟨by simp, by simp, fun w hw => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> omega

private theorem bellCircuit_eval_zero (y : Fin (1 + 1 + 0) → Bool) :
    (Circuit.matrix (Circuit.ofCodes (1 + 1 + 0) [(true, 0, []), (false, 1, [0])])).1
        y (fun _ => false) =
      if y ⟨0, by omega⟩ = y ⟨1, by omega⟩ then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
  have hwfH : GateCode.WellFormed (1 + 1 + 0) (true, 0, []) := ⟨by omega, rfl⟩
  have hwfC : GateCode.WellFormed (1 + 1 + 0) (false, 1, [0]) := by
    refine ⟨by simp, by simp, fun w hw => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> omega
  obtain ⟨pgH, hpgH⟩ := Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr hwfH)
  obtain ⟨pgC, hpgC⟩ := Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr hwfC)
  have hof : Circuit.ofCodes (1 + 1 + 0) [(true, 0, []), (false, 1, [0])] = [pgH, pgC] := by
    simp [Circuit.ofCodes, hpgH, hpgC]
  have hlhs : ((Circuit.ofCodes (1 + 1 + 0) [(true, 0, []), (false, 1, [0])]).eval
      (ket (fun _ => false))).ofLp y =
      (Circuit.matrix (Circuit.ofCodes (1 + 1 + 0) [(true, 0, []), (false, 1, [0])])).1
        y (fun _ => false) := by
    simp [Circuit.eval, mulVec, dotProduct]
  rw [← hlhs, hof, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_nil]
  have hh := GateCode.eval_toPlacedGate_hadamard_ket hpgH (by omega)
    (fun _ : Fin (1 + 1 + 0) => false)
  rw [hh, map_sum]
  simp only [Fintype.sum_bool, Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_mul, map_smul]
  have hcnot : ∀ c : Bool,
      pgC.eval (ket (Function.update (fun _ : Fin (1 + 1 + 0) => false) ⟨0, by omega⟩ c)) =
        ket (fun _ : Fin (1 + 1 + 0) => c) := by
    intro c
    have h := GateCode.eval_toPlacedGate_ket hpgC (by omega)
      (Function.update (fun _ : Fin (1 + 1 + 0) => false) ⟨0, by omega⟩ c)
    rw [h]
    congr 1; funext i
    have hi : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by omega
    rcases hi with h0 | h1
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [hi0]
      simp [Function.update]
    · have hi1 : i = ⟨1, by omega⟩ := Fin.ext h1
      rw [hi1]
      simp [Function.update]
  rw [hcnot true, hcnot false]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, ket_apply,
    smul_eq_mul]
  have htf : (fun _ : Fin (1 + 1 + 0) => true) ≠ (fun _ => false) := fun h =>
    Bool.false_ne_true (congrFun h ⟨0, by omega⟩).symm
  have hy_cases : y = (fun _ => true) ∨ y = (fun _ => false) ∨
      y ⟨0, by omega⟩ ≠ y ⟨1, by omega⟩ := by
    cases h0 : y ⟨0, by omega⟩ <;> cases h1 : y ⟨1, by omega⟩
    · right; left; funext i; fin_cases i <;> [exact h0; exact h1]
    · right; right; simp
    · right; right; simp
    · left; funext i; fin_cases i <;> [exact h0; exact h1]
  rcases hy_cases with rfl | rfl | hne
  · simp [htf]
  · simp [htf.symm]
  · have hnt : y ≠ fun _ => true := fun h => hne (by simp [h])
    have hnf : y ≠ fun _ => false := fun h => hne (by simp [h])
    rw [ite_eq_right hnt, ite_eq_right hnf, ite_eq_right hne]
    simp

theorem bellStateGenerator_outputState (lam : ℕ) :
    bellStateGenerator.outputState lam = flattenBipartite 1 1 (eprState 1) := by
  refine Matrix.ext fun x y => ?_
  rw [QPTStateGenerator.outputState_apply]
  let r₀ : Fin (bellStateGenerator.ancQubits lam) → Bool := fun i => i.elim0
  rw [Finset.sum_eq_single r₀ (fun r _ hne => absurd (funext fun i => i.elim0) hne)
    (fun hm => absurd (Finset.mem_univ _) hm)]
  let x' : Fin (1 + 1) → Bool := x
  let y' : Fin (1 + 1) → Bool := y
  let r₀' : Fin 0 → Bool := r₀
  change (Circuit.matrix (Circuit.ofCodes (1 + 1 + 0) [(true, 0, []), (false, 1, [0])])).1
      (bitAppend x' r₀') (fun _ => false) *
    star ((Circuit.matrix (Circuit.ofCodes (1 + 1 + 0) [(true, 0, []), (false, 1, [0])])).1
      (bitAppend y' r₀') (fun _ => false)) = flattenBipartite 1 1 (eprState 1) x' y'
  rw [bellCircuit_eval_zero, bellCircuit_eval_zero]
  simp only [flattenBipartite_apply, eprState_eq,
    pureState_apply, maxEntangled_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    pow_one, Nat.cast_ofNat]
  have hiff : ∀ z : Fin (1 + 1) → Bool,
      bitAppend z r₀' ⟨0, by omega⟩ = bitAppend z r₀' ⟨1, by omega⟩ ↔
        ((bitAppendEquiv 1 1).symm z).1 = ((bitAppendEquiv 1 1).symm z).2 := by
    intro z
    simp only [bitAppend_apply, bitAppendEquiv_symm_apply]
    constructor
    · intro h; funext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
      simpa using h
    · intro h; simpa using congrFun h 0
  rw [if_congr (hiff x') rfl rfl, if_congr (hiff y') rfl rfl]

/-- A non-trivial 1-bit keyed QPT state generator outputting `|00⟩⟨00|` on key `false` and `Φ⁺`
on key `true`. -/
@[expose] def keyedBellOrZeroGenerator : KeyedQPTStateGenerator (fun _ => 1) where
  outQubits := fun _ => 1 + 1
  ancQubits := fun _ => 0
  gates := fun _ k => if k 0 then [(true, 0, []), (false, 1, [0])] else []
  computable_out := ComputableInPolyTime.const 2
  computable_anc := ComputableInPolyTime.const 0
  computable_gates := by
    have hsnd : ComputableInPolyTime (fun p : ℕ × List Bool => p.2)
        (encPair encUnary encBits) encBits := by fun_prop
    have hlen_nat : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.length)
        (encPair encUnary encBits) encUnary :=
      ComputableInPolyTime.length_bits_comp hsnd
    have hlen : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.length == 1)
        (encPair encUnary encBits) encBool :=
      ComputableInPolyTime.unary_beq hlen_nat (ComputableInPolyTime.const 1)
    have hhead : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.getD 0 false)
        (encPair encUnary encBits) encBool :=
      ComputableInPolyTime.bitsGetDWithInput hsnd (ComputableInPolyTime.const 0) false
    have hinner : ComputableInPolyTime
        (fun p : ℕ × List Bool =>
          if p.2.getD 0 false = true then [(true, 0, []), (false, 1, [0])] else [])
        (encPair encUnary encBits) (encList encGateCode) :=
      ComputableInPolyTime.ite' hhead
        (ComputableInPolyTime.const [(true, 0, []), (false, 1, [0])])
        (ComputableInPolyTime.const [])
    have heq : (fun p : ℕ × List Bool =>
          if h : p.2.length = 1 then
            (if (fun i : Fin 1 => p.2[i.1]'(by omega)) 0 then
              [(true, 0, []), (false, 1, [0])] else [])
          else []) =
        (fun p : ℕ × List Bool =>
          if (p.2.length == 1) = true then
            (if p.2.getD 0 false = true then [(true, 0, []), (false, 1, [0])] else [])
          else []) := by
      funext ⟨lam, l⟩
      cases l with
      | nil => simp
      | cons b rest =>
        cases rest with
        | nil => cases b <;> simp
        | cons _ _ => simp
    rw [heq]
    exact ComputableInPolyTime.ite' hlen hinner (ComputableInPolyTime.const [])
  wf := fun _ k g hg => by
    split_ifs at hg
    · exact bellStateGenerator.wf 0 g hg
    · cases hg

private def witnessIdLOCC : LOCCCircuit 1 1 1 1 where
  tA := 0
  tB := 0
  c := 0
  rounds := 0
  houtA := le_rfl
  houtB := le_rfl
  gatesA := fun i => i.elim0
  gatesB := fun i => i.elim0
  wfA := fun i => i.elim0
  wfB := fun i => i.elim0

private theorem witnessIdLOCC_apply
    (ρ : Matrix ((Fin 1 → Bool) × (Fin 1 → Bool)) ((Fin 1 → Bool) × (Fin 1 → Bool)) ℂ) :
    witnessIdLOCC.apply ρ = ρ := by
  have hpt := witnessIdLOCC.deferred_partialTrace_eq_apply ρ
  rw [← hpt]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rw [Cslib.Quantum.partialTraceRight_apply]
  have hdef : witnessIdLOCC.deferredGates = [] := rfl
  let tr₀ : witnessIdLOCC.TrashState :=
    (fun i => i.elim0, fun j => j.elim0, fun c => c.elim0, fun r => r.elim0)
  have htriv : ∀ tr : witnessIdLOCC.TrashState, tr = tr₀ := by
    rintro ⟨aT, bT, cT, rT⟩
    exact Prod.ext (funext fun i => i.elim0) (Prod.ext (funext fun j => j.elim0)
      (Prod.ext (funext fun c => c.elim0) (funext fun r => r.elim0)))
  rw [Finset.sum_eq_single tr₀ (fun x _ hne => absurd (htriv x) hne)
    (fun hm => absurd (Finset.mem_univ _) hm)]
  simp only [hdef, Circuit.ofCodes_nil, Circuit.matrix_nil, OneMemClass.coe_one, Matrix.one_mul,
    conjTranspose_one, Matrix.mul_one, Matrix.reindex_apply, Matrix.submatrix_apply,
    LOCCCircuit.padInputState_apply]
  have hvac : ∀ (x : Fin witnessIdLOCC.deferredWidth → Bool)
      (w : Fin witnessIdLOCC.deferredWidth), 1 + 1 ≤ (w : ℕ) → x w = false := by
    intro x w hw; have : (w : ℕ) < 2 := w.2; omega
  rw [ite_eq_left ⟨hvac _, hvac _⟩]
  have hrt : ∀ (a b : Fin 1 → Bool),
      (fun i : Fin 1 => witnessIdLOCC.deferredOutputEquiv.symm ((a, b), tr₀)
          ⟨i, by rw [LOCCCircuit.deferredWidth_eq]; dsimp [witnessIdLOCC]; omega⟩) = a ∧
      (fun j : Fin 1 => witnessIdLOCC.deferredOutputEquiv.symm ((a, b), tr₀)
          ⟨1 + j, by rw [LOCCCircuit.deferredWidth_eq]; dsimp [witnessIdLOCC]; omega⟩) = b := by
    intro a b
    have h := witnessIdLOCC.deferredOutputEquiv.apply_symm_apply ((a, b), tr₀)
    refine ⟨funext fun i => ?_, funext fun j => ?_⟩
    · have hi := congrFun (congrArg (fun q => q.1.1) h) i
      change witnessIdLOCC.deferredOutputEquiv.symm ((a, b), tr₀)
        ⟨witnessIdLOCC.aliceWireFn i, _⟩ = a i at hi
      have hidx : (⟨witnessIdLOCC.aliceWireFn i,
          by rw [LOCCCircuit.aliceWireFn_eq, LOCCCircuit.deferredWidth_eq]; dsimp [witnessIdLOCC];
             split_ifs <;> omega⟩ : Fin witnessIdLOCC.deferredWidth) =
          ⟨i, by rw [LOCCCircuit.deferredWidth_eq]; dsimp [witnessIdLOCC]; omega⟩ := by
        apply Fin.ext; dsimp only; rw [LOCCCircuit.aliceWireFn_eq]; simp
      rw [← hidx]; exact hi
    · have hj := congrFun (congrArg (fun q => q.1.2) h) j
      change witnessIdLOCC.deferredOutputEquiv.symm ((a, b), tr₀)
        ⟨witnessIdLOCC.bobWireFn j, _⟩ = b j at hj
      have hidx : (⟨witnessIdLOCC.bobWireFn j,
          by rw [LOCCCircuit.bobWireFn_eq, LOCCCircuit.deferredWidth_eq]; dsimp [witnessIdLOCC];
             split_ifs <;> omega⟩ : Fin witnessIdLOCC.deferredWidth) =
          ⟨1 + j, by rw [LOCCCircuit.deferredWidth_eq]; dsimp [witnessIdLOCC]; omega⟩ := by
        apply Fin.ext; dsimp only; rw [LOCCCircuit.bobWireFn_eq]; simp
      rw [← hidx]; exact hj
  rw [(hrt a₁ b₁).1, (hrt a₁ b₁).2, (hrt a₂ b₂).1, (hrt a₂ b₂).2]

/-- Non-degenerate witness for `QPTStateGenerator`, `KeyedQPTStateGenerator`, and
`NonUniformQPTDistinguisher`: the Hadamard+CNOT circuit prepares `Φ⁺`, the keyed generator switches
between `|00⟩⟨00|` and `Φ⁺`, and the Bell distinguisher achieves distinguishing advantage `1/2`. -/
theorem witness_qptStateGenerators_and_distinguisher (lam : ℕ) :
    ∃ D : NonUniformQPTDistinguisher (fun _ => 1 + 1),
      bellStateGenerator.outputState lam = flattenBipartite 1 1 (eprState 1) ∧
      keyedBellOrZeroGenerator.outputState lam (fun _ => true) =
        flattenBipartite 1 1 (eprState 1) ∧
      D.acceptProb lam (bellStateGenerator.outputState lam) = 1 ∧
      D.acceptProb lam (flattenBipartite 1 1 zeroTwoQubit) = 1 / 2 := by
  let Γ : EfficientLOCCFamily (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) :=
    ⟨fun _ => witnessIdLOCC, ⟨Polynomial.C 0, fun _ => by
      rw [LOCCCircuit.gateCount_eq]; simp [witnessIdLOCC]⟩⟩
  let D := loccBellDistinguisher (n := fun _ => 1) ⟨Polynomial.C 1, fun _ => by simp⟩ Γ
  have hkey_t : keyedBellOrZeroGenerator.outputState lam (fun _ => true) =
      bellStateGenerator.outputState lam := by
    refine Matrix.ext fun x y => ?_
    rw [keyedBellOrZeroGenerator.outputState_apply]
    let x' : Fin (bellStateGenerator.outQubits lam) → Bool := x
    let y' : Fin (bellStateGenerator.outQubits lam) → Bool := y
    change ∑ r : Fin (keyedBellOrZeroGenerator.ancQubits lam) → Bool, _ =
      bellStateGenerator.outputState lam x' y'
    rw [QPTStateGenerator.outputState_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [keyedBellOrZeroGenerator.pureVec_apply, keyedBellOrZeroGenerator.pureVec_apply]
    rfl
  refine ⟨D, bellStateGenerator_outputState lam,
    hkey_t.trans (bellStateGenerator_outputState lam), ?_, ?_⟩
  · rw [bellStateGenerator_outputState lam,
      loccBellDistinguisher_acceptProb _ Γ lam (isDensityMatrix_eprState 1)]
    dsimp only [Γ]
    rw [witnessIdLOCC_apply, fidelity_self (isDensityMatrix_eprState 1)]
  · rw [loccBellDistinguisher_acceptProb _ Γ lam isDensityMatrix_zeroTwoQubit]
    dsimp only [Γ]
    rw [witnessIdLOCC_apply, fidelity_zeroTwoQubit_eprState_one]

/-! ### 4. Concrete non-degenerate `CanonicalQuantumCommitment` (`|0⟩` vs `|1⟩`) -/

/-- A concrete 1-qubit `CanonicalQuantumCommitment` committing to `|0⟩` (`gates = []`) vs `|1⟩`
(`gates = [(false, 0, [])]`, i.e., Pauli-X on wire `0`). -/
@[expose] def bitCanonicalCommitment : CanonicalQuantumCommitment where
  gen0 :=
    { outQubits := fun _ => 1
      ancQubits := fun _ => 0
      gates := fun _ => []
      computable_out := ComputableInPolyTime.const 1
      computable_anc := ComputableInPolyTime.const 0
      computable_gates := ComputableInPolyTime.const []
      wf := fun _ _ hg => by cases hg }
  gen1 :=
    { outQubits := fun _ => 1
      ancQubits := fun _ => 0
      gates := fun _ => [(false, 0, [])]
      computable_out := ComputableInPolyTime.const 1
      computable_anc := ComputableInPolyTime.const 0
      computable_gates := ComputableInPolyTime.const [(false, 0, [])]
      wf := fun _ g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        subst hg
        exact ⟨by simp, by simp, fun w hw => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; omega⟩ }
  hout := rfl
  hanc := rfl

/-- Non-degenerate witness for `CanonicalQuantumCommitment` and `HonestStatisticalBinding`:
`bitCanonicalCommitment` produces distinct orthogonal committed states `|0⟩⟨0| ≠ |1⟩⟨1|` and
satisfies `HonestStatisticalBinding` unconditionally (with exact `0` binding norm). -/
theorem witness_canonicalQuantumCommitment_binding :
    bitCanonicalCommitment.HonestStatisticalBinding ∧
    ∀ lam, bitCanonicalCommitment.commitState false lam ≠
      bitCanonicalCommitment.commitState true lam := by
  have h0_pure : ∀ lam (c : Fin 1 → Bool) (r : Fin 0 → Bool),
      (bitCanonicalCommitment.gen0.pureVec lam).ofLp (c, r) =
        if c = fun _ => false then 1 else 0 := by
    intro lam c r
    change (Circuit.matrix (Circuit.ofCodes (1 + 0) [])).1 (bitAppend c r) (fun _ => false) = _
    simp only [Circuit.ofCodes_nil, Circuit.matrix_nil, OneMemClass.coe_one, Matrix.one_apply]
    have hiff : bitAppend c r = (fun _ => false) ↔ c = fun _ => false := by
      constructor
      · intro h; funext i
        have hi : i = 0 := Subsingleton.elim i 0; subst hi
        simpa [bitAppend_apply] using congrFun h ⟨0, by omega⟩
      · rintro rfl; funext i; simp [bitAppend_apply]
    exact if_congr hiff rfl rfl
  have h1_pure : ∀ lam (c : Fin 1 → Bool) (r : Fin 0 → Bool),
      (bitCanonicalCommitment.gen1.pureVec lam).ofLp (c, r) =
        if c = fun _ => true then 1 else 0 := by
    intro lam c r
    have hwfX : GateCode.WellFormed (1 + 0) (false, 0, []) :=
      ⟨by simp, by simp, fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; omega⟩
    obtain ⟨pgX, hpgX⟩ := Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr hwfX)
    have hof : Circuit.ofCodes (1 + 0) [(false, 0, [])] = [pgX] := by simp [Circuit.ofCodes, hpgX]
    change (Circuit.matrix (Circuit.ofCodes (1 + 0) [(false, 0, [])])).1
      (bitAppend c r) (fun _ => false) = _
    have hlhs : ((Circuit.ofCodes (1 + 0) [(false, 0, [])]).eval (ket (fun _ => false))).ofLp
        (bitAppend c r) =
        (Circuit.matrix (Circuit.ofCodes (1 + 0) [(false, 0, [])])).1
          (bitAppend c r) (fun _ => false) := by
      simp [Circuit.eval, mulVec, dotProduct]
    rw [← hlhs, hof, Circuit.eval_cons, Circuit.eval_nil,
      GateCode.eval_toPlacedGate_ket hpgX (by omega)]
    simp only [List.all_nil, Bool.xor_true, Bool.not_false, ket_apply]
    have hiff : bitAppend c r = Function.update (fun _ : Fin (1 + 0) => false) ⟨0, by omega⟩ true ↔
        c = fun _ => true := by
      constructor
      · intro h; funext i
        have hi : i = 0 := Subsingleton.elim i 0; subst hi
        have h0 := congrFun h ⟨0, by omega⟩
        simpa [bitAppend_apply] using h0
      · rintro rfl; funext i
        have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega); subst hi
        simp [bitAppend_apply]
    exact if_congr hiff rfl rfl
  have h0_gen : ∀ lam, bitCanonicalCommitment.gen0.outputState lam =
      pureState (ket (fun _ : Fin 1 => false)) := by
    intro lam; refine Matrix.ext fun c₁ c₂ => ?_
    rw [QPTStateGenerator.outputState_apply]
    let r₀ : Fin (bitCanonicalCommitment.gen0.ancQubits lam) → Bool := fun i => i.elim0
    rw [Finset.sum_eq_single r₀ (fun r _ hne => absurd (funext fun i => i.elim0) hne)
      (fun hm => absurd (Finset.mem_univ _) hm)]
    let c₁' : Fin 1 → Bool := c₁
    let c₂' : Fin 1 → Bool := c₂
    let r₀' : Fin 0 → Bool := r₀
    have hc1 : (bitCanonicalCommitment.gen0.pureVec lam).ofLp (c₁, r₀) =
        if c₁' = fun _ => false then 1 else 0 := h0_pure lam c₁' r₀'
    have hc2 : (bitCanonicalCommitment.gen0.pureVec lam).ofLp (c₂, r₀) =
        if c₂' = fun _ => false then 1 else 0 := h0_pure lam c₂' r₀'
    change (bitCanonicalCommitment.gen0.pureVec lam).ofLp (c₁, r₀) *
        star ((bitCanonicalCommitment.gen0.pureVec lam).ofLp (c₂, r₀)) =
      pureState (ket (fun _ : Fin 1 => false)) c₁' c₂'
    rw [hc1, hc2, pureState_apply, ket_apply, ket_apply]
  have h1_gen : ∀ lam, bitCanonicalCommitment.gen1.outputState lam =
      pureState (ket (fun _ : Fin 1 => true)) := by
    intro lam; refine Matrix.ext fun c₁ c₂ => ?_
    rw [QPTStateGenerator.outputState_apply]
    let r₀ : Fin (bitCanonicalCommitment.gen1.ancQubits lam) → Bool := fun i => i.elim0
    rw [Finset.sum_eq_single r₀ (fun r _ hne => absurd (funext fun i => i.elim0) hne)
      (fun hm => absurd (Finset.mem_univ _) hm)]
    let c₁' : Fin 1 → Bool := c₁
    let c₂' : Fin 1 → Bool := c₂
    let r₀' : Fin 0 → Bool := r₀
    have hc1 : (bitCanonicalCommitment.gen1.pureVec lam).ofLp (c₁, r₀) =
        if c₁' = fun _ => true then 1 else 0 := h1_pure lam c₁' r₀'
    have hc2 : (bitCanonicalCommitment.gen1.pureVec lam).ofLp (c₂, r₀) =
        if c₂' = fun _ => true then 1 else 0 := h1_pure lam c₂' r₀'
    change (bitCanonicalCommitment.gen1.pureVec lam).ofLp (c₁, r₀) *
        star ((bitCanonicalCommitment.gen1.pureVec lam).ofLp (c₂, r₀)) =
      pureState (ket (fun _ : Fin 1 => true)) c₁' c₂'
    rw [hc1, hc2, pureState_apply, ket_apply, ket_apply]
  have h0_out : ∀ lam, bitCanonicalCommitment.commitState false lam =
      pureState (ket (fun _ : Fin 1 => false)) := h0_gen
  have h1_out : ∀ lam, bitCanonicalCommitment.commitState true lam =
      pureState (ket (fun _ : Fin 1 => true)) := by
    intro lam; ext (c₁ : Fin 1 → Bool) (c₂ : Fin 1 → Bool)
    change bitCanonicalCommitment.gen1.outputState lam c₁ c₂ = _
    rw [h1_gen lam]
  refine ⟨?_, fun lam heq => ?_⟩
  · intro zDim ψ hψ U
    have hrf01 : rootFidelity (pureState (ket (fun _ : Fin 1 => false)))
        (pureState (ket (fun _ : Fin 1 => true))) = 0 := by
      rw [rootFidelity_pureState_right (isDensityMatrix_pureState (by simp)).posSemidef (by simp)]
      have htr0 : (pureState (ket (fun _ : Fin 1 => false)) *
          pureState (ket (fun _ : Fin 1 => true))).trace = 0 := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply, ket_apply]
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        by_cases ha : a = fun _ => false
        · subst ha
          have hne : (fun _ : Fin 1 => false) ≠ fun _ : Fin 1 => true := fun h =>
            Bool.false_ne_true (congrFun h 0)
          simp [hne]
        · simp [ha]
      rw [htr0]; simp
    have hnonpos : ∀ lam, honestBindingNorm (bitCanonicalCommitment.gen0.pureVec lam)
        (WithLp.toLp 2 fun p =>
          (bitCanonicalCommitment.gen1.pureVec lam).ofLp
            (p.1 ∘ finCongr rfl, p.2 ∘ finCongr rfl)) (ψ lam) (U lam) ≤ 0 := by
      intro lam
      have hle := honestBindingNorm_le_rootFidelity
        (ϕ₀ := bitCanonicalCommitment.gen0.pureVec lam)
        (ϕ₁ := bitCanonicalCommitment.gen1.pureVec lam)
        (bitCanonicalCommitment.gen1.norm_pureVec lam) (hψ lam) (U lam)
      have hrf : rootFidelity (bitCanonicalCommitment.gen0.outputState lam)
          (bitCanonicalCommitment.gen1.outputState lam) = 0 := by
        rw [h0_gen lam, h1_gen lam]
        exact hrf01
      have heq_phi : (WithLp.toLp 2 fun p : (Fin (bitCanonicalCommitment.gen0.outQubits lam) → Bool)
          × (Fin (bitCanonicalCommitment.gen0.ancQubits lam) → Bool) =>
          (bitCanonicalCommitment.gen1.pureVec lam).ofLp
            (p.1 ∘ finCongr rfl, p.2 ∘ finCongr rfl)) =
          bitCanonicalCommitment.gen1.pureVec lam := by
        ext ⟨c, r⟩; rfl
      rw [heq_phi]
      exact hle.trans hrf.le
    have hfun : (fun lam => Real.toNNReal (honestBindingNorm
        (bitCanonicalCommitment.gen0.pureVec lam)
        (WithLp.toLp 2 fun p =>
          (bitCanonicalCommitment.gen1.pureVec lam).ofLp
            (p.1 ∘ finCongr rfl, p.2 ∘ finCongr rfl)) (ψ lam) (U lam))) = fun _ => 0 := by
      funext lam
      exact Real.toNNReal_of_nonpos (hnonpos lam)
    change Negligible (fun lam => Real.toNNReal (honestBindingNorm
      (bitCanonicalCommitment.gen0.pureVec lam)
      (WithLp.toLp 2 fun p =>
        (bitCanonicalCommitment.gen1.pureVec lam).ofLp
          (p.1 ∘ finCongr rfl, p.2 ∘ finCongr rfl)) (ψ lam) (U lam)))
    rw [hfun]
    exact negligible_zero
  · rw [h0_out lam, h1_out lam] at heq
    have hval := congrFun (congrFun heq (fun _ => false)) (fun _ => false)
    have hne : (fun _ : Fin 1 => false) ≠ fun _ : Fin 1 => true := fun h =>
      Bool.false_ne_true (congrFun h 0)
    simp [pureState_apply, ket_apply, hne] at hval

/-! ### 5. Interactive 1-round `LOCCCircuit` and asymptotic entanglement chain witness -/

/-- A concrete 1-round interactive `LOCCCircuit` (`rounds = 1, c = 1`): Alice copies her input bit
onto the communication qubit via `CNOT_{0 → 1}` and measures it; Bob XORs the received message bit
onto his output qubit via `CNOT_{1 → 0}`. -/
@[expose] def interactiveOneRoundLOCC : LOCCCircuit 1 1 1 1 where
  tA := 0
  tB := 0
  c := 1
  rounds := 1
  houtA := le_rfl
  houtB := le_rfl
  gatesA := fun _ => [(false, 1, [0])]
  gatesB := fun _ => [(false, 0, [1])]
  wfA := fun _ g hg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg
    refine ⟨by simp, by simp, fun w hw => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> omega
  wfB := fun _ g hg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg
    refine ⟨by simp, by simp, fun w hw => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> omega

theorem interactiveOneRoundLOCC_gateCount : interactiveOneRoundLOCC.gateCount = 5 := by
  rw [LOCCCircuit.gateCount_eq]
  change 0 + 0 + 1 + ∑ _i : Fin 1, (1 + 1 + 2 * 1) = 5
  simp

private theorem reindex_mem_separableStates {α₁ α₂ β₁ β₂ : Type} [Fintype α₁] [Fintype α₂]
    [Fintype β₁] [Fintype β₂] (eA : α₁ ≃ α₂) (eB : β₁ ≃ β₂)
    {σ : Matrix (α₁ × β₁) (α₁ × β₁) ℂ} (hσ : σ ∈ separableStates α₁ β₁) :
    Matrix.reindex (Equiv.prodCongr eA eB) (Equiv.prodCongr eA eB) σ ∈
      separableStates α₂ β₂ := by
  let f : Matrix (α₁ × β₁) (α₁ × β₁) ℂ →ₗ[ℝ] Matrix (α₂ × β₂) (α₂ × β₂) ℂ :=
    { toFun := Matrix.reindex (Equiv.prodCongr eA eB) (Equiv.prodCongr eA eB)
      map_add' := fun M N => by ext x y; simp [Matrix.reindex_apply]
      map_smul' := fun c M => by ext x y; simp [Matrix.reindex_apply] }
  have hmem : f σ ∈ f '' separableStates α₁ β₁ := ⟨σ, hσ, rfl⟩
  rw [separableStates_eq_convexHull, LinearMap.image_convexHull] at hmem
  refine convexHull_min ?_ convex_separableStates hmem
  rintro _ ⟨_, hprod, rfl⟩
  obtain ⟨ρA, ρB, hA, hB, rfl⟩ := isProductState_iff.mp hprod
  have hkr : f (ρA ⊗ₖ ρB) = Matrix.reindex eA eA ρA ⊗ₖ Matrix.reindex eB eB ρB := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp [f, Matrix.reindex_apply, Matrix.submatrix_apply, kroneckerMap_apply]
  rw [hkr]
  exact isSeparable_iff_mem_separableStates.mp
    (isSeparable_kronecker (isDensityMatrix_reindex eA hA) (isDensityMatrix_reindex eB hB))

/-- Non-degenerate asymptotic entanglement chain witness on `Φ⁺ = eprState 1` and `|00⟩⟨00|`:
* `interactiveOneRoundLOCC` has `rounds = 1`, `c = 1`, `gateCount = 5 > 0`.
* `E_D^∞(Φ⁺) = E_R^∞(Φ⁺) = E_C^∞(Φ⁺) = 1` (extremality chain tightness).
* `E_R^∞(|00⟩⟨00|) = 0`, so `E_R^∞(Φ⁺) - E_R^∞(|00⟩⟨00|) = 1 > 0`. -/
theorem witness_asymptotic_entanglement_chain :
    interactiveOneRoundLOCC.gateCount = 5 ∧
    asymptoticDistillableEntanglement (eprState 1) = 1 ∧
    regularisedRelativeEntropyOfEntanglement (eprState 1) = 1 ∧
    asymptoticEntanglementCost (eprState 1) = 1 ∧
    regularisedRelativeEntropyOfEntanglement zeroTwoQubit = 0 := by
  have hER_bp : ∀ t : ℕ,
      relativeEntropyOfEntanglement (bipartitePower (eprState 1) t) = (t : ℝ) := by
    intro t
    have hbp : bipartitePower (eprState 1) t =
        Matrix.reindex
          (Equiv.prodCongr (flatPowerEquiv t 1).symm (flatPowerEquiv t 1).symm)
          (Equiv.prodCongr (flatPowerEquiv t 1).symm (flatPowerEquiv t 1).symm)
          (eprState (t * 1)) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      rw [bipartitePower_apply]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, eprState_eq, pureState_apply,
        maxEntangled_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.symm_symm,
        Prod.map_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
        Nat.cast_ofNat]
      have hiff : ∀ a b : Fin t → Fin 1 → Bool,
          (∀ j : Fin t, a j = b j) ↔ flatPowerEquiv t 1 a = flatPowerEquiv t 1 b := fun a b =>
        ⟨fun h => congrArg (flatPowerEquiv t 1) (funext h),
          fun h j => congrFun ((flatPowerEquiv t 1).injective h) j⟩
      by_cases h1 : ∀ j : Fin t, a₁ j = b₁ j
      · by_cases h2 : ∀ j : Fin t, a₂ j = b₂ j
        · rw [ite_eq_left ((hiff a₁ b₁).mp h1), ite_eq_left ((hiff a₂ b₂).mp h2)]
          have hprod : ∏ j : Fin t,
              ((if a₁ j = b₁ j then (((Real.sqrt ((2 : ℝ) ^ 1))⁻¹ : ℝ) : ℂ) else 0) *
                star (if a₂ j = b₂ j then (((Real.sqrt ((2 : ℝ) ^ 1))⁻¹ : ℝ) : ℂ) else 0)) =
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ t := by
            rw [Finset.prod_congr rfl fun j _ => by
              rw [ite_eq_left (h1 j), ite_eq_left (h2 j), pow_one],
              Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [hprod]
          simp only [mul_one, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
            ← Complex.ofReal_pow]
          congr 1
          rw [← mul_inv, Real.mul_self_sqrt (by norm_num), inv_pow, ← mul_inv,
            Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ t)]
        · push Not at h2
          obtain ⟨j₀, hj₀⟩ := h2
          rw [ite_eq_right (mt (hiff a₂ b₂).mpr (by push Not; exact ⟨j₀, hj₀⟩))]
          rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])]
          simp
      · push Not at h1
        obtain ⟨j₀, hj₀⟩ := h1
        rw [ite_eq_right (mt (hiff a₁ b₁).mpr (by push Not; exact ⟨j₀, hj₀⟩))]
        rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])]
        simp
    rw [hbp, relativeEntropyOfEntanglement_eq, relativeEntropyOfResource_eq]
    have hset :
        {r : ℝ | ∃ σ ∈ separableStates (Fin t → Fin 1 → Bool) (Fin t → Fin 1 → Bool),
          relativeEntropyBits (Matrix.reindex
            (Equiv.prodCongr (flatPowerEquiv t 1).symm (flatPowerEquiv t 1).symm)
            (Equiv.prodCongr (flatPowerEquiv t 1).symm (flatPowerEquiv t 1).symm)
            (eprState (t * 1))) σ = (r : WithTop ℝ)} =
        {r : ℝ | ∃ σ ∈ separableStates (Fin (t * 1) → Bool) (Fin (t * 1) → Bool),
          relativeEntropyBits (eprState (t * 1)) σ = (r : WithTop ℝ)} := by
      let eL := (flatPowerEquiv t 1).symm
      ext r; constructor
      · rintro ⟨σ, hσ, hr⟩
        refine ⟨Matrix.reindex (Equiv.prodCongr eL.symm eL.symm)
          (Equiv.prodCongr eL.symm eL.symm) σ,
          reindex_mem_separableStates eL.symm eL.symm hσ, ?_⟩
        have h1 := relativeEntropyBits_reindex (Equiv.prodCongr eL.symm eL.symm)
          (isDensityMatrix_reindex (Equiv.prodCongr eL eL)
            (isDensityMatrix_eprState (t * 1))).posSemidef.isHermitian
          (isDensityMatrix_of_mem_separableStates hσ).posSemidef
        have hback : Matrix.reindex (Equiv.prodCongr eL.symm eL.symm)
            (Equiv.prodCongr eL.symm eL.symm)
            (Matrix.reindex (Equiv.prodCongr eL eL) (Equiv.prodCongr eL eL)
              (eprState (t * 1))) = eprState (t * 1) := by
          ext ⟨x1, x2⟩ ⟨y1, y2⟩; simp [Matrix.reindex_apply, Matrix.submatrix_apply]
        rw [hback] at h1
        exact h1.trans hr
      · rintro ⟨σ, hσ, hr⟩
        refine ⟨Matrix.reindex (Equiv.prodCongr eL eL) (Equiv.prodCongr eL eL) σ,
          reindex_mem_separableStates eL eL hσ, ?_⟩
        rw [relativeEntropyBits_reindex (Equiv.prodCongr eL eL)
          (isDensityMatrix_eprState (t * 1)).posSemidef.isHermitian
          (isDensityMatrix_of_mem_separableStates hσ).posSemidef]
        exact hr
    rw [hset, ← relativeEntropyOfResource_eq, ← relativeEntropyOfEntanglement_eq,
      relativeEntropyOfEntanglement_eprState]
    simp
  have hER_epr : regularisedRelativeEntropyOfEntanglement (eprState 1) = 1 := by
    have htend := tendsto_relativeEntropyOfEntanglement_bipartitePower_div
      (isDensityMatrix_eprState 1)
    have hval : ∀ t : ℕ, 1 ≤ t →
        relativeEntropyOfEntanglement (bipartitePower (eprState 1) t) / (t : ℝ) = 1 := by
      intro t ht
      rw [hER_bp t]
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
      exact div_self ht_pos.ne'
    exact tendsto_nhds_unique htend
      ((tendsto_const_nhds (x := (1 : ℝ))).congr'
        ((Filter.eventually_ge_atTop 1).mono fun t ht => (hval t ht).symm))
  have hED_ge : 1 ≤ asymptoticDistillableEntanglement (eprState 1) := by
    rw [asymptoticDistillableEntanglement_eq]
    refine le_csInf ⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ ?_
    rintro _ ⟨ε, hε, rfl⟩
    have hstep : ∀ t : ℕ, 1 ≤ t →
        (1 : ℝ) ≤ oneShotDistillableEntanglement ε (bipartitePower (eprState 1) t) / (t : ℝ) := by
      intro t ht
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
      rw [le_div_iff₀ ht_pos, one_mul]
      let eL : (Fin t → Fin 1 → Bool) ≃ (Fin t → Bool) :=
        (flatPowerEquiv t 1).trans (Equiv.arrowCongr (finCongr (mul_one t)) (Equiv.refl Bool))
      let Γ : LOCCMap (Fin t → Fin 1 → Bool) (Fin t → Fin 1 → Bool) (Fin t → Bool) (Fin t → Bool) :=
        .localOp 1 1 (fun _ => Matrix.of fun y x => if y = eL x then 1 else 0)
          (fun _ => Matrix.of fun y x => if y = eL x then 1 else 0)
          (by
            ext x₁ x₂
            simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
              Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.one_apply]
            rw [Finset.sum_eq_single (eL x₁)]
            · by_cases h : x₁ = x₂
              · subst h; simp
              · simp [h, eL.injective.ne h]
            · intro y _ hne; simp [hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm)
          (by
            ext x₁ x₂
            simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
              Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.one_apply]
            rw [Finset.sum_eq_single (eL x₁)]
            · by_cases h : x₁ = x₂
              · subst h; simp
              · simp [h, eL.injective.ne h]
            · intro y _ hne; simp [hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm)
      have happ : Γ.apply (bipartitePower (eprState 1) t) = eprState t := by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        simp only [Γ, LOCCMap.apply_localOp, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply,
          of_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (eL.symm a₂)]
        · rw [Finset.sum_eq_single (eL.symm b₂)]
          · rw [Finset.sum_eq_single (eL.symm a₁)]
            · rw [Finset.sum_eq_single (eL.symm b₁)]
              · simp only [Equiv.apply_symm_apply, ↓reduceIte, mul_one, star_one, one_mul]
                rw [bipartitePower_apply]
                simp only [eprState_eq, pureState_apply, maxEntangled_apply,
                  Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
                  Nat.cast_ofNat]
                have hiff : ∀ x y : Fin t → Bool,
                    (∀ j : Fin t, eL.symm x j = eL.symm y j) ↔ x = y := fun x y =>
                  ⟨fun h => eL.symm.injective (funext h), fun h j => h ▸ rfl⟩
                by_cases h1 : a₁ = b₁
                · by_cases h2 : a₂ = b₂
                  · rw [ite_eq_left h1, ite_eq_left h2]
                    have hprod : ∏ j : Fin t,
                        ((if eL.symm a₁ j = eL.symm b₁ j then
                            (((Real.sqrt ((2 : ℝ) ^ 1))⁻¹ : ℝ) : ℂ) else 0) *
                          star (if eL.symm a₂ j = eL.symm b₂ j then
                            (((Real.sqrt ((2 : ℝ) ^ 1))⁻¹ : ℝ) : ℂ) else 0)) =
                        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ t := by
                      rw [Finset.prod_congr rfl fun j _ => by
                        rw [ite_eq_left ((hiff a₁ b₁).mpr h1 j),
                          ite_eq_left ((hiff a₂ b₂).mpr h2 j), pow_one],
                        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                    rw [hprod]
                    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
                      ← Complex.ofReal_pow]
                    congr 1
                    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), inv_pow, ← mul_inv,
                      Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ t)]
                  · have hne : ∃ j₀, eL.symm a₂ j₀ ≠ eL.symm b₂ j₀ := by
                      by_contra hall; push Not at hall; exact h2 ((hiff a₂ b₂).mp hall)
                    obtain ⟨j₀, hj₀⟩ := hne
                    rw [ite_eq_right h2, Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])]
                    simp
                · have hne : ∃ j₀, eL.symm a₁ j₀ ≠ eL.symm b₁ j₀ := by
                    by_contra hall; push Not at hall; exact h1 ((hiff a₁ b₁).mp hall)
                  obtain ⟨j₀, hj₀⟩ := hne
                  rw [ite_eq_right h1, Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])]
                  simp
              · intro x _ hne; simp [show b₁ ≠ eL x from fun h => hne (eL.symm_apply_eq.mpr h).symm]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro x _ hne; simp [show a₁ ≠ eL x from fun h => hne (eL.symm_apply_eq.mpr h).symm]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro x _ hne; simp [show b₂ ≠ eL x from fun h => hne (eL.symm_apply_eq.mpr h).symm]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro x _ hne; simp [show a₂ ≠ eL x from fun h => hne (eL.symm_apply_eq.mpr h).symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      refine le_oneShotDistillableEntanglement hε.2
        (isDensityMatrix_bipartitePower (isDensityMatrix_eprState 1) t) Γ ?_
      rw [happ, fidelity_self (isDensityMatrix_eprState t)]
      linarith [hε.1]
    have hbdd_abv : IsBoundedUnder (· ≤ ·) Filter.atTop (fun t : ℕ =>
        oneShotDistillableEntanglement ε (bipartitePower (eprState 1) t) / (t : ℝ)) := by
      refine ⟨(1 + 1) / (1 - ε),
        Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨1, fun t ht => ?_⟩)⟩
      have hdt := oneShotDistillableEntanglement_le_div hε.1.le hε.2
        (isDensityMatrix_bipartitePower (isDensityMatrix_eprState 1) t)
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
      have h1e : 0 < 1 - ε := sub_pos.mpr hε.2
      rw [hER_bp t] at hdt
      have hdiv : oneShotDistillableEntanglement ε (bipartitePower (eprState 1) t) / (t : ℝ) ≤
          ((t : ℝ) + 1) / (1 - ε) / (t : ℝ) :=
        div_le_div_of_nonneg_right hdt ht_pos.le
      refine hdiv.trans ?_
      rw [div_div, div_le_div_iff₀ (mul_pos h1e ht_pos) h1e]
      nlinarith [show (1 : ℝ) ≤ (t : ℝ) by exact_mod_cast ht]
    have hlim := Filter.liminf_le_liminf (Filter.eventually_atTop.mpr ⟨1, hstep⟩)
      (tendsto_const_nhds (x := (1 : ℝ))).isBoundedUnder_ge hbdd_abv.isCoboundedUnder_ge
    simpa [Filter.liminf_const] using hlim
  have hEC_le : asymptoticEntanglementCost (eprState 1) ≤ 1 := by
    rw [asymptoticEntanglementCost_eq]
    refine csSup_le ⟨_, ⟨1, ⟨by norm_num, le_rfl⟩, rfl⟩⟩ ?_
    rintro _ ⟨ε, hε, rfl⟩
    have hstep : ∀ t : ℕ, 1 ≤ t →
        oneShotEntanglementCost ε (bipartitePower (eprState 1) t) / (t : ℝ) ≤ 1 := by
      intro t ht
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
      rw [div_le_iff₀ ht_pos, one_mul]
      have hclog := oneShotEntanglementCost_le_clog hε.1.le
        (isDensityMatrix_bipartitePower (isDensityMatrix_eprState 1) t)
      have hcard : Fintype.card (Fin t → Fin 1 → Bool) = 2 ^ t := by simp
      rw [hcard, Nat.clog_pow 2 t (by norm_num)] at hclog
      exact hclog
    have hbdd_blw : IsBoundedUnder (· ≥ ·) Filter.atTop (fun t : ℕ =>
        oneShotEntanglementCost ε (bipartitePower (eprState 1) t) / (t : ℝ)) :=
      ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun t =>
        div_nonneg (oneShotEntanglementCost_nonneg ε _) (Nat.cast_nonneg t))⟩
    have hlim := Filter.limsup_le_limsup (Filter.eventually_atTop.mpr ⟨1, hstep⟩)
      hbdd_blw.isCoboundedUnder_le (tendsto_const_nhds (x := (1 : ℝ))).isBoundedUnder_le
    simpa [Filter.limsup_const] using hlim
  have hED_eq : asymptoticDistillableEntanglement (eprState 1) = 1 :=
    le_antisymm
      ((asymptoticDistillableEntanglement_le_regularisedRelativeEntropy
        (isDensityMatrix_eprState 1)).trans hER_epr.le)
      hED_ge
  have hEC_eq : asymptoticEntanglementCost (eprState 1) = 1 :=
    le_antisymm hEC_le
      (hER_epr.ge.trans (regularisedRelativeEntropy_le_asymptoticEntanglementCost
        (isDensityMatrix_eprState 1)))
  have hER_zero : regularisedRelativeEntropyOfEntanglement zeroTwoQubit = 0 := by
    have h1 := regularisedRelativeEntropyOfEntanglement_le_single isDensityMatrix_zeroTwoQubit
    have h2 := regularisedRelativeEntropyOfEntanglement_nonneg isDensityMatrix_zeroTwoQubit
    rw [relativeEntropyOfEntanglement_eq_zero_of_isSeparable isSeparable_zeroTwoQubit] at h1
    linarith
  exact ⟨interactiveOneRoundLOCC_gateCount, hED_eq, hER_epr, hEC_eq, hER_zero⟩

end NonDegenerateWitnesses

end Papers.arxiv_2504_15025
