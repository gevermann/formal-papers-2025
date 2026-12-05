module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan H. C. Shum, Angela Capel, "Efficient
   quantum Gibbs sampling of stabilizer codes using hybrid computation", arXiv:2511.10839,
   https://arxiv.org/abs/2511.10839. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10839.RotatedSurfaceCodeOdd
public import Papers.arxiv_2511_10839.Section5Notes
public import Papers.arxiv_2511_10839.ToricCodeGibbs

/-!
# Concrete Non-Degenerate Witnesses for `arXiv:2511.10839`

This module provides concrete, non-degenerate instantiations of every headline theorem and every
Section 5 formalization-note disproof and repair in `Papers.arxiv_2511_10839`.

## Main results

* `Papers.arxiv_2511_10839.witness_rsc_L1`, `witness_rsc_L2`, `witness_rsc_L3`,
  `witness_rsc_L4`: concrete witnesses for rotated surface code decoupling and Gibbs sampling
  across base (`L = 1`), even (`L = 2, 4`), and odd (`L = 3`) lattice sizes (4, 9, 16, 25 qubits).
* `Papers.arxiv_2511_10839.witness_rscEvenZeroLogical_L2`: ground-state witness for `L = 2`.
* `Papers.arxiv_2511_10839.witness_toric_L2`, `witness_toric_L3`: concrete witnesses for
  Theorem 1 (toric code decoupling), `|00_L⟩` preparation, two-Ising-loop equivalence, and
  Theorem 2 (local hybrid Gibbs sampling) at `L = 2` (8 qubits) and `L = 3` (18 qubits).
* `Papers.arxiv_2511_10839.witness_isingLoop_n2`, `witness_isingLoop_n3`,
  `witness_isingLoop_n4`: concrete witnesses for Repaired Theorem 3 at `n = 2, 3, 4` and `β = 1`.
* `Papers.arxiv_2511_10839.witness_section5_notes`: joint non-vacuity and concrete witnesses
  for the Section 5 disproofs and repairs at `β = 1`.
* `Papers.arxiv_2511_10839.witness_section2_and_appendixA`: concrete witnesses for Section 2
  Clifford identities and Appendix A classical-model equivalences.
-/

public section

namespace Papers.arxiv_2511_10839

open Matrix Finset Cslib.Quantum

section RotatedSurfaceCodeWitnesses

/-- Concrete witness for Theorem 1 and Gibbs sampling of the `1 × 1` (4-qubit) rotated surface
code at `β = 1`. -/
theorem witness_rsc_L1 :
    Fintype.card (RscQubit 1) = 4 ∧
    IsValidLayeredCircuit (rscFullCircuit 1) ∧
    (rscFullCircuit 1).depth ≤ 12 ∧
    IsLocalLayeredCircuit rscDist 2 (rscFullCircuit 1) ∧
    (rscFullCircuit 1).matrix * rscHamiltonian 1 * (rscFullCircuit 1).matrixᴴ =
      uniformMagneticField (Finset.univ.erase (rscLogicalQubit 1)) ∧
    gibbsSampleState [ryMagneticFieldLayer (Finset.univ.erase (rscLogicalQubit 1)) 1]
        (rscFullCircuit 1).adjoint =
      gibbsDensity (rscHamiltonian 1) 1 := by
  obtain ⟨hv, hd, hl, hconj⟩ := rsc_local_decoupling_to_magnetic_field 1 (by decide)
  exact ⟨by decide, hv, hd, hl, hconj, rsc_local_gibbs_sampling 1 (by decide) 1⟩

/-- Concrete witness for Theorem 1 and Gibbs sampling of the even `2 × 2` (9-qubit) rotated
surface code at `β = 1`. -/
theorem witness_rsc_L2 :
    Fintype.card (RscQubit 2) = 9 ∧
    IsValidLayeredCircuit (rscFullCircuit 2) ∧
    (rscFullCircuit 2).depth ≤ 15 ∧
    IsLocalLayeredCircuit rscDist 2 (rscFullCircuit 2) ∧
    (rscFullCircuit 2).matrix * rscHamiltonian 2 * (rscFullCircuit 2).matrixᴴ =
      uniformMagneticField (Finset.univ.erase (rscLogicalQubit 2)) ∧
    gibbsSampleState [ryMagneticFieldLayer (Finset.univ.erase (rscLogicalQubit 2)) 1]
        (rscFullCircuit 2).adjoint =
      gibbsDensity (rscHamiltonian 2) 1 := by
  obtain ⟨hv, hd, hl, hconj⟩ := rsc_local_decoupling_to_magnetic_field 2 (by decide)
  exact ⟨by decide, hv, hd, hl, hconj, rsc_local_gibbs_sampling 2 (by decide) 1⟩

/-- Concrete witness for Theorem 1 and Gibbs sampling of the odd `3 × 3` (16-qubit) rotated
surface code at `β = 1`. -/
theorem witness_rsc_L3 :
    Fintype.card (RscQubit 3) = 16 ∧
    IsValidLayeredCircuit (rscFullCircuit 3) ∧
    (rscFullCircuit 3).depth ≤ 18 ∧
    IsLocalLayeredCircuit rscDist 2 (rscFullCircuit 3) ∧
    (rscFullCircuit 3).matrix * rscHamiltonian 3 * (rscFullCircuit 3).matrixᴴ =
      uniformMagneticField (Finset.univ.erase (rscLogicalQubit 3)) ∧
    gibbsSampleState [ryMagneticFieldLayer (Finset.univ.erase (rscLogicalQubit 3)) 1]
        (rscFullCircuit 3).adjoint =
      gibbsDensity (rscHamiltonian 3) 1 := by
  obtain ⟨hv, hd, hl, hconj⟩ := rsc_local_decoupling_to_magnetic_field 3 (by decide)
  exact ⟨by decide, hv, hd, hl, hconj, rsc_local_gibbs_sampling 3 (by decide) 1⟩

/-- Concrete witness for Theorem 1 and Gibbs sampling of the even `4 × 4` (25-qubit) rotated
surface code at `β = 1`. -/
theorem witness_rsc_L4 :
    Fintype.card (RscQubit 4) = 25 ∧
    IsValidLayeredCircuit (rscFullCircuit 4) ∧
    (rscFullCircuit 4).depth ≤ 21 ∧
    IsLocalLayeredCircuit rscDist 2 (rscFullCircuit 4) ∧
    (rscFullCircuit 4).matrix * rscHamiltonian 4 * (rscFullCircuit 4).matrixᴴ =
      uniformMagneticField (Finset.univ.erase (rscLogicalQubit 4)) ∧
    gibbsSampleState [ryMagneticFieldLayer (Finset.univ.erase (rscLogicalQubit 4)) 1]
        (rscFullCircuit 4).adjoint =
      gibbsDensity (rscHamiltonian 4) 1 := by
  obtain ⟨hv, hd, hl, hconj⟩ := rsc_local_decoupling_to_magnetic_field 4 (by decide)
  exact ⟨by decide, hv, hd, hl, hconj, rsc_local_gibbs_sampling 4 (by decide) 1⟩

/-- Concrete witness for logical `|0_L⟩` preparation on the `2 × 2` (9-qubit) rotated surface
code (`m = 1`). -/
theorem witness_rscEvenZeroLogical_L2 :
    IsValidLayeredCircuit (rscEvenZeroLogicalCircuit 1) ∧
    (rscEvenZeroLogicalCircuit 1).depth ≤ 7 ∧
    IsLocalLayeredCircuit rscDist 1 (rscEvenZeroLogicalCircuit 1) ∧
    (∀ p ∈ rscBulkXIdx 2,
      pauliXPow (sqMask p.1 p.2) *ᵥ
          ((rscEvenZeroLogicalCircuit 1).matrix *ᵥ (zeroState (RscQubit 2)).ofLp) =
        (rscEvenZeroLogicalCircuit 1).matrix *ᵥ (zeroState (RscQubit 2)).ofLp) ∧
    (∀ p ∈ rscBulkZIdx 2,
      pauliZPow (sqMask p.1 p.2) *ᵥ
          ((rscEvenZeroLogicalCircuit 1).matrix *ᵥ (zeroState (RscQubit 2)).ofLp) =
        (rscEvenZeroLogicalCircuit 1).matrix *ᵥ (zeroState (RscQubit 2)).ofLp) :=
  rscEvenZeroLogical_props 1

end RotatedSurfaceCodeWitnesses

section ToricCodeWitnesses

/-- Concrete witness for Theorem 1 (decoupling), `|00_L⟩` preparation, two-Ising-loop equivalence,
and Theorem 2 (local hybrid Gibbs sampling) on the `2 × 2` (8-qubit) 2D toric code at `β = 1`. -/
theorem witness_toric_L2 :
    Fintype.card (ToricQubit 2) = 8 ∧
    IsValidLayeredCircuit (toricWCircuit 2) ∧
    (toricWCircuit 2).matrix * toricHamiltonian 2 * (toricWCircuit 2).matrixᴴ =
      parityCheckHam (toricSX 2) + parityCheckHam (toricTStar 2) ∧
    (∀ u : Fin 2 × Fin 2,
      pauliXPow (toricAMask u) *ᵥ
          ((toricWCircuit 2).adjoint.matrix *ᵥ (zeroState (ToricQubit 2)).ofLp) =
        (toricWCircuit 2).adjoint.matrix *ᵥ (zeroState (ToricQubit 2)).ofLp) ∧
    (toricToTwoIsingLoopsCircuit 2 (by decide)).matrix * toricHamiltonian 2 *
        (toricToTwoIsingLoopsCircuit 2 (by decide)).matrixᴴ =
      embedMatrix (toricXLoopEmbed 2 (by decide)) (isingLoop 4) +
      embedMatrix (toricZLoopEmbed 2 (by decide)) (isingLoop 4) ∧
    gibbsSampleState (toricGibbsPreCircuit 2 (by decide) 1) (toricWCircuit 2).adjoint =
      gibbsDensity (toricHamiltonian 2) 1 := by
  have h2 : 2 ≤ 2 := by decide
  obtain ⟨hvW, _, _, hconjW⟩ := toricWCircuit_conj_hamiltonian h2
  obtain ⟨_, _, _, hX0, _⟩ := toricZeroLogical_props h2
  obtain ⟨_, _, _, hLoops⟩ := toric_equiv_two_isingLoops 2 h2
  obtain ⟨_, _, _, _, _, _, hGibbs⟩ := toric_code_local_gibbs_sampling 2 h2 1
  exact ⟨by decide, hvW, hconjW, hX0, hLoops, hGibbs⟩

/-- Concrete witness for Theorem 1 (decoupling), `|00_L⟩` preparation, two-Ising-loop equivalence,
and Theorem 2 (local hybrid Gibbs sampling) on the `3 × 3` (18-qubit) 2D toric code at `β = 1`. -/
theorem witness_toric_L3 :
    Fintype.card (ToricQubit 3) = 18 ∧
    IsValidLayeredCircuit (toricWCircuit 3) ∧
    (toricWCircuit 3).matrix * toricHamiltonian 3 * (toricWCircuit 3).matrixᴴ =
      parityCheckHam (toricSX 3) + parityCheckHam (toricTStar 3) ∧
    (∀ p : Fin 3 × Fin 3,
      pauliZPow (toricBMask p) *ᵥ
          ((toricWCircuit 3).adjoint.matrix *ᵥ (zeroState (ToricQubit 3)).ofLp) =
        (toricWCircuit 3).adjoint.matrix *ᵥ (zeroState (ToricQubit 3)).ofLp) ∧
    (toricToTwoIsingLoopsCircuit 3 (by decide)).matrix * toricHamiltonian 3 *
        (toricToTwoIsingLoopsCircuit 3 (by decide)).matrixᴴ =
      embedMatrix (toricXLoopEmbed 3 (by decide)) (isingLoop 9) +
      embedMatrix (toricZLoopEmbed 3 (by decide)) (isingLoop 9) ∧
    gibbsSampleState (toricGibbsPreCircuit 3 (by decide) 1) (toricWCircuit 3).adjoint =
      gibbsDensity (toricHamiltonian 3) 1 := by
  have h3 : 2 ≤ 3 := by decide
  obtain ⟨hvW, _, _, hconjW⟩ := toricWCircuit_conj_hamiltonian h3
  obtain ⟨_, _, _, _, hZ0⟩ := toricZeroLogical_props h3
  obtain ⟨_, _, _, hLoops⟩ := toric_equiv_two_isingLoops 3 h3
  obtain ⟨_, _, _, _, _, _, hGibbs⟩ := toric_code_local_gibbs_sampling 3 h3 1
  exact ⟨by decide, hvW, hconjW, hZ0, hLoops, hGibbs⟩

end ToricCodeWitnesses

section IsingLoopAndSection5Witnesses

/-- Concrete witness for Repaired Theorem 3 on a 2-qubit Ising loop at `β = 1`. -/
theorem witness_isingLoop_n2 :
    IsValidLayeredCircuit (isingLoopPreCircuit 2 (by decide) 1) ∧
    IsValidLayeredCircuit (blellochSuffixXor 2) ∧
    (isingLoopPreCircuit 2 (by decide) 1).depth ≤ 3 ∧
    (blellochSuffixXor 2).depth ≤ 2 ∧
    gibbsSampleState (isingLoopPreCircuit 2 (by decide) 1) (blellochSuffixXor 2) =
      gibbsDensity (isingLoop 2) 1 := by
  obtain ⟨hv1, hv2, hd1, hd2, hEq⟩ := ising_loop_log_depth_gibbs_sampling 2 (by decide) 1
  exact ⟨hv1, hv2, by exact le_trans hd1 (by decide), by exact le_trans hd2 (by decide), hEq⟩

/-- Concrete witness for Repaired Theorem 3 on a 3-qubit (odd-length) Ising loop at `β = 1`. -/
theorem witness_isingLoop_n3 :
    IsValidLayeredCircuit (isingLoopPreCircuit 3 (by decide) 1) ∧
    IsValidLayeredCircuit (blellochSuffixXor 3) ∧
    (isingLoopPreCircuit 3 (by decide) 1).depth ≤ 5 ∧
    (blellochSuffixXor 3).depth ≤ 4 ∧
    gibbsSampleState (isingLoopPreCircuit 3 (by decide) 1) (blellochSuffixXor 3) =
      gibbsDensity (isingLoop 3) 1 := by
  obtain ⟨hv1, hv2, hd1, hd2, hEq⟩ := ising_loop_log_depth_gibbs_sampling 3 (by decide) 1
  exact ⟨hv1, hv2, by exact le_trans hd1 (by decide), by exact le_trans hd2 (by decide), hEq⟩

/-- Concrete witness for Repaired Theorem 3 on a 4-qubit Ising loop at `β = 1`. -/
theorem witness_isingLoop_n4 :
    IsValidLayeredCircuit (isingLoopPreCircuit 4 (by decide) 1) ∧
    IsValidLayeredCircuit (blellochSuffixXor 4) ∧
    (isingLoopPreCircuit 4 (by decide) 1).depth ≤ 5 ∧
    (blellochSuffixXor 4).depth ≤ 4 ∧
    gibbsSampleState (isingLoopPreCircuit 4 (by decide) 1) (blellochSuffixXor 4) =
      gibbsDensity (isingLoop 4) 1 := by
  obtain ⟨hv1, hv2, hd1, hd2, hEq⟩ := ising_loop_log_depth_gibbs_sampling 4 (by decide) 1
  exact ⟨hv1, hv2, by exact le_trans hd1 (by decide), by exact le_trans hd2 (by decide), hEq⟩

/-- Concrete joint non-vacuity and witness instantiations for the Section 5 formalization-note
disproofs (`classical_extension_marginal_ne`, `rotation_ratio_ne`,
`ising_loop_pure_ancilla_ne_gibbs`) and exact repairs
(`fanOut_gibbs_isingChainBothEnds_eq_isingLoop`, `chainJoin_conj`) at `β = 1`. -/
theorem witness_section5_notes :
    (∃ x : Fin 2 → Bool,
      marginalLastDiag 2 (fullParityCheckGibbs 3 1) x ≠ fullParityCheckGibbs 2 1 x x) ∧
    ((Real.exp ((1 : ℝ) / 2) / Real.sqrt (Real.exp 1 + Real.exp (-1))) ^ 2 /
        (Real.exp (-(1 : ℝ) / 2) / Real.sqrt (Real.exp 1 + Real.exp (-1))) ^ 2 ≠
      Real.exp (4 * (1 : ℝ))) ∧
    (let ρ₀ : Matrix (Fin (3 - 1) → Bool) (Fin (3 - 1) → Bool) ℂ :=
        gibbsDensity (uniformMagneticField (Finset.univ : Finset (Fin (3 - 1)))) 1
     let init : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ :=
        fun y x ↦
          if y ⟨2, by decide⟩ = false ∧ x ⟨2, by decide⟩ = false then
            ρ₀ (fun i ↦ y ⟨i.1, by omega⟩) (fun i ↦ x ⟨i.1, by omega⟩)
          else 0
     cxLayerMatrix (fanOutLayer 3) * init * (cxLayerMatrix (fanOutLayer 3))ᴴ ≠
       gibbsDensity (isingLoop 3) 1) ∧
    (cxLayerMatrix (fanOutLayer 3) * gibbsDensity (isingChainBothEnds 3) 1 *
        (cxLayerMatrix (fanOutLayer 3))ᴴ =
      gibbsDensity (isingLoop 3) 1) := by
  refine ⟨classical_extension_marginal_ne (n := 2) (by decide) one_ne_zero,
    rotation_ratio_ne (β := 1) one_ne_zero, ?_,
    fanOut_gibbs_isingChainBothEnds_eq_isingLoop 3 (by decide) 1⟩
  exact ising_loop_pure_ancilla_ne_gibbs (n := 3) (by decide) 1
    (gibbsDensity (uniformMagneticField (Finset.univ : Finset (Fin (3 - 1)))) 1)

/-- Concrete witnesses for Section 2 Clifford identities and Appendix A classical-model
equivalences on 2-, 3-, and 4-qubit registers. -/
theorem witness_section2_and_appendixA :
    ((cxGate (0 : Fin 2) 1 (by decide)).matrix * pauliXAt (0 : Fin 2) *
        (cxGate (0 : Fin 2) 1 (by decide)).matrix =
      pauliXAt (0 : Fin 2) * pauliXAt (1 : Fin 2)) ∧
    (gibbsSampleState [ryMagneticFieldLayer (Finset.univ : Finset (Fin 3)) 1] [] =
      gibbsDensity (uniformMagneticField (Finset.univ : Finset (Fin 3))) 1) ∧
    (cxLayerMatrix (seqXorLayer 3) * isingChainOneEnd 3 * (cxLayerMatrix (seqXorLayer 3))ᴴ =
      uniformMagneticField (Finset.univ : Finset (Fin 3))) ∧
    (cxLayerMatrix (seqXorLayer 4) * isingLoop 4 * (cxLayerMatrix (seqXorLayer 4))ᴴ =
      parityCheckHamFin 4) ∧
    (cxLayerMatrix (fanOutLayer 4) * isingChainBothEnds 4 * (cxLayerMatrix (fanOutLayer 4))ᴴ =
      isingLoop 4) :=
  ⟨cx_conj_XI (0 : Fin 2) 1 (by decide),
   gibbsSampleState_uniformMagneticField (Finset.univ : Finset (Fin 3)) 1,
   seqXor_conj_isingChainOneEnd 3 (by decide),
   seqXor_conj_isingLoop 4 (by decide),
   fanOut_conj_isingChainBothEnds 4 (by decide)⟩

end IsingLoopAndSection5Witnesses

end Papers.arxiv_2511_10839
