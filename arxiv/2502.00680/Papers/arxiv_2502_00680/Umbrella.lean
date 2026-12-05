module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Meer, Adrian Wurm, "Some structural
   complexity results for $\exists\mathbb R$", arXiv:2502.00680,
   https://arxiv.org/abs/2502.00680, DOI: https://doi.org/10.1007/978-3-031-95908-0_22. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00680.QPS
public import Papers.arxiv_2502_00680.BSS
public import Papers.arxiv_2502_00680.BSSArithLayout
public import Papers.arxiv_2502_00680.BSSArithDefs
public import Papers.arxiv_2502_00680.BSSArithSound
public import Papers.arxiv_2502_00680.BSSArith
public import Papers.arxiv_2502_00680.BSSArithPolyTime
public import Papers.arxiv_2502_00680.BSSTMSimCore
public import Papers.arxiv_2502_00680.BSSTMSimOps
public import Papers.arxiv_2502_00680.BSSTMSim
public import Papers.arxiv_2502_00680.BSSBytecodeDefs
public import Papers.arxiv_2502_00680.BSSBytecodeOps
public import Papers.arxiv_2502_00680.BSSBytecode
public import Papers.arxiv_2502_00680.BSSTheorem1
public import Papers.arxiv_2502_00680.DiophantineBits
public import Papers.arxiv_2502_00680.DiophantineTMDefs
public import Papers.arxiv_2502_00680.DiophantineTMSound
public import Papers.arxiv_2502_00680.DiophantineTM
public import Papers.arxiv_2502_00680.Hilbert10
public import Papers.arxiv_2502_00680.PSPACEOracle
public import Papers.arxiv_2502_00680.Relativization
public import Papers.arxiv_2502_00680.DescriptiveComplexityDefs
public import Papers.arxiv_2502_00680.DescriptiveComplexityExample
public import Papers.arxiv_2502_00680.DescriptiveComplexityESOToQPSCore
public import Papers.arxiv_2502_00680.DescriptiveComplexityESOToQPSSound
public import Papers.arxiv_2502_00680.DescriptiveComplexityESOToQPS
public import Papers.arxiv_2502_00680.DescriptiveComplexityESOSimDefs
public import Papers.arxiv_2502_00680.DescriptiveComplexityESOSimSound
public import Papers.arxiv_2502_00680.DescriptiveComplexityESO
public import Papers.arxiv_2502_00680.DescriptiveComplexityFPDefs
public import Papers.arxiv_2502_00680.DescriptiveComplexityFPBSSDefs
public import Papers.arxiv_2502_00680.DescriptiveComplexityFPBSS
public import Papers.arxiv_2502_00680.OptBytecodeDefs
public import Papers.arxiv_2502_00680.OptBytecodeOps
public import Papers.arxiv_2502_00680.OptBytecodeBodies
public import Papers.arxiv_2502_00680.OptBytecode
public import Papers.arxiv_2502_00680.DescriptiveComplexityFPCompile
public import Papers.arxiv_2502_00680.DescriptiveComplexityFP
public import Papers.arxiv_2502_00680.LadnerProp1
public import Papers.arxiv_2502_00680.Ladner
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Some Structural Complexity Results for `∃ℝ` (`arXiv:2502.00680`)

Root module exporting the complete Lean 4 formalization of Klaus Meer and Adrian Wurm,
*Some structural complexity results for $\exists\mathbb R$* (`arXiv:2502.00680`, CiE 2025,
LNCS 15764, pp. 305–320), proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

* **Theorem 1 (`BP_NPR0_eq_ExistsR`)**: `BP(NP_R^0) = ∃ℝ`, characterizing `∃ℝ` via constant-free
  nondeterministic polynomial-time BSS machines (`BSSTheorem1.lean`).
* **Theorem 2 (`theorem2a`, `theorem2b`, `theorem2c`)**:
  (a) `P^QBF = NP^QBF = ∃ℝ^QBF = PSPACE^QBF = PSPACE` (`PSPACEOracle.lean`);
  (b) `∃ℝ^ℤ ≠ NP^ℤ` via undecidability of Hilbert's tenth problem (`Relativization.lean`);
  (c) `P_R^ℤ ≠ NP_R^ℤ` via `ℚ · 2π` (`Relativization.lean`).
* **Section 3 Example (`qpsExampleESO0_iff`)**: explicit `ESO^0` sentence for `QPS⁰`
  (`DescriptiveComplexityExample.lean`).
* **Theorem 3 (`ExistsR_eq_DiscreteESO0`, `theorem3_structures`)**: `∃ℝ = ESO^0` on discrete
  `ℝ`-structures (`DescriptiveComplexityESO.lean`).
* **Theorem 4 (`FFP0_eq_PolyTimeBSSPartialFunc`, `FFP0Total_eq_PolyTimeBSSFunc`, `FP0_eq_BP_PR0`)**:
  `FFP^0` characterizes polynomial-time constant-free deterministic BSS computation on ranked
  discrete `ℝ`-structures (`DescriptiveComplexityFP.lean`).
* **Theorem 5 (`theorem5_ladner`)**: if `∃ℝ ≠ NP`, there exists an `∃ℝ`-intermediate problem in
  `∃ℝ \ NP` that is not `∃ℝ`-complete (`Ladner.lean`).
* **Proposition 1 (`proposition1a`, `proposition1b`, `proposition1b_of_ntm`)**: uniform
  polynomial-time existential real formulas characterizing `QPS⁰` and `NP` (`LadnerProp1.lean`).
* **Lemmas 1–2 and Theorem 6 (`not_ExistsRComplete_of_hasTimeGap`, `langOfSeq_mem_ExistsR`,
  `theorem6_repaired`)**: gap-sequence non-completeness, `∃ℝ`-membership, and repaired 4-phase
  delayed diagonalization producing two incomparable intermediate languages (`Ladner.lean`).

## References

* Klaus Meer, Adrian Wurm, *Some structural complexity results for $\exists\mathbb R$*,
  `arXiv:2502.00680`, CiE 2025, LNCS 15764 (2025), 305–320,
  DOI `10.1007/978-3-031-95908-0_22`.
-/

public section

namespace Papers.arxiv_2502_00680

/-! ### Unconditional non-degenerate joint-hypothesis non-vacuity witnesses -/

/-- Non-degenerate 2-variable, 1-equation `QPSIntSystem` encoding `x₁² - 2 x₀² = 0` (`x₀ = 1`,
`x₁ = √2`) witnessing joint satisfiability of `qpsExampleESO0_iff` with an irrational root. -/
def sqrt2QPSIntSystem : QPSIntSystem where
  numVars := 2
  numEqs := 1
  bitWidth := 2
  coeffSign := fun i j _ => !(i.val == 0 && j.val == 0)
  coeffBit := fun i j _ b =>
    (i.val == 0 && j.val == 0 && b.val == 1) ||
    (i.val == 1 && j.val == 1 && b.val == 0)

/-- Non-vacuity witness for the Section 3 `QPS⁰` `ESO^0` Example: `sqrt2QPSIntSystem` has
`numVars = 2 > 0`, is solvable over `ℝ` (via `x = (1, √2)`), and satisfies `qpsExampleESO0`. -/
theorem qpsExampleESO0_nontrivial_witness :
    0 < sqrt2QPSIntSystem.numVars ∧
    sqrt2QPSIntSystem.IsSolvable ∧
    qpsExampleESO0.eval (qpsDiscreteStructure sqrt2QPSIntSystem) := by
  have hpos : 0 < sqrt2QPSIntSystem.numVars := by decide
  have hsol : sqrt2QPSIntSystem.IsSolvable := by
    refine ⟨![1, Real.sqrt 2], fun _ => rfl, fun k => ?_⟩
    fin_cases k
    let i0 : Fin sqrt2QPSIntSystem.numVars := ⟨0, by decide⟩
    let i1 : Fin sqrt2QPSIntSystem.numVars := ⟨1, by decide⟩
    let k0 : Fin sqrt2QPSIntSystem.numEqs := ⟨0, by decide⟩
    have hbw : sqrt2QPSIntSystem.bitWidth = 2 := rfl
    have hc00 : sqrt2QPSIntSystem.coeffReal i0 i0 k0 = -2 := by
      rw [QPSIntSystem.coeffReal_neg_sign _ _ _ _ (by decide), hbw, QPSIntSystem.coeffMag_succ,
        QPSIntSystem.coeffMag_succ, QPSIntSystem.coeffMag_zero]
      simp [sqrt2QPSIntSystem, i0]
    have hc01 : sqrt2QPSIntSystem.coeffReal i0 i1 k0 = 0 := by
      rw [QPSIntSystem.coeffReal_pos_sign _ _ _ _ (by decide), hbw, QPSIntSystem.coeffMag_succ,
        QPSIntSystem.coeffMag_succ, QPSIntSystem.coeffMag_zero]
      simp [sqrt2QPSIntSystem, i0, i1]
    have hc10 : sqrt2QPSIntSystem.coeffReal i1 i0 k0 = 0 := by
      rw [QPSIntSystem.coeffReal_pos_sign _ _ _ _ (by decide), hbw, QPSIntSystem.coeffMag_succ,
        QPSIntSystem.coeffMag_succ, QPSIntSystem.coeffMag_zero]
      simp [sqrt2QPSIntSystem, i0, i1]
    have hc11 : sqrt2QPSIntSystem.coeffReal i1 i1 k0 = 1 := by
      rw [QPSIntSystem.coeffReal_pos_sign _ _ _ _ (by decide), hbw, QPSIntSystem.coeffMag_succ,
        QPSIntSystem.coeffMag_succ, QPSIntSystem.coeffMag_zero]
      simp [sqrt2QPSIntSystem, i1]
    change ∑ x : Fin 2, ∑ y : Fin 2,
      sqrt2QPSIntSystem.coeffReal x y k0 * ![1, Real.sqrt 2] x * ![1, Real.sqrt 2] y = 0
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    change sqrt2QPSIntSystem.coeffReal i0 i0 k0 * 1 * 1 +
      sqrt2QPSIntSystem.coeffReal i0 i1 k0 * 1 * Real.sqrt 2 +
      (sqrt2QPSIntSystem.coeffReal i1 i0 k0 * Real.sqrt 2 * 1 +
        sqrt2QPSIntSystem.coeffReal i1 i1 k0 * Real.sqrt 2 * Real.sqrt 2) = 0
    rw [hc00, hc01, hc10, hc11]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    linarith
  exact ⟨hpos, hsol, (qpsExampleESO0_iff sqrt2QPSIntSystem hpos).mpr hsol⟩

/-- Non-vacuity witness for the oracles `oracleZ` and `A_rat2pi` in Theorem 2(b)-(c): both sets
and their complements are unconditionally inhabited by concrete real vectors. -/
theorem relativization_oracles_nontrivial_witness :
    ([3] : List ℝ) ∈ oracleZ ∧
    ([Real.sqrt 2] : List ℝ) ∉ oracleZ ∧
    ([Real.pi] : List ℝ) ∈ A_rat2pi ∧
    ([Real.sqrt 2 * Real.pi] : List ℝ) ∉ A_rat2pi := by
  refine ⟨⟨3, by norm_num⟩, ?_, ?_, ?_⟩
  · rintro ⟨z, hz⟩
    simp only [List.cons.injEq, and_true] at hz
    exact irrational_sqrt_two ⟨(z : ℚ), by simpa using hz.symm⟩
  · refine ⟨Real.pi, rfl, Real.pi_pos.le, by linarith [Real.pi_pos], 2, by decide, 1, ?_⟩
    norm_num
  · rintro ⟨t, ht, _, _, k, hk, m, hkm⟩
    simp only [List.cons.injEq, and_true] at ht
    rw [← ht] at hkm
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let q : ℚ := (2 * m : ℚ) / (k : ℚ)
    have hsq : (q : ℝ) = Real.sqrt 2 := by
      simp only [q, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
      have h1 : (k : ℝ) * Real.sqrt 2 = (m : ℝ) * 2 := by
        apply mul_right_cancel₀ hpi
        linarith
      exact (div_eq_iff hk0).mpr (by linarith)
    exact irrational_sqrt_two ⟨q, hsq⟩

/-- Iterated base-2 exponential tower `expTower 0 = 1`, `expTower (k + 1) = 2 ^ expTower k`,
used to construct a concrete non-degenerate witness for `HasExpGap`. -/
def expTower : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 ^ expTower k

private theorem expTower_lt_succ (k : ℕ) : expTower k < expTower (k + 1) := by
  simpa [expTower] using Nat.lt_two_pow_self (n := expTower k)

private theorem expTower_strictMono : StrictMono expTower :=
  strictMono_nat_of_lt_succ expTower_lt_succ

/-- Non-vacuity witness for Definition 10(a) (`HasExpGap`): the 4-phase interleaved
binary-exponential tower `a k = expTower (if k % 2 = 0 then 2 * k else 2 * k - 1)` and
`b k = expTower (if k % 2 = 0 then 2 * k + 2 else 2 * k + 1)` unconditionally satisfies
`HasExpGap a b`. -/
theorem hasExpGap_nontrivial_witness :
    HasExpGap
      (fun k => expTower (if k % 2 = 0 then 2 * k else 2 * k - 1))
      (fun k => expTower (if k % 2 = 0 then 2 * k + 2 else 2 * k + 1)) := by
  refine ⟨?_, ?_, fun i => ⟨?_, ?_⟩⟩
  · intro i j hij
    apply expTower_strictMono
    split_ifs <;> omega
  · intro i j hij
    apply expTower_strictMono
    split_ifs <;> omega
  · have h1 : (2 * i + 1) % 2 ≠ 0 := by omega
    have h2 : (2 * i) % 2 = 0 := by omega
    simp only [h1, h2, ↓reduceIte, show 2 * (2 * i + 1) - 1 = 4 * i + 1 by omega,
      show 2 * (2 * i) + 2 = (4 * i + 1) + 1 by omega]
    exact le_rfl
  · have h1 : (2 * i + 1) % 2 ≠ 0 := by omega
    have h2 : (2 * i + 2) % 2 = 0 := by omega
    simp only [h1, h2, ↓reduceIte, show 2 * (2 * i + 1) + 1 = 4 * i + 3 by omega,
      show 2 * (2 * i + 2) = (4 * i + 3) + 1 by omega]
    exact le_rfl

end Papers.arxiv_2502_00680
