
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akanksha, Anuj Kumar Bhagat, Ritumoni
   Sarma, "$(\Theta, \Delta_\Theta, \mathbf{a})$-cyclic codes over $\mathbb{F}_q^l$ and their
   applications in the construction of quantum codes", arXiv:2501.01708,
   https://arxiv.org/abs/2501.01708. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01708.ConcreteFields
public import PaperLib.InformationTheory.Coding.SingletonBound

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Section 7 Examples 3–5 and Verified Counterexamples

Formalization of Section 7 Examples 3–5 (`main.tex` lines 639–688) of Akanksha, Bhagat, and Sarma
(`arXiv:2501.01708v1`) together with compiling counterexamples documented in
`Papers/arxiv-2501.01708/README.md` (`## Formalization Notes`) (Example 6 is formalized in
`RepeatedRootMDS.lean`):

1. Example 3 (`example1_skewConstacyclic_f4`, lines 639–650): `[12, 3, 8]_4` linear code over `𝔽₄`.
2. Example 4 (`example2_skewConstacyclic_f8`, `example2_quantum_f8`, lines 651–670): self-dual
   `[12, 6, 6]_8` linear code and `[[12, 0, ≥ 6]]_8` almost-MDS quantum code over `𝔽₈`.
3. Example 5 (`example3_skewConstacyclic_f9`, `example3_quantum_f9`, lines 671–688):
   dual-containing MDS `[8, 5, 4]_9` linear code and MDS `[[8, 2, 4]]_9` quantum code over `𝔽₉`.
4. Compiling counterexamples: `erratum_thm68_missing_orthogonal_gray_and_dim` and
   `erratum_lem69_skew_annihilator_pairing`.
-/

public section

namespace Papers.arxiv_2501_01708

open TauCeti TauCeti.OreExtension

/-! ### Example 3 (`main.tex` lines 639–650): `[12, 3, 8]_4` Code with Nonzero Derivation -/

section Example1

/-- Generator `g₁(x) = x⁵ + x⁴ + x³ + x² + x + 1` in `ConcreteF4[x; σ₂, δ_{σ₂, w}]`. -/
noncomputable def ex1G1 : OreExtension (ConcreteF4.frob : ConcreteF4 →ₐ[ZMod 2] ConcreteF4)
    (innerSigmaDeriv (ConcreteF4.frob : ConcreteF4 →ₐ[ZMod 2] ConcreteF4) ConcreteF4.w) :=
  X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1

/-- Generator `g₂(x) = w x⁴ + w x³ + w x + w` in `ConcreteF4[x; σ₂, δ_{σ₂, w}]`. -/
noncomputable def ex1G2 : OreExtension (ConcreteF4.frob : ConcreteF4 →ₐ[ZMod 2] ConcreteF4)
    (innerSigmaDeriv (ConcreteF4.frob : ConcreteF4 →ₐ[ZMod 2] ConcreteF4) ConcreteF4.w) :=
  OreExtension.C ConcreteF4.w * X ^ 4 + OreExtension.C ConcreteF4.w * X ^ 3 +
    OreExtension.C ConcreteF4.w * X + OreExtension.C ConcreteF4.w

/-- Invertible Gray matrix `M = !![1, 1; 1, w + 1]` over `ConcreteF4` (`main.tex` line 647). -/
def ex1GrayMatrix : (Matrix (Fin 2) (Fin 2) ConcreteF4)ˣ where
  val := Matrix.of ![![1, 1], ![1, ConcreteF4.w + 1]]
  inv := ConcreteF4.w⁻¹ • Matrix.of ![![ConcreteF4.w + 1, 1], ![1, 1]]
  val_inv := by decide
  inv_val := by decide

private def ex1GenMatrix : Matrix (Fin 3) (Fin 12) ConcreteF4 :=
  Matrix.of ![
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![1, ConcreteF4.w + 1, 1, ConcreteF4.w + 1, 0, 0,
      1, ConcreteF4.w + 1, 1, ConcreteF4.w + 1, 0, 0],
    ![0, 0, 1, ConcreteF4.w + 1, 1, ConcreteF4.w + 1,
      0, 0, 1, ConcreteF4.w + 1, 1, ConcreteF4.w + 1]]

private def ex1GenRightInv : Matrix (Fin 12) (Fin 3) ConcreteF4 :=
  Matrix.of fun i j ↦
    if i = 0 then ![ConcreteF4.w, ConcreteF4.w + 1, 1] j
    else if i = 1 then ![ConcreteF4.w + 1, ConcreteF4.w + 1, 0] j
    else if i = 2 then ![0, 0, 1] j else 0

/-- Example 3 (`main.tex` lines 639–650): both factorizations of `X⁶ - 1` hold in
`ConcreteF4[X; σ₂, δ_{σ₂, w}]`, `C = e₁ C₁ ⊕ e₂ C₂` is `(σ₂ × σ₂, Δ_{Θ,(w,w)}, (1,1))`-cyclic,
and its Gray image `Φ(C)` is a `[12, 3, 8]_4` linear code over `ConcreteF4`. -/
theorem example1_skewConstacyclic_f4 :
    let θ : ConcreteF4 →ₐ[ZMod 2] ConcreteF4 := ConcreteF4.frob
    let δ : SigmaDerivation θ := innerSigmaDeriv θ ConcreteF4.w
    let h₁ : OreExtension θ δ := X + 1
    let h₂ : OreExtension θ δ :=
      OreExtension.C (ConcreteF4.w + 1) * X ^ 2 + OreExtension.C (ConcreteF4.w + 1) * X +
        OreExtension.C (ConcreteF4.w + 1)
    let C₁ : LinearCode ConcreteF4 (Fin 6) := skewConstacyclicCodeOfGen θ δ (n := 6) 1 ex1G1
    let C₂ : LinearCode ConcreteF4 (Fin 6) := skewConstacyclicCodeOfGen θ δ (n := 6) 1 ex1G2
    let code : LinearCode (Fin 2 → ConcreteF4) (Fin 6) := prodCodeOfComponents ![C₁, C₂]
    let ΦC : LinearCode ConcreteF4 (Fin 12) :=
      (code.restrictScalars ConcreteF4).map
        (matrixGrayFinEquiv 6 2 (fun _ ↦ ex1GrayMatrix)).toLinearMap
    h₁ * ex1G1 = X ^ 6 - 1 ∧
      h₂ * ex1G2 = X ^ 6 - 1 ∧
      IsSkewConstacyclic
        (prodInnerSigmaDeriv (prodAlgEquiv ![ConcreteF4.frob, ConcreteF4.frob])
          ![ConcreteF4.w, ConcreteF4.w])
        ![1, 1] code ∧
      Module.finrank ConcreteF4 ΦC = 3 ∧
      (ΦC : Set (Fin 12 → ConcreteF4)).hammingMinDist = 8 := by
  intro θ δ h₁ h₂ C₁ C₂ code ΦC
  have hw0 : ConcreteF4.w ≠ 0 := by decide
  have hchar2 := ConcreteF4.ore_add_self (θ := θ) (δ := δ)
  have hneg1 : (-1 : OreExtension θ δ) = 1 := neg_eq_iff_add_eq_zero.mpr (hchar2 1)
  have hsub1 : (X (σ := θ) (δ := δ) ^ 6 - 1) = X ^ 6 + 1 := by rw [sub_eq_add_neg, hneg1]
  have h1_fac : h₁ * ex1G1 = X ^ 6 - 1 := by
    rw [hsub1]; simp only [h₁, ex1G1]
    have hcalc : (X + 1) * (X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : OreExtension θ δ) =
        X ^ 6 + (X ^ 5 + X ^ 5) + (X ^ 4 + X ^ 4) + (X ^ 3 + X ^ 3) +
          (X ^ 2 + X ^ 2) + (X + X) + 1 := by noncomm_ring
    rw [hcalc, hchar2, hchar2, hchar2, hchar2, hchar2]; simp only [add_zero]
  let g2m : OreExtension θ δ := X ^ 4 + X ^ 3 + X + 1
  have hg2_eq : ex1G2 = OreExtension.C ConcreteF4.w * g2m := by
    simp only [ex1G2, g2m, mul_add, mul_one]
  obtain ⟨hXw, -, hX2w⟩ := ConcreteF4.X_mul_w_id
  have hsum_c : OreExtension.C (σ := θ) (δ := δ) ConcreteF4.w +
      OreExtension.C (ConcreteF4.w + 1) = 1 := by
    rw [← map_add, show ConcreteF4.w + (ConcreteF4.w + 1) = 1 from by decide, C_one]
  have hprod_c : OreExtension.C (σ := θ) (δ := δ) (ConcreteF4.w + 1) *
      OreExtension.C ConcreteF4.w = 1 := by
    rw [← C_mul, show (ConcreteF4.w + 1) * ConcreteF4.w = 1 from by decide, C_one]
  have hsq_c : OreExtension.C (σ := θ) (δ := δ) (ConcreteF4.w + 1) *
      OreExtension.C (ConcreteF4.w + 1) = OreExtension.C ConcreteF4.w := by
    rw [← C_mul, show (ConcreteF4.w + 1) * (ConcreteF4.w + 1) = ConcreteF4.w from by decide]
  have h2_fac : h₂ * ex1G2 = X ^ 6 - 1 := by
    have hmid : h₂ * OreExtension.C ConcreteF4.w = X ^ 2 + X + 1 := calc
      h₂ * OreExtension.C ConcreteF4.w
        = OreExtension.C (ConcreteF4.w + 1) * (X ^ 2 * OreExtension.C ConcreteF4.w) +
            OreExtension.C (ConcreteF4.w + 1) * (X * OreExtension.C ConcreteF4.w) +
            OreExtension.C (ConcreteF4.w + 1) * OreExtension.C ConcreteF4.w := by
          simp only [h₂, add_mul, mul_assoc]
      _ = OreExtension.C (ConcreteF4.w + 1) *
            (OreExtension.C ConcreteF4.w * X ^ 2 + X + OreExtension.C ConcreteF4.w) +
          OreExtension.C (ConcreteF4.w + 1) *
            (OreExtension.C (ConcreteF4.w + 1) * X + OreExtension.C ConcreteF4.w) + 1 := by
          rw [hX2w, hXw, hprod_c]
      _ = (OreExtension.C (ConcreteF4.w + 1) * OreExtension.C ConcreteF4.w) * X ^ 2 +
          (OreExtension.C (ConcreteF4.w + 1) +
            OreExtension.C (ConcreteF4.w + 1) * OreExtension.C (ConcreteF4.w + 1)) * X +
          (OreExtension.C (ConcreteF4.w + 1) * OreExtension.C ConcreteF4.w +
            OreExtension.C (ConcreteF4.w + 1) * OreExtension.C ConcreteF4.w) + 1 := by
          noncomm_ring
      _ = X ^ 2 + X + 1 := by
          rw [hprod_c, hsq_c, one_mul, add_comm (OreExtension.C (ConcreteF4.w + 1)), hsum_c,
            one_mul, hchar2 1, add_zero]
    rw [hg2_eq, ← mul_assoc, hmid, hsub1]
    have hexp : (X ^ 2 + X + 1) * g2m =
        X ^ 6 + (X ^ 5 + X ^ 5) + (X ^ 4 + X ^ 4) + (X ^ 3 + X ^ 3) +
          (X ^ 2 + X ^ 2) + (X + X) + 1 := by simp only [g2m]; noncomm_ring
    rw [hexp, hchar2, hchar2, hchar2, hchar2, hchar2]; simp only [add_zero]
  have hcyc : IsSkewConstacyclic
      (prodInnerSigmaDeriv (prodAlgEquiv ![ConcreteF4.frob, ConcreteF4.frob])
        ![ConcreteF4.w, ConcreteF4.w]) ![1, 1] code := by
    rw [isSkewConstacyclic_prod_iff]; intro i; fin_cases i
    · simpa [code, C₁] using isSkewConstacyclic_skewConstacyclicCodeOfGen θ δ (n := 6) 1 ex1G1
    · simpa [code, C₂] using isSkewConstacyclic_skewConstacyclicCodeOfGen θ δ (n := 6) 1 ex1G2
  have hg1_vec : ex1G1 = oreOfVec (θ := θ) (δ := δ) (![1, 1, 1, 1, 1, 1] : Fin 6 → ConcreteF4) :=
    ore_eq_of_coeff 6 (fun m ↦ by
        simp only [ex1G1, coeff_oreOfVec, m.isLt, ↓reduceDIte, coeff_add, ← C_one, coeff_C, coeff_X,
          X_pow_eq_monomial, coeff_monomial]; fin_cases m <;> decide)
      (fun m hm ↦ by simp [ex1G1, coeff_add, ← C_one, coeff_C, coeff_X, X_pow_eq_monomial,
        coeff_monomial, show 5 ≠ m by omega, show 4 ≠ m by omega, show 3 ≠ m by omega,
        show 2 ≠ m by omega, show m ≠ 1 by omega, show m ≠ 0 by omega])
      (fun m hm ↦ by rw [coeff_oreOfVec]; simp [show ¬ m < 6 by omega])
  have hg2m_vec : g2m = oreOfVec (θ := θ) (δ := δ) (![1, 1, 0, 1, 1] : Fin 5 → ConcreteF4) :=
    ore_eq_of_coeff 5 (fun m ↦ by
        simp only [g2m, coeff_oreOfVec, m.isLt, ↓reduceDIte, coeff_add, ← C_one, coeff_C, coeff_X,
          X_pow_eq_monomial, coeff_monomial]; fin_cases m <;> decide)
      (fun m hm ↦ by simp [g2m, coeff_add, ← C_one, coeff_C, coeff_X, X_pow_eq_monomial,
        coeff_monomial, show 4 ≠ m by omega, show 3 ≠ m by omega, show m ≠ 1 by omega,
        show m ≠ 0 by omega])
      (fun m hm ↦ by rw [coeff_oreOfVec]; simp [show ¬ m < 5 by omega])
  have hg1_deg : ex1G1.natDegree = 5 := hg1_vec ▸ natDegree_oreOfVec_eq _ (by decide)
  have hg1_mon : ex1G1.Monic := by
    rw [monic_iff, leadingCoeff_def, hg1_deg, hg1_vec, coeff_oreOfVec]; decide
  have hg2m_deg : g2m.natDegree = 4 := hg2m_vec ▸ natDegree_oreOfVec_eq _ (by decide)
  have hg2m_mon : g2m.Monic := by
    rw [monic_iff, leadingCoeff_def, hg2m_deg, hg2m_vec, coeff_oreOfVec]; decide
  have hC2_eq : C₂ = skewConstacyclicCodeOfGen θ δ (n := 6) 1 g2m := by
    simp only [C₂, hg2_eq]; exact skewConstacyclicCodeOfGen_C_mul hw0 g2m
  have hd1 : Module.finrank ConcreteF4 C₁ = 1 := by
    rw [show C₁ = skewConstacyclicCodeOfGen θ δ (n := 6) 1 ex1G1 from rfl,
      finrank_skewConstacyclicCodeOfGen hg1_mon ⟨h₁, by simpa [C_one] using h1_fac.symm⟩, hg1_deg]
  have hd2 : Module.finrank ConcreteF4 C₂ = 2 := by
    rw [hC2_eq, finrank_skewConstacyclicCodeOfGen hg2m_mon
      ⟨h₂ * OreExtension.C ConcreteF4.w,
        by rw [mul_assoc, ← hg2_eq]; simpa [C_one] using h2_fac.symm⟩,
      hg2m_deg]
  have hdim_ΦC : Module.finrank ConcreteF4 ΦC = 3 := by
    rw [LinearEquiv.finrank_map_eq, finrank_prodCodeOfComponents, Fin.sum_univ_two]
    change Module.finrank ConcreteF4 C₁ + Module.finrank ConcreteF4 C₂ = 3; rw [hd1, hd2]
  have hrows : ∀ r : Fin 3, ex1GenMatrix.row r ∈ ΦC := by
    have hg1_word : (fun _ : Fin 6 ↦ (1 : ConcreteF4)) ∈ C₁ := ⟨1, by
      rw [one_mul, wordToOreQuot_apply, hg1_vec]
      exact congrArg Submodule.Quotient.mk <| wordToOre_eq_ore_of_coeff _ _
        (fun m ↦ by rw [coeff_oreOfVec]; fin_cases m <;> rfl)
        (fun m hm ↦ by simp [coeff_oreOfVec, show ¬ m < 6 by omega])⟩
    have hg2_word : (![1, 1, 0, 1, 1, 0] : Fin 6 → ConcreteF4) ∈ C₂ := by
      rw [hC2_eq]; refine ⟨1, ?_⟩; rw [one_mul, wordToOreQuot_apply, hg2m_vec]
      exact congrArg Submodule.Quotient.mk <| wordToOre_eq_ore_of_coeff _ _
        (fun m ↦ by rw [coeff_oreOfVec]; fin_cases m <;> decide)
        (fun m hm ↦ by simp [coeff_oreOfVec, show ¬ m < 5 by omega])
    have hXg2_word : (![0, 1, 1, 0, 1, 1] : Fin 6 → ConcreteF4) ∈ C₂ := by
      rw [hC2_eq]; refine ⟨X, ?_⟩; rw [wordToOreQuot_apply]
      have hXg2 : (X : OreExtension θ δ) * g2m = X ^ 5 + X ^ 4 + X ^ 2 + X := by
        simp only [g2m, mul_add, mul_one, ← pow_succ', ← sq]
      rw [hXg2]
      exact congrArg Submodule.Quotient.mk <| wordToOre_eq_ore_of_coeff _ _
        (fun m ↦ by simp only [coeff_add, coeff_X, X_pow_eq_monomial, coeff_monomial]
                    fin_cases m <;> decide)
        (fun m hm ↦ by simp [coeff_add, coeff_X, X_pow_eq_monomial, coeff_monomial,
          show 5 ≠ m by omega, show 4 ≠ m by omega, show 2 ≠ m by omega, show m ≠ 1 by omega])
    intro r; fin_cases r
    · refine mem_gray_of_component (idx := 0) (w := fun _ ↦ 1) ?_ fun k ↦ by
        simp only [finProdFinEquiv_symm_apply]; revert k; decide
      rw [prodComponentCode_prodCodeOfComponents]; exact hg1_word
    · refine mem_gray_of_component (idx := 1) (w := ![1, 1, 0, 1, 1, 0]) ?_ fun k ↦ by
        simp only [finProdFinEquiv_symm_apply]; revert k; decide
      rw [prodComponentCode_prodCodeOfComponents]; exact hg2_word
    · refine mem_gray_of_component (idx := 1) (w := ![0, 1, 1, 0, 1, 1]) ?_ fun k ↦ by
        simp only [finProdFinEquiv_symm_apply]; revert k; decide
      rw [prodComponentCode_prodCodeOfComponents]; exact hXg2_word
  have hΦC_eq : ΦC = ex1GenMatrix.generatedBy :=
    code_eq_generatedBy_of_le_finrank ΦC ex1GenMatrix hrows hdim_ΦC
      (linearIndependent_row_of_mul_eq_one ex1GenMatrix ex1GenRightInv (by decide))
  have hdist : (ΦC : Set (Fin 12 → ConcreteF4)).hammingMinDist = 8 := by
    rw [hΦC_eq]
    refine hammingMinDist_eq_of_bounds ⟨ex1GenMatrix.row 1, ?_, by decide, by decide⟩ ?_
    · exact Matrix.mem_generatedBy_iff.mpr ⟨![0, 1, 0], funext fun j ↦ by revert j; decide⟩
    · intro x hx hx0; obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
      exact (by decide : ∀ v : Fin 3 → ConcreteF4,
        v ≠ 0 → 8 ≤ hammingNorm (Matrix.vecMul v ex1GenMatrix)) a (fun h ↦ hx0 (by simp [h]))
  exact ⟨h1_fac, h2_fac, hcyc, hdim_ΦC, hdist⟩

end Example1

/-! ### Example 4 (`main.tex` lines 651–670): Self-Dual `[12, 6, 6]_8` and `[[12, 0, ≥ 6]]_8` -/

section Example2

/-- Helper constructor for `ConcreteF8` elements. -/
def f8 (a b c : ZMod 2) : ConcreteF8 := ⟨a, b, c⟩
/-- Coefficient vector of `g₁` in Example 4. -/
def ex2G1Vec : Fin 4 → ConcreteF8 := ![f8 0 1 1, f8 0 1 1, f8 0 1 0, f8 0 1 0]
/-- Coefficient vector of `h₁` in Example 4. -/
def ex2H1Vec : Fin 4 → ConcreteF8 := ![f8 1 1 0, f8 1 0 1, f8 1 1 0, f8 1 0 1]
/-- Coefficient vector of `g₂` in Example 4. -/
def ex2G2Vec : Fin 4 → ConcreteF8 := ![f8 1 0 1, f8 1 0 1, f8 0 1 1, f8 0 1 1]
/-- Coefficient vector of `h₂` in Example 4. -/
def ex2H2Vec : Fin 4 → ConcreteF8 := ![f8 0 1 0, f8 0 1 1, f8 1 0 1, f8 1 1 0]

/-- Generator `g₁(x) = w x³ + w x² + (w² + w) x + (w² + w)` in `ConcreteF8[x; σ₂, 0]`. -/
noncomputable def ex2G1 : OreExtension (ConcreteF8.frob : ConcreteF8 →ₐ[ZMod 2] ConcreteF8) 0 :=
  oreOfVec ex2G1Vec
/-- Cofactor `h₁(x) = (w² + 1) x³ + (w + 1) x² + (w² + 1) x + (w + 1)`. -/
noncomputable def ex2H1 : OreExtension (ConcreteF8.frob : ConcreteF8 →ₐ[ZMod 2] ConcreteF8) 0 :=
  oreOfVec ex2H1Vec
/-- Generator `g₂(x) = (w² + w) x³ + (w² + w) x² + (w² + 1) x + (w² + 1)`
in `ConcreteF8[x; σ₂², 0]`. -/
noncomputable def ex2G2 : OreExtension (ConcreteF8.frobSq : ConcreteF8 →ₐ[ZMod 2] ConcreteF8) 0 :=
  oreOfVec ex2G2Vec
/-- Cofactor `h₂(x) = (w + 1) x³ + (w² + 1) x² + (w² + w) x + w`. -/
noncomputable def ex2H2 : OreExtension (ConcreteF8.frobSq : ConcreteF8 →ₐ[ZMod 2] ConcreteF8) 0 :=
  oreOfVec ex2H2Vec

/-- Invertible Gray matrix `M = !![w² + w + 1, 1; 1, w² + w + 1]` over `ConcreteF8`. -/
def ex2GrayMatrix : (Matrix (Fin 2) (Fin 2) ConcreteF8)ˣ where
  val := Matrix.of ![![f8 1 1 1, 1], ![1, f8 1 1 1]]
  inv := (f8 0 1 0)⁻¹ • Matrix.of ![![f8 1 1 1, 1], ![1, f8 1 1 1]]
  val_inv := by decide
  inv_val := by decide

private def ex2BlockB : Matrix (Fin 6) (Fin 6) ConcreteF8 :=
  Matrix.of ![
    ![f8 1 0 1, f8 0 0 1, f8 1 0 1, f8 0 0 1, 1, 0],
    ![f8 0 0 1, f8 0 1 0, f8 0 0 1, f8 0 1 0, 0, 1],
    ![f8 1 0 1, f8 0 0 1, f8 0 1 1, 0, f8 0 1 0, f8 0 0 1],
    ![f8 0 0 1, f8 0 1 0, 0, f8 0 1 1, f8 0 0 1, f8 1 0 1],
    ![1, 0, f8 0 1 0, f8 0 0 1, f8 0 1 0, f8 0 0 1],
    ![0, 1, f8 0 0 1, f8 1 0 1, f8 0 0 1, f8 1 0 1]]

private def ex2SysGen : Matrix (Fin 6) (Fin 12) ConcreteF8 :=
  Matrix.of fun i j ↦
    if hj : (j : ℕ) < 6 then (if i.1 = j.1 then 1 else 0) else ex2BlockB i ⟨j.1 - 6, by omega⟩

private def ex2RawGen : Matrix (Fin 6) (Fin 12) ConcreteF8 :=
  Matrix.of ![
    ![f8 0 0 1, f8 0 1 1, f8 0 0 1, f8 0 1 1, f8 1 0 1, f8 0 1 0, f8 1 0 1, f8 0 1 0, 0, 0, 0, 0],
    ![0, 0, f8 1 0 1, f8 0 1 0, f8 1 0 1, f8 0 1 0, 1, f8 0 0 1, 1, f8 0 0 1, 0, 0],
    ![0, 0, 0, 0, 1, f8 0 0 1, 1, f8 0 0 1, f8 0 0 1, f8 0 1 1, f8 0 0 1, f8 0 1 1],
    ![f8 1 0 1, f8 0 1 1, f8 1 0 1, f8 0 1 1, f8 0 1 1, f8 0 0 1, f8 0 1 1, f8 0 0 1, 0, 0, 0, 0],
    ![0, 0, f8 1 1 0, f8 0 1 0, f8 1 1 0, f8 0 1 0, f8 0 0 1, 1, f8 0 0 1, 1, 0, 0],
    ![0, 0, 0, 0, f8 1 1 1, f8 1 1 0, f8 1 1 1, f8 1 1 0, f8 0 1 0, f8 1 0 1, f8 0 1 0, f8 1 0 1]]

private def ex2RowChange : Matrix (Fin 6) (Fin 6) ConcreteF8 :=
  Matrix.of ![
    ![1, f8 1 1 0, 1, 1, f8 1 1 0, f8 1 1 1],
    ![f8 0 0 1, f8 1 1 1, f8 0 0 1, f8 1 1 1, f8 0 1 0, f8 1 1 0],
    ![0, f8 1 1 0, f8 0 0 1, 0, f8 1 1 0, f8 0 1 0],
    ![0, f8 1 1 1, f8 0 1 1, 0, f8 0 1 0, f8 1 0 1],
    ![0, 0, f8 0 0 1, 0, 0, f8 0 1 0],
    ![0, 0, f8 0 1 1, 0, 0, f8 1 0 1]]

private lemma ex2_B_mul_transpose : ex2BlockB * ex2BlockB.transpose = 1 := by decide
private lemma ex2_rowChange_mul : ex2RowChange * ex2RawGen = ex2SysGen := by decide
private lemma ex2_wt1 : ∀ i : Fin 6, 5 ≤ hammingNorm (ex2BlockB.row i) := by decide
private lemma ex2_wt2 : ∀ (i j : Fin 6) (t : ConcreteF8),
    i ≠ j → t ≠ 0 → 4 ≤ hammingNorm (ex2BlockB.row i + t • ex2BlockB.row j) := by decide
private lemma ex2_wt1_T : ∀ i : Fin 6, 5 ≤ hammingNorm (ex2BlockB.transpose.row i) := by decide
private lemma ex2_wt2_T : ∀ (i j : Fin 6) (t : ConcreteF8),
    i ≠ j → t ≠ 0 → 4 ≤ hammingNorm (ex2BlockB.transpose.row i + t • ex2BlockB.transpose.row j) :=
  by decide

private lemma hammingNorm_smul_eq {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {c : F} (hc : c ≠ 0) (v : ι → F) : hammingNorm (c • v) = hammingNorm v := by
  simp only [hammingNorm, Pi.smul_apply, smul_eq_mul]; congr 1; ext i; simp [hc]

private lemma hammingNorm_append_split {F : Type*} [Zero F] [DecidableEq F] {m n : ℕ}
    (x : Fin (m + n) → F) (a : Fin m → F) (b : Fin n → F)
    (ha : ∀ i : Fin m, x ⟨i.1, by omega⟩ = a i) (hb : ∀ i : Fin n, x ⟨m + i.1, by omega⟩ = b i) :
    hammingNorm x = hammingNorm a + hammingNorm b := by
  let e1 : Fin m ↪ Fin (m + n) := ⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  let e2 : Fin n ↪ Fin (m + n) :=
    ⟨fun i ↦ ⟨m + i.1, by omega⟩, fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)⟩
  let S := Finset.univ.filter fun k : Fin (m + n) ↦ x k ≠ 0
  let S1 := (Finset.univ.filter fun i : Fin m ↦ a i ≠ 0).map e1
  let S2 := (Finset.univ.filter fun i : Fin n ↦ b i ≠ 0).map e2
  have hU : S1 ∪ S2 = S := by
    ext k; simp only [S, S1, S2, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact ha i ▸ hi
      · exact hb i ▸ hi
    · intro hk; by_cases hm : k.1 < m
      · exact Or.inl ⟨⟨k.1, hm⟩, by rwa [← ha ⟨k.1, hm⟩], Fin.ext rfl⟩
      · refine Or.inr ⟨⟨k.1 - m, by omega⟩, ?_, Fin.ext (by change m + (k.1 - m) = k.1; omega)⟩
        have hkeq : (⟨m + (k.1 - m), by omega⟩ : Fin (m + n)) = k :=
          Fin.ext (by change m + (k.1 - m) = k.1; omega)
        rwa [← hb ⟨k.1 - m, by omega⟩, hkeq]
  have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun k h1 h2 ↦ by
    rcases Finset.mem_map.mp h1 with ⟨i, _, rfl⟩; rcases Finset.mem_map.mp h2 with ⟨j, _, hj⟩
    have hi := i.isLt; have hv : m + j.1 = i.1 := congrArg Fin.val hj; omega
  change S.card = _
  rw [← hU, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]; rfl

private lemma ex2_half_weight_lb (M : Matrix (Fin 6) (Fin 6) ConcreteF8)
    (h1 : ∀ i : Fin 6, 5 ≤ hammingNorm (M.row i))
    (h2 : ∀ (i j : Fin 6) (t : ConcreteF8),
      i ≠ j → t ≠ 0 → 4 ≤ hammingNorm (M.row i + t • M.row j))
    (a : Fin 6 → ConcreteF8) (ha0 : a ≠ 0) (hale : hammingNorm a ≤ 2) :
    6 ≤ hammingNorm a + hammingNorm (Matrix.vecMul a M) := by
  let S := Finset.univ.filter fun i : Fin 6 ↦ a i ≠ 0
  have hSpos : 1 ≤ S.card := Finset.one_le_card.mpr <|
    let ⟨i, hi⟩ := Function.ne_iff.mp ha0; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  rcases (show S.card = 1 ∨ S.card = 2 by change S.card ≤ 2 at hale; omega) with hc1 | hc2
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc1
    have hai : a i ≠ 0 := by
      have him : i ∈ S := hi ▸ Finset.mem_singleton_self i
      exact (Finset.mem_filter.mp him).2
    have hvec : Matrix.vecMul a M = a i • M.row i := funext fun j ↦ by
      simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, Matrix.row_apply, smul_eq_mul]
      refine (Finset.sum_eq_single i (fun k _ hki ↦ ?_)
        fun hm ↦ absurd (Finset.mem_univ i) hm).trans rfl
      have hk : a k = 0 := by
        by_contra hne
        have hkm : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        exact hki (Finset.mem_singleton.mp (hi ▸ hkm))
      rw [hk, zero_mul]
    change 6 ≤ S.card + hammingNorm (Matrix.vecMul a M)
    rw [hc1, hvec, hammingNorm_smul_eq hai (M.row i)]; have := h1 i; omega
  · obtain ⟨i, j, hij, hSij⟩ := Finset.card_eq_two.mp hc2
    have hai : a i ≠ 0 := by
      have him : i ∈ S := hSij ▸ Finset.mem_insert_self i {j}
      exact (Finset.mem_filter.mp him).2
    have haj : a j ≠ 0 := by
      have hjm : j ∈ S := hSij ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
      exact (Finset.mem_filter.mp hjm).2
    have hvec : Matrix.vecMul a M = a i • (M.row i + ((a i)⁻¹ * a j) • M.row j) :=
      funext fun k ↦ by
        simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, Pi.add_apply, Matrix.row_apply,
          smul_eq_mul]
        have hsub : (∑ r : Fin 6, a r * M r k) =
            ∑ r ∈ ({i, j} : Finset (Fin 6)), a r * M r k := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
          have har : a r = 0 := by
            by_contra hne
            have hrm : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
            exact hr (hSij ▸ hrm)
          rw [har, zero_mul]
        rw [hsub, Finset.sum_pair hij, mul_add, ← mul_assoc, mul_inv_cancel_left₀ hai]
    change 6 ≤ S.card + hammingNorm (Matrix.vecMul a M)
    rw [hc2, hvec, hammingNorm_smul_eq hai _]
    have := h2 i j ((a i)⁻¹ * a j) hij (mul_ne_zero (inv_ne_zero hai) haj); omega

private lemma ex2_sysGen_weight_lb (a : Fin 6 → ConcreteF8) (ha0 : a ≠ 0) :
    6 ≤ hammingNorm (Matrix.vecMul a ex2SysGen) := by
  let x : Fin 12 → ConcreteF8 := Matrix.vecMul a ex2SysGen
  let b : Fin 6 → ConcreteF8 := Matrix.vecMul a ex2BlockB
  have hleft : ∀ i : Fin 6, x ⟨i.1, by omega⟩ = a i := fun i ↦ by
    simp only [x, Matrix.vecMul, dotProduct, ex2SysGen, Matrix.of_apply, i.isLt, ↓reduceDIte]
    refine (Finset.sum_eq_single i (fun r _ hri ↦ ?_)
      fun hm ↦ absurd (Finset.mem_univ i) hm).trans (by simp)
    simp [show r.1 ≠ i.1 from fun h ↦ hri (Fin.ext h)]
  have hright : ∀ i : Fin 6, x ⟨6 + i.1, by omega⟩ = b i := fun i ↦ by
    simp only [x, b, Matrix.vecMul, dotProduct, ex2SysGen, Matrix.of_apply,
      show ¬ 6 + i.1 < 6 by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
  change 6 ≤ hammingNorm x; rw [hammingNorm_append_split x a b hleft hright]
  by_cases ha2 : hammingNorm a ≤ 2
  · exact ex2_half_weight_lb ex2BlockB ex2_wt1 ex2_wt2 a ha0 ha2
  · by_cases hb2 : hammingNorm b ≤ 2
    · have ha_eq : Matrix.vecMul b ex2BlockB.transpose = a := by
        simp only [b, Matrix.vecMul_vecMul, ex2_B_mul_transpose, Matrix.vecMul_one]
      have hlb := ex2_half_weight_lb ex2BlockB.transpose ex2_wt1_T ex2_wt2_T b
        (fun h ↦ ha0 (by rw [← ha_eq, h, Matrix.zero_vecMul])) hb2
      rw [ha_eq] at hlb; omega
    · omega

private def f8FrobPow (k : ℕ) (x : ConcreteF8) : ConcreteF8 :=
  if k % 3 = 0 then x else if k % 3 = 1 then x * x else (x * x) * (x * x)
private def f8FrobSqPow (k : ℕ) (x : ConcreteF8) : ConcreteF8 :=
  if k % 3 = 0 then x else if k % 3 = 1 then (x * x) * (x * x) else x * x

private lemma ex2_frob_iter (k : ℕ) (x : ConcreteF8) :
    ((ConcreteF8.frob : ConcreteF8 →ₐ[ZMod 2] ConcreteF8) : ConcreteF8 → ConcreteF8)^[k] x =
      f8FrobPow k x := by
  induction k with
  | zero => simp [f8FrobPow]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, AlgEquiv.coe_toAlgHom, ConcreteF8.frob_apply]
    dsimp only [f8FrobPow]
    rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with h | h | h
    · simp [h, show (k + 1) % 3 = 1 by omega]
    · simp [h, show (k + 1) % 3 = 2 by omega]
    · simp only [h, show (k + 1) % 3 = 0 by omega, ↓reduceIte]
      exact (by decide : ∀ z : ConcreteF8, (z * z * (z * z)) * (z * z * (z * z)) = z) x

private lemma ex2_frobSq_iter (k : ℕ) (x : ConcreteF8) :
    ((ConcreteF8.frobSq : ConcreteF8 →ₐ[ZMod 2] ConcreteF8) : ConcreteF8 → ConcreteF8)^[k] x =
      f8FrobSqPow k x := by
  induction k with
  | zero => simp [f8FrobSqPow]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, AlgEquiv.coe_toAlgHom, ConcreteF8.frobSq_apply]
    dsimp only [f8FrobSqPow]
    rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with h | h | h
    · simp [h, show (k + 1) % 3 = 1 by omega]
    · simp only [h, show (k + 1) % 3 = 2 by omega, ↓reduceIte]
      exact (by decide : ∀ z : ConcreteF8,
        ((z * z * (z * z)) * (z * z * (z * z))) * ((z * z * (z * z)) * (z * z * (z * z))) =
          z * z) x
    · simp only [h, show (k + 1) % 3 = 0 by omega, ↓reduceIte]
      exact (by decide : ∀ z : ConcreteF8, (z * z * (z * z)) * (z * z * (z * z)) = z) x

/-- Example 4 (`main.tex` lines 651–670): both two-sided Ore factorizations of `X⁶ - 1` hold in
`ConcreteF8[X; σ₂, 0]` and `ConcreteF8[X; σ₂², 0]`, `h₁†` and `h₂†` match lines 665 and 667 and
are right-divisible by `g₁` and `g₂`, `M * Mᵀ = w • I₂`, and `Φ(C)` is a self-dual `[12, 6, 6]_8`
code. -/
theorem example2_skewConstacyclic_f8 :
    let θ₁ : ConcreteF8 →ₐ[ZMod 2] ConcreteF8 := ConcreteF8.frob
    let θ₂ : ConcreteF8 →ₐ[ZMod 2] ConcreteF8 := ConcreteF8.frobSq
    let C₁ : LinearCode ConcreteF8 (Fin 6) := skewConstacyclicCodeOfGen θ₁ 0 (n := 6) 1 ex2G1
    let C₂ : LinearCode ConcreteF8 (Fin 6) := skewConstacyclicCodeOfGen θ₂ 0 (n := 6) 1 ex2G2
    let code : LinearCode (Fin 2 → ConcreteF8) (Fin 6) := prodCodeOfComponents ![C₁, C₂]
    let ΦC : LinearCode ConcreteF8 (Fin 12) :=
      (code.restrictScalars ConcreteF8).map
        (matrixGrayFinEquiv 6 2 (fun _ ↦ ex2GrayMatrix)).toLinearMap
    (ex2H1 * ex2G1 = X ^ 6 - OreExtension.C 1 ∧ ex2G1 * ex2H1 = X ^ 6 - OreExtension.C 1) ∧
      (ex2H2 * ex2G2 = X ^ 6 - OreExtension.C 1 ∧ ex2G2 * ex2H2 = X ^ 6 - OreExtension.C 1) ∧
      skewDagger θ₁ ex2H1 = oreOfVec ![f8 1 0 1, f8 1 0 1, f8 1 1 0, f8 1 1 0] ∧
      skewDagger θ₂ ex2H2 = oreOfVec ![f8 1 1 0, f8 1 1 0, f8 0 1 0, f8 0 1 0] ∧
      OreExtension.RightDvd ex2G1 (skewDagger θ₁ ex2H1) ∧
      OreExtension.RightDvd ex2G2 (skewDagger θ₂ ex2H2) ∧
      ex2GrayMatrix.1 * ex2GrayMatrix.1.transpose =
        ConcreteF8.w • (1 : Matrix (Fin 2) (Fin 2) ConcreteF8) ∧
      ΦC.euclideanDual ≤ ΦC ∧
      Module.finrank ConcreteF8 ΦC = 6 ∧
      (ΦC : Set (Fin 12 → ConcreteF8)).hammingMinDist = 6 := by
  intro θ₁ θ₂ C₁ C₂ code ΦC
  have h1_hg : ex2H1 * ex2G1 = X ^ 6 - OreExtension.C 1 :=
    oreOfVec_mul_eq_X_pow_sub_C (by omega) ex2H1Vec ex2G1Vec 1 fun m ↦ by
      simp_rw [ex2_frob_iter]; revert m; decide
  have h1_gh : ex2G1 * ex2H1 = X ^ 6 - OreExtension.C 1 :=
    (commute_of_mul_mem_center θ₁.injective (h1_hg ▸ X_pow_sub_C_mem_center
      (fun x ↦ by dsimp only [θ₁]; rw [ex2_frob_iter]; simp [f8FrobPow]) (map_one θ₁))).trans h1_hg
  have h2_hg : ex2H2 * ex2G2 = X ^ 6 - OreExtension.C 1 :=
    oreOfVec_mul_eq_X_pow_sub_C (by omega) ex2H2Vec ex2G2Vec 1 fun m ↦ by
      simp_rw [ex2_frobSq_iter]; revert m; decide
  have h2_gh : ex2G2 * ex2H2 = X ^ 6 - OreExtension.C 1 :=
    (commute_of_mul_mem_center θ₂.injective (h2_hg ▸ X_pow_sub_C_mem_center
      (fun x ↦ by dsimp only [θ₂]; rw [ex2_frobSq_iter]; simp [f8FrobSqPow]) (map_one θ₂))).trans
      h2_hg
  have hdag1 : skewDagger θ₁ ex2H1 = oreOfVec ![f8 1 0 1, f8 1 0 1, f8 1 1 0, f8 1 1 0] :=
    skewDagger_oreOfVec_eq ex2H1Vec (by decide) _ fun m ↦ by
      rw [ex2_frob_iter]; revert m; decide
  have hdag2 : skewDagger θ₂ ex2H2 = oreOfVec ![f8 1 1 0, f8 1 1 0, f8 0 1 0, f8 0 1 0] :=
    skewDagger_oreOfVec_eq ex2H2Vec (by decide) _ fun m ↦ by
      rw [ex2_frobSq_iter]; revert m; decide
  have hrdiv1 : OreExtension.RightDvd ex2G1 (skewDagger θ₁ ex2H1) :=
    ⟨OreExtension.C (f8 0 0 1), hdag1 ▸ by
      rw [← oreOfVec_singleton (θ := θ₁) (δ := 0) (f8 0 0 1)]
      exact (oreOfVec_mul_eq_oreOfVec (by omega) ![f8 0 0 1] ex2G1Vec _ fun m ↦ by
        dsimp only [θ₁]; simp_rw [ex2_frob_iter]; revert m; decide).symm⟩
  have hrdiv2 : OreExtension.RightDvd ex2G2 (skewDagger θ₂ ex2H2) :=
    ⟨OreExtension.C (f8 0 1 1), hdag2 ▸ by
      rw [← oreOfVec_singleton (θ := θ₂) (δ := 0) (f8 0 1 1)]
      exact (oreOfVec_mul_eq_oreOfVec (by omega) ![f8 0 1 1] ex2G2Vec _ fun m ↦ by
        dsimp only [θ₂]; simp_rw [ex2_frobSq_iter]; revert m; decide).symm⟩
  have hM_orth : ex2GrayMatrix.1 * ex2GrayMatrix.1.transpose =
      ConcreteF8.w • (1 : Matrix (Fin 2) (Fin 2) ConcreteF8) := by decide
  have hd1 := finrank_skewConstacyclic_of_vec (θ := θ₁) (n := 6) (α := 1) ex2G1Vec (by decide)
    ⟨ex2H1, h1_hg.symm⟩
  have hd2 := finrank_skewConstacyclic_of_vec (θ := θ₂) (n := 6) (α := 1) ex2G2Vec (by decide)
    ⟨ex2H2, h2_hg.symm⟩
  have hdim_ΦC : Module.finrank ConcreteF8 ΦC = 6 := by
    rw [LinearEquiv.finrank_map_eq, finrank_prodCodeOfComponents, Fin.sum_univ_two]
    change Module.finrank ConcreteF8 C₁ + Module.finrank ConcreteF8 C₂ = 6
    rw [show C₁ = skewConstacyclicCodeOfGen θ₁ 0 1 (oreOfVec ex2G1Vec) from rfl,
      show C₂ = skewConstacyclicCodeOfGen θ₂ 0 1 (oreOfVec ex2G2Vec) from rfl, hd1, hd2]
  have hraw_rows : ∀ r : Fin 6, ex2RawGen.row r ∈ ΦC := fun r ↦ by
    fin_cases r
    · exact mem_gray_row ![C₁, C₂] 0 θ₁ 1 ex2G1Vec rfl ex2GrayMatrix f8FrobPow ex2_frob_iter 0
        (by omega) (by decide)
    · exact mem_gray_row ![C₁, C₂] 0 θ₁ 1 ex2G1Vec rfl ex2GrayMatrix f8FrobPow ex2_frob_iter 1
        (by omega) (by decide)
    · exact mem_gray_row ![C₁, C₂] 0 θ₁ 1 ex2G1Vec rfl ex2GrayMatrix f8FrobPow ex2_frob_iter 2
        (by omega) (by decide)
    · exact mem_gray_row ![C₁, C₂] 1 θ₂ 1 ex2G2Vec rfl ex2GrayMatrix f8FrobSqPow ex2_frobSq_iter 0
        (by omega) (by decide)
    · exact mem_gray_row ![C₁, C₂] 1 θ₂ 1 ex2G2Vec rfl ex2GrayMatrix f8FrobSqPow ex2_frobSq_iter 1
        (by omega) (by decide)
    · exact mem_gray_row ![C₁, C₂] 1 θ₂ 1 ex2G2Vec rfl ex2GrayMatrix f8FrobSqPow ex2_frobSq_iter 2
        (by omega) (by decide)
  have hsys_rows : ∀ r : Fin 6, ex2SysGen.row r ∈ ΦC := fun r ↦ by
    have hrow : ex2SysGen.row r = ∑ k : Fin 6, ex2RowChange r k • ex2RawGen.row k :=
      funext fun j ↦ by
        rw [← ex2_rowChange_mul]; simp [Matrix.mul_apply, Finset.sum_apply, smul_eq_mul]
    rw [hrow]; exact ΦC.sum_mem fun k _ ↦ ΦC.smul_mem _ (hraw_rows k)
  have hsys_li : LinearIndependent ConcreteF8 ex2SysGen.row := by
    rw [← Matrix.vecMul_injective_iff]; intro a b hab; funext i
    have ev : ∀ v : Fin 6 → ConcreteF8, (Matrix.vecMul v ex2SysGen) ⟨i.1, by omega⟩ = v i :=
      fun v ↦ by
        simp only [Matrix.vecMul, dotProduct, ex2SysGen, Matrix.of_apply, i.isLt, ↓reduceDIte]
        refine (Finset.sum_eq_single i (fun r _ hri ↦ ?_)
          fun hm ↦ absurd (Finset.mem_univ i) hm).trans (by simp)
        simp [show r.1 ≠ i.1 from fun h ↦ hri (Fin.ext h)]
    simpa [ev] using congrFun hab ⟨i.1, by omega⟩
  have hΦC_eq : ΦC = ex2SysGen.generatedBy :=
    code_eq_generatedBy_of_le_finrank ΦC ex2SysGen hsys_rows hdim_ΦC hsys_li
  have hdual_le := dual_le_self_of_selfOrthogonal hΦC_eq hdim_ΦC (by omega) (by decide)
  have hdist : (ΦC : Set (Fin 12 → ConcreteF8)).hammingMinDist = 6 := by
    rw [hΦC_eq]
    refine hammingMinDist_eq_of_bounds ⟨ex2SysGen.row 0, ?_, by decide, by decide⟩ ?_
    · exact Matrix.mem_generatedBy_iff.mpr ⟨![1, 0, 0, 0, 0, 0], funext fun j ↦ by revert j; decide⟩
    · intro x hx hx0; obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
      exact ex2_sysGen_weight_lb a (fun h ↦ hx0 (by simp [h]))
  exact ⟨⟨h1_hg, h1_gh⟩, ⟨h2_hg, h2_gh⟩, hdag1, hdag2, hrdiv1, hrdiv2,
    hM_orth, hdual_le, hdim_ΦC, hdist⟩

/-- Example 4 quantum corollary (`main.tex` line 669): CSS construction yields an almost-MDS
`[[12, 0, ≥ 6]]_8` quantum code over `ConcreteF8`. -/
theorem example2_quantum_f8 :
    let α₀ := ConcreteF8.basis
    let β₀ := FiniteField.traceDualBasis 2 α₀
    let C₁ : LinearCode ConcreteF8 (Fin 6) :=
      skewConstacyclicCodeOfGen (ConcreteF8.frob : ConcreteF8 →ₐ[ZMod 2] ConcreteF8) 0 1 ex2G1
    let C₂ : LinearCode ConcreteF8 (Fin 6) :=
      skewConstacyclicCodeOfGen (ConcreteF8.frobSq : ConcreteF8 →ₐ[ZMod 2] ConcreteF8) 0 1 ex2G2
    let code : LinearCode (Fin 2 → ConcreteF8) (Fin 6) := prodCodeOfComponents ![C₁, C₂]
    let ΦC : LinearCode ConcreteF8 (Fin 12) :=
      (code.restrictScalars ConcreteF8).map
        (matrixGrayFinEquiv 6 2 (fun _ ↦ ex2GrayMatrix)).toLinearMap
    let Q := cssCode α₀ β₀ ΦC ΦC
    Module.finrank ℂ Q = 1 ∧ IsQuantumCodeOfDist α₀ β₀ Q 6 ∧ IsQuantumAlmostMDS 12 0 6 := by
  intro α₀ β₀ C₁ C₂ code ΦC Q
  have hdual : ΦC.euclideanDual ≤ ΦC := example2_skewConstacyclic_f8.2.2.2.2.2.2.2.1
  have hdim : Module.finrank ConcreteF8 ΦC = 6 := example2_skewConstacyclic_f8.2.2.2.2.2.2.2.2.1
  have hdist : (ΦC : Set (Fin 12 → ConcreteF8)).hammingMinDist = 6 :=
    example2_skewConstacyclic_f8.2.2.2.2.2.2.2.2.2
  have hcss := css_selfDualContaining (FiniteField.isTraceDualBasis_traceDualBasis 2 α₀) hdual
  rw [hdim, hdist] at hcss
  refine ⟨by simpa using hcss.1, hcss.2.1, (isQuantumAlmostMDS_iff 12 0 6).mpr (by omega)⟩

end Example2

/-! ### Example 5 (`main.tex` lines 671–688): Dual-Containing MDS `[8, 5, 4]_9` & `[[8, 2, 4]]_9` -/

section Example3

/-- Helper constructor for `ConcreteF9` elements. -/
def f9 (a b : ZMod 3) : ConcreteF9 := ⟨a, b⟩
/-- Coefficient vector of `g₁` in Example 5. -/
def ex3G1Vec : Fin 2 → ConcreteF9 := ![f9 1 1, f9 2 0]
/-- Coefficient vector of `h₁` in Example 5. -/
def ex3H1Vec : Fin 4 → ConcreteF9 := ![f9 1 1, f9 2 0, f9 1 1, f9 2 0]
/-- Coefficient vector of `g₂` in Example 5. -/
def ex3G2Vec : Fin 3 → ConcreteF9 := ![f9 0 1, f9 0 2, f9 0 2]
/-- Coefficient vector of `h₂` in Example 5. -/
def ex3H2Vec : Fin 3 → ConcreteF9 := ![f9 2 1, f9 0 2, f9 1 2]

/-- Generator `g₁(x) = 2x + (w + 1)` in `ConcreteF9[x; σ₃, 0]` (`main.tex` line 674). -/
noncomputable def ex3G1 : OreExtension (ConcreteF9.frob : ConcreteF9 →ₐ[ZMod 3] ConcreteF9) 0 :=
  oreOfVec ex3G1Vec
/-- Cofactor `h₁(x) = 2x³ + (w + 1) x² + 2x + (w + 1)` (`main.tex` line 682). -/
noncomputable def ex3H1 : OreExtension (ConcreteF9.frob : ConcreteF9 →ₐ[ZMod 3] ConcreteF9) 0 :=
  oreOfVec ex3H1Vec
/-- Generator `g₂(x) = 2w x² + 2w x + w` in `ConcreteF9[x; σ₃, 0]` (`main.tex` line 675). -/
noncomputable def ex3G2 : OreExtension (ConcreteF9.frob : ConcreteF9 →ₐ[ZMod 3] ConcreteF9) 0 :=
  oreOfVec ex3G2Vec
/-- Cofactor `h₂(x) = (2w + 1) x² + 2w x + (w + 2)` (`main.tex` line 684). -/
noncomputable def ex3H2 : OreExtension (ConcreteF9.frob : ConcreteF9 →ₐ[ZMod 3] ConcreteF9) 0 :=
  oreOfVec ex3H2Vec

/-- Invertible orthogonal-type Gray matrix `M = !![2w, w; w, w]` over `ConcreteF9`. -/
def ex3GrayMatrix : (Matrix (Fin 2) (Fin 2) ConcreteF9)ˣ where
  val := Matrix.of ![![f9 0 2, f9 0 1], ![f9 0 1, f9 0 1]]
  inv := (f9 2 2)⁻¹ • Matrix.of ![![f9 0 2, f9 0 1], ![f9 0 1, f9 0 1]]
  val_inv := by decide
  inv_val := by decide

private def ex3GenMat : Matrix (Fin 5) (Fin 8) ConcreteF9 :=
  Matrix.of ![
    ![f9 2 1, f9 1 2, f9 0 1, f9 0 2, 0, 0, 0, 0],
    ![0, 0, f9 1 2, f9 2 1, f9 0 1, f9 0 2, 0, 0],
    ![0, 0, 0, 0, f9 2 1, f9 1 2, f9 0 1, f9 0 2],
    ![f9 1 1, f9 1 1, f9 2 2, f9 2 2, f9 2 2, f9 2 2, 0, 0],
    ![0, 0, f9 2 0, f9 2 0, f9 1 0, f9 1 0, f9 1 0, f9 1 0]]

private def ex3GenRightInv : Matrix (Fin 8) (Fin 5) ConcreteF9 :=
  Matrix.of ![
    ![f9 0 2, f9 2 1, 0, f9 1 1, f9 1 0],
    ![f9 0 1, f9 1 2, f9 0 2, f9 1 1, f9 1 0],
    ![0, f9 0 1, f9 2 0, 0, f9 1 0],
    ![0, f9 0 2, f9 1 1, 0, f9 1 0],
    ![0, 0, f9 0 1, 0, 0],
    ![0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0]]

private def ex3ParityMat : Matrix (Fin 3) (Fin 8) ConcreteF9 :=
  Matrix.of ![
    ![f9 1 0, 0, 0, f9 2 2, f9 0 2, f9 2 2, f9 2 1, f9 1 0],
    ![0, f9 1 0, 0, f9 1 1, f9 1 1, f9 2 1, f9 0 2, f9 1 0],
    ![0, 0, f9 1 0, f9 1 0, f9 2 0, f9 2 0, f9 2 0, f9 2 0]]

private def ex3G1Mat : Matrix (Fin 3) (Fin 4) ConcreteF9 :=
  Matrix.of ![
    ![f9 1 1, f9 2 0, 0, 0],
    ![0, f9 2 2, f9 2 0, 0],
    ![0, 0, f9 1 1, f9 2 0]]
private def ex3G1RightInv : Matrix (Fin 4) (Fin 3) ConcreteF9 :=
  Matrix.of ![
    ![f9 2 2, f9 1 0, f9 2 2],
    ![0, f9 1 1, f9 1 0],
    ![0, 0, f9 2 2],
    ![0, 0, 0]]
private def ex3G2Mat : Matrix (Fin 2) (Fin 4) ConcreteF9 :=
  Matrix.of ![![f9 0 1, f9 0 2, f9 0 2, 0], ![0, f9 1 2, f9 2 1, f9 2 1]]
private def ex3G2RightInv : Matrix (Fin 4) (Fin 2) ConcreteF9 :=
  Matrix.of ![
    ![f9 2 1, f9 0 2],
    ![0, f9 0 2],
    ![0, 0],
    ![0, 0]]

private def f9FrobPow (k : ℕ) (x : ConcreteF9) : ConcreteF9 :=
  if k % 2 = 0 then x else x * (x * x)

private lemma ex3_frob_iter (θ : ConcreteF9 →ₐ[ZMod 3] ConcreteF9)
    (hθ : θ = ConcreteF9.frob) (k : ℕ) (x : ConcreteF9) :
    (θ : ConcreteF9 → ConcreteF9)^[k] x = f9FrobPow k x := by
  subst hθ; induction k with
  | zero => simp [f9FrobPow]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, AlgEquiv.coe_toAlgHom, ConcreteF9.frob_apply]
    dsimp only [f9FrobPow]
    rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with h | h
    · simp [h, show (k + 1) % 2 = 1 by omega]
    · simp only [h, show (k + 1) % 2 = 0 by omega, ↓reduceIte]
      exact (by decide : ∀ z : ConcreteF9, (z * (z * z)) * (z * (z * z) * (z * (z * z))) = z) x

private lemma ex3_all_3x3_minors_ne_zero :
    ∀ c0 c1 c2 : Fin 8, c0 < c1 → c1 < c2 →
      (ex3ParityMat.submatrix id ![c0, c1, c2]).det ≠ 0 := by decide

private lemma ex3_components_eq_generatedBy :
    let θ : ConcreteF9 →ₐ[ZMod 3] ConcreteF9 := ConcreteF9.frob
    let C₁ : LinearCode ConcreteF9 (Fin 4) := skewConstacyclicCodeOfGen θ 0 (n := 4) 1 ex3G1
    let C₂ : LinearCode ConcreteF9 (Fin 4) := skewConstacyclicCodeOfGen θ 0 (n := 4) 2 ex3G2
    C₁ = ex3G1Mat.generatedBy ∧ C₂ = ex3G2Mat.generatedBy := by
  intro θ C₁ C₂
  have h1 : ex3H1 * ex3G1 = X ^ 4 - OreExtension.C 1 :=
    oreOfVec_mul_eq_X_pow_sub_C (by omega) ex3H1Vec ex3G1Vec 1 fun m ↦ by
      simp_rw [ex3_frob_iter ConcreteF9.frob rfl]; revert m; decide
  have h2 : ex3H2 * ex3G2 = X ^ 4 - OreExtension.C 2 :=
    oreOfVec_mul_eq_X_pow_sub_C (by omega) ex3H2Vec ex3G2Vec 2 fun m ↦ by
      simp_rw [ex3_frob_iter ConcreteF9.frob rfl]; revert m; decide
  have hC1_dim : Module.finrank ConcreteF9 C₁ = 3 :=
    finrank_skewConstacyclic_of_vec ex3G1Vec (by decide) ⟨ex3H1, h1.symm⟩
  have hC2_dim : Module.finrank ConcreteF9 C₂ = 2 :=
    finrank_skewConstacyclic_of_vec ex3G2Vec (by decide) ⟨ex3H2, h2.symm⟩
  refine ⟨?_, ?_⟩
  · refine code_eq_generatedBy_of_le_finrank C₁ ex3G1Mat (fun r ↦ ?_) hC1_dim
      (linearIndependent_row_of_mul_eq_one ex3G1Mat ex3G1RightInv (by decide))
    have hrow : ex3G1Mat.row r =
        fun m : Fin 4 ↦ coeff ((X (σ := θ) (δ := 0) ^ r.1) * oreOfVec ex3G1Vec) m.1 :=
      funext fun m ↦ by
        rw [coeff_X_pow_mul_oreOfVec]; simp_rw [ex3_frob_iter θ rfl]; revert r m; decide
    rw [hrow]
    exact mem_code_of_X_pow_mul_oreOfVec (θ := θ) (n := 4) (α := 1) ex3G1Vec (by omega)
  · refine code_eq_generatedBy_of_le_finrank C₂ ex3G2Mat (fun r ↦ ?_) hC2_dim
      (linearIndependent_row_of_mul_eq_one ex3G2Mat ex3G2RightInv (by decide))
    have hrow : ex3G2Mat.row r =
        fun m : Fin 4 ↦ coeff ((X (σ := θ) (δ := 0) ^ r.1) * oreOfVec ex3G2Vec) m.1 :=
      funext fun m ↦ by
        rw [coeff_X_pow_mul_oreOfVec]; simp_rw [ex3_frob_iter θ rfl]; revert r m; decide
    rw [hrow]
    exact mem_code_of_X_pow_mul_oreOfVec (θ := θ) (n := 4) (α := 2) ex3G2Vec (by omega)

private lemma ex3_component_dual_le :
    let θ : ConcreteF9 →ₐ[ZMod 3] ConcreteF9 := ConcreteF9.frob
    let C₁ : LinearCode ConcreteF9 (Fin 4) := skewConstacyclicCodeOfGen θ 0 (n := 4) 1 ex3G1
    let C₂ : LinearCode ConcreteF9 (Fin 4) := skewConstacyclicCodeOfGen θ 0 (n := 4) 2 ex3G2
    C₁.euclideanDual ≤ C₁ ∧ C₂.euclideanDual ≤ C₂ := by
  intro θ C₁ C₂
  obtain ⟨hC1_eq, hC2_eq⟩ := ex3_components_eq_generatedBy
  have h1 : ex3H1 * ex3G1 = X ^ 4 - OreExtension.C 1 :=
    oreOfVec_mul_eq_X_pow_sub_C (by omega) ex3H1Vec ex3G1Vec 1 fun m ↦ by
      simp_rw [ex3_frob_iter ConcreteF9.frob rfl]; revert m; decide
  have h2 : ex3H2 * ex3G2 = X ^ 4 - OreExtension.C 2 :=
    oreOfVec_mul_eq_X_pow_sub_C (by omega) ex3H2Vec ex3G2Vec 2 fun m ↦ by
      simp_rw [ex3_frob_iter ConcreteF9.frob rfl]; revert m; decide
  have hC1_dim : Module.finrank ConcreteF9 C₁ = 3 :=
    finrank_skewConstacyclic_of_vec ex3G1Vec (by decide) ⟨ex3H1, h1.symm⟩
  have hC2_dim : Module.finrank ConcreteF9 C₂ = 2 :=
    finrank_skewConstacyclic_of_vec ex3G2Vec (by decide) ⟨ex3H2, h2.symm⟩
  constructor
  · let d₁ : Fin 4 → ConcreteF9 := ![f9 2 0, f9 2 2, f9 2 0, f9 2 2]
    have hd_in : d₁ ∈ C₁ := by
      dsimp only [C₁, θ]; rw [hC1_eq]
      exact Matrix.mem_generatedBy_iff.mpr ⟨![f9 1 1, 0, f9 1 1], by decide⟩
    have hmul0 : Matrix.mulVec ex3G1Mat d₁ = 0 := by decide
    have hd_orth : d₁ ∈ C₁.euclideanDual := by
      dsimp only [C₁, θ]; rw [hC1_eq, Submodule.mem_euclideanDual]; intro y hy
      obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hy
      rw [← Matrix.dotProduct_mulVec, hmul0, dotProduct_zero]
    have hle : Submodule.span ConcreteF9 {d₁} ≤ C₁.euclideanDual :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hd_orth)
    have hdim_d : Module.finrank ConcreteF9 C₁.euclideanDual = 1 := by
      have := Submodule.finrank_add_finrank_euclideanDual C₁; rw [hC1_dim, Fintype.card_fin] at this
      omega
    have hspan_dim : Module.finrank ConcreteF9 (Submodule.span ConcreteF9 {d₁}) = 1 :=
      finrank_span_singleton (by decide)
    rw [← Submodule.eq_of_le_of_finrank_eq hle (hspan_dim.trans hdim_d.symm)]
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hd_in)
  · exact dual_le_self_of_selfOrthogonal hC2_eq hC2_dim (by omega) (by decide)

/-- Example 5 (`main.tex` lines 671–688, noting the source typo `\mathbb{F}_2[w]` for
`\mathbb{F}_3[w]` at line 672): both two-sided Ore factorizations of `X⁴ - 1` and `X⁴ - 2` hold
in `ConcreteF9[X; σ₃, 0]`, `h₁†` and `h₂†` match lines 683 and 685 and are right-divisible by
`g₁` and `g₂`, `M * Mᵀ = (2 w²) • I₂`, `Φ(C)⊥ ≤ Φ(C)`, `dim Φ(C) = 5`, `d(Φ(C)) = 4`, and
`IsMDS Φ(C)`. -/
theorem example3_skewConstacyclic_f9 :
    let θ : ConcreteF9 →ₐ[ZMod 3] ConcreteF9 := ConcreteF9.frob
    let C₁ : LinearCode ConcreteF9 (Fin 4) := skewConstacyclicCodeOfGen θ 0 (n := 4) 1 ex3G1
    let C₂ : LinearCode ConcreteF9 (Fin 4) := skewConstacyclicCodeOfGen θ 0 (n := 4) 2 ex3G2
    let code : LinearCode (Fin 2 → ConcreteF9) (Fin 4) := prodCodeOfComponents ![C₁, C₂]
    let ΦC : LinearCode ConcreteF9 (Fin 8) :=
      (code.restrictScalars ConcreteF9).map
        (matrixGrayFinEquiv 4 2 (fun _ ↦ ex3GrayMatrix)).toLinearMap
    (ex3H1 * ex3G1 = X ^ 4 - OreExtension.C 1 ∧ ex3G1 * ex3H1 = X ^ 4 - OreExtension.C 1) ∧
      (ex3H2 * ex3G2 = X ^ 4 - OreExtension.C 2 ∧ ex3G2 * ex3H2 = X ^ 4 - OreExtension.C 2) ∧
      skewDagger θ ex3H1 = oreOfVec ![f9 2 0, f9 2 2, f9 2 0, f9 2 2] ∧
      skewDagger θ ex3H2 = oreOfVec ![f9 1 2, f9 2 1, f9 2 1] ∧
      OreExtension.RightDvd ex3G1 (skewDagger θ ex3H1) ∧
      OreExtension.RightDvd ex3G2 (skewDagger θ ex3H2) ∧
      ex3GrayMatrix.1 * ex3GrayMatrix.1.transpose =
        (2 * ConcreteF9.w ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ConcreteF9) ∧
      ΦC.euclideanDual ≤ ΦC ∧
      Module.finrank ConcreteF9 ΦC = 5 ∧
      (ΦC : Set (Fin 8 → ConcreteF9)).hammingMinDist = 4 ∧
      IsMDS ΦC := by
  intro θ C₁ C₂ code ΦC
  have h1_hg : ex3H1 * ex3G1 = X ^ 4 - OreExtension.C 1 :=
    oreOfVec_mul_eq_X_pow_sub_C (by omega) ex3H1Vec ex3G1Vec 1 fun m ↦ by
      simp_rw [ex3_frob_iter ConcreteF9.frob rfl]; revert m; decide
  have h1_gh : ex3G1 * ex3H1 = X ^ 4 - OreExtension.C 1 :=
    (commute_of_mul_mem_center θ.injective (h1_hg ▸ X_pow_sub_C_mem_center
      (fun x ↦ by rw [ex3_frob_iter θ rfl]; simp [f9FrobPow]) (map_one θ))).trans h1_hg
  have h2_hg : ex3H2 * ex3G2 = X ^ 4 - OreExtension.C 2 :=
    oreOfVec_mul_eq_X_pow_sub_C (by omega) ex3H2Vec ex3G2Vec 2 fun m ↦ by
      simp_rw [ex3_frob_iter ConcreteF9.frob rfl]; revert m; decide
  have h2_gh : ex3G2 * ex3H2 = X ^ 4 - OreExtension.C 2 :=
    (commute_of_mul_mem_center θ.injective (h2_hg ▸ X_pow_sub_C_mem_center
      (fun x ↦ by rw [ex3_frob_iter θ rfl]; simp [f9FrobPow]) (by decide))).trans h2_hg
  have hdag1 : skewDagger θ ex3H1 = oreOfVec ![f9 2 0, f9 2 2, f9 2 0, f9 2 2] :=
    skewDagger_oreOfVec_eq ex3H1Vec (by decide) _ fun m ↦ by
      rw [ex3_frob_iter θ rfl]; revert m; decide
  have hdag2 : skewDagger θ ex3H2 = oreOfVec ![f9 1 2, f9 2 1, f9 2 1] :=
    skewDagger_oreOfVec_eq ex3H2Vec (by decide) _ fun m ↦ by
      rw [ex3_frob_iter θ rfl]; revert m; decide
  have hrdiv1 : OreExtension.RightDvd ex3G1 (skewDagger θ ex3H1) :=
    ⟨oreOfVec ![f9 1 1, 0, f9 1 1], hdag1 ▸ (oreOfVec_mul_eq_oreOfVec (by omega)
      ![f9 1 1, 0, f9 1 1] ex3G1Vec _ fun m ↦ by
        simp_rw [ex3_frob_iter θ rfl]; revert m; decide).symm⟩
  have hrdiv2 : OreExtension.RightDvd ex3G2 (skewDagger θ ex3H2) :=
    ⟨OreExtension.C (f9 1 1), hdag2 ▸ by
      rw [← oreOfVec_singleton (θ := θ) (δ := 0) (f9 1 1)]
      exact (oreOfVec_mul_eq_oreOfVec (by omega) ![f9 1 1] ex3G2Vec _ fun m ↦ by
        simp_rw [ex3_frob_iter θ rfl]; revert m; decide).symm⟩
  have hM_orth : ex3GrayMatrix.1 * ex3GrayMatrix.1.transpose =
      (2 * ConcreteF9.w ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ConcreteF9) := by decide
  have hCdual : code.euclideanDual ≤ code := by
    rw [euclideanDual_le_prod_iff]; intro i; fin_cases i
    · rw [prodComponentCode_prodCodeOfComponents]; exact ex3_component_dual_le.1
    · rw [prodComponentCode_prodCodeOfComponents]; exact ex3_component_dual_le.2
  have hΦC_dual : ΦC.euclideanDual ≤ ΦC :=
    (euclideanDual_matrixGrayFinEquiv_le (fun _ ↦ ex3GrayMatrix) code hCdual
      ⟨2 * ConcreteF9.w ^ 2, (2 * ConcreteF9.w ^ 2)⁻¹, by decide, by decide⟩ (fun _ ↦ hM_orth)).2
  have hd1 := finrank_skewConstacyclic_of_vec (θ := θ) (n := 4) (α := 1) ex3G1Vec (by decide)
    ⟨ex3H1, h1_hg.symm⟩
  have hd2 := finrank_skewConstacyclic_of_vec (θ := θ) (n := 4) (α := 2) ex3G2Vec (by decide)
    ⟨ex3H2, h2_hg.symm⟩
  have hdim_ΦC : Module.finrank ConcreteF9 ΦC = 5 := by
    rw [LinearEquiv.finrank_map_eq, finrank_prodCodeOfComponents, Fin.sum_univ_two]
    change Module.finrank ConcreteF9 C₁ + Module.finrank ConcreteF9 C₂ = 5
    rw [show C₁ = skewConstacyclicCodeOfGen θ 0 1 (oreOfVec ex3G1Vec) from rfl,
      show C₂ = skewConstacyclicCodeOfGen θ 0 2 (oreOfVec ex3G2Vec) from rfl, hd1, hd2]
  have hgen_rows : ∀ r : Fin 5, ex3GenMat.row r ∈ ΦC := fun r ↦ by
    fin_cases r
    · exact mem_gray_row ![C₁, C₂] 0 θ 1 ex3G1Vec rfl ex3GrayMatrix f9FrobPow
        (ex3_frob_iter θ rfl) 0 (by omega) (by decide)
    · exact mem_gray_row ![C₁, C₂] 0 θ 1 ex3G1Vec rfl ex3GrayMatrix f9FrobPow
        (ex3_frob_iter θ rfl) 1 (by omega) (by decide)
    · exact mem_gray_row ![C₁, C₂] 0 θ 1 ex3G1Vec rfl ex3GrayMatrix f9FrobPow
        (ex3_frob_iter θ rfl) 2 (by omega) (by decide)
    · exact mem_gray_row ![C₁, C₂] 1 θ 2 ex3G2Vec rfl ex3GrayMatrix f9FrobPow
        (ex3_frob_iter θ rfl) 0 (by omega) (by decide)
    · exact mem_gray_row ![C₁, C₂] 1 θ 2 ex3G2Vec rfl ex3GrayMatrix f9FrobPow
        (ex3_frob_iter θ rfl) 1 (by omega) (by decide)
  have hΦC_eq : ΦC = ex3GenMat.generatedBy :=
    code_eq_generatedBy_of_le_finrank ΦC ex3GenMat hgen_rows hdim_ΦC
      (linearIndependent_row_of_mul_eq_one ex3GenMat ex3GenRightInv (by decide))
  have hH_chk : ΦC.IsParityCheckMatrix ex3ParityMat := by
    rw [LinearCode.isParityCheckMatrix_def]
    have hmul0 : ex3GenMat * ex3ParityMat.transpose = 0 := by decide
    have hle : ΦC ≤ ex3ParityMat.checkedBy := by
      rw [hΦC_eq, Matrix.generatedBy_le_checkedBy_iff]
      simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hmul0
    have hrk : ex3ParityMat.rank = Fintype.card (Fin 3) := by
      rw [Matrix.rank_eq_card_iff_vecMul_injective]; intro a b hab; apply funext; intro i
      have hi := congrFun hab ⟨i.1, by omega⟩
      simp only [Matrix.vecMul, dotProduct, ex3ParityMat, Fin.sum_univ_three] at hi
      have h10 : f9 1 0 = 1 := rfl
      fin_cases i <;> simpa [h10] using hi
    have hdim_chk : Module.finrank ConcreteF9 ex3ParityMat.checkedBy = 5 := by
      rw [Matrix.finrank_checkedBy, hrk, Fintype.card_fin, Fintype.card_fin]
    exact (Submodule.eq_of_le_of_finrank_eq hle (hdim_ΦC.trans hdim_chk.symm)).symm
  have hΦC_ne : ΦC ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hdim_ΦC; omega
  have hmds : IsMDS ΦC := by
    rw [LinearCode.isMDS_iff_linearIndepOn_col_of_isParityCheckMatrix hΦC_ne hH_chk,
      hdim_ΦC, Fintype.card_fin]
    intro t ht
    let _ : Fintype t := Fintype.ofFinite t
    have ht_card : t.toFinset.card = 3 := by rw [← Set.ncard_eq_toFinset_card']; exact ht
    let eFin : Fin 3 ≃o t.toFinset := t.toFinset.orderIsoOfFin ht_card
    let ord := t.toFinset.orderEmbOfFin ht_card
    have hdet : (ex3ParityMat.submatrix id ![ord 0, ord 1, ord 2]).det ≠ 0 :=
      ex3_all_3x3_minors_ne_zero (ord 0) (ord 1) (ord 2)
        (ord.strictMono (by decide)) (ord.strictMono (by decide))
    have hli3 : LinearIndependent ConcreteF9
        (fun i : Fin 3 ↦ ex3ParityMat.col (![ord 0, ord 1, ord 2] i)) :=
      Matrix.Nonsingular.linearIndependent_col (Matrix.nonsingular_iff_det_ne_zero.mpr hdet)
    let hequiv : Fin 3 ≃ t := eFin.toEquiv.trans (Equiv.subtypeEquivRight fun _ ↦ Set.mem_toFinset)
    have hcomp : (fun i : Fin 3 ↦ ex3ParityMat.col (![ord 0, ord 1, ord 2] i)) =
        (fun x : t ↦ ex3ParityMat.col x) ∘ hequiv := funext fun i ↦ funext fun r ↦ by
      fin_cases i <;> rfl
    rw [hcomp] at hli3; exact (linearIndependent_equiv hequiv).mp hli3
  have hdist : (ΦC : Set (Fin 8 → ConcreteF9)).hammingMinDist = 4 := by
    have := hmds.hammingMinDist_eq; rw [hdim_ΦC, Fintype.card_fin] at this; exact this
  exact ⟨⟨h1_hg, h1_gh⟩, ⟨h2_hg, h2_gh⟩, hdag1, hdag2, hrdiv1, hrdiv2,
    hM_orth, hΦC_dual, hdim_ΦC, hdist, hmds⟩

/-- Example 5 quantum corollary (`main.tex` line 688): CSS construction yields an MDS
`[[8, 2, 4]]_9` quantum code over `ConcreteF9`. -/
theorem example3_quantum_f9 :
    let α₀ := ConcreteF9.basis
    let β₀ := FiniteField.traceDualBasis 3 α₀
    let C₁ : LinearCode ConcreteF9 (Fin 4) :=
      skewConstacyclicCodeOfGen (ConcreteF9.frob : ConcreteF9 →ₐ[ZMod 3] ConcreteF9) 0 1 ex3G1
    let C₂ : LinearCode ConcreteF9 (Fin 4) :=
      skewConstacyclicCodeOfGen (ConcreteF9.frob : ConcreteF9 →ₐ[ZMod 3] ConcreteF9) 0 2 ex3G2
    let code : LinearCode (Fin 2 → ConcreteF9) (Fin 4) := prodCodeOfComponents ![C₁, C₂]
    let ΦC : LinearCode ConcreteF9 (Fin 8) :=
      (code.restrictScalars ConcreteF9).map
        (matrixGrayFinEquiv 4 2 (fun _ ↦ ex3GrayMatrix)).toLinearMap
    let Q := cssCode α₀ β₀ ΦC ΦC
    Module.finrank ℂ Q = 9 ^ 2 ∧ quantumMinDist α₀ β₀ Q = 4 ∧
      HasQuantumCodeParams α₀ β₀ Q 8 2 4 ∧ IsQuantumMDS 8 2 4 := by
  intro α₀ β₀ C₁ C₂ code ΦC Q
  have hdual : ΦC.euclideanDual ≤ ΦC := example3_skewConstacyclic_f9.2.2.2.2.2.2.2.1
  have hdim : Module.finrank ConcreteF9 ΦC = 5 := example3_skewConstacyclic_f9.2.2.2.2.2.2.2.2.1
  have hdist : (ΦC : Set (Fin 8 → ConcreteF9)).hammingMinDist = 4 :=
    example3_skewConstacyclic_f9.2.2.2.2.2.2.2.2.2.1
  have htr := FiniteField.isTraceDualBasis_traceDualBasis 3 α₀
  have hcss := css_selfDualContaining htr hdual
  rw [hdim, ConcreteF9.fintype_card, hdist] at hcss
  have hdimQ : Module.finrank ℂ Q = 9 ^ 2 := by simpa using hcss.1
  have hlt : Fintype.card (Fin 8) < 2 * 5 := by rw [Fintype.card_fin]; omega
  obtain ⟨_, hlb⟩ := hcss.2.2 hlt
  have hK2 : 2 ≤ Module.finrank ℂ Q := by rw [hdimQ]; norm_num
  have hparams : HasQuantumCodeParams α₀ β₀ Q 8 2 (quantumMinDist α₀ β₀ Q) :=
    ⟨by rw [Fintype.card_fin], hdimQ, one_le_quantumMinDist htr hK2,
      isQuantumCodeOfDist_quantumMinDist htr hK2⟩
  have hsb := (quantum_singleton_bound htr (by decide : 1 ≤ 2) hparams).1
  have hub : quantumMinDist α₀ β₀ Q ≤ 4 := by omega
  have hqd : quantumMinDist α₀ β₀ Q = 4 := le_antisymm hub (by convert hlb)
  exact ⟨hdimQ, hqd, hqd ▸ hparams, (isQuantumMDS_iff (by omega)).mpr (by omega)⟩

end Example3


/-! ### Verified Counterexamples (`Papers/arxiv-2501.01708/README.md`) -/

section ErrataCounterexamples

/-- Non-orthogonal invertible matrix `M_bad = !![1, 1; 0, 1] ∈ GL₂(ConcreteF9)`. -/
def erratumBadGrayMatrix : (Matrix (Fin 2) (Fin 2) ConcreteF9)ˣ where
  val := Matrix.of ![![1, 1], ![0, 1]]
  inv := Matrix.of ![![1, 2], ![0, 1]]
  val_inv := by decide
  inv_val := by decide

/-- **Theorem 6.8 counterexample (`main.tex` line 566)**:
1. On Example 5's dual-containing code `C = e₁ C₁ ⊕ e₂ C₂` over `ConcreteF9²`, the invertible
   non-orthogonal Gray matrix `M_bad = !![1, 1; 0, 1]` yields `¬ Φ_{M_bad}(C)⊥ ≤ Φ_{M_bad}(C)`.
2. Theorem 6.8 states `∑ k_i - n l` instead of `2 ∑ k_i - n l`; for Example 5 (`n = 4, l = 2,
   k₁ = 3, k₂ = 2`), `∑ k_i - n l = -3 < 0` whereas `2 ∑ k_i - n l = 2`. -/
theorem erratum_thm68_missing_orthogonal_gray_and_dim :
    let θ : ConcreteF9 →ₐ[ZMod 3] ConcreteF9 := ConcreteF9.frob
    let C₁ : LinearCode ConcreteF9 (Fin 4) := skewConstacyclicCodeOfGen θ 0 (n := 4) 1 ex3G1
    let C₂ : LinearCode ConcreteF9 (Fin 4) := skewConstacyclicCodeOfGen θ 0 (n := 4) 2 ex3G2
    let code : LinearCode (Fin 2 → ConcreteF9) (Fin 4) := prodCodeOfComponents ![C₁, C₂]
    let Φbad : LinearCode ConcreteF9 (Fin 8) :=
      (code.restrictScalars ConcreteF9).map
        (matrixGrayFinEquiv 4 2 (fun _ ↦ erratumBadGrayMatrix)).toLinearMap
    code.euclideanDual ≤ code ∧
      ¬ (Φbad.euclideanDual ≤ Φbad) ∧
      ((3 + 2 : ℤ) - (4 * 2 : ℤ) < 0 ∧ 2 * (3 + 2 : ℤ) - (4 * 2 : ℤ) = 2) := by
  intro θ C₁ C₂ code Φbad
  have hCdual : code.euclideanDual ≤ code := by
    rw [euclideanDual_le_prod_iff]; intro i; fin_cases i
    · rw [prodComponentCode_prodCodeOfComponents]; exact ex3_component_dual_le.1
    · rw [prodComponentCode_prodCodeOfComponents]; exact ex3_component_dual_le.2
  obtain ⟨hC1_eq, hC2_eq⟩ := ex3_components_eq_generatedBy
  let b : Fin 4 → ConcreteF9 := ![f9 0 1, f9 0 2, f9 0 2, 0]
  have hb_in_C2dual : b ∈ C₂.euclideanDual := by
    have hmul0 : Matrix.mulVec ex3G2Mat b = 0 := by decide
    dsimp only [C₂, θ]; rw [hC2_eq, Submodule.mem_euclideanDual]; intro y hy
    obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hy
    rw [← Matrix.dotProduct_mulVec, hmul0, dotProduct_zero]
  let v : Fin 8 → ConcreteF9 :=
    matrixGrayFinEquiv 4 2 (fun _ ↦ 1) (fun i ↦ ![-b i, b i])
  have hv_dual : v ∈ Φbad.euclideanDual := by
    rw [Submodule.mem_euclideanDual]; rintro _ ⟨c, hc, rfl⟩
    have hdot : (matrixGrayFinEquiv 4 2 (fun _ ↦ erratumBadGrayMatrix) c) ⬝ᵥ v =
        (fun i ↦ c i 1) ⬝ᵥ b := by
      have hre : ∀ f g : Fin 4 × Fin 2 → ConcreteF9,
          (fun p : Fin 8 ↦ f (finProdFinEquiv.symm p)) ⬝ᵥ
            (fun p : Fin 8 ↦ g (finProdFinEquiv.symm p)) = f ⬝ᵥ g := fun f g ↦
        finProdFinEquiv.symm.sum_comp (fun p ↦ f p * g p)
      change (fun p : Fin 8 ↦ matrixGrayEquiv 4 2 (fun _ ↦ erratumBadGrayMatrix) c
          (finProdFinEquiv.symm p)) ⬝ᵥ
        (fun p : Fin 8 ↦ matrixGrayEquiv 4 2 (fun _ ↦ 1) (fun i ↦ ![-b i, b i])
          (finProdFinEquiv.symm p)) = _
      rw [hre, dotProduct, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hterm : ∀ u0 u1 w : ConcreteF9,
          (u0 * 1 + u1 * 0) * (-w * 1 + w * 0) + (u0 * 1 + u1 * 1) * (-w * 0 + w * 1) =
            u1 * w := fun u0 u1 w ↦ by ring
      simpa [Fin.sum_univ_two, matrixGrayEquiv_apply, Matrix.vecMul, dotProduct,
        erratumBadGrayMatrix, Units.val_one] using hterm (c i 0) (c i 1) (b i)
    change (matrixGrayFinEquiv 4 2 (fun _ ↦ erratumBadGrayMatrix) c) ⬝ᵥ v = 0
    rw [hdot]; exact Submodule.mem_euclideanDual.mp hb_in_C2dual _ (by
      have := (mem_prodCodeOfComponents ![C₁, C₂] c).mp hc 1; simpa using this)
  have hv_not : v ∉ Φbad := by
    rintro ⟨c, hc, hce⟩
    have hc0 : ∀ i : Fin 4, c i 0 = -b i := fun i ↦ by
      have h := congrFun hce (finProdFinEquiv (i, (0 : Fin 2)))
      change matrixGrayEquiv 4 2 (fun _ ↦ erratumBadGrayMatrix) c
          (finProdFinEquiv.symm (finProdFinEquiv (i, (0 : Fin 2)))) =
        matrixGrayEquiv 4 2 (fun _ ↦ 1) (fun i ↦ ![-b i, b i])
          (finProdFinEquiv.symm (finProdFinEquiv (i, (0 : Fin 2)))) at h
      simp only [Equiv.symm_apply_apply, matrixGrayEquiv_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two, erratumBadGrayMatrix, Units.val_one] at h
      simpa using h
    have hb_in_C1 : b ∈ C₁ := by
      have h0 : (fun i ↦ -b i) ∈ C₁ := by
        simpa [hc0] using (mem_prodCodeOfComponents ![C₁, C₂] c).mp hc 0
      have heq : -(fun i ↦ -b i) = b := funext fun i ↦ neg_neg (b i)
      exact heq ▸ C₁.neg_mem h0
    dsimp only [C₁, θ] at hb_in_C1; rw [hC1_eq] at hb_in_C1
    obtain ⟨a, ha⟩ := Matrix.mem_generatedBy_iff.mp hb_in_C1
    let h1vec : Fin 4 → ConcreteF9 := ![f9 0 1, f9 1 2, f9 0 1, f9 1 2]
    have hmul0 : Matrix.mulVec ex3G1Mat h1vec = 0 := by decide
    have hbd0 : b ⬝ᵥ h1vec = 0 := by
      rw [← ha, ← Matrix.dotProduct_mulVec, hmul0, dotProduct_zero]
    exact (by decide : b ⬝ᵥ h1vec ≠ 0) hbd0
  exact ⟨hCdual, fun hle ↦ hv_not (hle hv_dual), by omega, by omega⟩

/-- **Equation (6.3) and Lemma 6.9 counterexample (`main.tex` lines 573–584)**:
Over `ConcreteF4` with `θ = σ₂` (`o(θ) = 2 ∣ 2`) and `α = 1 ∈ (ConcreteF4ˣ)^θ`:
1. When `δ = δ_{σ₂, w} ≠ 0`, `X² - 1 ∈ Ideal.span {X² - 1}`, yet
   `annihilatorPairing σ₂ δ 1 (X² - 1) (C w) ≠ annihilatorPairing σ₂ δ 1 0 (C w)`.
2. When `δ = 0` and `θ = σ₂ ≠ id`, `annihilatorPairing σ₂ 0 1 X (C w * X) ≠ w * ⟨X | X⟩`
   (failing right `ConcreteF4`-linearity) and `⟨C w * X | X⟩ ≠ ⟨X | C w * X⟩`. -/
theorem erratum_lem69_skew_annihilator_pairing :
    let θ : ConcreteF4 →ₐ[ZMod 2] ConcreteF4 := ConcreteF4.frob
    let δ : SigmaDerivation θ := innerSigmaDeriv θ ConcreteF4.w
    ((X (σ := θ) (δ := δ) ^ 2 - OreExtension.C 1) ∈
        Ideal.span ({X (σ := θ) (δ := δ) ^ 2 - OreExtension.C 1} : Set (OreExtension θ δ)) ∧
      annihilatorPairing θ δ (n := 2) 1 (X ^ 2 - OreExtension.C 1) (OreExtension.C ConcreteF4.w) ≠
        annihilatorPairing θ δ (n := 2) 1 0 (OreExtension.C ConcreteF4.w)) ∧
      (annihilatorPairing θ 0 (n := 2) 1 X (OreExtension.C ConcreteF4.w * X) ≠
          ConcreteF4.w * annihilatorPairing θ 0 (n := 2) 1 X X ∧
        annihilatorPairing θ 0 (n := 2) 1 (OreExtension.C ConcreteF4.w * X) X ≠
          annihilatorPairing θ 0 (n := 2) 1 X (OreExtension.C ConcreteF4.w * X)) := by
  intro θ δ
  have h1_mem := Ideal.mem_span_singleton_self (X (σ := θ) (δ := δ) ^ 2 - OreExtension.C 1)
  have h1_ne : annihilatorPairing θ δ (n := 2) 1 (X ^ 2 - OreExtension.C 1)
      (OreExtension.C ConcreteF4.w) ≠
      annihilatorPairing θ δ (n := 2) 1 0 (OreExtension.C ConcreteF4.w) := by
    obtain ⟨_, _, hX2w⟩ := ConcreteF4.X_mul_w_id
    have hneg_eq : ∀ p : OreExtension θ δ, -p = p :=
      fun p ↦ neg_eq_iff_add_eq_zero.mpr (ConcreteF4.ore_add_self p)
    have hw2 : OreExtension.C (σ := θ) (δ := δ) ConcreteF4.w + OreExtension.C ConcreteF4.w = 0 := by
      rw [← map_add, show ConcreteF4.w + ConcreteF4.w = 0 from by decide, map_zero]
    have hprod : (X (σ := θ) (δ := δ) ^ 2 - OreExtension.C 1) * OreExtension.C ConcreteF4.w =
        OreExtension.C ConcreteF4.w * (X ^ 2 - OreExtension.C 1) +
          (X + OreExtension.C ConcreteF4.w) := by
      rw [sub_mul, hX2w, C_one, one_mul, mul_sub, mul_one, sub_eq_add_neg, hneg_eq,
        sub_eq_add_neg, hneg_eq]
      calc OreExtension.C ConcreteF4.w * X ^ 2 + X + OreExtension.C ConcreteF4.w +
            OreExtension.C ConcreteF4.w
          = OreExtension.C ConcreteF4.w * X ^ 2 + X +
              (OreExtension.C ConcreteF4.w + OreExtension.C ConcreteF4.w) := by abel
        _ = OreExtension.C ConcreteF4.w * X ^ 2 +
              (OreExtension.C ConcreteF4.w + OreExtension.C ConcreteF4.w) + X := by
            rw [hw2, add_zero, add_zero]
        _ = OreExtension.C ConcreteF4.w * X ^ 2 + OreExtension.C ConcreteF4.w +
              (X + OreExtension.C ConcreteF4.w) := by abel
    have hmu := (monic_X_pow_sub_C' (k := ZMod 2) (R := ConcreteF4) (θ := θ) (δ := δ)
      (by omega : 0 < 2) (1 : ConcreteF4)).isUnit_leadingCoeff
    have hr_deg : (X (σ := θ) (δ := δ) + OreExtension.C ConcreteF4.w) = 0 ∨
        (X (σ := θ) (δ := δ) + OreExtension.C ConcreteF4.w).natDegree <
          (X (σ := θ) (δ := δ) ^ 2 - OreExtension.C 1).natDegree := Or.inr <| by
      rw [natDegree_X_pow_sub_C' (by omega : 0 < 2) (1 : ConcreteF4)]
      refine lt_of_le_of_lt (natDegree_add_le _ _) ?_; simp [natDegree_C]
    rw [annihilatorPairing_def, annihilatorPairing_def,
      (eq_divByUnit_and_modByUnit_of_eq hmu hprod hr_deg).2.symm, zero_mul,
      (modByUnit_eq_zero_iff 0 hmu).mpr (Ideal.zero_mem _), coeff_add, coeff_X, coeff_C, coeff_zero]
    decide
  have hX : (X : OreExtension θ 0) = wordToOre ![0, 1] :=
    (wordToOre_eq_ore_of_coeff _ (X : OreExtension θ 0)
      (fun m ↦ by rw [coeff_X]; fin_cases m <;> decide)
      (fun m hm ↦ by rw [coeff_X]; simp [show m ≠ 1 by omega])).symm
  have hwX : OreExtension.C ConcreteF4.w * (X : OreExtension θ 0) =
      wordToOre ![0, ConcreteF4.w] :=
    (wordToOre_eq_ore_of_coeff _ _
      (fun m ↦ by rw [← smul_eq_C_mul, coeff_smul, smul_eq_mul, coeff_X]; fin_cases m <;> decide)
      (fun m hm ↦ by
        rw [← smul_eq_C_mul, coeff_smul, smul_eq_mul, coeff_X]; simp [show m ≠ 1 by omega])).symm
  have h2_lin : annihilatorPairing θ 0 (n := 2) 1 X (OreExtension.C ConcreteF4.w * X) ≠
      ConcreteF4.w * annihilatorPairing θ 0 (n := 2) 1 X X := by
    rw [hwX, hX, annihilatorPairing_wordToOre_zero_deriv, annihilatorPairing_wordToOre_zero_deriv]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      Function.iterate_zero_apply, Function.iterate_one]; dsimp only [θ]; decide
  have h2_symm : annihilatorPairing θ 0 (n := 2) 1 (OreExtension.C ConcreteF4.w * X) X ≠
      annihilatorPairing θ 0 (n := 2) 1 X (OreExtension.C ConcreteF4.w * X) := by
    rw [hwX, hX, annihilatorPairing_wordToOre_zero_deriv, annihilatorPairing_wordToOre_zero_deriv]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      Function.iterate_zero_apply, Function.iterate_one]; dsimp only [θ]; decide
  exact ⟨⟨h1_mem, h1_ne⟩, h2_lin, h2_symm⟩

end ErrataCounterexamples

end Papers.arxiv_2501_01708
