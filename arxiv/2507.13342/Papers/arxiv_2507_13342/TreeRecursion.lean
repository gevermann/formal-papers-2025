module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Placke, Grace M. Sommers, Nikolas
   P. Breuckmann, Tibor Rakovszky, Vedika Khemani, "Expansion creates spin-glass order in
   finite-connectivity models: a rigorous and intuitive approach from the theory of LDPC codes",
   arXiv:2507.13342 (v1), https://arxiv.org/abs/2507.13342. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.TannerCode
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2507_13342.Defs
public import Papers.arxiv_2507_13342.GibbsSampling

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Hamming Tree Recursions and Memory / Two-Copy Transitions

Formalization of Section 5.3 (`sec:recursive`) and Appendix H (`app:TensorNetwork`: exact
`[7, 4, 3]` Hamming code 1-copy memory recursion and 2-copy annealed spin-glass recursion, critical
temperatures `T_mem = 4 / ln 25` and `T^(2) = 4 / ln(143 / (16 √3 - 25))`, fixed points, marginal
stability, and bulk spin combination) of Placke et al., "Expansion creates spin-glass order in
finite-connectivity models: a rigorous and intuitive approach from the theory of LDPC codes"
(`arXiv:2507.13342v1`), proved under standard Lean axioms.

## Main declarations

- **One-copy `[7, 4, 3]` Hamming tree recursion and memory transition**: `hammingVertexTensor`,
  `hammingTreeNum`, `hammingTreeDen`, `hammingTreeRecursion`, `hammingTreeNum_eq`,
  `hammingTreeDen_eq`, `hammingTreeRecursion_eq`, `treeMemTemp`,
  `hasDerivAt_hammingTreeRecursion`, `hasDerivAt_hammingTreeRecursion_zero`,
  `hammingTreeRecursion_fixedPoint_iff`, `exists_ne_zero_fixedPoint_hammingTreeRecursion_iff`,
  `exists_ne_zero_fixedPoint_hammingTreeRecursion_temp_iff`,
  `hammingTreeRecursion_fixedPoint_solutions_iff`,
  `hasDerivAt_hammingTreeRecursion_of_fixedPoint`, `hammingTreeRecursion_critical_fixedPoint`,
  `hasDerivAt_hammingTreeRecursion_critical`, `hammingVertexMeanEnergy`,
  `hammingVertexMeanEnergy_eq`.
- **Two-copy annealed recursion, `T^(2)`, and bulk combination**: `hammingTwoCopyNum`,
  `hammingTwoCopyDen`, `hammingTwoCopyRecursion`, `hammingTwoCopyNum_eq`, `hammingTwoCopyDen_eq`,
  `hammingTwoCopyRecursion_eq`, `treeTwoCopyTemp`, `hasDerivAt_hammingTwoCopyRecursion_zero`,
  `hammingTwoCopyRecursion_fixedPoint_iff`, `exists_ne_zero_fixedPoint_hammingTwoCopy_iff`,
  `exists_ne_zero_fixedPoint_hammingTwoCopy_temp_iff`,
  `hammingTwoCopyRecursion_fixedPoint_solutions_iff`, `treeTwoCopyTemp_pos_and_lt_treeMemTemp`,
  `bulkMagnetization`, `sum_bulkWeight_pos`, `bulkMagnetization_eq_expectation`,
  `bulkMagnetization_mem_Ioo`.
- **Paramagnetic log-partition density and leading configurational entropy**:
  `hammingParamagneticLogPartitionDensity`, `symmetrizedTanner_logPartitionDensity_hamming`,
  `hammingTreeConfigEntropyLeading`, `hammingTreeConfigEntropyLeading_approx_bounds`,
  `hasDerivAt_hammingTreeConfigEntropyLeading`, `one_div_seven_lt_hammingTreeConfigEntropyLeading`.

## Source correspondence

Corresponds to `main_classical_ldpc_arXiv.tex`
(`arXiv:2507.13342v1`):
- Section 5.3.2 and Appendix H.1--H.3 (`\label{eq:m-recursion}`, `\label{eq:z}`, `\label{eq:mr}`,
  `\label{eq:tree-mem}`): `hammingVertexTensor`, `hammingTreeNum`, `hammingTreeDen`,
  `hammingTreeRecursion`, `hammingTreeNum_eq`, `hammingTreeDen_eq`, `hammingTreeRecursion_eq`,
  `treeMemTemp`, `hasDerivAt_hammingTreeRecursion`, `hasDerivAt_hammingTreeRecursion_zero`,
  `hammingTreeRecursion_fixedPoint_iff`, `exists_ne_zero_fixedPoint_hammingTreeRecursion_iff`,
  `exists_ne_zero_fixedPoint_hammingTreeRecursion_temp_iff`,
  `hammingTreeRecursion_fixedPoint_solutions_iff`,
  `hasDerivAt_hammingTreeRecursion_of_fixedPoint`, `hammingTreeRecursion_critical_fixedPoint`,
  `hasDerivAt_hammingTreeRecursion_critical`, `hammingVertexMeanEnergy`,
  `hammingVertexMeanEnergy_eq`.
- Section 5.3.3 and Appendix H.4 (`\label{eq:mstar}`, `\label{eq:eta-bulk}`):
  `hammingTwoCopyNum`, `hammingTwoCopyDen`, `hammingTwoCopyRecursion`, `hammingTwoCopyNum_eq`,
  `hammingTwoCopyDen_eq`, `hammingTwoCopyRecursion_eq`, `treeTwoCopyTemp`,
  `hasDerivAt_hammingTwoCopyRecursion_zero`, `hammingTwoCopyRecursion_fixedPoint_iff`,
  `exists_ne_zero_fixedPoint_hammingTwoCopy_iff`,
  `exists_ne_zero_fixedPoint_hammingTwoCopy_temp_iff`,
  `hammingTwoCopyRecursion_fixedPoint_solutions_iff`, `treeTwoCopyTemp_pos_and_lt_treeMemTemp`,
  `bulkMagnetization`, `sum_bulkWeight_pos`, `bulkMagnetization_eq_expectation`,
  `bulkMagnetization_mem_Ioo`.
- Section 5.3.4 and Appendix H.5 (`\label{sec:complexity-tree}`, `\label{eq:s-conf-series}`,
  `\label{eq:f-para}`): `hammingParamagneticLogPartitionDensity`,
  `symmetrizedTanner_logPartitionDensity_hamming`, `hammingTreeConfigEntropyLeading`,
  `hammingTreeConfigEntropyLeading_approx_bounds`,
  `hasDerivAt_hammingTreeConfigEntropyLeading`, `one_div_seven_lt_hammingTreeConfigEntropyLeading`.

## Formalization Notes

In Appendix H.5 (`main_classical_ldpc_arXiv.tex`, lines 2326–2327 and 2347), `eq:f-para` omits the
`-1 / β` prefactor when writing `(1 / n) ln Z` and line 2347 prints `2 / y` as a typographical slip
for `2 / s = 2 / 7`; `symmetrizedTanner_logPartitionDensity_hamming` and
`hammingTreeConfigEntropyLeading_approx_bounds` formalize the exact log-partition density and its
leading-order reduction to `eq:s-conf-series` (`Papers/arxiv-2507.13342/README.md`).
-/

@[expose] public section

namespace Papers.arxiv_2507_13342

open Finset Function
open scoped Matrix

private lemma sum_zmod2_real (f : ZMod 2 → ℝ) : ∑ z : ZMod 2, f z = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> decide

/-! ### 1. Section 5.3 & Appendix H.3: Exact `[7, 4, 3]` Hamming Tree 1-Copy Recursion -/

section HammingTree

open InformationTheory.TannerCode (hamming743Matrix hamming743Matrix_apply)

/-- Boltzmann vertex tensor `T_v(x)` of the symmetrized `[7, 4, 3]` Hamming code: `1` on codewords
and `y` (`= exp (-4 β)`) on non-codewords. -/
def hammingVertexTensor (y : ℝ) (x : Fin 7 → ZMod 2) : ℝ :=
  if hamming743Matrix *ᵥ x = 0 then 1 else y

/-- Definitional equality for `hammingVertexTensor`. -/
theorem hammingVertexTensor_def (y : ℝ) (x : Fin 7 → ZMod 2) :
    hammingVertexTensor y x = if hamming743Matrix *ᵥ x = 0 then 1 else y := rfl

/-- Characterization of `hammingVertexTensor` via `hamming743Matrix.checkedBy`. -/
theorem hammingVertexTensor_eq_ite_checkedBy (y : ℝ) (x : Fin 7 → ZMod 2)
    [Decidable (x ∈ hamming743Matrix.checkedBy)] :
    hammingVertexTensor y x = if x ∈ hamming743Matrix.checkedBy then 1 else y := by
  rw [hammingVertexTensor_def]
  by_cases hx : x ∈ hamming743Matrix.checkedBy
  · simp [hx, Matrix.mem_checkedBy_iff.mp hx]
  · simp [hx, Matrix.mem_checkedBy_iff.not.mp hx]

private def spinZ2 (z : ZMod 2) : ℝ := if z = 0 then 1 else -1

private lemma spinZ2_add (a b : ZMod 2) : spinZ2 (a + b) = spinZ2 a * spinZ2 b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp [spinZ2, h11]

private lemma spinOfBit_eq_spinZ2 {n : ℕ} (x : Fin n → ZMod 2) (j : Fin n) :
    spinOfBit x j = spinZ2 (x j) := rfl

private def hamming743Encode (u : Fin 4 → ZMod 2) : Fin 7 → ZMod 2 :=
  ![u 0 + u 1 + u 3, u 0 + u 2 + u 3, u 0, u 1 + u 2 + u 3, u 1, u 2, u 3]

private lemma hamming743Encode_injective : Function.Injective hamming743Encode := by
  intro u v h; ext i; fin_cases i
  · exact congrFun h 2
  · exact congrFun h 4
  · exact congrFun h 5
  · exact congrFun h 6

private lemma hamming743Encode_spins (a b c d : ZMod 2) :
    spinOfBit (hamming743Encode ![a, b, c, d]) 0 = spinZ2 a * spinZ2 b * spinZ2 d ∧
    spinOfBit (hamming743Encode ![a, b, c, d]) 1 = spinZ2 a * spinZ2 c * spinZ2 d ∧
    spinOfBit (hamming743Encode ![a, b, c, d]) 2 = spinZ2 a ∧
    spinOfBit (hamming743Encode ![a, b, c, d]) 3 = spinZ2 b * spinZ2 c * spinZ2 d ∧
    spinOfBit (hamming743Encode ![a, b, c, d]) 4 = spinZ2 b ∧
    spinOfBit (hamming743Encode ![a, b, c, d]) 5 = spinZ2 c ∧
    spinOfBit (hamming743Encode ![a, b, c, d]) 6 = spinZ2 d :=
  ⟨by change spinZ2 (a + b + d) = _; rw [spinZ2_add, spinZ2_add],
   by change spinZ2 (a + c + d) = _; rw [spinZ2_add, spinZ2_add], rfl,
   by change spinZ2 (b + c + d) = _; rw [spinZ2_add, spinZ2_add], rfl, rfl, rfl⟩

private lemma filter_hamming743_eq_image :
    (Finset.univ.filter fun x : Fin 7 → ZMod 2 ↦ hamming743Matrix *ᵥ x = 0) =
      Finset.univ.image hamming743Encode := by
  have hrows : ∀ x : Fin 7 → ZMod 2,
      (hamming743Matrix *ᵥ x) 0 = x 0 + x 2 + x 4 + x 6 ∧
      (hamming743Matrix *ᵥ x) 1 = x 1 + x 2 + x 5 + x 6 ∧
      (hamming743Matrix *ᵥ x) 2 = x 3 + x 4 + x 5 + x 6 := fun x ↦ by
    refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero,
        hamming743Matrix_apply]
      first
        | (change 1 * x 0 + (0 * x 1 + (1 * x 2 + (0 * x 3 + (1 * x 4 + (0 * x 5 +
            (1 * x 6 + 0)))))) = _; ring)
        | (change 0 * x 0 + (1 * x 1 + (1 * x 2 + (0 * x 3 + (0 * x 4 + (1 * x 5 +
            (1 * x 6 + 0)))))) = _; ring)
        | (change 0 * x 0 + (0 * x 1 + (0 * x 2 + (1 * x 3 + (1 * x 4 + (1 * x 5 +
            (1 * x 6 + 0)))))) = _; ring)
  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hx; obtain ⟨r0, r1, r2⟩ := hrows x
    have solve : ∀ a b : ZMod 2, a + b = 0 → b = a := fun a b h ↦ by
      calc b = (a + b) + a := by rw [add_comm a b, add_assoc, zmod2_add_self, add_zero]
        _ = a := by rw [h, zero_add]
    refine ⟨![x 2, x 4, x 5, x 6], ?_⟩; ext j
    fin_cases j
    · exact solve (x 0) (x 2 + x 4 + x 6) (by linear_combination (by rw [← r0, hx]; rfl :
        x 0 + x 2 + x 4 + x 6 = 0))
    · exact solve (x 1) (x 2 + x 5 + x 6) (by linear_combination (by rw [← r1, hx]; rfl :
        x 1 + x 2 + x 5 + x 6 = 0))
    · rfl
    · exact solve (x 3) (x 4 + x 5 + x 6) (by linear_combination (by rw [← r2, hx]; rfl :
        x 3 + x 4 + x 5 + x 6 = 0))
    · rfl
    · rfl
    · rfl
  · rintro ⟨u, rfl⟩; obtain ⟨r0, r1, r2⟩ := hrows (hamming743Encode u)
    have cancel3 : ∀ p q r : ZMod 2, (p + q + r) + p + q + r = 0 := fun p q r ↦ by
      rw [show (p + q + r) + p + q + r = (p + p) + (q + q) + (r + r) by ring]
      simp [zmod2_add_self]
    ext i; fin_cases i
    · change (hamming743Matrix *ᵥ hamming743Encode u) 0 = 0; rw [r0]; exact cancel3 _ _ _
    · change (hamming743Matrix *ᵥ hamming743Encode u) 1 = 0; rw [r1]; exact cancel3 _ _ _
    · change (hamming743Matrix *ᵥ hamming743Encode u) 2 = 0; rw [r2]; exact cancel3 _ _ _

private lemma sum_hamming743_codewords (F : (Fin 7 → ZMod 2) → ℝ) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin 7 → ZMod 2 ↦ hamming743Matrix *ᵥ x = 0), F x =
      ∑ a : ZMod 2, ∑ b : ZMod 2, ∑ c : ZMod 2, ∑ d : ZMod 2,
        F (hamming743Encode ![a, b, c, d]) := by
  rw [filter_hamming743_eq_image, Finset.sum_image (fun _ _ _ _ h ↦ hamming743Encode_injective h)]
  let e : ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) ≃ (Fin 4 → ZMod 2) :=
    { toFun := fun p ↦ ![p.1.1, p.1.2, p.2.1, p.2.2], invFun := fun u ↦ ((u 0, u 1), (u 2, u 3))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl, right_inv := fun u ↦ by ext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e]; simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk]

private lemma sum_fin7_head_tail (f g : ZMod 2 → ℝ) :
    ∑ x : Fin 7 → ZMod 2, f (x 0) * ∏ i : Fin 6, g (x i.succ) =
      (∑ a : ZMod 2, f a) * (∑ z : ZMod 2, g z) ^ 6 := by
  let e := Fin.consEquiv (fun _ : Fin 7 ↦ ZMod 2)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp_rw [show ∀ (a : ZMod 2) (t : Fin 6 → ZMod 2),
      f (e (a, t) 0) * ∏ i : Fin 6, g (e (a, t) i.succ) = f a * ∏ i : Fin 6, g (t i) from
    fun _ _ ↦ by simp [e], ← Finset.mul_sum, ← Finset.sum_mul,
    ← Fintype.prod_sum (fun (_ : Fin 6) (z : ZMod 2) ↦ g z), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

private lemma sum_all_branch_num (m : ℝ) :
    ∑ x : Fin 7 → ZMod 2, spinOfBit x 0 * ∏ i : Fin 6, (1 + spinOfBit x i.succ * m) / 2 = 0 := by
  simp_rw [spinOfBit_eq_spinZ2]
  rw [sum_fin7_head_tail spinZ2 (fun z ↦ (1 + spinZ2 z * m) / 2), sum_zmod2_real]; simp [spinZ2]

private lemma sum_all_branch_den (m : ℝ) :
    ∑ x : Fin 7 → ZMod 2, ∏ i : Fin 6, (1 + spinOfBit x i.succ * m) / 2 = 2 := by
  simp_rw [show ∀ x : Fin 7 → ZMod 2, ∏ i : Fin 6, (1 + spinOfBit x i.succ * m) / 2 =
      (1 : ℝ) * ∏ i : Fin 6, (1 + spinZ2 (x i.succ) * m) / 2 from fun _ ↦ by rw [one_mul]; rfl]
  rw [sum_fin7_head_tail (fun _ ↦ (1 : ℝ)) (fun z ↦ (1 + spinZ2 z * m) / 2),
    sum_zmod2_real, sum_zmod2_real]
  simp only [spinZ2, ↓reduceIte, one_ne_zero]; ring

private lemma prod_six_hamming743Encode (a b c d : ZMod 2) (m : ℝ) :
    ∏ i : Fin 6, (1 + spinOfBit (hamming743Encode ![a, b, c, d]) i.succ * m) / 2 =
      ((1 + spinZ2 a * spinZ2 c * spinZ2 d * m) / 2) * ((1 + spinZ2 a * m) / 2) *
      ((1 + spinZ2 b * spinZ2 c * spinZ2 d * m) / 2) * ((1 + spinZ2 b * m) / 2) *
      ((1 + spinZ2 c * m) / 2) * ((1 + spinZ2 d * m) / 2) := by
  obtain ⟨_, s1, s2, s3, s4, s5, s6⟩ := hamming743Encode_spins a b c d
  let w := hamming743Encode ![a, b, c, d]
  rw [Fin.prod_univ_six]; change ((1 + spinOfBit w 1 * m) / 2) * ((1 + spinOfBit w 2 * m) / 2) *
    ((1 + spinOfBit w 3 * m) / 2) * ((1 + spinOfBit w 4 * m) / 2) *
    ((1 + spinOfBit w 5 * m) / 2) * ((1 + spinOfBit w 6 * m) / 2) = _
  rw [s1, s2, s3, s4, s5, s6]

private lemma sum_codewords_branch_num (m : ℝ) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin 7 → ZMod 2 ↦ hamming743Matrix *ᵥ x = 0),
      spinOfBit x 0 * ∏ i : Fin 6, (1 + spinOfBit x i.succ * m) / 2 = m ^ 3 := by
  rw [sum_hamming743_codewords]
  simp_rw [prod_six_hamming743Encode, fun a b c d ↦ (hamming743Encode_spins a b c d).1]
  simp only [sum_zmod2_real, spinZ2, ↓reduceIte, one_ne_zero, one_mul, mul_one, neg_mul, mul_neg,
    neg_neg]
  set p : ℝ := (1 + m) / 2; set q : ℝ := (1 + -m) / 2
  have h1 : p ^ 6 - q ^ 6 + 3 * p ^ 2 * q ^ 2 * (q ^ 2 - p ^ 2) = m ^ 3 := by
    simp only [p, q]; ring
  rw [← h1]; ring

private lemma sum_codewords_branch_den (m : ℝ) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin 7 → ZMod 2 ↦ hamming743Matrix *ᵥ x = 0),
      ∏ i : Fin 6, (1 + spinOfBit x i.succ * m) / 2 = (1 + 3 * m ^ 4) / 4 := by
  rw [sum_hamming743_codewords]; simp_rw [prod_six_hamming743Encode]
  simp only [sum_zmod2_real, spinZ2, ↓reduceIte, one_ne_zero, one_mul, mul_one, neg_mul, mul_neg,
    neg_neg]
  set p : ℝ := (1 + m) / 2; set q : ℝ := (1 + -m) / 2
  have h1 : p ^ 6 + q ^ 6 + 3 * p ^ 4 * q ^ 2 + 3 * p ^ 2 * q ^ 4 + 8 * p ^ 3 * q ^ 3 =
      (1 + 3 * m ^ 4) / 4 := by simp only [p, q]; ring
  rw [← h1]; ring

private lemma sum_hammingVertexTensor_decomp (y : ℝ) (g : (Fin 7 → ZMod 2) → ℝ) :
    ∑ x : Fin 7 → ZMod 2, hammingVertexTensor y x * g x =
      y * (∑ x : Fin 7 → ZMod 2, g x) + (1 - y) *
        ∑ x ∈ Finset.univ.filter (fun x : Fin 7 → ZMod 2 ↦ hamming743Matrix *ᵥ x = 0), g x := by
  simp_rw [show ∀ x : Fin 7 → ZMod 2, hammingVertexTensor y x * g x =
      y * g x + (1 - y) * (if hamming743Matrix *ᵥ x = 0 then g x else 0) from
    fun x ↦ by rw [hammingVertexTensor_def]; split_ifs <;> ring,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero]

/-- Single-step message-passing numerator for the `[7, 4, 3]` Hamming tree recursion. -/
noncomputable def hammingTreeNum (y m : ℝ) : ℝ :=
  ∑ x : Fin 7 → ZMod 2,
    hammingVertexTensor y x * spinOfBit x 0 * ∏ i : Fin 6, (1 + spinOfBit x i.succ * m) / 2

/-- Definitional equality for `hammingTreeNum`. -/
theorem hammingTreeNum_def (y m : ℝ) :
    hammingTreeNum y m = ∑ x : Fin 7 → ZMod 2, hammingVertexTensor y x * spinOfBit x 0 *
      ∏ i : Fin 6, (1 + spinOfBit x i.succ * m) / 2 := rfl

/-- Single-step message-passing partition function `z(m, ..., m)` for the `[7, 4, 3]` Hamming
tree recursion. -/
noncomputable def hammingTreeDen (y m : ℝ) : ℝ :=
  ∑ x : Fin 7 → ZMod 2, hammingVertexTensor y x * ∏ i : Fin 6, (1 + spinOfBit x i.succ * m) / 2

/-- Definitional equality for `hammingTreeDen`. -/
theorem hammingTreeDen_def (y m : ℝ) :
    hammingTreeDen y m = ∑ x : Fin 7 → ZMod 2, hammingVertexTensor y x *
      ∏ i : Fin 6, (1 + spinOfBit x i.succ * m) / 2 := rfl

/-- Exact 1-copy message-passing recursion for the symmetrized `[7, 4, 3]` Hamming tree. -/
noncomputable def hammingTreeRecursion (y m : ℝ) : ℝ := hammingTreeNum y m / hammingTreeDen y m

/-- Definitional equality for `hammingTreeRecursion`. -/
theorem hammingTreeRecursion_def (y m : ℝ) :
    hammingTreeRecursion y m = hammingTreeNum y m / hammingTreeDen y m := rfl

/-- Exact closed form of the `[7, 4, 3]` Hamming tree numerator: `m ^ 3 * (1 - y)`. -/
theorem hammingTreeNum_eq (y m : ℝ) : hammingTreeNum y m = m ^ 3 * (1 - y) := by
  rw [hammingTreeNum_def]; simp_rw [mul_assoc]
  rw [sum_hammingVertexTensor_decomp, sum_all_branch_num, sum_codewords_branch_num]; ring

/-- Exact closed form of the `[7, 4, 3]` Hamming tree denominator:
`(1 + 7 * y + 3 * m ^ 4 * (1 - y)) / 4`. -/
theorem hammingTreeDen_eq (y m : ℝ) :
    hammingTreeDen y m = (1 + 7 * y + 3 * m ^ 4 * (1 - y)) / 4 := by
  rw [hammingTreeDen_def, sum_hammingVertexTensor_decomp, sum_all_branch_den,
    sum_codewords_branch_den]; ring

/-- Exact closed form of the 1-copy `[7, 4, 3]` Hamming tree recursion (`eq:mr`). -/
theorem hammingTreeRecursion_eq (y m : ℝ) :
    hammingTreeRecursion y m = (4 * m ^ 3 * (1 - y)) / (1 + 7 * y + 3 * m ^ 4 * (1 - y)) := by
  rw [hammingTreeRecursion_def, hammingTreeNum_eq, hammingTreeDen_eq, div_div_eq_mul_div]; ring

private lemma hasDerivAt_rational_rec {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (4 * t ^ 3 * a) / (b + 3 * t ^ 4 * a))
      ((12 * a * x ^ 2 * (b - a * x ^ 4)) / (b + 3 * x ^ 4 * a) ^ 2) x := by
  have hden_pos : 0 < b + 3 * x ^ 4 * a := by positivity
  have hnum : HasDerivAt (fun t : ℝ ↦ 4 * t ^ 3 * a) (12 * x ^ 2 * a) x := by
    convert ((hasDerivAt_pow 3 x).const_mul (4 : ℝ)).mul_const a using 1; ring
  have hden : HasDerivAt (fun t : ℝ ↦ b + 3 * t ^ 4 * a) (12 * x ^ 3 * a) x := by
    convert (((hasDerivAt_pow 4 x).const_mul (3 : ℝ)).mul_const a).const_add b using 1; ring
  convert hnum.div hden hden_pos.ne' using 1; ring

private lemma rational_rec_fixedPoint_iff {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ≠ 0) :
    (4 * x ^ 3 * a) / (b + 3 * x ^ 4 * a) = x ↔ 3 * a * x ^ 4 - 4 * a * x ^ 2 + b = 0 := by
  rw [div_eq_iff (by positivity : b + 3 * x ^ 4 * a ≠ 0)]
  exact ⟨fun h ↦ (mul_eq_zero.mp (by linarith :
    x * (3 * a * x ^ 4 - 4 * a * x ^ 2 + b) = 0)).resolve_left hx,
    fun h ↦ by linear_combination -x * h⟩

private lemma exists_ne_zero_fixedPoint_rational_rec_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∃ x : ℝ, x ≠ 0 ∧ (4 * x ^ 3 * a) / (b + 3 * x ^ 4 * a) = x) ↔ 3 * b ≤ 4 * a := by
  constructor
  · rintro ⟨x, hx, hfix⟩
    have hsq : (3 * a * x ^ 2 - 2 * a) ^ 2 = a * (4 * a - 3 * b) := by
      linear_combination 3 * a * (rational_rec_fixedPoint_iff ha hb hx).mp hfix
    nlinarith [sq_nonneg (3 * a * x ^ 2 - 2 * a)]
  · intro hle
    let R : ℝ := Real.sqrt (a * (4 * a - 3 * b))
    have hpos : 0 < (2 * a + R) / (3 * a) :=
      div_pos (by linarith [Real.sqrt_nonneg (a * (4 * a - 3 * b))]) (by linarith)
    refine ⟨Real.sqrt ((2 * a + R) / (3 * a)), (Real.sqrt_pos.mpr hpos).ne', ?_⟩
    rw [rational_rec_fixedPoint_iff ha hb (Real.sqrt_pos.mpr hpos).ne']
    have hsq : Real.sqrt ((2 * a + R) / (3 * a)) ^ 2 = (2 * a + R) / (3 * a) := Real.sq_sqrt hpos.le
    have h3 : 3 * a * Real.sqrt ((2 * a + R) / (3 * a)) ^ 2 - 2 * a = R := by
      rw [hsq]; field_simp [ha.ne']; ring
    have hR : R ^ 2 = a * (4 * a - 3 * b) := Real.sq_sqrt (mul_nonneg ha.le (by linarith))
    have hpow4 : Real.sqrt ((2 * a + R) / (3 * a)) ^ 4 =
        (Real.sqrt ((2 * a + R) / (3 * a)) ^ 2) ^ 2 := by ring
    nlinarith [show (3 * a * Real.sqrt ((2 * a + R) / (3 * a)) ^ 2 - 2 * a) ^ 2 =
      a * (4 * a - 3 * b) by rw [h3, hR]]

private lemma rational_rec_fixedPoint_solutions_iff {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hle : 3 * b ≤ 4 * a) :
    (4 * x ^ 3 * a) / (b + 3 * x ^ 4 * a) = x ↔
      x = 0 ∨ x ^ 2 = (2 * a + Real.sqrt (a * (4 * a - 3 * b))) / (3 * a) ∨
        x ^ 2 = (2 * a - Real.sqrt (a * (4 * a - 3 * b))) / (3 * a) := by
  by_cases hx : x = 0
  · subst hx; simp
  · have h3a : 3 * a ≠ 0 := by linarith
    have hq : 3 * a * x ^ 4 - 4 * a * x ^ 2 + b = 0 ↔
        3 * a * x ^ 2 - 2 * a = Real.sqrt (a * (4 * a - 3 * b)) ∨
        3 * a * x ^ 2 - 2 * a = -Real.sqrt (a * (4 * a - 3 * b)) := by
      have hsq : 3 * a * x ^ 4 - 4 * a * x ^ 2 + b = 0 ↔
          (3 * a * x ^ 2 - 2 * a) ^ 2 = a * (4 * a - 3 * b) :=
        ⟨fun h ↦ by linear_combination 3 * a * h, fun h ↦ by
          nlinarith [show 3 * a * (3 * a * x ^ 4 - 4 * a * x ^ 2 + b) = 0 by linear_combination h]⟩
      rw [← Real.sq_sqrt (mul_nonneg ha.le (by linarith))] at hsq
      rw [hsq, sq_eq_sq_iff_eq_or_eq_neg]
    rw [rational_rec_fixedPoint_iff ha hb hx, hq]; simp only [hx, false_or]
    refine or_congr ?_ ?_ <;> (rw [eq_div_iff h3a]; constructor <;> intro h <;> linarith)

private lemma exp_neg_four_div_le_iff {T c : ℝ} (hT : 0 < T) (hc0 : 0 < c) (hc1 : c < 1) :
    Real.exp (-4 / T) ≤ c ↔ T ≤ 4 / Real.log c⁻¹ := by
  have hlog : 0 < Real.log c⁻¹ := Real.log_pos ((one_lt_inv₀ hc0).mpr hc1)
  have h1 : Real.exp (-4 / T) ≤ c ↔ -4 / T ≤ Real.log c :=
    Iff.trans (by rw [Real.exp_log hc0]) Real.exp_le_exp
  rw [h1, neg_div, show Real.log c = -Real.log c⁻¹ by rw [Real.log_inv, neg_neg], neg_le_neg_iff,
    le_div_iff₀ hT, mul_comm, le_div_iff₀ hlog]

/-- Analytical memory transition temperature `T_mem = 4 / ln 25` (`eq:tree-mem`). -/
noncomputable def treeMemTemp : ℝ := 4 / Real.log 25

/-- Definitional equality for `treeMemTemp`. -/
theorem treeMemTemp_def : treeMemTemp = 4 / Real.log 25 := rfl

/-- The paramagnetic state `m = 0` is always a fixed point of `hammingTreeRecursion y`. -/
@[simp]
theorem hammingTreeRecursion_zero (y : ℝ) : hammingTreeRecursion y 0 = 0 := by
  rw [hammingTreeRecursion_eq]; simp

/-- Exact derivative of `hammingTreeRecursion y` for `0 < y < 1`. -/
theorem hasDerivAt_hammingTreeRecursion {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (m : ℝ) :
    HasDerivAt (hammingTreeRecursion y)
      ((12 * (1 - y) * m ^ 2 * (1 + 7 * y - (1 - y) * m ^ 4)) /
        (1 + 7 * y + 3 * m ^ 4 * (1 - y)) ^ 2) m := by
  rw [show hammingTreeRecursion y =
    fun t ↦ (4 * t ^ 3 * (1 - y)) / (1 + 7 * y + 3 * t ^ 4 * (1 - y)) from
      funext fun t ↦ hammingTreeRecursion_eq y t]
  exact hasDerivAt_rational_rec (sub_pos.mpr hy1) (by linarith) m

/-- The paramagnetic fixed point `m = 0` is linearly stable (`f'(0) = 0`) for all `0 < y < 1`. -/
theorem hasDerivAt_hammingTreeRecursion_zero {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    HasDerivAt (hammingTreeRecursion y) 0 0 := by
  simpa using hasDerivAt_hammingTreeRecursion hy0 hy1 0

/-- Quartic equation characterizing nonzero fixed points of `hammingTreeRecursion y`. -/
theorem hammingTreeRecursion_fixedPoint_iff {y m : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (hm : m ≠ 0) :
    hammingTreeRecursion y m = m ↔
      3 * (1 - y) * m ^ 4 - 4 * (1 - y) * m ^ 2 + (1 + 7 * y) = 0 := by
  rw [hammingTreeRecursion_eq]
  exact rational_rec_fixedPoint_iff (sub_pos.mpr hy1) (by linarith) hm

/-- Nontrivial fixed points of `hammingTreeRecursion y` exist iff `y ≤ 1 / 25`. -/
theorem exists_ne_zero_fixedPoint_hammingTreeRecursion_iff {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    (∃ m : ℝ, m ≠ 0 ∧ hammingTreeRecursion y m = m) ↔ y ≤ 1 / 25 := by
  simp_rw [hammingTreeRecursion_eq]
  rw [exists_ne_zero_fixedPoint_rational_rec_iff (sub_pos.mpr hy1) (by linarith)]
  constructor <;> intro h <;> linarith

/-- Temperature characterization of the memory transition (`eq:tree-mem`): nontrivial fixed points
at `y = exp (-4 / T)` exist iff `T ≤ treeMemTemp = 4 / ln 25`. -/
theorem exists_ne_zero_fixedPoint_hammingTreeRecursion_temp_iff {T : ℝ} (hT : 0 < T) :
    (∃ m : ℝ, m ≠ 0 ∧ hammingTreeRecursion (Real.exp (-4 / T)) m = m) ↔ T ≤ treeMemTemp := by
  have hy0 : 0 < Real.exp (-4 / T) := Real.exp_pos _
  have hy1 : Real.exp (-4 / T) < 1 := Real.exp_lt_one_iff.mpr <| by
    rw [neg_div]; linarith [div_pos (by norm_num : (0 : ℝ) < 4) hT]
  rw [exists_ne_zero_fixedPoint_hammingTreeRecursion_iff hy0 hy1,
    exp_neg_four_div_le_iff hT (by norm_num) (by norm_num), treeMemTemp_def]; norm_num

/-- Exact characterization of all five fixed points of `hammingTreeRecursion y` for
`0 < y ≤ 1 / 25`. -/
theorem hammingTreeRecursion_fixedPoint_solutions_iff {y m : ℝ} (hy0 : 0 < y) (hy25 : y ≤ 1 / 25) :
    hammingTreeRecursion y m = m ↔
      m = 0 ∨
        m ^ 2 = (2 + Real.sqrt ((1 - 25 * y) / (1 - y))) / 3 ∨
        m ^ 2 = (2 - Real.sqrt ((1 - 25 * y) / (1 - y))) / 3 := by
  have h1y : 0 < 1 - y := by linarith
  rw [hammingTreeRecursion_eq,
    rational_rec_fixedPoint_solutions_iff h1y (by linarith) (by linarith)]
  have hsqrt : Real.sqrt ((1 - y) * (4 * (1 - y) - 3 * (1 + 7 * y))) =
      (1 - y) * Real.sqrt ((1 - 25 * y) / (1 - y)) := by
    rw [show (1 - y) * (4 * (1 - y) - 3 * (1 + 7 * y)) =
      (1 - y) ^ 2 * ((1 - 25 * y) / (1 - y)) by field_simp [h1y.ne']; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1y.le]
  rw [hsqrt,
    show (2 * (1 - y) + (1 - y) * Real.sqrt ((1 - 25 * y) / (1 - y))) / (3 * (1 - y)) =
      (2 + Real.sqrt ((1 - 25 * y) / (1 - y))) / 3 by field_simp [h1y.ne'],
    show (2 * (1 - y) - (1 - y) * Real.sqrt ((1 - 25 * y) / (1 - y))) / (3 * (1 - y)) =
      (2 - Real.sqrt ((1 - 25 * y) / (1 - y))) / 3 by field_simp [h1y.ne']]

/-- Simplified derivative `f'(m_*) = 3 * (1 - m_* ^ 2)` at any nonzero fixed point `m_*`. -/
theorem hasDerivAt_hammingTreeRecursion_of_fixedPoint {y m : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    (hm : m ≠ 0) (hfix : hammingTreeRecursion y m = m) :
    HasDerivAt (hammingTreeRecursion y) (3 * (1 - m ^ 2)) m := by
  have hq := (hammingTreeRecursion_fixedPoint_iff hy0 hy1 hm).mp hfix
  convert hasDerivAt_hammingTreeRecursion hy0 hy1 m using 1
  rw [show 1 + 7 * y + 3 * m ^ 4 * (1 - y) = 4 * (1 - y) * m ^ 2 by linarith,
    show 1 + 7 * y - (1 - y) * m ^ 4 = 4 * (1 - y) * m ^ 2 * (1 - m ^ 2) by linarith]
  field_simp [(sub_pos.mpr hy1).ne', hm]; ring

/-- At `y = 1 / 25`, `m_* = √(2 / 3)` is a fixed point of `hammingTreeRecursion`. -/
theorem hammingTreeRecursion_critical_fixedPoint :
    hammingTreeRecursion (1 / 25) (Real.sqrt (2 / 3)) = Real.sqrt (2 / 3) := by
  rw [hammingTreeRecursion_fixedPoint_solutions_iff (by norm_num) le_rfl]
  right; left; rw [Real.sq_sqrt (by norm_num)]; norm_num

/-- At `y = 1 / 25`, `m_* = √(2 / 3)` is marginal with derivative `1`. -/
theorem hasDerivAt_hammingTreeRecursion_critical :
    HasDerivAt (hammingTreeRecursion (1 / 25)) 1 (Real.sqrt (2 / 3)) := by
  convert hasDerivAt_hammingTreeRecursion_of_fixedPoint (by norm_num) (by norm_num)
    (Real.sqrt_pos.mpr (by norm_num)).ne' hammingTreeRecursion_critical_fixedPoint using 1
  rw [Real.sq_sqrt (by norm_num)]; norm_num

/-- Bulk vertex mean energy `⟨E_v⟩` for seven incoming branches with magnetization `m`. -/
noncomputable def hammingVertexMeanEnergy (y m : ℝ) : ℝ :=
  (∑ x : Fin 7 → ZMod 2,
      hammingVertexTensor y x * (if hamming743Matrix *ᵥ x = 0 then (0 : ℝ) else 4) *
        ∏ i : Fin 7, (1 + spinOfBit x i * m) / 2) /
    (∑ x : Fin 7 → ZMod 2, hammingVertexTensor y x * ∏ i : Fin 7, (1 + spinOfBit x i * m) / 2)

/-- Definitional equality for `hammingVertexMeanEnergy`. -/
theorem hammingVertexMeanEnergy_def (y m : ℝ) :
    hammingVertexMeanEnergy y m = (∑ x : Fin 7 → ZMod 2,
        hammingVertexTensor y x * (if hamming743Matrix *ᵥ x = 0 then (0 : ℝ) else 4) *
          ∏ i : Fin 7, (1 + spinOfBit x i * m) / 2) /
      (∑ x : Fin 7 → ZMod 2, hammingVertexTensor y x * ∏ i : Fin 7, (1 + spinOfBit x i * m) / 2) :=
  rfl

private lemma prod_seven_branch_weight (x : Fin 7 → ZMod 2) (m : ℝ) :
    ∏ i : Fin 7, (1 + spinOfBit x i * m) / 2 =
      ((1 + spinOfBit x 0 * m) / 2) * ∏ i : Fin 6, (1 + spinOfBit x i.succ * m) / 2 :=
  Fin.prod_univ_succ _

private lemma sum_all_seven_branch_weight (m : ℝ) :
    ∑ x : Fin 7 → ZMod 2, ∏ i : Fin 7, (1 + spinOfBit x i * m) / 2 = 1 := by
  simp_rw [prod_seven_branch_weight, spinOfBit_eq_spinZ2]
  rw [sum_fin7_head_tail (fun z ↦ (1 + spinZ2 z * m) / 2) (fun z ↦ (1 + spinZ2 z * m) / 2),
    sum_zmod2_real]; simp only [spinZ2, ↓reduceIte, one_ne_zero]; ring

private lemma sum_codewords_seven_branch_weight (m : ℝ) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin 7 → ZMod 2 ↦ hamming743Matrix *ᵥ x = 0),
      ∏ i : Fin 7, (1 + spinOfBit x i * m) / 2 = (1 + 7 * m ^ 4) / 8 := by
  rw [sum_hamming743_codewords]; simp_rw [prod_seven_branch_weight, prod_six_hamming743Encode,
    fun a b c d ↦ (hamming743Encode_spins a b c d).1]
  simp only [sum_zmod2_real, spinZ2, ↓reduceIte, one_ne_zero, one_mul, mul_one, neg_mul, mul_neg,
    neg_neg]
  set p : ℝ := (1 + m) / 2; set q : ℝ := (1 + -m) / 2
  have h1 : p ^ 7 + q ^ 7 + 7 * p ^ 4 * q ^ 3 + 7 * p ^ 3 * q ^ 4 = (1 + 7 * m ^ 4) / 8 := by
    simp only [p, q]; ring
  rw [← h1]; ring

/-- Exact closed form of the bulk vertex mean energy `⟨E_v⟩` on the `[7, 4, 3]` Hamming tree. -/
theorem hammingVertexMeanEnergy_eq (y m : ℝ) :
    hammingVertexMeanEnergy y m = (28 * y * (1 - m ^ 4)) / (1 + 7 * y + 7 * (1 - y) * m ^ 4) := by
  rw [hammingVertexMeanEnergy_def, sum_hammingVertexTensor_decomp y]
  simp_rw [show ∀ x : Fin 7 → ZMod 2, hammingVertexTensor y x *
        (if hamming743Matrix *ᵥ x = 0 then (0 : ℝ) else 4) *
        (∏ i : Fin 7, (1 + spinOfBit x i * m) / 2) =
      4 * y * (∏ i : Fin 7, (1 + spinOfBit x i * m) / 2) -
        4 * y * (if hamming743Matrix *ᵥ x = 0 then ∏ i : Fin 7, (1 + spinOfBit x i * m) / 2
          else 0) from fun x ↦ by rw [hammingVertexTensor_def]; split_ifs <;> ring,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    sum_all_seven_branch_weight, sum_codewords_seven_branch_weight]
  rw [show 4 * y * 1 - 4 * y * ((1 + 7 * m ^ 4) / 8) = (28 * y * (1 - m ^ 4)) / 8 by ring,
    show y * 1 + (1 - y) * ((1 + 7 * m ^ 4) / 8) = (1 + 7 * y + 7 * (1 - y) * m ^ 4) / 8 by ring,
    div_div_div_cancel_right₀ (by norm_num : (8 : ℝ) ≠ 0)]

/-! ### 2. Appendix H.4: Exact 2-Copy Annealed Recursion, `T^(2)`, and Bulk Combination -/

private lemma sum_twoCopy_tensor_decomp (y : ℝ) (F : (Fin 7 → ZMod 2) → ℝ) :
    ∑ p : (Fin 7 → ZMod 2) × (Fin 7 → ZMod 2),
      hammingVertexTensor y p.1 * hammingVertexTensor y p.2 * F (p.1 + p.2) =
      (128 * y ^ 2 + 32 * y * (1 - y)) * (∑ c : Fin 7 → ZMod 2, F c) +
        16 * (1 - y) ^ 2 *
          ∑ c ∈ Finset.univ.filter (fun c : Fin 7 → ZMod 2 ↦ hamming743Matrix *ᵥ c = 0), F c := by
  let C : Finset (Fin 7 → ZMod 2) :=
    Finset.univ.filter fun x : Fin 7 → ZMod 2 ↦ hamming743Matrix *ᵥ x = 0
  have hadd : ∀ a b : Fin 7 → ZMod 2, a + (a + b) = b := fun a b ↦ by
    ext j; simp only [Pi.add_apply, ← add_assoc, zmod2_add_self, zero_add]
  have hmemC : ∀ {a b}, a ∈ C → b ∈ C → a + b ∈ C := fun ha hb ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [Matrix.mulVec_add, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2, add_zero]⟩
  have hshift_all : ∀ x₁, ∑ x₂ : Fin 7 → ZMod 2, F (x₁ + x₂) = ∑ c, F c := fun x₁ ↦
    Equiv.sum_comp
      { toFun := (x₁ + ·), invFun := (x₁ + ·), left_inv := hadd x₁, right_inv := hadd x₁ } F
  have hshift_C : ∀ x₁ ∈ C, ∑ x₂ ∈ C, F (x₁ + x₂) = ∑ c ∈ C, F c := fun x₁ hx₁ ↦
    Finset.sum_bij (fun x₂ _ ↦ x₁ + x₂) (fun _ hx₂ ↦ hmemC hx₁ hx₂)
      (fun _ _ _ _ h ↦ add_left_cancel h) (fun c hc ↦ ⟨x₁ + c, hmemC hx₁ hc, hadd x₁ c⟩)
      (fun _ _ ↦ rfl)
  have hcardC : (#C : ℝ) = 16 := by
    exact_mod_cast (by
      rw [show C = Finset.univ.image hamming743Encode from filter_hamming743_eq_image,
        Finset.card_image_of_injective _ hamming743Encode_injective, Finset.card_univ,
        Fintype.card_fun, ZMod.card, Fintype.card_fin]; decide : #C = 16)
  have hcardU : (#(Finset.univ : Finset (Fin 7 → ZMod 2)) : ℝ) = 128 := by
    exact_mod_cast (by rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]; decide
      : #(Finset.univ : Finset (Fin 7 → ZMod 2)) = 128)
  have hite : ∀ (P : Prop) [Decidable P] (g : (Fin 7 → ZMod 2) → ℝ),
      ∑ x, (if P then g x else 0) = if P then ∑ x, g x else 0 := fun P _ g ↦ by split_ifs <;> simp
  have hpt : ∀ x₁ x₂ : Fin 7 → ZMod 2,
      hammingVertexTensor y x₁ * hammingVertexTensor y x₂ * F (x₁ + x₂) =
        y ^ 2 * F (x₁ + x₂) + y * (1 - y) * (if x₁ ∈ C then F (x₁ + x₂) else 0) +
          y * (1 - y) * (if x₂ ∈ C then F (x₁ + x₂) else 0) +
          (1 - y) ^ 2 * (if x₁ ∈ C then (if x₂ ∈ C then F (x₁ + x₂) else 0) else 0) := by
    intro x₁ x₂
    simp only [hammingVertexTensor_def, C, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> ring
  have h1 : ∑ x₁, ∑ x₂, F (x₁ + x₂) = 128 * ∑ c, F c := by
    simp_rw [hshift_all, Finset.sum_const, nsmul_eq_mul, hcardU]
  have h2 : ∑ x₁, ∑ x₂, (if x₁ ∈ C then F (x₁ + x₂) else 0) = 16 * ∑ c, F c := by
    simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter, hshift_all, Finset.sum_const,
      nsmul_eq_mul, hcardC]
  have h3 : ∑ x₁, ∑ x₂, (if x₂ ∈ C then F (x₁ + x₂) else 0) = 16 * ∑ c, F c := by
    rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_congr rfl fun x₁ _ ↦ by
      rw [add_comm x₁ x₂]).trans h2
  have h4 : ∑ x₁, ∑ x₂, (if x₁ ∈ C then (if x₂ ∈ C then F (x₁ + x₂) else 0) else 0) =
      16 * ∑ c ∈ C, F c := by
    simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
    rw [Finset.sum_congr rfl hshift_C, Finset.sum_const, nsmul_eq_mul, hcardC]
  rw [Fintype.sum_prod_type]; simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h1, h2, h3, h4]
  change _ = (128 * y ^ 2 + 32 * y * (1 - y)) * _ + 16 * (1 - y) ^ 2 * ∑ c ∈ C, F c; ring

/-- Single-step doubled-tensor contraction numerator for the 2-copy annealed `[7, 4, 3]` Hamming
tree recursion (`α = 2`). -/
noncomputable def hammingTwoCopyNum (y μ : ℝ) : ℝ :=
  ∑ p : (Fin 7 → ZMod 2) × (Fin 7 → ZMod 2),
    hammingVertexTensor y p.1 * hammingVertexTensor y p.2 * (spinOfBit p.1 0 * spinOfBit p.2 0) *
      ∏ i : Fin 6, (1 + spinOfBit p.1 i.succ * spinOfBit p.2 i.succ * μ) / 4

/-- Definitional equality for `hammingTwoCopyNum`. -/
theorem hammingTwoCopyNum_def (y μ : ℝ) :
    hammingTwoCopyNum y μ = ∑ p : (Fin 7 → ZMod 2) × (Fin 7 → ZMod 2),
      hammingVertexTensor y p.1 * hammingVertexTensor y p.2 * (spinOfBit p.1 0 * spinOfBit p.2 0) *
        ∏ i : Fin 6, (1 + spinOfBit p.1 i.succ * spinOfBit p.2 i.succ * μ) / 4 := rfl

/-- Single-step doubled-tensor contraction denominator for the 2-copy annealed `[7, 4, 3]` Hamming
tree recursion (`α = 2`). -/
noncomputable def hammingTwoCopyDen (y μ : ℝ) : ℝ :=
  ∑ p : (Fin 7 → ZMod 2) × (Fin 7 → ZMod 2),
    hammingVertexTensor y p.1 * hammingVertexTensor y p.2 *
      ∏ i : Fin 6, (1 + spinOfBit p.1 i.succ * spinOfBit p.2 i.succ * μ) / 4

/-- Definitional equality for `hammingTwoCopyDen`. -/
theorem hammingTwoCopyDen_def (y μ : ℝ) :
    hammingTwoCopyDen y μ = ∑ p : (Fin 7 → ZMod 2) × (Fin 7 → ZMod 2),
      hammingVertexTensor y p.1 * hammingVertexTensor y p.2 *
        ∏ i : Fin 6, (1 + spinOfBit p.1 i.succ * spinOfBit p.2 i.succ * μ) / 4 := rfl

/-- Exact 2-copy annealed recursion for the symmetrized `[7, 4, 3]` Hamming tree. -/
noncomputable def hammingTwoCopyRecursion (y μ : ℝ) : ℝ :=
  hammingTwoCopyNum y μ / hammingTwoCopyDen y μ

/-- Definitional equality for `hammingTwoCopyRecursion`. -/
theorem hammingTwoCopyRecursion_def (y μ : ℝ) :
    hammingTwoCopyRecursion y μ = hammingTwoCopyNum y μ / hammingTwoCopyDen y μ := rfl

private lemma prod_div_four_pair_eq (p : (Fin 7 → ZMod 2) × (Fin 7 → ZMod 2)) (μ : ℝ) :
    ∏ i : Fin 6, (1 + spinOfBit p.1 i.succ * spinOfBit p.2 i.succ * μ) / 4 =
      (1 / 64 : ℝ) * ∏ i : Fin 6, (1 + spinOfBit (p.1 + p.2) i.succ * μ) / 2 := by
  have hpt : ∀ i : Fin 6, (1 + spinOfBit p.1 i.succ * spinOfBit p.2 i.succ * μ) / 4 =
      (1 / 2 : ℝ) * ((1 + spinOfBit (p.1 + p.2) i.succ * μ) / 2) := fun i ↦ by
    rw [spinOfBit_eq_spinZ2, spinOfBit_eq_spinZ2, spinOfBit_eq_spinZ2, Pi.add_apply, spinZ2_add]
    ring
  simp_rw [hpt, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- Exact closed form of the 2-copy annealed numerator: `μ ^ 3 * (1 - y) ^ 2 / 4`. -/
theorem hammingTwoCopyNum_eq (y μ : ℝ) : hammingTwoCopyNum y μ = μ ^ 3 * (1 - y) ^ 2 / 4 := by
  rw [hammingTwoCopyNum_def]
  simp_rw [show ∀ p : (Fin 7 → ZMod 2) × (Fin 7 → ZMod 2),
      hammingVertexTensor y p.1 * hammingVertexTensor y p.2 *
          (spinOfBit p.1 0 * spinOfBit p.2 0) *
          ∏ i : Fin 6, (1 + spinOfBit p.1 i.succ * spinOfBit p.2 i.succ * μ) / 4 =
        hammingVertexTensor y p.1 * hammingVertexTensor y p.2 *
          ((1 / 64 : ℝ) * (spinOfBit (p.1 + p.2) 0 *
            ∏ i : Fin 6, (1 + spinOfBit (p.1 + p.2) i.succ * μ) / 2)) from fun p ↦ by
      rw [prod_div_four_pair_eq, show spinOfBit p.1 0 * spinOfBit p.2 0 = spinOfBit (p.1 + p.2) 0
        from (spinZ2_add (p.1 0) (p.2 0)).symm]; ring]
  rw [sum_twoCopy_tensor_decomp y (fun c ↦
    (1 / 64 : ℝ) * (spinOfBit c 0 * ∏ i : Fin 6, (1 + spinOfBit c i.succ * μ) / 2))]
  simp_rw [← Finset.mul_sum, sum_all_branch_num, sum_codewords_branch_num]; ring

/-- Exact closed form of the 2-copy annealed denominator:
`((1 + 7 * y) ^ 2 + 3 * μ ^ 4 * (1 - y) ^ 2) / 16`. -/
theorem hammingTwoCopyDen_eq (y μ : ℝ) :
    hammingTwoCopyDen y μ = ((1 + 7 * y) ^ 2 + 3 * μ ^ 4 * (1 - y) ^ 2) / 16 := by
  rw [hammingTwoCopyDen_def]; simp_rw [prod_div_four_pair_eq]
  rw [sum_twoCopy_tensor_decomp y (fun c ↦
    (1 / 64 : ℝ) * ∏ i : Fin 6, (1 + spinOfBit c i.succ * μ) / 2)]
  simp_rw [← Finset.mul_sum, sum_all_branch_den, sum_codewords_branch_den]; ring

/-- Exact closed form of the 2-copy annealed `[7, 4, 3]` Hamming tree recursion. -/
theorem hammingTwoCopyRecursion_eq (y μ : ℝ) :
    hammingTwoCopyRecursion y μ =
      (4 * μ ^ 3 * (1 - y) ^ 2) / ((1 + 7 * y) ^ 2 + 3 * μ ^ 4 * (1 - y) ^ 2) := by
  rw [hammingTwoCopyRecursion_def, hammingTwoCopyNum_eq, hammingTwoCopyDen_eq, div_div_eq_mul_div]
  ring

/-- Exact 2-copy annealed transition temperature `T^(2) = 4 / ln(143 / (16 √3 - 25))`. -/
noncomputable def treeTwoCopyTemp : ℝ := 4 / Real.log (143 / (16 * Real.sqrt 3 - 25))

/-- Definitional equality for `treeTwoCopyTemp`. -/
theorem treeTwoCopyTemp_def :
    treeTwoCopyTemp = 4 / Real.log (143 / (16 * Real.sqrt 3 - 25)) := rfl

/-- The decoupled fixed point `μ = 0` is always a fixed point of `hammingTwoCopyRecursion y`. -/
@[simp]
theorem hammingTwoCopyRecursion_zero (y : ℝ) : hammingTwoCopyRecursion y 0 = 0 := by
  rw [hammingTwoCopyRecursion_eq]; simp

/-- The decoupled fixed point `μ = 0` is linearly stable (`f₂'(0) = 0`) for `0 < y < 1`. -/
theorem hasDerivAt_hammingTwoCopyRecursion_zero {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    HasDerivAt (hammingTwoCopyRecursion y) 0 0 := by
  rw [show hammingTwoCopyRecursion y =
    fun t ↦ (4 * t ^ 3 * (1 - y) ^ 2) / ((1 + 7 * y) ^ 2 + 3 * t ^ 4 * (1 - y) ^ 2) from
      funext fun t ↦ hammingTwoCopyRecursion_eq y t]
  simpa using hasDerivAt_rational_rec (sq_pos_of_pos (sub_pos.mpr hy1)) (by positivity) 0

/-- Quartic equation characterizing nonzero fixed points of `hammingTwoCopyRecursion y`. -/
theorem hammingTwoCopyRecursion_fixedPoint_iff {y μ : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (hμ : μ ≠ 0) :
    hammingTwoCopyRecursion y μ = μ ↔
      3 * (1 - y) ^ 2 * μ ^ 4 - 4 * (1 - y) ^ 2 * μ ^ 2 + (1 + 7 * y) ^ 2 = 0 := by
  rw [hammingTwoCopyRecursion_eq]
  exact rational_rec_fixedPoint_iff (sq_pos_of_pos (sub_pos.mpr hy1)) (by positivity) hμ

private lemma sixteen_sqrt_three_bounds : 25 < 16 * Real.sqrt 3 ∧ 16 * Real.sqrt 3 < 28 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  constructor <;> nlinarith

private lemma twoCopy_discriminant_nonneg_iff {y : ℝ} (hy0 : 0 < y) :
    0 ≤ 1 - y * (50 + 143 * y) ↔ y ≤ (16 * Real.sqrt 3 - 25) / 143 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < y + (16 * Real.sqrt 3 + 25) / 143 := by linarith [sixteen_sqrt_three_bounds.1]
  have hfac : 1 - y * (50 + 143 * y) =
      143 * ((16 * Real.sqrt 3 - 25) / 143 - y) * (y + (16 * Real.sqrt 3 + 25) / 143) := by
    nlinarith
  rw [hfac, mul_nonneg_iff_of_pos_right hpos]; constructor <;> intro h <;> linarith

/-- Nontrivial fixed points of `hammingTwoCopyRecursion y` exist iff `y ≤ (16 √3 - 25) / 143`. -/
theorem exists_ne_zero_fixedPoint_hammingTwoCopy_iff {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    (∃ μ : ℝ, μ ≠ 0 ∧ hammingTwoCopyRecursion y μ = μ) ↔
      y ≤ (16 * Real.sqrt 3 - 25) / 143 := by
  simp_rw [hammingTwoCopyRecursion_eq]
  rw [exists_ne_zero_fixedPoint_rational_rec_iff (sq_pos_of_pos (sub_pos.mpr hy1)) (by positivity),
    ← twoCopy_discriminant_nonneg_iff hy0]
  constructor <;> intro h <;> linarith

/-- Temperature characterization of the 2-copy annealed transition: nontrivial fixed points at
`y = exp (-4 / T)` exist iff `T ≤ treeTwoCopyTemp`. -/
theorem exists_ne_zero_fixedPoint_hammingTwoCopy_temp_iff {T : ℝ} (hT : 0 < T) :
    (∃ μ : ℝ, μ ≠ 0 ∧ hammingTwoCopyRecursion (Real.exp (-4 / T)) μ = μ) ↔
      T ≤ treeTwoCopyTemp := by
  have h16 := sixteen_sqrt_three_bounds
  have hy1 : Real.exp (-4 / T) < 1 := Real.exp_lt_one_iff.mpr (by
    rw [neg_div]; linarith [div_pos (by norm_num : (0 : ℝ) < 4) hT])
  rw [exists_ne_zero_fixedPoint_hammingTwoCopy_iff (Real.exp_pos _) hy1,
    exp_neg_four_div_le_iff hT (by linarith) (by linarith), inv_div, treeTwoCopyTemp_def]

/-- Exact characterization of all fixed points of `hammingTwoCopyRecursion y` (`eq:mstar`). -/
theorem hammingTwoCopyRecursion_fixedPoint_solutions_iff {y μ : ℝ} (hy0 : 0 < y)
    (hyc : y ≤ (16 * Real.sqrt 3 - 25) / 143) :
    hammingTwoCopyRecursion y μ = μ ↔
      μ = 0 ∨ μ ^ 2 = (2 * (1 - y) + Real.sqrt (1 - y * (50 + 143 * y))) / (3 * (1 - y)) ∨
        μ ^ 2 = (2 * (1 - y) - Real.sqrt (1 - y * (50 + 143 * y))) / (3 * (1 - y)) := by
  have h16 := sixteen_sqrt_three_bounds; have h1y : 0 < 1 - y := by linarith
  have hdisc : 0 ≤ 1 - y * (50 + 143 * y) := (twoCopy_discriminant_nonneg_iff hy0).mpr hyc
  rw [hammingTwoCopyRecursion_eq,
    rational_rec_fixedPoint_solutions_iff (sq_pos_of_pos h1y) (by positivity) (by linarith)]
  have hsqrt : Real.sqrt ((1 - y) ^ 2 * (4 * (1 - y) ^ 2 - 3 * (1 + 7 * y) ^ 2)) =
      (1 - y) * Real.sqrt (1 - y * (50 + 143 * y)) := by
    rw [show 4 * (1 - y) ^ 2 - 3 * (1 + 7 * y) ^ 2 = 1 - y * (50 + 143 * y) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1y.le]
  rw [hsqrt,
    show (2 * (1 - y) ^ 2 + (1 - y) * Real.sqrt (1 - y * (50 + 143 * y))) / (3 * (1 - y) ^ 2) =
      (2 * (1 - y) + Real.sqrt (1 - y * (50 + 143 * y))) / (3 * (1 - y)) by field_simp [h1y.ne'],
    show (2 * (1 - y) ^ 2 - (1 - y) * Real.sqrt (1 - y * (50 + 143 * y))) / (3 * (1 - y) ^ 2) =
      (2 * (1 - y) - Real.sqrt (1 - y * (50 + 143 * y))) / (3 * (1 - y)) by field_simp [h1y.ne']]

/-- Strict temperature hierarchy `0 < T^(2) < T_mem` on the `[7, 4, 3]` Hamming tree. -/
theorem treeTwoCopyTemp_pos_and_lt_treeMemTemp :
    0 < treeTwoCopyTemp ∧ treeTwoCopyTemp < treeMemTemp := by
  rw [treeTwoCopyTemp_def, treeMemTemp_def]; have h16 := sixteen_sqrt_three_bounds
  have hlog25 : 0 < Real.log 25 := Real.log_pos (by norm_num)
  have hlog_lt : Real.log 25 < Real.log (143 / (16 * Real.sqrt 3 - 25)) :=
    Real.log_lt_log (by norm_num) ((lt_div_iff₀ (by linarith)).mpr (by linarith))
  exact ⟨div_pos (by norm_num) (hlog25.trans hlog_lt),
    div_lt_div_of_pos_left (by norm_num) hlog25 hlog_lt⟩

/-- Bulk spin combination `m_bulk = (m₁ + m₂) / (1 + m₁ * m₂)` (`eq:eta-bulk`). -/
noncomputable def bulkMagnetization (m₁ m₂ : ℝ) : ℝ := (m₁ + m₂) / (1 + m₁ * m₂)

/-- Definitional equality for `bulkMagnetization`. -/
theorem bulkMagnetization_def (m₁ m₂ : ℝ) :
    bulkMagnetization m₁ m₂ = (m₁ + m₂) / (1 + m₁ * m₂) := rfl

/-- Positivity of the unnormalized bulk combination weight `(1 + m₁ m₂) / 2` on `(-1, 1)²`. -/
theorem sum_bulkWeight_pos {m₁ m₂ : ℝ} (hm₁l : -1 < m₁) (hm₁u : m₁ < 1)
    (hm₂l : -1 < m₂) (hm₂u : m₂ < 1) :
    0 < ∑ σ ∈ ({1, -1} : Finset ℝ), ((1 + σ * m₁) / 2) * ((1 + σ * m₂) / 2) := by
  rw [Finset.sum_pair (by norm_num : (1 : ℝ) ≠ -1)]
  have h1 : 0 < (1 - m₁) * (1 - m₂) := mul_pos (by linarith) (by linarith)
  have h2 : 0 < (1 + m₁) * (1 + m₂) := mul_pos (by linarith) (by linarith)
  nlinarith

/-- `bulkMagnetization m₁ m₂` equals the normalized expectation of `σ ∈ {1, -1}` under the product
of root marginals `((1 + σ m₁) / 2) * ((1 + σ m₂) / 2)` (`eq:eta-bulk`). -/
theorem bulkMagnetization_eq_expectation (m₁ m₂ : ℝ) :
    (∑ σ ∈ ({1, -1} : Finset ℝ), σ * ((1 + σ * m₁) / 2) * ((1 + σ * m₂) / 2)) /
        (∑ σ ∈ ({1, -1} : Finset ℝ), ((1 + σ * m₁) / 2) * ((1 + σ * m₂) / 2)) =
      bulkMagnetization m₁ m₂ := by
  rw [bulkMagnetization_def, Finset.sum_pair (by norm_num : (1 : ℝ) ≠ -1),
    Finset.sum_pair (by norm_num : (1 : ℝ) ≠ -1)]
  rw [show 1 * ((1 + 1 * m₁) / 2) * ((1 + 1 * m₂) / 2) +
      -1 * ((1 + -1 * m₁) / 2) * ((1 + -1 * m₂) / 2) = (m₁ + m₂) / 2 by ring,
    show ((1 + 1 * m₁) / 2) * ((1 + 1 * m₂) / 2) +
      ((1 + -1 * m₁) / 2) * ((1 + -1 * m₂) / 2) = (1 + m₁ * m₂) / 2 by ring,
    div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]

/-- The bulk spin combination map sends `(-1, 1) × (-1, 1)` into `(-1, 1)`. -/
theorem bulkMagnetization_mem_Ioo {m₁ m₂ : ℝ} (hm₁l : -1 < m₁) (hm₁u : m₁ < 1)
    (hm₂l : -1 < m₂) (hm₂u : m₂ < 1) :
    -1 < bulkMagnetization m₁ m₂ ∧ bulkMagnetization m₁ m₂ < 1 := by
  rw [bulkMagnetization_def]
  have hpos1 : 0 < (1 - m₁) * (1 - m₂) := mul_pos (by linarith) (by linarith)
  have hpos2 : 0 < (1 + m₁) * (1 + m₂) := mul_pos (by linarith) (by linarith)
  have hden : 0 < 1 + m₁ * m₂ := by nlinarith
  exact ⟨(lt_div_iff₀ hden).mpr (by nlinarith), (div_lt_iff₀ hden).mpr (by nlinarith)⟩

/-! ### 3. Section 5.3.4 & Appendix H.5: Paramagnetic Free Energy and Configurational Entropy -/

/-- Paramagnetic log-partition density `(1 / 7) * ln 2 + (2 / 7) * ln (1 + 7 * y)` for the
symmetrized `[7, 4, 3]` Hamming code (`sec:complexity-tree`, substituting `s = 7, m₀ = 3, r = 1 / 7`
into `eq:f-para`; the source prints `2 / y` as a typographical slip for `2 / s = 2 / 7`). -/
noncomputable def hammingParamagneticLogPartitionDensity (y : ℝ) : ℝ :=
  (1 / 7 : ℝ) * Real.log 2 + (2 / 7 : ℝ) * Real.log (1 + 7 * y)

/-- Definitional equality for `hammingParamagneticLogPartitionDensity`. -/
theorem hammingParamagneticLogPartitionDensity_def (y : ℝ) :
    hammingParamagneticLogPartitionDensity y =
      (1 / 7 : ℝ) * Real.log 2 + (2 / 7 : ℝ) * Real.log (1 + 7 * y) := rfl

/-- Specializing `symmetrizedTanner_logPartitionDensity_eq` to a full-rank symmetrized Tanner code
on a `7`-regular graph with `m₀ = 3` independent local checks (e.g. the `[7, 4, 3]` Hamming code,
global rate `r = 1 / 7`) yields `hammingParamagneticLogPartitionDensity (exp (-4 * β))`
(`sec:complexity-tree`, `eq:f-para`). -/
theorem symmetrizedTanner_logPartitionDensity_hamming {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (T : InformationTheory.TannerCode G 7 3)
    [Fintype G.edgeSet] (hfull : T.parityCheckMatrix.rank = Fintype.card V * 3)
    (hreg : G.IsRegularOfDegree 7) (hn : 0 < Fintype.card G.edgeSet) (β : ℝ) :
    (1 / (Fintype.card G.edgeSet : ℝ)) * Real.log (symmetrizedTannerPartition T β) =
      hammingParamagneticLogPartitionDensity (Real.exp (-4 * β)) := by
  have hhand_nat : Fintype.card V * 7 = 2 * Fintype.card G.edgeSet := by
    have hdeg := G.sum_degrees_eq_twice_card_edges
    have hsum : ∑ v : V, G.degree v = Fintype.card V * 7 := by simp [hreg.degree_eq]
    rw [hsum, @SimpleGraph.edgeFinset_card _ G G.fintypeEdgeSet] at hdeg
    have hcard : @Fintype.card G.edgeSet G.fintypeEdgeSet = Fintype.card G.edgeSet :=
      @Fintype.card_congr _ _ G.fintypeEdgeSet ‹_› (Equiv.refl _)
    rwa [hcard] at hdeg
  have hle : Fintype.card V * 3 ≤ Fintype.card G.edgeSet := by omega
  have hrate :
      ((Fintype.card G.edgeSet - Fintype.card V * 3 : ℕ) : ℝ) / (Fintype.card G.edgeSet : ℝ) =
        (1 / 7 : ℝ) := by
    rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat]
    have hhand_r : (Fintype.card V : ℝ) * 7 = 2 * (Fintype.card G.edgeSet : ℝ) := by
      exact_mod_cast hhand_nat
    have hn_ne : (Fintype.card G.edgeSet : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    field_simp [hn_ne]; linarith
  have hexp : -β * (2 ^ (3 - 1) : ℝ) = -4 * β := by norm_num; ring
  have hpow7 : ((2 ^ 3 - 1 : ℕ) : ℝ) = 7 := by norm_num
  rw [symmetrizedTanner_logPartitionDensity_eq T hfull hreg (by omega) hn β, hrate, hexp, hpow7,
    hammingParamagneticLogPartitionDensity_def]
  norm_num

/-- Leading low-temperature configurational entropy density `s_conf(y)` (`eq:s-conf-series`) for
the symmetrized `[7, 4, 3]` Hamming code on a locally tree-like graph. -/
noncomputable def hammingTreeConfigEntropyLeading (y : ℝ) : ℝ :=
  1 / 7 + 2 * y * (1 - Real.log (2 * y)) / Real.log 2

/-- Definitional equality for `hammingTreeConfigEntropyLeading`. -/
theorem hammingTreeConfigEntropyLeading_def (y : ℝ) :
    hammingTreeConfigEntropyLeading y = 1 / 7 + 2 * y * (1 - Real.log (2 * y)) / Real.log 2 := rfl

private lemma sub_sq_div_two_le_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ Real.log (1 + u) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (t ^ 2 / (1 + t)) t := by
    intro t ht
    have ht0 : 0 ≤ t := Set.mem_Ici.mp ht
    have hpos : 0 < 1 + t := by linarith
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 t := by simpa using (hasDerivAt_id t).const_add 1
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := by
      have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      convert hpow.div_const 2 using 1; ring
    have h2 : HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2) (1 - t) t := (hasDerivAt_id t).sub hsq
    convert (h1.log hpos.ne').sub h2 using 1
    field_simp [hpos.ne']; ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hmem : t ∈ Set.Ici (0 : ℝ) := interior_subset ht
      rw [(hderiv t hmem).deriv]
      have ht0 : 0 ≤ t := Set.mem_Ici.mp hmem
      positivity
  have h0 : g 0 ≤ g u := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  simp only [g, add_zero, Real.log_one, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_self] at h0
  linarith

/-- Quantitative Appendix H.5 derivation (`sec:complexity-tree`, `eq:s-conf-series`): subtracting
the leading `α = 1` free-energy contribution `2 * y * ln (2 * y)` from
`hammingParamagneticLogPartitionDensity y` and dividing by `ln 2` agrees with
`hammingTreeConfigEntropyLeading y` up to the explicit `O(y^2)` remainder `7 * y ^ 2 / ln 2`
for all `0 ≤ y`. -/
theorem hammingTreeConfigEntropyLeading_approx_bounds {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ hammingTreeConfigEntropyLeading y -
          (hammingParamagneticLogPartitionDensity y - 2 * y * Real.log (2 * y)) / Real.log 2 ∧
      hammingTreeConfigEntropyLeading y -
          (hammingParamagneticLogPartitionDensity y - 2 * y * Real.log (2 * y)) / Real.log 2 ≤
        7 * y ^ 2 / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiff :
      hammingTreeConfigEntropyLeading y -
          (hammingParamagneticLogPartitionDensity y - 2 * y * Real.log (2 * y)) / Real.log 2 =
        (2 * y - (2 / 7 : ℝ) * Real.log (1 + 7 * y)) / Real.log 2 := by
    rw [hammingTreeConfigEntropyLeading_def, hammingParamagneticLogPartitionDensity_def]
    field_simp [hlog2.ne']; ring
  have hupper : Real.log (1 + 7 * y) ≤ 7 * y := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + 7 * y)]
  have hlower : 7 * y - (7 * y) ^ 2 / 2 ≤ Real.log (1 + 7 * y) :=
    sub_sq_div_two_le_log_one_add (by linarith)
  rw [hdiff]
  exact ⟨div_nonneg (by linarith) hlog2.le,
    div_le_div_of_nonneg_right (by nlinarith) hlog2.le⟩

/-- Exact derivative of the leading configurational entropy density for `0 < y`. -/
theorem hasDerivAt_hammingTreeConfigEntropyLeading {y : ℝ} (hy : 0 < y) :
    HasDerivAt hammingTreeConfigEntropyLeading (-2 * Real.log (2 * y) / Real.log 2) y := by
  have h2y : 2 * y ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 y := by simpa using (hasDerivAt_id y).const_mul (2 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 - Real.log (2 * t)) (-((2 : ℝ) / (2 * y))) y :=
    (h1.log h2y).const_sub (1 : ℝ)
  rw [show hammingTreeConfigEntropyLeading =
    fun t : ℝ ↦ 1 / 7 + 2 * t * (1 - Real.log (2 * t)) / Real.log 2 from rfl]
  convert ((h1.mul h2).div_const (Real.log 2)).const_add (1 / 7 : ℝ) using 1
  field_simp [h2y]; ring

/-- For `0 < y < 1 / 2`, the leading configurational entropy strictly exceeds `1 / 7`. -/
theorem one_div_seven_lt_hammingTreeConfigEntropyLeading {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1 / 2) :
    1 / 7 < hammingTreeConfigEntropyLeading y := by
  rw [hammingTreeConfigEntropyLeading_def]
  have h1 : Real.log (2 * y) < 0 := Real.log_neg (by linarith) (by linarith)
  linarith [div_pos (mul_pos (by linarith : (0 : ℝ) < 2 * y)
    (by linarith : 0 < 1 - Real.log (2 * y))) (Real.log_pos (by norm_num : (1 : ℝ) < 2))]

end HammingTree

end Papers.arxiv_2507_13342
