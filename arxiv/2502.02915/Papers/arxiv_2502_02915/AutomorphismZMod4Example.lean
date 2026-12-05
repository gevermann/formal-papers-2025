module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Luo, "On a trace formula for counting
   Eulerian cycles", arXiv:2502.02915, https://arxiv.org/abs/2502.02915. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02915.AutomorphismReduction
public import Papers.arxiv_2502_02915.GraphExamples

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases

/-!
# Section 6.2, Example 1: `ℤ/4ℤ`-Twisted Adjacency Matrices and Similarity on `G₂`

Formalizes Section 6.2, Example 1 (`CountingEuerian.tex`, lines
791–853): the automorphism `τ` of `exampleG2`, the `ℤ/4ℤ` cochain `γ`, its image `τ(γ)`, the exact
`4 × 4` twisted vertex adjacency matrices `A_γ`, `A_{τ(γ)}`, the exact `16 × 16` twisted edge
adjacency matrices `W_{1,γ}`, `W_{1,τ(γ)}`, and their similarity relations.

## Main declarations

* `exampleG2Ex1Aut`, `exampleG2Ex1Gamma`, `exampleG2Ex1TauGamma`,
  `autChainEquiv_exampleG2Ex1Aut_gamma`: the automorphism `τ` and action `τ(γ)` on `G₂`.
* `rootOfUnity_four`, `exampleG2Ex1AVert`, `exampleG2Ex1TauAVert`, `exampleG2Ex1WEdge`,
  `exampleG2Ex1TauWEdge`, `exampleG2_ex1_matrices_and_similarity`: exact matrix verification and
  similarity relations (`L:auto`).

## Source correspondence

Source file: `CountingEuerian.tex`, lines 791–853.

## Formalization Notes

* Line 849 (`W_{1,τ(γ)}` entry `(16, 13)`, 0-indexed `(15, 12)`): printed `1c` instead of `1`.
-/

public section

open scoped BigOperators Nat Papers.arxiv_2502_02915

namespace Papers.arxiv_2502_02915

open Complex Finset Matrix TauCeti TauCeti.SerreGraph

/-- Automorphism `τ` of `G₂` from Section 6.2 Example 1 (`v₀↔v₂, v₁↔v₃`, `e₁↔e₂`, etc.). -/
def exampleG2Ex1Aut : exampleG2.Aut where
  equivV :=
    { toFun := ![2, 3, 0, 1], invFun := ![2, 3, 0, 1]
      left_inv := by decide, right_inv := by decide }
  equivE :=
    { toFun := ![15, 2, 1, 12, 11, 14, 13, 8, 7, 10, 9, 4, 3, 6, 5, 0]
      invFun := ![15, 2, 1, 12, 11, 14, 13, 8, 7, 10, 9, 4, 3, 6, 5, 0]
      left_inv := by decide, right_inv := by decide }
  map_src := by decide
  map_rev := by decide

/-- Cochain `γ = e₁ + 2 e₂ + 3 e₃ + 2 e₅ + e₆ + 3 e₇ ∈ C₁(G₂, ℤ/4ℤ)`. -/
noncomputable def exampleG2Ex1Gamma : Chain₁ exampleG2 (ZMod 4) :=
  ∑ i : Fin 8, (![0, 1, 2, 3, 0, 2, 1, 3] : Fin 8 → ZMod 4) i •
    dartChain exampleG2 (ZMod 4) ⟨i.1, by omega⟩

/-- Image cochain `τ(γ) = e₀ + 2 e₁ + e₂ + e₄ + 3 e₅ + 2 e₆ ∈ C₁(G₂, ℤ/4ℤ)`. -/
noncomputable def exampleG2Ex1TauGamma : Chain₁ exampleG2 (ZMod 4) :=
  ∑ i : Fin 8, (![1, 2, 1, 0, 1, 3, 2, 0] : Fin 8 → ZMod 4) i •
    dartChain exampleG2 (ZMod 4) ⟨i.1, by omega⟩

theorem autChainEquiv_exampleG2Ex1Aut_gamma :
    autChainEquiv exampleG2 (ZMod 4) exampleG2Ex1Aut exampleG2Ex1Gamma =
      exampleG2Ex1TauGamma := by
  dsimp only [exampleG2Ex1Gamma, exampleG2Ex1TauGamma]
  simp only [Fin.sum_univ_eight, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, map_add, map_smul, autChainEquiv_dartChain, Aut.smul_dart_def exampleG2Ex1Aut]
  have hs : ∀ k : Fin 8, exampleG2Ex1Aut.equivE ⟨k.1, by omega⟩ =
      (![15, 2, 1, 12, 11, 14, 13, 8] : Fin 8 → Fin 16) k := fun k => by
    fin_cases k <;> rfl
  simp only [hs, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hr (k a : Fin 16) (h : k = exampleG2.rev a) :
      dartChain exampleG2 (ZMod 4) k = -dartChain exampleG2 (ZMod 4) a := by
    rw [h, dartChain_rev]
  rw [hr 12 4 (by decide), hr 14 6 (by decide), hr 13 5 (by decide), hr 8 0 (by decide)]
  simp only [smul_neg, zero_smul, zero_add, add_zero]
  have hb0 : (⟨(0 : Fin 8).1, by omega⟩ : Fin 16) = 0 := rfl
  have hb1 : (⟨(1 : Fin 8).1, by omega⟩ : Fin 16) = 1 := rfl
  have hb2 : (⟨(2 : Fin 8).1, by omega⟩ : Fin 16) = 2 := rfl
  have hb4 : (⟨(4 : Fin 8).1, by omega⟩ : Fin 16) = 4 := rfl
  have hb5 : (⟨(5 : Fin 8).1, by omega⟩ : Fin 16) = 5 := rfl
  have hb6 : (⟨(6 : Fin 8).1, by omega⟩ : Fin 16) = 6 := rfl
  rw [hb0, hb1, hb2, hb4, hb5, hb6]
  have hn1 : (-1 : ZMod 4) = 3 := by decide
  have hn2 : (-2 : ZMod 4) = 2 := by decide
  have hn3 : (-3 : ZMod 4) = 1 := by decide
  simp only [← neg_smul, hn1, hn2, hn3]
  module

theorem rootOfUnity_four : rootOfUnity 4 = Complex.I := by
  rw [rootOfUnity_def, show (2 * Real.pi * Complex.I / ((4 : ℕ) : ℂ)) =
    ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
  simp

private def zmod4ToGauss : ZMod 4 → ℤ × ℤ
  | 0 => (1, 0) | 1 => (0, 1) | 2 => (-1, 0) | 3 => (0, -1)

private theorem rootPow_four_eq_gauss (c : ZMod 4) :
    rootPow 4 c = ((zmod4ToGauss c).1 : ℂ) + ((zmod4ToGauss c).2 : ℂ) * Complex.I := by
  rw [rootPow_def, rootOfUnity_four]
  have h : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  rcases h c with rfl | rfl | rfl | rfl
  · rw [ZMod.val_zero]; simp [zmod4ToGauss]
  · rw [show (1 : ZMod 4).val = 1 by decide]; simp [zmod4ToGauss]
  · rw [show (2 : ZMod 4).val = 2 by decide]; simp [zmod4ToGauss]
  · rw [show (3 : ZMod 4).val = 3 by decide, pow_succ, pow_two]; simp [zmod4ToGauss]

private def g2Ex1Z4Vec : Fin 8 → ZMod 4 := ![0, 1, 2, 3, 0, 2, 1, 3]
private def g2Ex1TauZ4Vec : Fin 8 → ZMod 4 := ![1, 2, 1, 0, 1, 3, 2, 0]

private noncomputable def optZMod4ToComplex : Option (ZMod 4) → ℂ
  | none => 0
  | some c => rootPow 4 c

private def g2Ex1WTable : Fin 16 → Fin 16 → Option (ZMod 4) := ![
  ![none, none, some 0, some 0, none, none, none, none,
    none, some 0, none, none, none, none, none, none],
  ![none, none, some 1, some 1, none, none, none, none,
    some 1, none, none, none, none, none, none, none],
  ![none, some 2, none, none, none, none, none, some 2,
    none, none, none, none, some 2, none, none, none],
  ![none, none, none, none, none, some 3, some 3, none,
    none, none, none, none, none, none, none, some 3],
  ![none, some 0, none, none, none, none, none, some 0,
    none, none, some 0, none, none, none, none, none],
  ![some 2, none, none, none, some 2, none, none, none,
    none, none, none, none, none, none, some 2, none],
  ![some 1, none, none, none, some 1, none, none, none,
    none, none, none, none, none, some 1, none, none],
  ![none, none, none, none, none, some 3, some 3, none,
    none, none, none, some 3, none, none, none, none],
  ![none, none, none, none, some 0, none, none, none,
    none, none, none, none, none, some 0, some 0, none],
  ![none, none, none, none, none, none, none, some 3,
    none, none, some 3, none, some 3, none, none, none],
  ![none, none, none, some 2, none, none, none, none,
    some 2, some 2, none, none, none, none, none, none],
  ![none, none, some 1, none, none, none, none, none,
    some 1, some 1, none, none, none, none, none, none],
  ![some 0, none, none, none, none, none, none, none,
    none, none, none, none, none, some 0, some 0, none],
  ![none, none, none, none, none, none, some 2, none,
    none, none, none, some 2, none, none, none, some 2],
  ![none, none, none, none, none, some 3, none, none,
    none, none, none, some 3, none, none, none, some 3],
  ![none, some 1, none, none, none, none, none, none,
    none, none, some 1, none, some 1, none, none, none]]

private def g2Ex1TauWTable : Fin 16 → Fin 16 → Option (ZMod 4) := ![
  ![none, none, some 1, some 1, none, none, none, none,
    none, some 1, none, none, none, none, none, none],
  ![none, none, some 2, some 2, none, none, none, none,
    some 2, none, none, none, none, none, none, none],
  ![none, some 1, none, none, none, none, none, some 1,
    none, none, none, none, some 1, none, none, none],
  ![none, none, none, none, none, some 0, some 0, none,
    none, none, none, none, none, none, none, some 0],
  ![none, some 1, none, none, none, none, none, some 1,
    none, none, some 1, none, none, none, none, none],
  ![some 3, none, none, none, some 3, none, none, none,
    none, none, none, none, none, none, some 3, none],
  ![some 2, none, none, none, some 2, none, none, none,
    none, none, none, none, none, some 2, none, none],
  ![none, none, none, none, none, some 0, some 0, none,
    none, none, none, some 0, none, none, none, none],
  ![none, none, none, none, some 3, none, none, none,
    none, none, none, none, none, some 3, some 3, none],
  ![none, none, none, none, none, none, none, some 2,
    none, none, some 2, none, some 2, none, none, none],
  ![none, none, none, some 3, none, none, none, none,
    some 3, some 3, none, none, none, none, none, none],
  ![none, none, some 0, none, none, none, none, none,
    some 0, some 0, none, none, none, none, none, none],
  ![some 3, none, none, none, none, none, none, none,
    none, none, none, none, none, some 3, some 3, none],
  ![none, none, none, none, none, none, some 1, none,
    none, none, none, some 1, none, none, none, some 1],
  ![none, none, none, none, none, some 2, none, none,
    none, none, none, some 2, none, none, none, some 2],
  ![none, some 0, none, none, none, none, none, none,
    none, none, some 0, none, some 0, none, none, none]]

/-- Exact `4 × 4` twisted vertex adjacency matrix `A_γ` from Section 6.2 Example 1. -/
noncomputable def exampleG2Ex1AVert : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![0, 1, -1 - Complex.I, -Complex.I], ![1, 0, 1, -1 - Complex.I],
    ![-1 + Complex.I, 1, 0, -Complex.I], ![Complex.I, -1 + Complex.I, Complex.I, 0]]

/-- Exact `4 × 4` twisted vertex adjacency matrix `A_{τ(γ)}` from Section 6.2 Example 1. -/
noncomputable def exampleG2Ex1TauAVert : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![0, -Complex.I, -1 + Complex.I, 1], ![Complex.I, 0, Complex.I, -1 + Complex.I],
    ![-1 - Complex.I, -Complex.I, 0, 1], ![1, -1 - Complex.I, 1, 0]]

/-- Exact `16 × 16` twisted edge adjacency matrix `W_{1,γ}` from Section 6.2 Example 1. -/
noncomputable def exampleG2Ex1WEdge : Matrix (Fin 16) (Fin 16) ℂ :=
  Matrix.of fun d₁ d₂ => optZMod4ToComplex (g2Ex1WTable d₁ d₂)

/-- Exact `16 × 16` twisted edge adjacency matrix `W_{1,τ(γ)}` from Section 6.2 Example 1
(correcting the source line 849 `(16, 13)` typo `1c` to `1`). -/
noncomputable def exampleG2Ex1TauWEdge : Matrix (Fin 16) (Fin 16) ℂ :=
  Matrix.of fun d₁ d₂ => optZMod4ToComplex (g2Ex1TauWTable d₁ d₂)

private theorem g2_zmod4_twistChar (vec : Fin 8 → ZMod 4) (d : Fin 16) :
    twistChar exampleG2 hExampleG2Orientation 4
        (∑ i : Fin 8, vec i • dartChain exampleG2 (ZMod 4) ⟨i.1, by omega⟩)
        (dartChain exampleG2 (ZMod 4) d) =
      rootPow 4 (if h : d.1 < 8 then vec ⟨d.1, h⟩ else -vec ⟨d.1 - 8, by omega⟩) := by
  classical
  let _ : Fintype exampleG2Orientation := Fintype.ofFinite _
  rw [twistChar_def]; congr 1
  have hsum : ∀ x : exampleG2Orientation,
      chainEquivFun exampleG2 hExampleG2Orientation (ZMod 4)
          (∑ i : Fin 8, vec i • dartChain exampleG2 (ZMod 4) ⟨i.1, by omega⟩) x =
        vec (exampleG2OrientationEquivFin8 x) := fun x => by
    rw [map_sum, Finset.sum_apply]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (exampleG2OrientationEquivFin8 x)]
    · have heq : (⟨(exampleG2OrientationEquivFin8 x).1, by omega⟩ : Fin 16) = x.1 :=
        Fin.ext (exampleG2OrientationEquivFin8_val x).symm
      rw [heq, chainEquivFun_dartChain_of_mem exampleG2 hExampleG2Orientation (ZMod 4) x.2]
      simp
    · intro i _ hne
      have hne' : (⟨i.1, by omega⟩ : Fin 16) ≠ x.1 := fun h => hne (Fin.ext (by
        rw [exampleG2OrientationEquivFin8_val]; exact congrArg Fin.val h))
      rw [chainEquivFun_dartChain_of_mem exampleG2 hExampleG2Orientation (ZMod 4)
        ((mem_exampleG2Orientation_iff _).mpr i.2)]
      simp [Subtype.ext_iff, hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  by_cases hd : d.1 < 8
  · simp only [hd, ↓reduceDIte]
    rw [chainPair_dartChain_right_of_mem exampleG2 hExampleG2Orientation (ZMod 4) _
      ((mem_exampleG2Orientation_iff d).mpr hd)]
    refine (hsum ⟨d, (mem_exampleG2Orientation_iff d).mpr hd⟩).trans (congrArg vec (Fin.ext ?_))
    exact exampleG2OrientationEquivFin8_val _
  · simp only [hd, ↓reduceDIte]
    have hd8 : d.1 - 8 < 8 := by omega
    have hrev : exampleG2.rev d = ⟨d.1 - 8, by omega⟩ := Fin.ext (by
      change (d.1 + 8) % 16 = d.1 - 8
      rw [show d.1 + 8 = (d.1 - 8) + 16 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
    have hneg : ∀ α : Chain₁ exampleG2 (ZMod 4),
        chainPair exampleG2 hExampleG2Orientation (ZMod 4) α (dartChain exampleG2 (ZMod 4) d) =
          -chainPair exampleG2 hExampleG2Orientation (ZMod 4) α
            (dartChain exampleG2 (ZMod 4) ⟨d.1 - 8, by omega⟩) := fun α => by
      conv_lhs => rw [← exampleG2.rev_rev d, dartChain_rev, hrev, map_neg]
    rw [hneg, chainPair_dartChain_right_of_mem exampleG2 hExampleG2Orientation (ZMod 4) _
      ((mem_exampleG2Orientation_iff _).mpr hd8)]
    refine congrArg Neg.neg ((hsum ⟨⟨d.1 - 8, by omega⟩,
      (mem_exampleG2Orientation_iff _).mpr hd8⟩).trans (congrArg vec (Fin.ext ?_)))
    exact exampleG2OrientationEquivFin8_val _

private theorem g2_zmod4_vert_eq (vec : Fin 8 → ZMod 4) (G : Fin 4 → Fin 4 → ℤ × ℤ)
    (hdec : ∀ u v : Fin 4,
      (∑ d : Fin 16, if (exampleG2Src d == u) && (exampleG2Src ⟨(d.1 + 8) % 16,
          Nat.mod_lt _ (by decide)⟩ == v) then
        zmod4ToGauss (if h : d.1 < 8 then vec ⟨d.1, h⟩ else -vec ⟨d.1 - 8, by omega⟩)
        else (0, 0)) = G u v) :
    twistedVertexAdjMatrix exampleG2 hExampleG2Orientation 4
        (∑ i : Fin 8, vec i • dartChain exampleG2 (ZMod 4) ⟨i.1, by omega⟩) =
      Matrix.of fun u v => ((G u v).1 : ℂ) + ((G u v).2 : ℂ) * Complex.I := by
  ext u v
  rw [twistedVertexAdjMatrix_apply, Matrix.of_apply, Finset.sum_filter]
  simp_rw [g2_zmod4_twistChar, rootPow_four_eq_gauss, exampleG2.tgt_def]
  let w : Fin 16 → ZMod 4 := fun d => if h : d.1 < 8 then vec ⟨d.1, h⟩ else -vec ⟨d.1 - 8, by omega⟩
  have hsum : (∑ d : Fin 16, if exampleG2Src d = u ∧ exampleG2Src ⟨(d.1 + 8) % 16,
        Nat.mod_lt _ (by decide)⟩ = v then ((zmod4ToGauss (w d)).1 : ℂ) +
        ((zmod4ToGauss (w d)).2 : ℂ) * Complex.I else 0) =
      ((∑ d : Fin 16, (if (exampleG2Src d == u) && (exampleG2Src ⟨(d.1 + 8) % 16,
          Nat.mod_lt _ (by decide)⟩ == v) then zmod4ToGauss (w d) else (0, 0)).1 : ℤ) : ℂ) +
      ((∑ d : Fin 16, (if (exampleG2Src d == u) && (exampleG2Src ⟨(d.1 + 8) % 16,
          Nat.mod_lt _ (by decide)⟩ == v) then zmod4ToGauss (w d) else (0, 0)).2 : ℤ) : ℂ) *
        Complex.I := by
    rw [Int.cast_sum, Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hc : exampleG2Src d = u ∧
        exampleG2Src ⟨(d.1 + 8) % 16, Nat.mod_lt _ (by decide)⟩ = v
    · simp [hc]
    · simp [hc]
  have huv := hdec u v
  have h1 : (∑ d : Fin 16, (if (exampleG2Src d == u) && (exampleG2Src ⟨(d.1 + 8) % 16,
      Nat.mod_lt _ (by decide)⟩ == v) then zmod4ToGauss (w d) else (0, 0)).1) = (G u v).1 := by
    have := congrArg Prod.fst huv
    simpa only [Prod.fst_sum] using this
  have h2 : (∑ d : Fin 16, (if (exampleG2Src d == u) && (exampleG2Src ⟨(d.1 + 8) % 16,
      Nat.mod_lt _ (by decide)⟩ == v) then zmod4ToGauss (w d) else (0, 0)).2) = (G u v).2 := by
    have := congrArg Prod.snd huv
    simpa only [Prod.snd_sum] using this
  exact hsum.trans (by rw [h1, h2])

private theorem g2_zmod4_edge_eq (vec : Fin 8 → ZMod 4)
    (T : Fin 16 → Fin 16 → Option (ZMod 4))
    (hdec : ∀ d₁ d₂ : Fin 16,
      (if (d₂.1 != (d₁.1 + 8) % 16) && ((exampleG2Src ⟨(d₁.1 + 8) % 16,
          Nat.mod_lt _ (by decide)⟩).1 == (exampleG2Src d₂).1) then
        some (if h : d₁.1 < 8 then vec ⟨d₁.1, h⟩ else -vec ⟨d₁.1 - 8, by omega⟩) else none) =
      T d₁ d₂) :
    twistedEdgeAdjMatrix exampleG2 hExampleG2Orientation 4
        (∑ i : Fin 8, vec i • dartChain exampleG2 (ZMod 4) ⟨i.1, by omega⟩) =
      Matrix.of fun d₁ d₂ => optZMod4ToComplex (T d₁ d₂) := by
  ext d₁ d₂
  rw [twistedEdgeAdjMatrix_apply, Matrix.of_apply, g2_zmod4_twistChar, ← hdec d₁ d₂]
  have hcond : FeedsInto exampleG2 d₁ d₂ ↔ ((d₂.1 != (d₁.1 + 8) % 16) &&
      ((exampleG2Src ⟨(d₁.1 + 8) % 16, Nat.mod_lt _ (by decide)⟩).1 ==
        (exampleG2Src d₂).1)) = true := by
    rw [feedsInto_def, exampleG2.tgt_def]
    simp [Fin.ext_iff, bne_iff_ne, beq_iff_eq]
  split_ifs with hf hc <;> simp_all [optZMod4ToComplex]

/-- Section 6.2 Example 1: exact `A_γ`, `A_{τ(γ)}`, `W_{1,γ}`, `W_{1,τ(γ)}` matrices and their
matrix similarity relations (`L:auto`). -/
theorem exampleG2_ex1_matrices_and_similarity :
    twistedVertexAdjMatrix exampleG2 hExampleG2Orientation 4 exampleG2Ex1Gamma =
      exampleG2Ex1AVert ∧
    twistedVertexAdjMatrix exampleG2 hExampleG2Orientation 4 exampleG2Ex1TauGamma =
      exampleG2Ex1TauAVert ∧
    twistedEdgeAdjMatrix exampleG2 hExampleG2Orientation 4 exampleG2Ex1Gamma =
      exampleG2Ex1WEdge ∧
    twistedEdgeAdjMatrix exampleG2 hExampleG2Orientation 4 exampleG2Ex1TauGamma =
      exampleG2Ex1TauWEdge ∧
    exampleG2Ex1AVert.IsSimilar exampleG2Ex1TauAVert ∧
    exampleG2Ex1WEdge.IsSimilar exampleG2Ex1TauWEdge := by
  let gA : Fin 4 → Fin 4 → ℤ × ℤ :=
    ![![(0, 0), (1, 0), (-1, -1), (0, -1)], ![(1, 0), (0, 0), (1, 0), (-1, -1)],
      ![(-1, 1), (1, 0), (0, 0), (0, -1)], ![(0, 1), (-1, 1), (0, 1), (0, 0)]]
  let gTauA : Fin 4 → Fin 4 → ℤ × ℤ :=
    ![![(0, 0), (0, -1), (-1, 1), (1, 0)], ![(0, 1), (0, 0), (0, 1), (-1, 1)],
      ![(-1, -1), (0, -1), (0, 0), (1, 0)], ![(1, 0), (-1, -1), (1, 0), (0, 0)]]
  have hA : twistedVertexAdjMatrix exampleG2 hExampleG2Orientation 4 exampleG2Ex1Gamma =
      exampleG2Ex1AVert := by
    refine (g2_zmod4_vert_eq g2Ex1Z4Vec gA (by decide)).trans ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [gA, exampleG2Ex1AVert] <;> ring
  have hTauA : twistedVertexAdjMatrix exampleG2 hExampleG2Orientation 4 exampleG2Ex1TauGamma =
      exampleG2Ex1TauAVert := by
    refine (g2_zmod4_vert_eq g2Ex1TauZ4Vec gTauA (by decide)).trans ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [gTauA, exampleG2Ex1TauAVert] <;> ring
  have hW : twistedEdgeAdjMatrix exampleG2 hExampleG2Orientation 4 exampleG2Ex1Gamma =
      exampleG2Ex1WEdge := g2_zmod4_edge_eq g2Ex1Z4Vec g2Ex1WTable (by decide)
  have hTauW : twistedEdgeAdjMatrix exampleG2 hExampleG2Orientation 4 exampleG2Ex1TauGamma =
      exampleG2Ex1TauWEdge := g2_zmod4_edge_eq g2Ex1TauZ4Vec g2Ex1TauWTable (by decide)
  have hsimA := isSimilar_twistedVertexAdjMatrix_aut exampleG2 hExampleG2Orientation 4
    exampleG2Ex1Aut exampleG2Ex1Gamma
  have hsimW := isSimilar_twistedEdgeAdjMatrix_aut exampleG2 hExampleG2Orientation 4
    exampleG2Ex1Aut exampleG2Ex1Gamma
  rw [autChainEquiv_exampleG2Ex1Aut_gamma, hA, hTauA] at hsimA
  rw [autChainEquiv_exampleG2Ex1Aut_gamma, hW, hTauW] at hsimW
  exact ⟨hA, hTauA, hW, hTauW, hsimA, hsimW⟩

end Papers.arxiv_2502_02915
