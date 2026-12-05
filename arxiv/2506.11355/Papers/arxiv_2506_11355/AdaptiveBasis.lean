module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghal Gupta, William He, Ryan O'Donnell,
   "Few Single-Qubit Measurements Suffice to Certify Any Quantum State", arXiv:2506.11355,
   https://arxiv.org/abs/2506.11355. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11355.SICPOVM
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive Orthonormal Bases and Cross-Term Combinatorics (`arXiv:2506.11355`)

Formalizes the `ℓ`-adaptive orthonormal basis framework of Section 1 and Section 3.2 of
`arXiv:2506.11355`, the single-pair Cauchy–Schwarz/Parseval reduction to single-qubit cross terms,
the 3-edge non-triangle graph labeling lemmas, and the triangle cross-term bound used to establish
Lemma 5 (`lem:lower bound from concentration`).

## Main definitions

* `LAdaptiveBasis`: an `ℓ`-adaptive orthonormal basis of `(ℂ²)^{⊗ n}` (Section 1 & Section 3.2).
* `tripleVerts`: endpoint vertex set of three strictly ordered edges.

## Main results

* `LAdaptiveBasis.sum_crossTerm_le_prod_singleQubitCrossTerm`: Cauchy–Schwarz + Parseval bound
  reducing a single codeword pair `(c, d)` under any `ℓ`-adaptive basis to the product of
  `singleQubitCrossTerm` over non-adaptive coordinates.
* `exists_nonTriangle_triple_of_four_le_card`, `exists_good_labeling_of_nonTriangle`: 3-edge
  non-triangle extraction and 4-color labeling guaranteeing a `≤ 0.99` edge for every 1-qubit basis.
* `triangle_cross_term_le`: Parseval + Cauchy–Schwarz cross-term bound on any 3-word triangle `K₃`.
-/

public section

namespace Papers.arxiv_2506_11355

open Cslib.Quantum Matrix Finset
open scoped BigOperators ComplexOrder

/-! ### `ℓ`-adaptive orthonormal bases and single-pair Cauchy–Schwarz bound -/

/-- An `ℓ`-adaptive orthonormal basis of `(ℂ²)^{⊗ n}` (Section 1 & Section 3.2):
a subset `adaptSet ⊆ Fin n` of size `≤ ℓ` is measured in an arbitrary orthonormal basis
`adaptBasis x_out` depending on the non-adaptive single-qubit measurement outcomes outside
`adaptSet`. -/
structure LAdaptiveBasis (n ℓ : ℕ) where
  /-- Subset `S ⊆ Fin n` of adaptively measured qubits (`|S| ≤ ℓ`). -/
  adaptSet : Finset (Fin n)
  /-- Size bound `|S| ≤ ℓ`. -/
  card_le : adaptSet.card ≤ ℓ
  /-- Non-adaptive single-qubit basis for each qubit `i ∉ S`. -/
  nonAdaptBasis : {i : Fin n // i ∉ adaptSet} → SingleQubitBasis
  /-- Arbitrary orthonormal basis on `S`, depending on the outcomes outside `S`. -/
  adaptBasis : ({i : Fin n // i ∉ adaptSet} → Bool) →
    OrthonormalBasis ({i : Fin n // i ∈ adaptSet} → Bool) ℂ
      (EuclideanSpace ℂ ({i : Fin n // i ∈ adaptSet} → Bool))

namespace LAdaptiveBasis

/-- Splitting `Fin n → Bool` into coordinates outside and inside `S`. -/
private def splitEquiv {n : ℕ} (S : Finset (Fin n)) :
    (Fin n → Bool) ≃ ({i : Fin n // i ∉ S} → Bool) × ({i : Fin n // i ∈ S} → Bool) where
  toFun x := (fun i ↦ x i.1, fun i ↦ x i.1)
  invFun p i := if h : i ∈ S then p.2 ⟨i, h⟩ else p.1 ⟨i, h⟩
  left_inv x := by
    funext i; dsimp only; split_ifs <;> rfl
  right_inv := fun ⟨xOut, xIn⟩ ↦ by
    refine Prod.ext ?_ ?_
    · funext ⟨i, hi⟩; simp [hi]
    · funext ⟨i, hi⟩; simp [hi]

/-- Basis vector `|φ_x⟩ = (⨂_{i ∉ S} |φ^i_{x_i}⟩) ⊗ |φ_{x_S}^{(x_{Sᶜ})}⟩`. -/
noncomputable def basisVec {n ℓ : ℕ} (B : LAdaptiveBasis n ℓ) (x : Fin n → Bool) : Qubits n :=
  WithLp.toLp 2 (fun y : Fin n → Bool ↦
    (∏ i : {i : Fin n // i ∉ B.adaptSet}, ((B.nonAdaptBasis i).vec (x i.1)).ofLp (y i.1)) *
      (B.adaptBasis (fun i ↦ x i.1) (fun i ↦ x i.1)).ofLp (fun i ↦ y i.1))

@[simp]
theorem basisVec_ofLp {n ℓ : ℕ} (B : LAdaptiveBasis n ℓ) (x y : Fin n → Bool) :
    (B.basisVec x).ofLp y =
      (∏ i : {i : Fin n // i ∉ B.adaptSet}, ((B.nonAdaptBasis i).vec (x i.1)).ofLp (y i.1)) *
        (B.adaptBasis (fun i ↦ x i.1) (fun i ↦ x i.1)).ofLp (fun i ↦ y i.1) := by
  rfl

/-- The vectors `B.basisVec x` form an orthonormal family in `Qubits n`. -/
theorem orthonormal {n ℓ : ℕ} (B : LAdaptiveBasis n ℓ) : Orthonormal ℂ B.basisVec := by
  rw [orthonormal_iff_ite]
  intro x x'
  rw [PiLp.inner_apply, ← Equiv.sum_comp (splitEquiv B.adaptSet).symm, Fintype.sum_prod_type]
  have hterm : ∀ (yOut : {i : Fin n // i ∉ B.adaptSet} → Bool)
      (yIn : {i : Fin n // i ∈ B.adaptSet} → Bool),
      inner ℂ ((B.basisVec x).ofLp ((splitEquiv B.adaptSet).symm (yOut, yIn)))
        ((B.basisVec x').ofLp ((splitEquiv B.adaptSet).symm (yOut, yIn))) =
      (∏ i : {i : Fin n // i ∉ B.adaptSet},
        ((B.nonAdaptBasis i).vec (x' i.1)).ofLp (yOut i) *
          (starRingEnd ℂ) (((B.nonAdaptBasis i).vec (x i.1)).ofLp (yOut i))) *
      inner ℂ ((B.adaptBasis (fun i ↦ x i.1) (fun i ↦ x i.1)).ofLp yIn)
        ((B.adaptBasis (fun i ↦ x' i.1) (fun i ↦ x' i.1)).ofLp yIn) := by
    intro yOut yIn
    have hO : ∀ i : {i : Fin n // i ∉ B.adaptSet},
        (splitEquiv B.adaptSet).symm (yOut, yIn) i.1 = yOut i :=
      fun ⟨i, hi⟩ ↦ by simp [splitEquiv, hi]
    have hI : (fun i : {i : Fin n // i ∈ B.adaptSet} ↦
        (splitEquiv B.adaptSet).symm (yOut, yIn) i.1) = yIn := by
      funext ⟨i, hi⟩; simp [splitEquiv, hi]
    simp only [basisVec_ofLp, hO, hI, RCLike.inner_apply, map_mul, map_prod]
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
  have hout : (∑ yOut : {i : Fin n // i ∉ B.adaptSet} → Bool,
      ∏ i : {i : Fin n // i ∉ B.adaptSet},
        ((B.nonAdaptBasis i).vec (x' i.1)).ofLp (yOut i) *
          (starRingEnd ℂ) (((B.nonAdaptBasis i).vec (x i.1)).ofLp (yOut i))) =
      ∏ i : {i : Fin n // i ∉ B.adaptSet},
        inner ℂ ((B.nonAdaptBasis i).vec (x i.1)) ((B.nonAdaptBasis i).vec (x' i.1)) := by
    symm
    have h := Fintype.prod_sum (fun (i : {i : Fin n // i ∉ B.adaptSet}) (b : Bool) ↦
      ((B.nonAdaptBasis i).vec (x' i.1)).ofLp b *
        (starRingEnd ℂ) (((B.nonAdaptBasis i).vec (x i.1)).ofLp b))
    convert h using 2 with i
    rw [PiLp.inner_apply]; rfl
  rw [hout]
  have hin : (∑ yIn : {i : Fin n // i ∈ B.adaptSet} → Bool,
      inner ℂ ((B.adaptBasis (fun i ↦ x i.1) (fun i ↦ x i.1)).ofLp yIn)
        ((B.adaptBasis (fun i ↦ x' i.1) (fun i ↦ x' i.1)).ofLp yIn)) =
      inner ℂ (B.adaptBasis (fun i ↦ x i.1) (fun i ↦ x i.1))
        (B.adaptBasis (fun i ↦ x' i.1) (fun i ↦ x' i.1)) := by
    rw [PiLp.inner_apply]
  rw [hin]
  by_cases hOutEq : (fun i : {i : Fin n // i ∉ B.adaptSet} ↦ x i.1) =
      (fun i : {i : Fin n // i ∉ B.adaptSet} ↦ x' i.1)
  · have hprod1 : (∏ i : {i : Fin n // i ∉ B.adaptSet},
        inner ℂ ((B.nonAdaptBasis i).vec (x i.1)) ((B.nonAdaptBasis i).vec (x' i.1))) = 1 := by
      refine Finset.prod_eq_one fun i _ ↦ ?_
      have hi : x i.1 = x' i.1 := congr_fun hOutEq i
      rw [hi, (B.nonAdaptBasis i).inner_vec]; simp
    rw [hprod1, one_mul, hOutEq]
    have horth := orthonormal_iff_ite.mp
      (B.adaptBasis (fun i ↦ x' i.1)).orthonormal
      (fun i ↦ x i.1) (fun i ↦ x' i.1)
    rw [horth]
    by_cases hInEq : (fun i : {i : Fin n // i ∈ B.adaptSet} ↦ x i.1) =
        (fun i : {i : Fin n // i ∈ B.adaptSet} ↦ x' i.1)
    · have hxx : x = x' := by
        funext i
        by_cases hi : i ∈ B.adaptSet
        · exact congr_fun hInEq ⟨i, hi⟩
        · exact congr_fun hOutEq ⟨i, hi⟩
      simp [hxx]
    · have hxx : x ≠ x' := fun h ↦ hInEq (by subst h; rfl)
      simp [hInEq, hxx]
  · have hxx : x ≠ x' := fun h ↦ hOutEq (by subst h; rfl)
    have hex : ∃ i : {i : Fin n // i ∉ B.adaptSet}, x i.1 ≠ x' i.1 := by
      by_contra hall; push Not at hall; exact hOutEq (funext hall)
    obtain ⟨i, hi⟩ := hex
    have h0 : (∏ j : {j : Fin n // j ∉ B.adaptSet},
        inner ℂ ((B.nonAdaptBasis j).vec (x j.1)) ((B.nonAdaptBasis j).vec (x' j.1))) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [(B.nonAdaptBasis i).inner_vec]; simp [hi]
    rw [h0, zero_mul]
    simp [hxx]

/-- The `OrthonormalBasis` of `Qubits n` determined by `B : LAdaptiveBasis n ℓ`. -/
noncomputable def toOrthonormalBasis {n ℓ : ℕ} (B : LAdaptiveBasis n ℓ) :
    OrthonormalBasis (Fin n → Bool) ℂ (Qubits n) :=
  OrthonormalBasis.mkOfOrthogonalEqBot B.orthonormal (by
    rw [Submodule.orthogonal_eq_bot_iff]
    exact B.orthonormal.linearIndependent.span_eq_top_of_card_eq_finrank (by
      simp [finrank_euclideanSpace]))

@[simp]
theorem toOrthonormalBasis_apply {n ℓ : ℕ} (B : LAdaptiveBasis n ℓ) (x : Fin n → Bool) :
    B.toOrthonormalBasis x = B.basisVec x := by
  simp [toOrthonormalBasis]

/-- Projective `POVM` corresponding to measuring in `B : LAdaptiveBasis n ℓ`. -/
noncomputable def toPOVM {n ℓ : ℕ} (B : LAdaptiveBasis n ℓ) :
    POVM (Fin n → Bool) (Fin n → Bool) :=
  povmOfOrthonormalBasis B.toOrthonormalBasis

/-- Definitional equality `B.toPOVM = povmOfOrthonormalBasis B.toOrthonormalBasis`. -/
theorem toPOVM_eq {n ℓ : ℕ} (B : LAdaptiveBasis n ℓ) :
    B.toPOVM = povmOfOrthonormalBasis B.toOrthonormalBasis := by
  rfl

/-- Restriction of a product codeword state `|ψ_c⟩` to the adaptive coordinates `B.adaptSet`. -/
private noncomputable def codewordInVec {n ℓ : ℕ} (B : LAdaptiveBasis n ℓ) (c : Fin n → Fin 4) :
    EuclideanSpace ℂ ({i : Fin n // i ∈ B.adaptSet} → Bool) :=
  WithLp.toLp 2 (fun yIn ↦ ∏ i : {i : Fin n // i ∈ B.adaptSet}, (sicState (c i.1)).ofLp (yIn i))

private theorem norm_codewordInVec {n ℓ : ℕ} (B : LAdaptiveBasis n ℓ) (c : Fin n → Fin 4) :
    ‖B.codewordInVec c‖ = 1 := by
  have hsq : ‖B.codewordInVec c‖ ^ 2 = 1 := by
    have hinner : inner ℂ (B.codewordInVec c) (B.codewordInVec c) = 1 := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, codewordInVec, map_prod, ← Finset.prod_mul_distrib]
      have h := (Fintype.prod_sum (fun (i : {i : Fin n // i ∈ B.adaptSet}) (b : Bool) ↦
        (sicState (c i.1)).ofLp b * (starRingEnd ℂ) ((sicState (c i.1)).ofLp b))).symm
      rw [h]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      have hi : (∑ b : Bool, (sicState (c i.1)).ofLp b *
          (starRingEnd ℂ) ((sicState (c i.1)).ofLp b)) =
          inner ℂ (sicState (c i.1)) (sicState (c i.1)) := by
        rw [PiLp.inner_apply]; rfl
      rw [hi, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), norm_sicState]; norm_num
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow] at hinner
    have hre := congr_arg Complex.re hinner
    rw [Complex.ofReal_re, Complex.one_re] at hre
    exact hre
  nlinarith [norm_nonneg (B.codewordInVec c)]

private theorem inner_basisVec_codewordState {n ℓ : ℕ} (B : LAdaptiveBasis n ℓ)
    (x : Fin n → Bool) (c : Fin n → Fin 4) :
    inner ℂ (B.basisVec x) (codewordState c) =
      (∏ i : {i : Fin n // i ∉ B.adaptSet},
        inner ℂ ((B.nonAdaptBasis i).vec (x i.1)) (sicState (c i.1))) *
      inner ℂ (B.adaptBasis (fun i ↦ x i.1) (fun i ↦ x i.1)) (B.codewordInVec c) := by
  rw [PiLp.inner_apply, ← Equiv.sum_comp (splitEquiv B.adaptSet).symm, Fintype.sum_prod_type]
  have hprod_split : ∀ y : Fin n → Bool,
      (codewordState c).ofLp y =
        (∏ i : {i : Fin n // i ∉ B.adaptSet}, (sicState (c i.1)).ofLp (y i.1)) *
        (∏ i : {i : Fin n // i ∈ B.adaptSet}, (sicState (c i.1)).ofLp (y i.1)) := by
    intro y
    rw [codewordState_ofLp, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i : Fin n ↦ i ∉ B.adaptSet)]
    congr 1
    · exact Finset.prod_subtype (Finset.univ.filter fun i : Fin n ↦ i ∉ B.adaptSet)
        (p := (· ∉ B.adaptSet)) (fun _ ↦ by simp) (fun i ↦ (sicState (c i)).ofLp (y i))
    · exact Finset.prod_subtype (Finset.univ.filter fun i : Fin n ↦ ¬i ∉ B.adaptSet)
        (p := (· ∈ B.adaptSet)) (fun _ ↦ by simp) (fun i ↦ (sicState (c i)).ofLp (y i))
  have hterm : ∀ (yOut : {i : Fin n // i ∉ B.adaptSet} → Bool)
      (yIn : {i : Fin n // i ∈ B.adaptSet} → Bool),
      inner ℂ ((B.basisVec x).ofLp ((splitEquiv B.adaptSet).symm (yOut, yIn)))
        ((codewordState c).ofLp ((splitEquiv B.adaptSet).symm (yOut, yIn))) =
      (∏ i : {i : Fin n // i ∉ B.adaptSet},
        (sicState (c i.1)).ofLp (yOut i) *
          (starRingEnd ℂ) (((B.nonAdaptBasis i).vec (x i.1)).ofLp (yOut i))) *
      inner ℂ ((B.adaptBasis (fun i ↦ x i.1) (fun i ↦ x i.1)).ofLp yIn)
        ((B.codewordInVec c).ofLp yIn) := by
    intro yOut yIn
    have hO : ∀ i : {i : Fin n // i ∉ B.adaptSet},
        (splitEquiv B.adaptSet).symm (yOut, yIn) i.1 = yOut i :=
      fun ⟨i, hi⟩ ↦ by simp [splitEquiv, hi]
    have hI' : ∀ i : {i : Fin n // i ∈ B.adaptSet},
        (splitEquiv B.adaptSet).symm (yOut, yIn) i.1 = yIn i :=
      fun ⟨i, hi⟩ ↦ by simp [splitEquiv, hi]
    rw [basisVec_ofLp, hprod_split]
    simp only [hO, hI', RCLike.inner_apply, map_mul, map_prod, codewordInVec]
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
  congr 1
  symm
  have h := Fintype.prod_sum (fun (i : {i : Fin n // i ∉ B.adaptSet}) (b : Bool) ↦
    (sicState (c i.1)).ofLp b *
      (starRingEnd ℂ) (((B.nonAdaptBasis i).vec (x i.1)).ofLp b))
  convert h using 2 with i
  rw [PiLp.inner_apply]; rfl

/-- Single-pair Cauchy–Schwarz + Parseval bound for any `ℓ`-adaptive basis `B`:
`∑_x |⟨φ_x | ψ_c⟩ ⟨ψ_d | φ_x⟩| ≤ ∏_{i ∉ S} singleQubitCrossTerm (B.nonAdaptBasis i) (c i) (d i)`. -/
theorem sum_crossTerm_le_prod_singleQubitCrossTerm {n ℓ : ℕ} (B : LAdaptiveBasis n ℓ)
    (c d : Fin n → Fin 4) :
    ∑ x : Fin n → Bool,
      ‖inner ℂ (B.toOrthonormalBasis x) (codewordState c) *
        inner ℂ (codewordState d) (B.toOrthonormalBasis x)‖ ≤
      ∏ i : {i : Fin n // i ∉ B.adaptSet},
        singleQubitCrossTerm (B.nonAdaptBasis i) (c i.1) (d i.1) := by
  simp_rw [toOrthonormalBasis_apply]
  rw [← Equiv.sum_comp (splitEquiv B.adaptSet).symm, Fintype.sum_prod_type]
  have hinner_split : ∀ (xOut : {i : Fin n // i ∉ B.adaptSet} → Bool)
      (xIn : {i : Fin n // i ∈ B.adaptSet} → Bool),
      ‖inner ℂ (B.basisVec ((splitEquiv B.adaptSet).symm (xOut, xIn))) (codewordState c) *
        inner ℂ (codewordState d) (B.basisVec ((splitEquiv B.adaptSet).symm (xOut, xIn)))‖ =
      (∏ i : {i : Fin n // i ∉ B.adaptSet},
        ‖inner ℂ ((B.nonAdaptBasis i).vec (xOut i)) (sicState (c i.1)) *
          inner ℂ (sicState (d i.1)) ((B.nonAdaptBasis i).vec (xOut i))‖) *
      (‖inner ℂ (B.adaptBasis xOut xIn) (B.codewordInVec c)‖ *
        ‖inner ℂ (B.adaptBasis xOut xIn) (B.codewordInVec d)‖) := by
    intro xOut xIn
    have hO : (fun i : {i : Fin n // i ∉ B.adaptSet} ↦
        (splitEquiv B.adaptSet).symm (xOut, xIn) i.1) = xOut := by
      funext ⟨i, hi⟩; simp [splitEquiv, hi]
    have hI : (fun i : {i : Fin n // i ∈ B.adaptSet} ↦
        (splitEquiv B.adaptSet).symm (xOut, xIn) i.1) = xIn := by
      funext ⟨i, hi⟩; simp [splitEquiv, hi]
    rw [norm_mul, norm_inner_symm (𝕜 := ℂ) (codewordState d),
      inner_basisVec_codewordState, inner_basisVec_codewordState,
      hO, hI, norm_mul, norm_mul, norm_prod, norm_prod]
    have hprod_eq : (∏ i : {i : Fin n // i ∉ B.adaptSet},
          ‖inner ℂ ((B.nonAdaptBasis i).vec ((splitEquiv B.adaptSet).symm (xOut, xIn) i.1))
            (sicState (c i.1))‖) *
        (∏ i : {i : Fin n // i ∉ B.adaptSet},
          ‖inner ℂ ((B.nonAdaptBasis i).vec ((splitEquiv B.adaptSet).symm (xOut, xIn) i.1))
            (sicState (d i.1))‖) =
        ∏ i : {i : Fin n // i ∉ B.adaptSet},
          ‖inner ℂ ((B.nonAdaptBasis i).vec (xOut i)) (sicState (c i.1)) *
            inner ℂ (sicState (d i.1)) ((B.nonAdaptBasis i).vec (xOut i))‖ := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi : (splitEquiv B.adaptSet).symm (xOut, xIn) i.1 = xOut i := congr_fun hO i
      rw [hi, norm_mul, norm_inner_symm (𝕜 := ℂ) (sicState (d i.1))]
    calc _ = ((∏ i : {i : Fin n // i ∉ B.adaptSet},
                ‖inner ℂ ((B.nonAdaptBasis i).vec ((splitEquiv B.adaptSet).symm (xOut, xIn) i.1))
                  (sicState (c i.1))‖) *
              (∏ i : {i : Fin n // i ∉ B.adaptSet},
                ‖inner ℂ ((B.nonAdaptBasis i).vec ((splitEquiv B.adaptSet).symm (xOut, xIn) i.1))
                  (sicState (d i.1))‖)) *
              (‖inner ℂ (B.adaptBasis xOut xIn) (B.codewordInVec c)‖ *
                ‖inner ℂ (B.adaptBasis xOut xIn) (B.codewordInVec d)‖) := by ring
      _ = _ := by rw [hprod_eq]
  simp_rw [hinner_split, ← Finset.mul_sum]
  have hcs : ∀ xOut : {i : Fin n // i ∉ B.adaptSet} → Bool,
      ∑ xIn : {i : Fin n // i ∈ B.adaptSet} → Bool,
        ‖inner ℂ (B.adaptBasis xOut xIn) (B.codewordInVec c)‖ *
          ‖inner ℂ (B.adaptBasis xOut xIn) (B.codewordInVec d)‖ ≤ 1 := by
    intro xOut
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun xIn ↦ ‖inner ℂ (B.adaptBasis xOut xIn) (B.codewordInVec c)‖)
      (fun xIn ↦ ‖inner ℂ (B.adaptBasis xOut xIn) (B.codewordInVec d)‖)
    rw [(B.adaptBasis xOut).sum_sq_norm_inner_right,
      (B.adaptBasis xOut).sum_sq_norm_inner_right,
      norm_codewordInVec, norm_codewordInVec] at hsq
    have hnn : 0 ≤ ∑ xIn : {i : Fin n // i ∈ B.adaptSet} → Bool,
        ‖inner ℂ (B.adaptBasis xOut xIn) (B.codewordInVec c)‖ *
          ‖inner ℂ (B.adaptBasis xOut xIn) (B.codewordInVec d)‖ :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    nlinarith
  calc ∑ xOut : {i : Fin n // i ∉ B.adaptSet} → Bool,
        (∏ i : {i : Fin n // i ∉ B.adaptSet},
          ‖inner ℂ ((B.nonAdaptBasis i).vec (xOut i)) (sicState (c i.1)) *
            inner ℂ (sicState (d i.1)) ((B.nonAdaptBasis i).vec (xOut i))‖) *
        (∑ xIn : {i : Fin n // i ∈ B.adaptSet} → Bool,
          ‖inner ℂ (B.adaptBasis xOut xIn) (B.codewordInVec c)‖ *
            ‖inner ℂ (B.adaptBasis xOut xIn) (B.codewordInVec d)‖)
      ≤ ∑ xOut : {i : Fin n // i ∉ B.adaptSet} → Bool,
          (∏ i : {i : Fin n // i ∉ B.adaptSet},
            ‖inner ℂ ((B.nonAdaptBasis i).vec (xOut i)) (sicState (c i.1)) *
              inner ℂ (sicState (d i.1)) ((B.nonAdaptBasis i).vec (xOut i))‖) * 1 := by
        refine Finset.sum_le_sum fun xOut _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (hcs xOut) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    _ = ∏ i : {i : Fin n // i ∉ B.adaptSet},
          singleQubitCrossTerm (B.nonAdaptBasis i) (c i.1) (d i.1) := by
        simp_rw [mul_one]
        symm
        have h := Fintype.prod_sum (fun (i : {i : Fin n // i ∉ B.adaptSet}) (b : Bool) ↦
          ‖inner ℂ ((B.nonAdaptBasis i).vec b) (sicState (c i.1)) *
            inner ℂ (sicState (d i.1)) ((B.nonAdaptBasis i).vec b)‖)
        convert h using 2 with i
        rw [singleQubitCrossTerm_eq, Fintype.sum_bool, add_comm]

/-- `singleQubitCrossTerm B a b` is always at most `1`. -/
theorem singleQubitCrossTerm_le_one (B : SingleQubitBasis) (a b : Fin 4) :
    singleQubitCrossTerm B a b ≤ 1 := by
  have hsq : (singleQubitCrossTerm B a b) ^ 2 ≤ 1 := by
    have h := singleQubitCrossTerm_sq_le B a b
    have hnn : 0 ≤ (blochVec (pureState (B.vec false)) ⬝ᵥ sicBloch a -
        blochVec (pureState (B.vec false)) ⬝ᵥ sicBloch b) ^ 2 / 6 := by positivity
    linarith
  nlinarith [singleQubitCrossTerm_nonneg B a b]

end LAdaptiveBasis

/-! ### 3-edge non-triangle combinatorics and triangle cross-term bound -/

/-- Endpoint set of three edges `e₁, e₂, e₃ : Fin N × Fin N`. -/
def tripleVerts {N : ℕ} (e₁ e₂ e₃ : Fin N × Fin N) : Finset (Fin N) :=
  {e₁.1, e₁.2, e₂.1, e₂.2, e₃.1, e₃.2}

/-- First endpoint of `e₁` lies in `tripleVerts e₁ e₂ e₃`. -/
theorem mem_tripleVerts_fst₁ {N : ℕ} (e₁ e₂ e₃ : Fin N × Fin N) :
    e₁.1 ∈ tripleVerts e₁ e₂ e₃ := by simp [tripleVerts]

/-- Second endpoint of `e₁` lies in `tripleVerts e₁ e₂ e₃`. -/
theorem mem_tripleVerts_snd₁ {N : ℕ} (e₁ e₂ e₃ : Fin N × Fin N) :
    e₁.2 ∈ tripleVerts e₁ e₂ e₃ := by simp [tripleVerts]

/-- First endpoint of `e₂` lies in `tripleVerts e₁ e₂ e₃`. -/
theorem mem_tripleVerts_fst₂ {N : ℕ} (e₁ e₂ e₃ : Fin N × Fin N) :
    e₂.1 ∈ tripleVerts e₁ e₂ e₃ := by simp [tripleVerts]

/-- Second endpoint of `e₂` lies in `tripleVerts e₁ e₂ e₃`. -/
theorem mem_tripleVerts_snd₂ {N : ℕ} (e₁ e₂ e₃ : Fin N × Fin N) :
    e₂.2 ∈ tripleVerts e₁ e₂ e₃ := by simp [tripleVerts]

/-- First endpoint of `e₃` lies in `tripleVerts e₁ e₂ e₃`. -/
theorem mem_tripleVerts_fst₃ {N : ℕ} (e₁ e₂ e₃ : Fin N × Fin N) :
    e₃.1 ∈ tripleVerts e₁ e₂ e₃ := by simp [tripleVerts]

/-- Second endpoint of `e₃` lies in `tripleVerts e₁ e₂ e₃`. -/
theorem mem_tripleVerts_snd₃ {N : ℕ} (e₁ e₂ e₃ : Fin N × Fin N) :
    e₃.2 ∈ tripleVerts e₁ e₂ e₃ := by simp [tripleVerts]

/-- The endpoint set of three edges has size at most `6`. -/
theorem card_tripleVerts_le_six {N : ℕ} (e₁ e₂ e₃ : Fin N × Fin N) :
    (tripleVerts e₁ e₂ e₃).card ≤ 6 := by
  unfold tripleVerts
  calc ({e₁.1, e₁.2, e₂.1, e₂.2, e₃.1, e₃.2} : Finset (Fin N)).card
      ≤ ({e₁.2, e₂.1, e₂.2, e₃.1, e₃.2} : Finset (Fin N)).card + 1 := Finset.card_insert_le _ _
    _ ≤ ({e₂.1, e₂.2, e₃.1, e₃.2} : Finset (Fin N)).card + 2 := by
        linarith [Finset.card_insert_le e₁.2 {e₂.1, e₂.2, e₃.1, e₃.2}]
    _ ≤ ({e₂.2, e₃.1, e₃.2} : Finset (Fin N)).card + 3 := by
        linarith [Finset.card_insert_le e₂.1 {e₂.2, e₃.1, e₃.2}]
    _ ≤ ({e₃.1, e₃.2} : Finset (Fin N)).card + 4 := by
        linarith [Finset.card_insert_le e₂.2 {e₃.1, e₃.2}]
    _ ≤ ({e₃.2} : Finset (Fin N)).card + 5 := by
        linarith [Finset.card_insert_le e₃.1 {e₃.2}]
    _ = 6 := by simp

/-- A vertex set of size at most `3` contains at most `3` strictly ordered pairs. -/
theorem card_strictPairs_of_card_le_three {N : ℕ} {V : Finset (Fin N)} (hV : V.card ≤ 3) :
    ((V ×ˢ V).filter fun p : Fin N × Fin N ↦ p.1 < p.2).card ≤ 3 := by
  have h1 : ∀ s : Finset (Fin N),
      2 * ((s ×ˢ s).filter fun p : Fin N × Fin N ↦ p.1 < p.2).card ≤ s.card * (s.card - 1) := by
    intro s
    have hdisj : Disjoint
        ((s ×ˢ s).filter fun p : Fin N × Fin N ↦ p.1 < p.2)
        ((s ×ˢ s).filter fun p : Fin N × Fin N ↦ p.2 < p.1) := by
      rw [Finset.disjoint_filter]
      intro p _ hlt hgt; exact lt_asymm hlt hgt
    have hswap : ((s ×ˢ s).filter fun p : Fin N × Fin N ↦ p.2 < p.1).card =
        ((s ×ˢ s).filter fun p : Fin N × Fin N ↦ p.1 < p.2).card := by
      refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · intro p₁ _ p₂ _ h; exact Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)
      · intro q hq; refine ⟨(q.2, q.1), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
        exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
    have hunion : ((s ×ˢ s).filter fun p : Fin N × Fin N ↦ p.1 < p.2) ∪
        ((s ×ˢ s).filter fun p : Fin N × Fin N ↦ p.2 < p.1) =
        (s ×ˢ s).filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2 := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro (⟨hp, hlt⟩ | ⟨hp, hgt⟩)
        · exact ⟨hp, ne_of_lt hlt⟩
        · exact ⟨hp, ne_of_gt hgt⟩
      · rintro ⟨hp, hne⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hp, hlt⟩
        · exact Or.inr ⟨hp, hgt⟩
    have hcard_ne : ((s ×ˢ s).filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2).card + s.card =
        s.card * s.card := by
      have hdiag : ((s ×ˢ s).filter fun p : Fin N × Fin N ↦ p.1 = p.2).card = s.card := by
        refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp; exact hp.1.1
        · intro p₁ hp₁ p₂ hp₂ h
          simp only [Finset.mem_filter] at hp₁ hp₂
          exact Prod.ext h (hp₁.2.symm.trans (h.trans hp₂.2))
        · intro a ha; exact ⟨(a, a), by simp [ha], rfl⟩
      have hpart := Finset.card_filter_add_card_filter_not
        (s := s ×ˢ s) (p := fun p : Fin N × Fin N ↦ p.1 ≠ p.2)
      simp only [not_not, Finset.card_product] at hpart
      rw [hdiag] at hpart
      exact hpart
    have h2 : 2 * ((s ×ˢ s).filter fun p : Fin N × Fin N ↦ p.1 < p.2).card =
        ((s ×ˢ s).filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2).card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj, hswap, two_mul]
    rw [h2]
    rcases Nat.eq_zero_or_pos s.card with h0 | hpos
    · rw [h0] at hcard_ne; omega
    · have : s.card * (s.card - 1) + s.card = s.card * s.card := by
        calc s.card * (s.card - 1) + s.card = s.card * (s.card - 1 + 1) := by ring
          _ = s.card * s.card := by rw [Nat.sub_add_cancel hpos]
      omega
  have := h1 V
  have hle : V.card * (V.card - 1) ≤ 6 := by
    interval_cases h : V.card <;> norm_num
  omega

/-- Any set `E` of at least `4` strictly ordered edges (`e.1 < e.2`) contains `3` distinct edges
spanning at least `4` vertices (i.e., not forming a triangle `K₃`). -/
theorem exists_nonTriangle_triple_of_four_le_card {N : ℕ}
    {E : Finset (Fin N × Fin N)} (hE : ∀ e ∈ E, e.1 < e.2) (hcard : 4 ≤ E.card) :
    ∃ e₁ ∈ E, ∃ e₂ ∈ E, ∃ e₃ ∈ E,
      e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧ 4 ≤ (tripleVerts e₁ e₂ e₃).card := by
  have h1 : E.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨e₁, he₁⟩ := h1
  have h2 : (E.erase e₁).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem he₁]; omega)
  obtain ⟨e₂, he₂'⟩ := h2
  have he₂ : e₂ ∈ E := Finset.mem_of_mem_erase he₂'
  have h12 : e₁ ≠ e₂ := (Finset.ne_of_mem_erase he₂').symm
  have h3 : ((E.erase e₁).erase e₂).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem he₂', Finset.card_erase_of_mem he₁]; omega)
  obtain ⟨e₃, he₃'⟩ := h3
  have he₃ : e₃ ∈ E := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he₃')
  have h23 : e₂ ≠ e₃ := (Finset.ne_of_mem_erase he₃').symm
  have h13 : e₁ ≠ e₃ := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase he₃')).symm
  have h4 : (((E.erase e₁).erase e₂).erase e₃).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem he₃', Finset.card_erase_of_mem he₂',
      Finset.card_erase_of_mem he₁]; omega)
  obtain ⟨e₄, he₄'⟩ := h4
  have he₄ : e₄ ∈ E :=
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he₄'))
  have h34 : e₃ ≠ e₄ := (Finset.ne_of_mem_erase he₄').symm
  have h24 : e₂ ≠ e₄ := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase he₄')).symm
  have h14 : e₁ ≠ e₄ :=
    (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he₄'))).symm
  by_cases hV123 : 4 ≤ (tripleVerts e₁ e₂ e₃).card
  · exact ⟨e₁, he₁, e₂, he₂, e₃, he₃, h12, h13, h23, hV123⟩
  · push Not at hV123
    have hV12_ge3 : 3 ≤ ({e₁.1, e₁.2, e₂.1, e₂.2} : Finset (Fin N)).card := by
      by_contra hlt
      push Not at hlt
      have he1_lt := hE e₁ he₁
      have he2_lt := hE e₂ he₂
      have hpair1 : ({e₁.1, e₁.2} : Finset (Fin N)).card = 2 :=
        Finset.card_pair (ne_of_lt he1_lt)
      have hsub : ({e₁.1, e₁.2} : Finset (Fin N)) ⊆ {e₁.1, e₁.2, e₂.1, e₂.2} := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl <;> simp
      have heq : ({e₁.1, e₁.2} : Finset (Fin N)) = {e₁.1, e₁.2, e₂.1, e₂.2} :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have hm1 : e₂.1 ∈ ({e₁.1, e₁.2} : Finset (Fin N)) := by rw [heq]; simp
      have hm2 : e₂.2 ∈ ({e₁.1, e₁.2} : Finset (Fin N)) := by rw [heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      rcases hm1 with h1a | h1b <;> rcases hm2 with h2a | h2b
      · exact (ne_of_lt he2_lt) (h1a.trans h2a.symm)
      · exact h12 (Prod.ext h1a.symm h2b.symm)
      · exact lt_asymm he1_lt (h2a ▸ h1b ▸ he2_lt)
      · exact (ne_of_lt he2_lt) (h1b.trans h2b.symm)
    have hV12_sub : ({e₁.1, e₁.2, e₂.1, e₂.2} : Finset (Fin N)) ⊆ tripleVerts e₁ e₂ e₃ := by
      intro v hv; simp only [tripleVerts, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with h | h | h | h <;> simp [h]
    have hV12_eq : ({e₁.1, e₁.2, e₂.1, e₂.2} : Finset (Fin N)) = tripleVerts e₁ e₂ e₃ :=
      Finset.eq_of_subset_of_card_le hV12_sub (by omega)
    have he4_out : e₄.1 ∉ tripleVerts e₁ e₂ e₃ ∨ e₄.2 ∉ tripleVerts e₁ e₂ e₃ := by
      by_contra hall
      push Not at hall
      let P := ((tripleVerts e₁ e₂ e₃ ×ˢ tripleVerts e₁ e₂ e₃).filter
        fun p : Fin N × Fin N ↦ p.1 < p.2)
      have hP_le : P.card ≤ 3 := card_strictPairs_of_card_le_three (by omega)
      have hsub4 : ({e₁, e₂, e₃, e₄} : Finset (Fin N × Fin N)) ⊆ P := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        simp only [P, Finset.mem_filter, Finset.mem_product]
        rcases he with rfl | rfl | rfl | rfl
        · exact ⟨⟨by simp [tripleVerts], by simp [tripleVerts]⟩, hE _ he₁⟩
        · exact ⟨⟨by simp [tripleVerts], by simp [tripleVerts]⟩, hE _ he₂⟩
        · exact ⟨⟨by simp [tripleVerts], by simp [tripleVerts]⟩, hE _ he₃⟩
        · exact ⟨⟨hall.1, hall.2⟩, hE _ he₄⟩
      have h4card : ({e₁, e₂, e₃, e₄} : Finset (Fin N × Fin N)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
          Finset.card_insert_of_notMem (by simp [h23, h24]),
          Finset.card_insert_of_notMem (by simp [h34]),
          Finset.card_singleton]
      have := Finset.card_le_card hsub4
      omega
    refine ⟨e₁, he₁, e₂, he₂, e₄, he₄, h12, h14, h24, ?_⟩
    have hV12_sub' : ({e₁.1, e₁.2, e₂.1, e₂.2} : Finset (Fin N)) ⊆ tripleVerts e₁ e₂ e₄ := by
      intro v hv; simp only [tripleVerts, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with h | h | h | h <;> simp [h]
    rcases he4_out with h1out | h2out
    · have h1not : e₄.1 ∉ ({e₁.1, e₁.2, e₂.1, e₂.2} : Finset (Fin N)) := by
        rwa [hV12_eq]
      have hsub_ins : insert e₄.1 ({e₁.1, e₁.2, e₂.1, e₂.2} : Finset (Fin N)) ⊆
          tripleVerts e₁ e₂ e₄ := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · simp [tripleVerts]
        · exact hV12_sub' hv'
      have := Finset.card_le_card hsub_ins
      rw [Finset.card_insert_of_notMem h1not] at this
      omega
    · have h2not : e₄.2 ∉ ({e₁.1, e₁.2, e₂.1, e₂.2} : Finset (Fin N)) := by
        rwa [hV12_eq]
      have hsub_ins : insert e₄.2 ({e₁.1, e₁.2, e₂.1, e₂.2} : Finset (Fin N)) ⊆
          tripleVerts e₁ e₂ e₄ := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · simp [tripleVerts]
        · exact hV12_sub' hv'
      have := Finset.card_le_card hsub_ins
      rw [Finset.card_insert_of_notMem h2not] at this
      omega

/-- Helper: given any 3 distinct edges `e₁, e₂, e₃` (`e_j.1 < e_j.2`) spanning at least `4`
vertices, there exists a vertex coloring `f : tripleVerts e₁ e₂ e₃ → Fin 4` such that for EVERY
single-qubit basis `B`, at least one of the 3 edges has `singleQubitCrossTerm ≤ 99 / 100`. -/
theorem exists_good_labeling_of_nonTriangle {N : ℕ}
    {e₁ e₂ e₃ : Fin N × Fin N}
    (h1 : e₁.1 < e₁.2) (h2 : e₂.1 < e₂.2) (h3 : e₃.1 < e₃.2)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (hV4 : 4 ≤ (tripleVerts e₁ e₂ e₃).card) :
    ∃ f : tripleVerts e₁ e₂ e₃ → Fin 4,
      ∀ B : SingleQubitBasis,
        singleQubitCrossTerm B (f ⟨e₁.1, mem_tripleVerts_fst₁ e₁ e₂ e₃⟩)
          (f ⟨e₁.2, mem_tripleVerts_snd₁ e₁ e₂ e₃⟩) ≤ 99 / 100 ∨
        singleQubitCrossTerm B (f ⟨e₂.1, mem_tripleVerts_fst₂ e₁ e₂ e₃⟩)
          (f ⟨e₂.2, mem_tripleVerts_snd₂ e₁ e₂ e₃⟩) ≤ 99 / 100 ∨
        singleQubitCrossTerm B (f ⟨e₃.1, mem_tripleVerts_fst₃ e₁ e₂ e₃⟩)
          (f ⟨e₃.2, mem_tripleVerts_snd₃ e₁ e₂ e₃⟩) ≤ 99 / 100 := by
  classical
  -- Construct a total coloring `g : Fin N → Fin 4` whose unordered edge labels cover
  -- either `{{0,1}, {0,2}, {0,3}}` (star/matching) or `{{0,1}, {1,2}, {2,3}}` (path P₄).
  suffices ∃ g : Fin N → Fin 4,
      (∀ b : Fin 4, b ≠ 0 →
        ({g e₁.1, g e₁.2} : Finset (Fin 4)) = {0, b} ∨
        ({g e₂.1, g e₂.2} : Finset (Fin 4)) = {0, b} ∨
        ({g e₃.1, g e₃.2} : Finset (Fin 4)) = {0, b}) ∨
      (({g e₁.1, g e₁.2} : Finset (Fin 4)) = {0, 1} ∨
        ({g e₂.1, g e₂.2} : Finset (Fin 4)) = {0, 1} ∨
        ({g e₃.1, g e₃.2} : Finset (Fin 4)) = {0, 1}) ∧
      (({g e₁.1, g e₁.2} : Finset (Fin 4)) = {1, 2} ∨
        ({g e₂.1, g e₂.2} : Finset (Fin 4)) = {1, 2} ∨
        ({g e₃.1, g e₃.2} : Finset (Fin 4)) = {1, 2}) ∧
      (({g e₁.1, g e₁.2} : Finset (Fin 4)) = {2, 3} ∨
        ({g e₂.1, g e₂.2} : Finset (Fin 4)) = {2, 3} ∨
        ({g e₃.1, g e₃.2} : Finset (Fin 4)) = {2, 3}) by
    obtain ⟨g, hcov⟩ := this
    refine ⟨fun v ↦ g v.1, fun B ↦ ?_⟩
    have hpair_eq : ∀ {a b x y : Fin 4},
        ({x, y} : Finset (Fin 4)) = {a, b} → a ≠ b →
        singleQubitCrossTerm B x y = singleQubitCrossTerm B a b := by
      intro a b x y hxy hab
      have hx : x ∈ ({a, b} : Finset (Fin 4)) := by rw [← hxy]; simp
      have hy : y ∈ ({a, b} : Finset (Fin 4)) := by rw [← hxy]; simp
      have ha : a ∈ ({x, y} : Finset (Fin 4)) := by rw [hxy]; simp
      have hb : b ∈ ({x, y} : Finset (Fin 4)) := by rw [hxy]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ha hb
      rcases hx with hxa | hxb <;> rcases hy with hya | hyb
      · rcases hb with h | h
        · exact (hab (h.trans hxa).symm).elim
        · exact (hab (h.trans hya).symm).elim
      · rw [hxa, hyb]
      · rw [hxb, hya]; exact singleQubitCrossTerm_symm B b a
      · rcases ha with h | h
        · exact (hab (h.trans hxb)).elim
        · exact (hab (h.trans hyb)).elim
    rcases hcov with hstar | ⟨hp01, hp12, hp23⟩
    · obtain ⟨b, hb0, hbd⟩ := sicPOVM_uncertainty_one_particle B
      rcases hstar b hb0 with h | h | h
      · exact Or.inl (by rw [hpair_eq h hb0.symm]; exact hbd)
      · exact Or.inr (Or.inl (by rw [hpair_eq h hb0.symm]; exact hbd))
      · exact Or.inr (Or.inr (by rw [hpair_eq h hb0.symm]; exact hbd))
    · rcases sicPOVM_uncertainty_path4 B with hbd | hbd | hbd
      · rcases hp01 with h | h | h
        · exact Or.inl (by rw [hpair_eq h (by decide)]; exact hbd)
        · exact Or.inr (Or.inl (by rw [hpair_eq h (by decide)]; exact hbd))
        · exact Or.inr (Or.inr (by rw [hpair_eq h (by decide)]; exact hbd))
      · rcases hp12 with h | h | h
        · exact Or.inl (by rw [hpair_eq h (by decide)]; exact hbd)
        · exact Or.inr (Or.inl (by rw [hpair_eq h (by decide)]; exact hbd))
        · exact Or.inr (Or.inr (by rw [hpair_eq h (by decide)]; exact hbd))
      · rcases hp23 with h | h | h
        · exact Or.inl (by rw [hpair_eq h (by decide)]; exact hbd)
        · exact Or.inr (Or.inl (by rw [hpair_eq h (by decide)]; exact hbd))
        · exact Or.inr (Or.inr (by rw [hpair_eq h (by decide)]; exact hbd))
  -- Helper: check if an edge `{a, b}` shares a vertex with another.
  have hmem_pair : ∀ (e : Fin N × Fin N) (v : Fin N),
      e.1 < e.2 → (v = e.1 ∨ v = e.2) →
      ∃ u : Fin N, u ≠ v ∧ ({e.1, e.2} : Finset (Fin N)) = {v, u} := by
    intro e v hlt hv
    rcases hv with rfl | rfl
    · exact ⟨e.2, ne_of_gt hlt, rfl⟩
    · exact ⟨e.1, ne_of_lt hlt, Finset.pair_comm e.1 e.2⟩
  have hpair_ne : ∀ {e e' : Fin N × Fin N},
      e.1 < e.2 → e'.1 < e'.2 → e ≠ e' →
      ({e.1, e.2} : Finset (Fin N)) ≠ {e'.1, e'.2} := by
    intro e e' he he' hne heq
    have hm1 : e.1 ∈ ({e'.1, e'.2} : Finset (Fin N)) := by rw [← heq]; simp
    have hm2 : e.2 ∈ ({e'.1, e'.2} : Finset (Fin N)) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    rcases hm1 with h1a | h1b <;> rcases hm2 with h2a | h2b
    · exact (ne_of_lt he) (h1a.trans h2a.symm)
    · exact hne (Prod.ext h1a h2b)
    · exact lt_asymm he' (h2a ▸ h1b ▸ he)
    · exact (ne_of_lt he) (h1b.trans h2b.symm)
  -- Helper: if 3 edges have `{u₁, w₁}, {u₂, w₂}, {u₃, w₃}` covering a star or matching or K12+K2
  -- with distinct non-zero labels, handle by checking vertex coincidences.
  let P₁ : Finset (Fin N) := {e₁.1, e₁.2}
  let P₂ : Finset (Fin N) := {e₂.1, e₂.2}
  let P₃ : Finset (Fin N) := {e₃.1, e₃.2}
  -- Helper: given a star center `v` in all 3 edges:
  have hstar_case : ∀ v : Fin N, v ∈ P₁ → v ∈ P₂ → v ∈ P₃ →
      ∃ g : Fin N → Fin 4, ∀ b : Fin 4, b ≠ 0 →
        ({g e₁.1, g e₁.2} : Finset (Fin 4)) = {0, b} ∨
        ({g e₂.1, g e₂.2} : Finset (Fin 4)) = {0, b} ∨
        ({g e₃.1, g e₃.2} : Finset (Fin 4)) = {0, b} := by
    intro v hv1 hv2 hv3
    simp only [P₁, P₂, P₃, Finset.mem_insert, Finset.mem_singleton] at hv1 hv2 hv3
    obtain ⟨u₁, hu1, hP1⟩ := hmem_pair e₁ v h1 hv1
    obtain ⟨u₂, hu2, hP2⟩ := hmem_pair e₂ v h2 hv2
    obtain ⟨u₃, hu3, hP3⟩ := hmem_pair e₃ v h3 hv3
    have hu12 : u₁ ≠ u₂ := fun h ↦ hpair_ne h1 h2 h12 (hP1.trans (h ▸ hP2.symm))
    have hu13 : u₁ ≠ u₃ := fun h ↦ hpair_ne h1 h3 h13 (hP1.trans (h ▸ hP3.symm))
    have hu23 : u₂ ≠ u₃ := fun h ↦ hpair_ne h2 h3 h23 (hP2.trans (h ▸ hP3.symm))
    let g : Fin N → Fin 4 := fun x ↦
      if x = u₁ then 1 else if x = u₂ then 2 else if x = u₃ then 3 else 0
    have hge : ∀ (e : Fin N × Fin N) (u : Fin N),
        ({e.1, e.2} : Finset (Fin N)) = {v, u} →
        ({g e.1, g e.2} : Finset (Fin 4)) = {g v, g u} := by
      intro e u hP
      have := congr_arg (Finset.image g) hP
      simpa using this
    refine ⟨g, fun b hb ↦ ?_⟩
    have hgv : g v = 0 := by simp [g, hu1.symm, hu2.symm, hu3.symm]
    have hgu1 : g u₁ = 1 := by simp [g]
    have hgu2 : g u₂ = 2 := by simp [g, hu12.symm]
    have hgu3 : g u₃ = 3 := by simp [g, hu13.symm, hu23.symm]
    fin_cases b
    · exact (hb rfl).elim
    · exact Or.inl (by rw [hge e₁ u₁ hP1, hgv, hgu1]; rfl)
    · exact Or.inr (Or.inl (by rw [hge e₂ u₂ hP2, hgv, hgu2]; rfl))
    · exact Or.inr (Or.inr (by rw [hge e₃ u₃ hP3, hgv, hgu3]; rfl))
  -- Helper: adjacent edges `a, b` sharing `v` and third edge `c` not containing `v`.
  have hadj_case : ∀ (a b c : Fin N × Fin N),
      a.1 < a.2 → b.1 < b.2 → c.1 < c.2 →
      a ≠ b → a ≠ c → b ≠ c →
      4 ≤ (tripleVerts a b c).card →
      ∀ v : Fin N, v ∈ ({a.1, a.2} : Finset (Fin N)) → v ∈ ({b.1, b.2} : Finset (Fin N)) →
      v ∉ ({c.1, c.2} : Finset (Fin N)) →
      ∃ g : Fin N → Fin 4,
        (∀ x : Fin 4, x ≠ 0 →
          ({g a.1, g a.2} : Finset (Fin 4)) = {0, x} ∨
          ({g b.1, g b.2} : Finset (Fin 4)) = {0, x} ∨
          ({g c.1, g c.2} : Finset (Fin 4)) = {0, x}) ∨
        (({g a.1, g a.2} : Finset (Fin 4)) = {0, 1} ∨
          ({g b.1, g b.2} : Finset (Fin 4)) = {0, 1} ∨
          ({g c.1, g c.2} : Finset (Fin 4)) = {0, 1}) ∧
        (({g a.1, g a.2} : Finset (Fin 4)) = {1, 2} ∨
          ({g b.1, g b.2} : Finset (Fin 4)) = {1, 2} ∨
          ({g c.1, g c.2} : Finset (Fin 4)) = {1, 2}) ∧
        (({g a.1, g a.2} : Finset (Fin 4)) = {2, 3} ∨
          ({g b.1, g b.2} : Finset (Fin 4)) = {2, 3} ∨
          ({g c.1, g c.2} : Finset (Fin 4)) = {2, 3}) := by
    intro a b c ha hb hc hab hac hbc hV v hva hvb hvc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hva hvb
    obtain ⟨u₁, hu1, hPa⟩ := hmem_pair a v ha hva
    obtain ⟨u₂, hu2, hPb⟩ := hmem_pair b v hb hvb
    have hu12 : u₁ ≠ u₂ := fun h ↦ hpair_ne ha hb hab (hPa.trans (h ▸ hPb.symm))
    have hge : ∀ (g : Fin N → Fin 4) (e : Fin N × Fin N) (x y : Fin N),
        ({e.1, e.2} : Finset (Fin N)) = {x, y} →
        ({g e.1, g e.2} : Finset (Fin 4)) = {g x, g y} := by
      intro g e x y hP; simpa using congr_arg (Finset.image g) hP
    by_cases hcu1 : u₁ ∈ ({c.1, c.2} : Finset (Fin N))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hcu1
      obtain ⟨w, hwu1, hPc⟩ := hmem_pair c u₁ hc hcu1
      have hwv : w ≠ v := fun h ↦ hvc (by rw [hPc, h]; simp)
      have hwu2 : w ≠ u₂ := by
        intro h
        have hsub : tripleVerts a b c ⊆ {v, u₁, u₂} := by
          intro z hz
          have hz3 : z ∈ ({a.1, a.2} : Finset (Fin N)) ∨ z ∈ ({b.1, b.2} : Finset (Fin N)) ∨
              z ∈ ({c.1, c.2} : Finset (Fin N)) := by
            simp only [tripleVerts, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            rcases hz with h' | h' | h' | h' | h' | h' <;> simp [h']
          rw [hPa, hPb, hPc, h] at hz3
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz3 ⊢
          rcases hz3 with (h' | h') | (h' | h') | (h' | h') <;> simp [h']
        have hcard3 : ({v, u₁, u₂} : Finset (Fin N)).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans
            (by linarith [Finset.card_insert_le u₁ {u₂}, Finset.card_singleton u₂])
        have := Finset.card_le_card hsub
        omega
      -- Path u₂ - v - u₁ - w
      let g : Fin N → Fin 4 := fun x ↦
        if x = u₂ then 0 else if x = v then 1 else if x = u₁ then 2 else 3
      refine ⟨g, Or.inr ⟨?_, ?_, ?_⟩⟩
      · exact Or.inr (Or.inl (by
          rw [hge g b v u₂ hPb]
          simp [g, hu2.symm, Finset.pair_comm]))
      · exact Or.inl (by
          rw [hge g a v u₁ hPa]
          simp [g, hu1, hu2.symm, hu12])
      · exact Or.inr (Or.inr (by
          rw [hge g c u₁ w hPc]
          simp [g, hu1, hu12, hwu2, hwv, hwu1]))
    · by_cases hcu2 : u₂ ∈ ({c.1, c.2} : Finset (Fin N))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hcu2
        obtain ⟨w, hwu2, hPc⟩ := hmem_pair c u₂ hc hcu2
        have hwv : w ≠ v := fun h ↦ hvc (by rw [hPc, h]; simp)
        have hwu1 : w ≠ u₁ := fun h ↦ hcu1 (by rw [hPc, h]; simp)
        -- Path u₁ - v - u₂ - w
        let g : Fin N → Fin 4 := fun x ↦
          if x = u₁ then 0 else if x = v then 1 else if x = u₂ then 2 else 3
        refine ⟨g, Or.inr ⟨?_, ?_, ?_⟩⟩
        · exact Or.inl (by
            rw [hge g a v u₁ hPa]
            simp [g, hu1.symm, Finset.pair_comm])
        · exact Or.inr (Or.inl (by
            rw [hge g b v u₂ hPb]
            simp [g, hu2, hu1.symm, hu12.symm]))
        · exact Or.inr (Or.inr (by
            rw [hge g c u₂ w hPc]
            simp [g, hu2, hu12.symm, hwu1, hwv, hwu2]))
      · -- `c` is disjoint from `{v, u₁, u₂}`: K_{1,2} + K_2
        have hc1_ne_v : c.1 ≠ v := fun h ↦ hvc (by simp [h])
        have hc2_ne_v : c.2 ≠ v := fun h ↦ hvc (by simp [h])
        have hc1_ne_u1 : c.1 ≠ u₁ := fun h ↦ hcu1 (by simp [h])
        have hc2_ne_u1 : c.2 ≠ u₁ := fun h ↦ hcu1 (by simp [h])
        have hc1_ne_u2 : c.1 ≠ u₂ := fun h ↦ hcu2 (by simp [h])
        have hc2_ne_u2 : c.2 ≠ u₂ := fun h ↦ hcu2 (by simp [h])
        have hc12 : c.1 ≠ c.2 := ne_of_lt hc
        let g : Fin N → Fin 4 := fun x ↦
          if x = u₁ then 1 else if x = u₂ then 2 else if x = c.2 then 3 else 0
        refine ⟨g, Or.inl fun x hx ↦ ?_⟩
        fin_cases x
        · exact (hx rfl).elim
        · exact Or.inl (by
            rw [hge g a v u₁ hPa]; simp [g, hu1.symm, hu2.symm, hc2_ne_v.symm])
        · exact Or.inr (Or.inl (by
            rw [hge g b v u₂ hPb]; simp [g, hu1.symm, hu2.symm, hc2_ne_v.symm, hu12.symm]))
        · exact Or.inr (Or.inr (by
            simp [g, hc1_ne_u1, hc1_ne_u2, hc12, hc2_ne_u1, hc2_ne_u2]))
  -- Main dispatch: star, or adjacent pair (one of 3 pairs), or 3 disjoint edges!
  by_cases hstar : ∃ v : Fin N, v ∈ P₁ ∧ v ∈ P₂ ∧ v ∈ P₃
  · obtain ⟨v, hv1, hv2, hv3⟩ := hstar
    obtain ⟨g, hg⟩ := hstar_case v hv1 hv2 hv3
    exact ⟨g, Or.inl hg⟩
  · push Not at hstar
    by_cases h12_adj : ∃ v : Fin N, v ∈ P₁ ∧ v ∈ P₂
    · obtain ⟨v, hv1, hv2⟩ := h12_adj
      exact hadj_case e₁ e₂ e₃ h1 h2 h3 h12 h13 h23 hV4 v hv1 hv2 (hstar v hv1 hv2)
    · by_cases h13_adj : ∃ v : Fin N, v ∈ P₁ ∧ v ∈ P₃
      · obtain ⟨v, hv1, hv3⟩ := h13_adj
        have hV' : 4 ≤ (tripleVerts e₁ e₃ e₂).card := by
          have : tripleVerts e₁ e₃ e₂ = tripleVerts e₁ e₂ e₃ := by
            ext z; simp only [tripleVerts, Finset.mem_insert, Finset.mem_singleton]
            constructor <;> (rintro (h | h | h | h | h | h) <;> simp [h])
          rwa [this]
        have hv2 : v ∉ P₂ := fun h ↦ hstar v hv1 h hv3
        obtain ⟨g, hg⟩ := hadj_case e₁ e₃ e₂ h1 h3 h2 h13 h12 h23.symm hV' v hv1 hv3 hv2
        refine ⟨g, ?_⟩
        have hperm : ∀ {P Q R : Prop}, (P ∨ R ∨ Q) → (P ∨ Q ∨ R) := by
          intro _ _ _ h; rcases h with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl h)
        rcases hg with hs | ⟨hp1, hp2, hp3⟩
        · exact Or.inl fun b hb ↦ hperm (hs b hb)
        · exact Or.inr ⟨hperm hp1, hperm hp2, hperm hp3⟩
      · by_cases h23_adj : ∃ v : Fin N, v ∈ P₂ ∧ v ∈ P₃
        · obtain ⟨v, hv2, hv3⟩ := h23_adj
          have hV' : 4 ≤ (tripleVerts e₂ e₃ e₁).card := by
            have : tripleVerts e₂ e₃ e₁ = tripleVerts e₁ e₂ e₃ := by
              ext z; simp only [tripleVerts, Finset.mem_insert, Finset.mem_singleton]
              constructor <;> (rintro (h | h | h | h | h | h) <;> simp [h])
            rwa [this]
          have hv1 : v ∉ P₁ := fun h ↦ hstar v h hv2 hv3
          obtain ⟨g, hg⟩ := hadj_case e₂ e₃ e₁ h2 h3 h1 h23 h12.symm h13.symm hV' v hv2 hv3 hv1
          refine ⟨g, ?_⟩
          have hperm : ∀ {P Q R : Prop}, (Q ∨ R ∨ P) → (P ∨ Q ∨ R) := by
            intro _ _ _ h; rcases h with h | h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
            · exact Or.inl h
          rcases hg with hs | ⟨hp1, hp2, hp3⟩
          · exact Or.inl fun b hb ↦ hperm (hs b hb)
          · exact Or.inr ⟨hperm hp1, hperm hp2, hperm hp3⟩
        · -- Matching `3 K₂`: all 6 endpoints are pairwise distinct!
          push Not at h12_adj h13_adj h23_adj
          have he12 : e₁.1 ≠ e₁.2 := ne_of_lt h1
          have he22 : e₂.1 ≠ e₂.2 := ne_of_lt h2
          have he32 : e₃.1 ≠ e₃.2 := ne_of_lt h3
          have hd12_11 : e₁.1 ≠ e₂.1 := fun h ↦ h12_adj e₁.1 (by simp [P₁]) (by simp [P₂, h])
          have hd12_12 : e₁.1 ≠ e₂.2 := fun h ↦ h12_adj e₁.1 (by simp [P₁]) (by simp [P₂, h])
          have hd12_21 : e₁.2 ≠ e₂.1 := fun h ↦ h12_adj e₁.2 (by simp [P₁]) (by simp [P₂, h])
          have hd12_22 : e₁.2 ≠ e₂.2 := fun h ↦ h12_adj e₁.2 (by simp [P₁]) (by simp [P₂, h])
          have hd13_11 : e₁.1 ≠ e₃.1 := fun h ↦ h13_adj e₁.1 (by simp [P₁]) (by simp [P₃, h])
          have hd13_12 : e₁.1 ≠ e₃.2 := fun h ↦ h13_adj e₁.1 (by simp [P₁]) (by simp [P₃, h])
          have hd13_21 : e₁.2 ≠ e₃.1 := fun h ↦ h13_adj e₁.2 (by simp [P₁]) (by simp [P₃, h])
          have hd13_22 : e₁.2 ≠ e₃.2 := fun h ↦ h13_adj e₁.2 (by simp [P₁]) (by simp [P₃, h])
          have hd23_11 : e₂.1 ≠ e₃.1 := fun h ↦ h23_adj e₂.1 (by simp [P₂]) (by simp [P₃, h])
          have hd23_12 : e₂.1 ≠ e₃.2 := fun h ↦ h23_adj e₂.1 (by simp [P₂]) (by simp [P₃, h])
          have hd23_21 : e₂.2 ≠ e₃.1 := fun h ↦ h23_adj e₂.2 (by simp [P₂]) (by simp [P₃, h])
          have hd23_22 : e₂.2 ≠ e₃.2 := fun h ↦ h23_adj e₂.2 (by simp [P₂]) (by simp [P₃, h])
          let g : Fin N → Fin 4 := fun x ↦
            if x = e₁.2 then 1 else if x = e₂.2 then 2 else if x = e₃.2 then 3 else 0
          refine ⟨g, Or.inl fun b hb ↦ ?_⟩
          fin_cases b
          · exact (hb rfl).elim
          · exact Or.inl (by simp [g, he12, hd12_12, hd13_12])
          · exact Or.inr (Or.inl (by simp [g, hd12_21.symm, he22, hd23_12, hd12_22.symm]))
          · exact Or.inr (Or.inr (by
              simp [g, hd13_21.symm, hd23_21.symm, he32, hd13_22.symm, hd23_22.symm]))

/-- Triangle cross-term bound: for any 3-element set `T` of unit vectors `ψ : ι → Qubits n` and
any orthonormal basis `L`, the sum of off-diagonal cross terms on `T` satisfies
`∑_x ‖∑_{s ≠ t ∈ T} ⟨L x | ψ s⟩ ⟨ψ t | L x⟩‖ ≤ 4 + (1/3) ∑_{s ≠ t ∈ T} ‖⟨ψ t | ψ s⟩‖`. -/
theorem triangle_cross_term_le {n N : ℕ}
    (L : OrthonormalBasis (Fin n → Bool) ℂ (Qubits n))
    (ψ : Fin N → Qubits n) (hψ : ∀ s, ‖ψ s‖ = 1)
    (T : Finset (Fin N)) (hT : T.card = 3) :
    ∑ x : Fin n → Bool,
      ‖∑ s ∈ T, ∑ t ∈ T.erase s, inner ℂ (L x) (ψ s) * inner ℂ (ψ t) (L x)‖ ≤
      4 + (1 / 3 : ℝ) * ∑ s ∈ T, ∑ t ∈ T.erase s, ‖inner ℂ (ψ t) (ψ s)‖ := by
  let A (x : Fin n → Bool) : ℝ := ‖∑ s ∈ T, inner ℂ (L x) (ψ s)‖ ^ 2
  let B (x : Fin n → Bool) : ℝ := ∑ s ∈ T, ‖inner ℂ (L x) (ψ s)‖ ^ 2
  let F (x : Fin n → Bool) : ℂ :=
    ∑ s ∈ T, ∑ t ∈ T.erase s, inner ℂ (L x) (ψ s) * inner ℂ (ψ t) (L x)
  have hF_eq : ∀ x : Fin n → Bool, F x = Complex.ofReal (A x - B x) := by
    intro x
    have hA : Complex.ofReal (A x) =
        (∑ s ∈ T, inner ℂ (L x) (ψ s)) * (∑ t ∈ T, inner ℂ (ψ t) (L x)) := by
      have hconj : star (∑ t ∈ T, inner ℂ (L x) (ψ t)) = ∑ t ∈ T, inner ℂ (ψ t) (L x) := by
        rw [star_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        exact inner_conj_symm (ψ t) (L x)
      rw [← hconj, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    have hB : Complex.ofReal (B x) =
        ∑ s ∈ T, inner ℂ (L x) (ψ s) * inner ℂ (ψ s) (L x) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← inner_conj_symm (ψ s) (L x), Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    have hsplit : (∑ s ∈ T, inner ℂ (L x) (ψ s)) * (∑ t ∈ T, inner ℂ (ψ t) (L x)) =
        (∑ s ∈ T, inner ℂ (L x) (ψ s) * inner ℂ (ψ s) (L x)) + F x := by
      rw [Finset.sum_mul_sum]
      have hterm : ∀ s ∈ T,
          ∑ t ∈ T, inner ℂ (L x) (ψ s) * inner ℂ (ψ t) (L x) =
            inner ℂ (L x) (ψ s) * inner ℂ (ψ s) (L x) +
            ∑ t ∈ T.erase s, inner ℂ (L x) (ψ s) * inner ℂ (ψ t) (L x) :=
        fun s hs ↦ (Finset.add_sum_erase _ _ hs).symm
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    rw [Complex.ofReal_sub, hA, hB, hsplit, add_sub_cancel_left]
  have hnorm_F : ∀ x : Fin n → Bool, ‖F x‖ = |A x - B x| := by
    intro x; rw [hF_eq x, Complex.norm_real, Real.norm_eq_abs]
  have hAle3B : ∀ x : Fin n → Bool, A x ≤ 3 * B x := by
    intro x
    have h1 : ‖∑ s ∈ T, inner ℂ (L x) (ψ s)‖ ≤ ∑ s ∈ T, ‖inner ℂ (L x) (ψ s)‖ :=
      norm_sum_le _ _
    have h2 : (∑ s ∈ T, ‖inner ℂ (L x) (ψ s)‖) ^ 2 ≤ (T.card : ℝ) * B x :=
      sq_sum_le_card_mul_sum_sq
    rw [hT] at h2
    calc A x ≤ (∑ s ∈ T, ‖inner ℂ (L x) (ψ s)‖) ^ 2 := by
            exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ 3 * B x := by exact_mod_cast h2
  have hpt : ∀ x : Fin n → Bool, 3 * |A x - B x| ≤ 4 * B x + (A x - B x) := by
    intro x
    have hAnn : 0 ≤ A x := sq_nonneg _
    have h3B := hAle3B x
    rcases le_or_gt (B x) (A x) with hge | hlt
    · rw [abs_of_nonneg (sub_nonneg.mpr hge)]; linarith
    · rw [abs_of_neg (sub_neg.mpr hlt)]; linarith
  have hsumB : ∑ x : Fin n → Bool, B x = 3 := by
    dsimp [B]
    rw [Finset.sum_comm]
    have hterm : ∀ s ∈ T, ∑ x : Fin n → Bool, ‖inner ℂ (L x) (ψ s)‖ ^ 2 = 1 := by
      intro s _
      rw [L.sum_sq_norm_inner_right (ψ s), hψ s, one_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hT, nsmul_eq_mul, mul_one]
    norm_num
  have hsum_diff : ∑ x : Fin n → Bool, (A x - B x) ≤
      ∑ s ∈ T, ∑ t ∈ T.erase s, ‖inner ℂ (ψ t) (ψ s)‖ := by
    have hre_eq : ∀ x : Fin n → Bool, A x - B x = (F x).re := by
      intro x; rw [hF_eq x, Complex.ofReal_re]
    simp_rw [hre_eq]
    rw [← Complex.re_sum]
    have hsumF : ∑ x : Fin n → Bool, F x =
        ∑ s ∈ T, ∑ t ∈ T.erase s, inner ℂ (ψ t) (ψ s) := by
      dsimp [F]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hparse := L.sum_inner_mul_inner (ψ t) (ψ s)
      rw [← hparse]
      refine Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    rw [hsumF, Complex.re_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [Complex.re_sum]
    exact Finset.sum_le_sum fun t _ ↦ Complex.re_le_norm _
  have h3sum : 3 * ∑ x : Fin n → Bool, ‖F x‖ ≤
      12 + ∑ s ∈ T, ∑ t ∈ T.erase s, ‖inner ℂ (ψ t) (ψ s)‖ := by
    calc 3 * ∑ x : Fin n → Bool, ‖F x‖
        = ∑ x : Fin n → Bool, 3 * |A x - B x| := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by rw [hnorm_F x]
      _ ≤ ∑ x : Fin n → Bool, (4 * B x + (A x - B x)) := Finset.sum_le_sum fun x _ ↦ hpt x
      _ = 4 * (∑ x : Fin n → Bool, B x) + ∑ x : Fin n → Bool, (A x - B x) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 4 * 3 + ∑ s ∈ T, ∑ t ∈ T.erase s, ‖inner ℂ (ψ t) (ψ s)‖ := by
            rw [hsumB]; linarith
      _ = 12 + ∑ s ∈ T, ∑ t ∈ T.erase s, ‖inner ℂ (ψ t) (ψ s)‖ := by ring
  linarith


end Papers.arxiv_2506_11355
