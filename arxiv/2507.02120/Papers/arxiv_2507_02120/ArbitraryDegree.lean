module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Bertsimas, Dick den Hertog,
   Thodoris Koukouvinos, "A novel exact approach to polynomial optimization", arXiv:2507.02120,
   https://arxiv.org/abs/2507.02120v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Multiset.Basic
public import Papers.arxiv_2507_02120.Defs

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Convex.Deriv

/-!
# Arbitrary-Degree SLC Decompositions

Formalization of Section 4.1 and Appendix B of Dimitris Bertsimas, Dick den Hertog, and Thodoris
Koukouvinos, *"A novel exact approach to polynomial optimization"* (`arXiv:2507.02120`), proved
under standard Lean axioms:

1. **Section 4.1, Theorem 6 (`\label{thm:exists_degree_arb}`)**:
   `exists_slc_decomp_arbitrary_degree` decomposes any polynomial `p : MvPolynomial (Fin n) ℝ` of
   total degree `≤ d` (`3 ≤ d`) as a sum of multiset basis products
   `multisetBasisFactor I J x = (I.map x).prod * (J.map fun j ↦ 1 - x j).prod`
   (`I.card + J.card ≤ d - 2`) times convex quadratics `quadEval (P I J) (r I J) (w I J)`.
   Multisets are used instead of set-valued index pairs so repeated factors such as $x_i^d$ are
   represented faithfully.
2. **Appendix B, Theorem 8 (`\label{thm:arb_degree_first}`)**:
   `exists_first_type_slc_decomp_arbitrary_degree` constructs degree-`≤ d - 1` polynomials
   `p₁ i, q₁ i` convex on `[0, 1]^n` satisfying
   $\sum_i x_i p_1^i(x) + \sum_i (1 - x_i) q_1^i(x) = p(x)$ for `1 ≤ n` and `3 ≤ d`.

## Main declarations

- `Papers.«arxiv-2507.02120».multisetBasisFactor`,
  `Papers.«arxiv-2507.02120».multisetsCardLE`,
  `Papers.«arxiv-2507.02120».multisetIndexPairsLE`,
  `Papers.«arxiv-2507.02120».exists_slc_decomp_arbitrary_degree`.
- `Papers.«arxiv-2507.02120».exists_first_type_slc_decomp_arbitrary_degree`.

## Source correspondence

- `RPT_paper1.tex`, Section 4.1 (`\label{thm:exists_degree_arb}`)
  and Appendix B (`\label{thm:arb_degree_first}`).
-/

public section

namespace Papers.arxiv_2507_02120

open Matrix

/-! ### Section 4.1: Arbitrary-degree SLC decomposition with convex quadratics -/

/-- Multiset basis factor $f_{I,J}(x) = \prod_{i \in I} x_i \prod_{j \in J} (1 - x_j)$ with
multiplicity, generalizing `\eqref{eq:function_definition_f}` so pure powers $x_i^d$ are
covered. -/
def multisetBasisFactor {n : ℕ} (I J : Multiset (Fin n)) (x : Fin n → ℝ) : ℝ :=
  (I.map x).prod * (J.map fun j ↦ 1 - x j).prod

/-- Definitional expansion of `multisetBasisFactor`. -/
lemma multisetBasisFactor_def {n : ℕ} (I J : Multiset (Fin n)) (x : Fin n → ℝ) :
    multisetBasisFactor I J x = (I.map x).prod * (J.map fun j ↦ 1 - x j).prod := by
  unfold multisetBasisFactor; rfl

/-- Evaluating `multisetBasisFactor` at empty multisets gives `1`. -/
lemma multisetBasisFactor_zero_zero {n : ℕ} (x : Fin n → ℝ) :
    multisetBasisFactor (0 : Multiset (Fin n)) 0 x = 1 := by
  simp [multisetBasisFactor_def]

/-- Consing an element onto the first multiset multiplies `multisetBasisFactor _ 0 x` by `x a`. -/
lemma multisetBasisFactor_cons_zero {n : ℕ} (a : Fin n) (I : Multiset (Fin n))
    (x : Fin n → ℝ) :
    multisetBasisFactor (a ::ₘ I) 0 x = x a * multisetBasisFactor I 0 x := by
  simp [multisetBasisFactor_def]

/-- Evaluating `multisetBasisFactor` at `(0, {a})` gives `1 - x a`. -/
@[simp] lemma multisetBasisFactor_zero_singleton {n : ℕ} (a : Fin n) (x : Fin n → ℝ) :
    multisetBasisFactor (0 : Multiset (Fin n)) ({a} : Multiset (Fin n)) x = 1 - x a := by
  simp [multisetBasisFactor_def]

/-- Simplification of `multisetBasisFactor` when the second multiset is empty. -/
@[simp] lemma multisetBasisFactor_right_zero {n : ℕ} (I : Multiset (Fin n)) (x : Fin n → ℝ) :
    multisetBasisFactor I 0 x = (I.map x).prod := by
  simp [multisetBasisFactor_def]

/-- Finite set of all multisets on `Fin n` with cardinality at most `k`. -/
def multisetsCardLE (n k : ℕ) : Finset (Multiset (Fin n)) :=
  (Finset.range (k + 1)).biUnion fun m ↦
    (Finset.univ : Finset (Fin m → Fin n)).image fun f ↦
      (Finset.univ : Finset (Fin m)).val.map f

/-- Definitional expansion of `multisetsCardLE`. -/
lemma multisetsCardLE_def (n k : ℕ) :
    multisetsCardLE n k =
      (Finset.range (k + 1)).biUnion fun m ↦
        (Finset.univ : Finset (Fin m → Fin n)).image fun f ↦
          (Finset.univ : Finset (Fin m)).val.map f := by
  unfold multisetsCardLE; rfl

/-- Finite set of all multiset index pairs `(I, J)` on `Fin n` with `I.card + J.card ≤ k`. -/
def multisetIndexPairsLE (n k : ℕ) : Finset (Multiset (Fin n) × Multiset (Fin n)) :=
  (multisetsCardLE n k ×ˢ multisetsCardLE n k).filter fun pIJ ↦ pIJ.1.card + pIJ.2.card ≤ k

/-- Definitional expansion of `multisetIndexPairsLE`. -/
lemma multisetIndexPairsLE_def (n k : ℕ) :
    multisetIndexPairsLE n k =
      (multisetsCardLE n k ×ˢ multisetsCardLE n k).filter fun pIJ ↦
        pIJ.1.card + pIJ.2.card ≤ k := by
  unfold multisetIndexPairsLE; rfl

private lemma mem_multisetsCardLE {n k : ℕ} {I : Multiset (Fin n)} :
    I ∈ multisetsCardLE n k ↔ I.card ≤ k := by
  simp only [multisetsCardLE_def, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨m, hm, f, -, rfl⟩
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]; omega
  · intro hcard
    refine ⟨I.card, Nat.lt_succ_of_le hcard, fun i : Fin I.card ↦ I.toList[i.1], ?_⟩
    have hlist : (List.ofFn fun i : Fin I.card ↦ I.toList[i.1]) = I.toList :=
      List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ by simp
    have hcoe := congr_arg (fun l : List (Fin n) ↦ (l : Multiset (Fin n))) hlist
    simpa [Multiset.coe_toList] using hcoe

/-- Membership characterization for `multisetIndexPairsLE`. -/
lemma mem_multisetIndexPairsLE {n k : ℕ} {pIJ : Multiset (Fin n) × Multiset (Fin n)} :
    pIJ ∈ multisetIndexPairsLE n k ↔ pIJ.1.card + pIJ.2.card ≤ k := by
  simp only [multisetIndexPairsLE_def, Finset.mem_filter, Finset.mem_product, mem_multisetsCardLE]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by omega, by omega⟩, h⟩⟩

private structure QuadAcc (n : ℕ) where
  P : Multiset (Fin n) → Multiset (Fin n) → Matrix (Fin n) (Fin n) ℝ
  r : Multiset (Fin n) → Multiset (Fin n) → Fin n → ℝ
  w : Multiset (Fin n) → Multiset (Fin n) → ℝ

private def QuadAcc.add {n : ℕ} (q₁ q₂ : QuadAcc n) : QuadAcc n :=
  { P := fun I J ↦ q₁.P I J + q₂.P I J,
    r := fun I J ↦ q₁.r I J + q₂.r I J,
    w := fun I J ↦ q₁.w I J + q₂.w I J }

private def QuadAcc.single {n : ℕ} (I₀ J₀ : Multiset (Fin n))
    (P₀ : Matrix (Fin n) (Fin n) ℝ) (r₀ : Fin n → ℝ) (w₀ : ℝ) : QuadAcc n :=
  { P := fun I J ↦ if I = I₀ ∧ J = J₀ then P₀ else 0,
    r := fun I J ↦ if I = I₀ ∧ J = J₀ then r₀ else 0,
    w := fun I J ↦ if I = I₀ ∧ J = J₀ then w₀ else 0 }

private lemma quadAcc_single_sum {n : ℕ} (S : Finset (Multiset (Fin n) × Multiset (Fin n)))
    {I₀ J₀ : Multiset (Fin n)} (hmem : (I₀, J₀) ∈ S)
    (P₀ : Matrix (Fin n) (Fin n) ℝ) (r₀ : Fin n → ℝ) (w₀ : ℝ) (x : Fin n → ℝ) :
    ∑ pIJ ∈ S, multisetBasisFactor pIJ.1 pIJ.2 x *
      quadEval ((QuadAcc.single I₀ J₀ P₀ r₀ w₀).P pIJ.1 pIJ.2)
        ((QuadAcc.single I₀ J₀ P₀ r₀ w₀).r pIJ.1 pIJ.2)
        ((QuadAcc.single I₀ J₀ P₀ r₀ w₀).w pIJ.1 pIJ.2) x =
      multisetBasisFactor I₀ J₀ x * quadEval P₀ r₀ w₀ x := by
  rw [Finset.sum_eq_single (I₀, J₀)]
  · simp [QuadAcc.single]
  · intro pIJ _ hne
    have hnot : ¬ (pIJ.1 = I₀ ∧ pIJ.2 = J₀) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)
    simp [QuadAcc.single, hnot]
  · exact fun hnot ↦ False.elim (hnot hmem)

private lemma quadAcc_add_sum {n : ℕ} (S : Finset (Multiset (Fin n) × Multiset (Fin n)))
    (q₁ q₂ : QuadAcc n) (x : Fin n → ℝ) :
    ∑ pIJ ∈ S, multisetBasisFactor pIJ.1 pIJ.2 x *
      quadEval ((q₁.add q₂).P pIJ.1 pIJ.2) ((q₁.add q₂).r pIJ.1 pIJ.2)
        ((q₁.add q₂).w pIJ.1 pIJ.2) x =
    (∑ pIJ ∈ S, multisetBasisFactor pIJ.1 pIJ.2 x *
      quadEval (q₁.P pIJ.1 pIJ.2) (q₁.r pIJ.1 pIJ.2) (q₁.w pIJ.1 pIJ.2) x) +
    (∑ pIJ ∈ S, multisetBasisFactor pIJ.1 pIJ.2 x *
      quadEval (q₂.P pIJ.1 pIJ.2) (q₂.r pIJ.1 pIJ.2) (q₂.w pIJ.1 pIJ.2) x) := by
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [QuadAcc.add, quadEval_add]; ring

private lemma quadEval_rankOne_apply {n : ℕ} (c : ℝ) (u x : Fin n → ℝ) :
    quadEval (c • Matrix.vecMulVec u u) 0 0 x = c * (dotProduct u x) ^ 2 := by
  rw [quadEval_def]
  simp only [dotProduct, mulVec, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Finset.mul_sum,
    Finset.sum_mul, sq]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private noncomputable def negTripleAcc {n : ℕ} (r : ℝ) (I₀ : Multiset (Fin n))
    (a b c : Fin n) : QuadAcc n :=
  let ubc : Fin n → ℝ := Pi.single b 1 + Pi.single c 1
  let q1 := QuadAcc.single I₀ {a} ((r / 2) • Matrix.vecMulVec ubc ubc) 0 0
  let q2 := QuadAcc.single (a ::ₘ I₀) 0
    ((r / 2) • Matrix.vecMulVec (Pi.single b 1) (Pi.single b 1) +
      (r / 2) • Matrix.vecMulVec (Pi.single c 1) (Pi.single c 1)) 0 0
  let q3 := QuadAcc.single (b ::ₘ I₀) 0 0 (-(r / 2) • Pi.single b 1 - r • Pi.single c 1) 0
  let q4 := QuadAcc.single (c ::ₘ I₀) 0 0 (-(r / 2) • Pi.single c 1) 0
  ((q1.add q2).add q3).add q4

private lemma negTripleAcc_psd {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (I₀ : Multiset (Fin n))
    (a b c : Fin n) (I J : Multiset (Fin n)) :
    ((negTripleAcc r I₀ a b c).P I J).PosSemidef := by
  dsimp [negTripleAcc, QuadAcc.add, QuadAcc.single]
  refine Matrix.PosSemidef.add (Matrix.PosSemidef.add (Matrix.PosSemidef.add ?_ ?_) ?_) ?_
  · split_ifs
    · exact (Matrix.posSemidef_vecMulVec_self_star _).smul (by positivity)
    · exact Matrix.PosSemidef.zero
  · split_ifs
    · exact ((Matrix.posSemidef_vecMulVec_self_star _).smul (by positivity)).add
        ((Matrix.posSemidef_vecMulVec_self_star _).smul (by positivity))
    · exact Matrix.PosSemidef.zero
  · split_ifs <;> exact Matrix.PosSemidef.zero
  · split_ifs <;> exact Matrix.PosSemidef.zero

private lemma negTripleAcc_sum {n k : ℕ} {r : ℝ} {I₀ : Multiset (Fin n)}
    (hI₀ : I₀.card + 1 ≤ k) (a b c : Fin n) (x : Fin n → ℝ) :
    ∑ pIJ ∈ multisetIndexPairsLE n k, multisetBasisFactor pIJ.1 pIJ.2 x *
      quadEval ((negTripleAcc r I₀ a b c).P pIJ.1 pIJ.2)
        ((negTripleAcc r I₀ a b c).r pIJ.1 pIJ.2)
        ((negTripleAcc r I₀ a b c).w pIJ.1 pIJ.2) x =
      - r * (I₀.map x).prod * (x a * x b * x c) := by
  have hm1 : (I₀, ({a} : Multiset (Fin n))) ∈ multisetIndexPairsLE n k := by
    rw [mem_multisetIndexPairsLE]; simpa using hI₀
  have hm2 : (a ::ₘ I₀, (0 : Multiset (Fin n))) ∈ multisetIndexPairsLE n k := by
    rw [mem_multisetIndexPairsLE]; simp; omega
  have hm3 : (b ::ₘ I₀, (0 : Multiset (Fin n))) ∈ multisetIndexPairsLE n k := by
    rw [mem_multisetIndexPairsLE]; simp; omega
  have hm4 : (c ::ₘ I₀, (0 : Multiset (Fin n))) ∈ multisetIndexPairsLE n k := by
    rw [mem_multisetIndexPairsLE]; simp; omega
  dsimp [negTripleAcc]
  rw [quadAcc_add_sum, quadAcc_add_sum, quadAcc_add_sum,
    quadAcc_single_sum _ hm1, quadAcc_single_sum _ hm2,
    quadAcc_single_sum _ hm3, quadAcc_single_sum _ hm4]
  have h1 : quadEval ((r / 2) • Matrix.vecMulVec (Pi.single b 1 + Pi.single c 1)
      (Pi.single b 1 + Pi.single c 1)) 0 0 x = (r / 2) * (x b + x c) ^ 2 := by
    rw [quadEval_rankOne_apply]; simp [add_dotProduct]
  have h2 : quadEval ((r / 2) • Matrix.vecMulVec (Pi.single b 1) (Pi.single b 1) +
      (r / 2) • Matrix.vecMulVec (Pi.single c 1) (Pi.single c 1)) 0 0 x =
      (r / 2) * x b ^ 2 + (r / 2) * x c ^ 2 := by
    rw [← add_zero (0 : Fin n → ℝ), ← add_zero (0 : ℝ), quadEval_add,
      quadEval_rankOne_apply, quadEval_rankOne_apply]; simp
  have h3 : quadEval (0 : Matrix (Fin n) (Fin n) ℝ)
      (-(r / 2) • Pi.single b 1 - r • Pi.single c 1) 0 x = -(r / 2) * x b - r * x c := by
    rw [quadEval_def]; simp [sub_dotProduct, smul_dotProduct]
  have h4 : quadEval (0 : Matrix (Fin n) (Fin n) ℝ) (-(r / 2) • Pi.single c 1) 0 x =
      -(r / 2) * x c := by
    rw [quadEval_def]; simp [smul_dotProduct]
  rw [h1, h2, h3, h4]
  simp only [multisetBasisFactor_def, Multiset.map_zero, Multiset.prod_zero, mul_one,
    Multiset.map_singleton, Multiset.prod_singleton, Multiset.map_cons, Multiset.prod_cons]
  ring

private noncomputable def monomialAcc {n : ℕ} (s : Fin n →₀ ℕ) (coeff : ℝ) : QuadAcc n :=
  let M : Multiset (Fin n) := ∑ i ∈ s.support, Multiset.replicate (s i) i
  match M.toList with
  | [] => QuadAcc.single 0 0 0 0 coeff
  | [a] => QuadAcc.single 0 0 0 (Pi.single a coeff) 0
  | [a, b] => QuadAcc.single ({a} : Multiset (Fin n)) 0 0 (Pi.single b coeff) 0
  | a :: b :: c :: rest =>
    let I₀ : Multiset (Fin n) := ↑rest
    if coeff ≤ 0 then negTripleAcc (-coeff) I₀ a b c
    else
      let ubc : Fin n → ℝ := Pi.single b 1 + Pi.single c 1
      let qpos := QuadAcc.single (a ::ₘ I₀) 0 ((coeff / 2) • Matrix.vecMulVec ubc ubc) 0 0
      (qpos.add (negTripleAcc (coeff / 2) I₀ a b b)).add (negTripleAcc (coeff / 2) I₀ a c c)

private lemma monomialAcc_psd {n : ℕ} (s : Fin n →₀ ℕ) (coeff : ℝ) (I J : Multiset (Fin n)) :
    ((monomialAcc s coeff).P I J).PosSemidef := by
  dsimp [monomialAcc]; split
  · dsimp [QuadAcc.single]; split_ifs <;> exact Matrix.PosSemidef.zero
  · dsimp [QuadAcc.single]; split_ifs <;> exact Matrix.PosSemidef.zero
  · dsimp [QuadAcc.single]; split_ifs <;> exact Matrix.PosSemidef.zero
  · split_ifs with hle
    · exact negTripleAcc_psd (by linarith) _ _ _ _ I J
    · dsimp [QuadAcc.add]
      refine Matrix.PosSemidef.add
        (Matrix.PosSemidef.add ?_ (negTripleAcc_psd (by linarith) _ _ _ _ I J))
        (negTripleAcc_psd (by linarith) _ _ _ _ I J)
      dsimp [QuadAcc.single]; split_ifs
      · exact (Matrix.posSemidef_vecMulVec_self_star _).smul (by linarith)
      · exact Matrix.PosSemidef.zero

private lemma multiset_prod_finsupp_eq {n : ℕ} (s : Fin n →₀ ℕ) (x : Fin n → ℝ) :
    ((∑ i ∈ s.support, Multiset.replicate (s i) i).map x).prod = ∏ i ∈ s.support, x i ^ s i := by
  induction s.support using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Multiset.map_add, Multiset.prod_add, ih,
      Finset.prod_insert hi, Multiset.map_replicate, Multiset.prod_replicate]

private lemma monomialAcc_sum {n d : ℕ} (hd : 3 ≤ d) {s : Fin n →₀ ℕ}
    (hs : s.sum (fun _ k ↦ k) ≤ d) (coeff : ℝ) (x : Fin n → ℝ) :
    ∑ pIJ ∈ multisetIndexPairsLE n (d - 2), multisetBasisFactor pIJ.1 pIJ.2 x *
      quadEval ((monomialAcc s coeff).P pIJ.1 pIJ.2)
        ((monomialAcc s coeff).r pIJ.1 pIJ.2)
        ((monomialAcc s coeff).w pIJ.1 pIJ.2) x =
      coeff * ∏ i ∈ s.support, x i ^ s i := by
  set M : Multiset (Fin n) := ∑ i ∈ s.support, Multiset.replicate (s i) i
  have hMcard : M.toList.length ≤ d := by
    rw [Multiset.length_toList]; simpa [M, Finsupp.sum] using hs
  have hMprod : ((M.toList : Multiset (Fin n)).map x).prod = ∏ i ∈ s.support, x i ^ s i := by
    rw [Multiset.coe_toList]; exact multiset_prod_finsupp_eq s x
  dsimp [monomialAcc]; generalize hL : M.toList = L at hMcard hMprod ⊢
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · have hm : ((0 : Multiset (Fin n)), 0) ∈ multisetIndexPairsLE n (d - 2) := by
      rw [mem_multisetIndexPairsLE]; simp
    rw [quadAcc_single_sum _ hm, ← hMprod, quadEval_def]; simp
  · have hm : ((0 : Multiset (Fin n)), 0) ∈ multisetIndexPairsLE n (d - 2) := by
      rw [mem_multisetIndexPairsLE]; simp
    rw [quadAcc_single_sum _ hm, ← hMprod, quadEval_def]
    simp [mul_comm]
  · have hm : (({a} : Multiset (Fin n)), 0) ∈ multisetIndexPairsLE n (d - 2) := by
      rw [mem_multisetIndexPairsLE]; simp; omega
    rw [quadAcc_single_sum _ hm, ← hMprod, quadEval_def]
    simp; ring
  · have hI₀ : (rest : Multiset (Fin n)).card + 1 ≤ d - 2 := by
      simp only [List.length_cons] at hMcard; rw [Multiset.coe_card]; omega
    split_ifs with hle
    · rw [negTripleAcc_sum hI₀, ← hMprod]
      simp only [← Multiset.cons_coe, Multiset.map_cons, Multiset.prod_cons]; ring
    · have hma : ((↑(a :: rest) : Multiset (Fin n)), (0 : Multiset (Fin n))) ∈
          multisetIndexPairsLE n (d - 2) := by
        rw [mem_multisetIndexPairsLE]; simp only [Multiset.coe_card, List.length_cons,
          Multiset.card_zero, add_zero] at hMcard ⊢; omega
      rw [quadAcc_add_sum, quadAcc_add_sum, quadAcc_single_sum _ hma,
        negTripleAcc_sum hI₀, negTripleAcc_sum hI₀, ← hMprod]
      have hq : quadEval ((coeff / 2) • Matrix.vecMulVec (Pi.single b 1 + Pi.single c 1)
          (Pi.single b 1 + Pi.single c 1)) 0 0 x = (coeff / 2) * (x b + x c) ^ 2 := by
        rw [quadEval_rankOne_apply]; simp [add_dotProduct]
      rw [hq]; simp only [multisetBasisFactor_right_zero, ← Multiset.cons_coe,
        Multiset.map_cons, Multiset.prod_cons]; ring

/-- **Section 4.1, Theorem 6 (`\label{thm:exists_degree_arb}`)**: Every multivariate polynomial
`p : MvPolynomial (Fin n) ℝ` of total degree `p.totalDegree ≤ d` (`3 ≤ d`) admits an explicit sum
of linear-times-convex decomposition
$p(x) = \sum_{|I| + |J| \le d - 2} f_{I,J}(x) \, q_{I,J}(x)$ over multiset index pairs `(I, J)`,
where each $q_{I,J}(x) = x^T P_{I,J} x + r_{I,J}^T x + w_{I,J}$ is convex on $\mathbb{R}^n$. -/
theorem exists_slc_decomp_arbitrary_degree {n d : ℕ} (hd : 3 ≤ d)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ d) :
    ∃ (P : Multiset (Fin n) → Multiset (Fin n) → Matrix (Fin n) (Fin n) ℝ)
      (r : Multiset (Fin n) → Multiset (Fin n) → Fin n → ℝ)
      (w : Multiset (Fin n) → Multiset (Fin n) → ℝ),
      (∀ pIJ ∈ multisetIndexPairsLE n (d - 2),
        ConvexOn ℝ Set.univ (quadEval (P pIJ.1 pIJ.2) (r pIJ.1 pIJ.2) (w pIJ.1 pIJ.2))) ∧
      ∀ x : Fin n → ℝ,
        ∑ pIJ ∈ multisetIndexPairsLE n (d - 2),
          multisetBasisFactor pIJ.1 pIJ.2 x *
            quadEval (P pIJ.1 pIJ.2) (r pIJ.1 pIJ.2) (w pIJ.1 pIJ.2) x =
          MvPolynomial.eval x p := by
  classical
  let totalAcc : QuadAcc n :=
    { P := fun I J ↦ ∑ s ∈ p.support, (monomialAcc s (p.coeff s)).P I J,
      r := fun I J ↦ ∑ s ∈ p.support, (monomialAcc s (p.coeff s)).r I J,
      w := fun I J ↦ ∑ s ∈ p.support, (monomialAcc s (p.coeff s)).w I J }
  have hpsd : ∀ I J, (totalAcc.P I J).PosSemidef := by
    intro I J; dsimp [totalAcc]; induction p.support using Finset.induction_on with
    | empty => exact Matrix.PosSemidef.zero
    | insert s S hs ih =>
      rw [Finset.sum_insert hs]; exact (monomialAcc_psd s (p.coeff s) I J).add ih
  refine ⟨totalAcc.P, totalAcc.r, totalAcc.w,
    fun pIJ _ ↦ convexOn_quadEval_of_posSemidef (hpsd pIJ.1 pIJ.2) _ _, fun x ↦ ?_⟩
  rw [MvPolynomial.eval_eq']; dsimp [totalAcc]
  have hsub : ∀ S : Finset (Fin n →₀ ℕ), S ⊆ p.support →
      (∑ pIJ ∈ multisetIndexPairsLE n (d - 2), multisetBasisFactor pIJ.1 pIJ.2 x *
        quadEval (∑ s ∈ S, (monomialAcc s (p.coeff s)).P pIJ.1 pIJ.2)
          (∑ s ∈ S, (monomialAcc s (p.coeff s)).r pIJ.1 pIJ.2)
          (∑ s ∈ S, (monomialAcc s (p.coeff s)).w pIJ.1 pIJ.2) x) =
      ∑ s ∈ S, p.coeff s * ∏ i ∈ s.support, x i ^ s i := by
    intro S hS; induction S using Finset.induction_on with
    | empty => simp
    | insert s S hs ih =>
      have hsdeg : s.sum (fun _ k ↦ k) ≤ d :=
        (Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ k ↦ k)
          (hS (Finset.mem_insert_self s S))).trans hp
      let accS : QuadAcc n :=
        { P := fun I J ↦ ∑ s' ∈ S, (monomialAcc s' (p.coeff s')).P I J,
          r := fun I J ↦ ∑ s' ∈ S, (monomialAcc s' (p.coeff s')).r I J,
          w := fun I J ↦ ∑ s' ∈ S, (monomialAcc s' (p.coeff s')).w I J }
      have hsplit := quadAcc_add_sum (multisetIndexPairsLE n (d - 2))
        (monomialAcc s (p.coeff s)) accS x
      dsimp [QuadAcc.add, accS] at hsplit
      simp only [Finset.sum_insert hs]; rw [hsplit, monomialAcc_sum hd hsdeg (p.coeff s) x,
        ih (Finset.Subset.trans (Finset.subset_insert s S) hS)]
  have hprod_univ : ∀ s : Fin n →₀ ℕ,
      (∏ i ∈ s.support, x i ^ s i) = ∏ i : Fin n, x i ^ s i := fun s ↦
    Finset.prod_subset (Finset.subset_univ s.support) fun i _ hi ↦ by
      simp [Finsupp.notMem_support_iff.mp hi]
  simpa [hprod_univ] using hsub p.support Finset.Subset.rfl

/-! ### Appendix B: First-type SLC decomposition for arbitrary degree -/

private lemma totalDegree_finset_sum_le {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℝ) {k : ℕ} (hf : ∀ i ∈ s, (f i).totalDegree ≤ k) :
    (∑ i ∈ s, f i).totalDegree ≤ k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hf a (Finset.mem_insert_self a S))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private noncomputable def hessianPoly {n : ℕ} (f : MvPolynomial (Fin n) ℝ) (k l : Fin n) :
    MvPolynomial (Fin n) ℝ := MvPolynomial.pderiv k (MvPolynomial.pderiv l f)
private lemma hessianPoly_symm {n : ℕ} (f : MvPolynomial (Fin n) ℝ) (k l : Fin n) :
    hessianPoly f k l = hessianPoly f l k := MvPolynomial.pderiv_comm k l f
private lemma hessianPoly_add {n : ℕ} (f g : MvPolynomial (Fin n) ℝ) (k l : Fin n) :
    hessianPoly (f + g) k l = hessianPoly f k l + hessianPoly g k l := by simp [hessianPoly]
private lemma hessianPoly_sub {n : ℕ} (f g : MvPolynomial (Fin n) ℝ) (k l : Fin n) :
    hessianPoly (f - g) k l = hessianPoly f k l - hessianPoly g k l := by simp [hessianPoly]
private lemma hessianPoly_C_mul {n : ℕ} (c : ℝ) (f : MvPolynomial (Fin n) ℝ) (k l : Fin n) :
    hessianPoly (MvPolynomial.C c * f) k l = MvPolynomial.C c * hessianPoly f k l := by
  simp [hessianPoly]
private lemma hessianPoly_X {n : ℕ} (i k l : Fin n) :
    hessianPoly (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) k l = 0 := by
  dsimp [hessianPoly]; rw [MvPolynomial.pderiv_X]; by_cases hli : l = i <;> simp [hli]
private noncomputable def quadNormPoly (n : ℕ) : MvPolynomial (Fin n) ℝ :=
  ∑ m : Fin n, (MvPolynomial.X m : MvPolynomial (Fin n) ℝ) ^ 2

private lemma hessianPoly_quadNormPoly {n : ℕ} (k l : Fin n) :
    hessianPoly (quadNormPoly n) k l = if k = l then MvPolynomial.C (2 : ℝ) else 0 := by
  dsimp [hessianPoly, quadNormPoly]; rw [map_sum, map_sum]
  have hterm : ∀ m : Fin n,
      (MvPolynomial.pderiv k) ((MvPolynomial.pderiv l) ((MvPolynomial.X m) ^ 2)) =
        if m = l ∧ k = l then MvPolynomial.C (2 : ℝ) else 0 := by
    intro m; rw [MvPolynomial.pderiv_pow]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, MvPolynomial.pderiv_X]
    by_cases hml : m = l
    · subst hml; simp only [Pi.single_eq_same, mul_one, true_and]
      have h2 : ((2 : MvPolynomial (Fin n) ℝ) * MvPolynomial.X m) =
          MvPolynomial.C 2 * MvPolynomial.X m := by rw [map_ofNat]
      rw [h2, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X]
      by_cases hkm : k = m <;> simp [hkm]
    · simp [hml]
  simp_rw [hterm]; by_cases hkl : k = l <;> simp [hkl]

private noncomputable def coeffL1Norm {n : ℕ} (g : MvPolynomial (Fin n) ℝ) : ℝ :=
  ∑ s ∈ g.support, |g.coeff s|

private lemma abs_eval_le_coeffL1Norm {n : ℕ} (g : MvPolynomial (Fin n) ℝ)
    {x : Fin n → ℝ} (hx : x ∈ Set.Icc (0 : Fin n → ℝ) 1) :
    |MvPolynomial.eval x g| ≤ coeffL1Norm g := by
  rw [MvPolynomial.eval_eq']
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
  have hprod : ∏ i : Fin n, x i ^ s i ≤ 1 := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.prod_insert ha]
      calc x a ^ s a * ∏ i ∈ S, x i ^ s i
        _ ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (hx.1 a) (hx.2 a)) ih
            (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx.1 i) (s i)) zero_le_one
        _ = 1 := mul_one 1
  rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx.1 i) (s i))]
  exact mul_le_of_le_one_right (abs_nonneg _) hprod

private noncomputable def hessianShiftBound {n : ℕ} (f : MvPolynomial (Fin n) ℝ) : ℝ :=
  (Finset.univ : Finset (Fin n)).fold max 0 fun k ↦
    (∑ l ∈ Finset.univ.erase k, coeffL1Norm (hessianPoly f k l)) +
      coeffL1Norm (hessianPoly f k k)

private lemma le_finset_fold_max {ι : Type*} (s : Finset ι) (f : ι → ℝ) {i : ι} (hi : i ∈ s) :
    f i ≤ s.fold max 0 f := by
  classical
  revert hi
  induction s using Finset.induction_on with
  | empty => intro hi; exact False.elim (Finset.notMem_empty i hi)
  | insert a S ha ih =>
    intro hi; simp only [Finset.fold_insert ha]; rcases Finset.mem_insert.mp hi with rfl | hiS
    · exact le_max_left (f i) _
    · exact le_max_of_le_right (ih hiS)

private lemma rowDiagMargin_hessian_le {n : ℕ} (f : MvPolynomial (Fin n) ℝ)
    {x : Fin n → ℝ} (hx : x ∈ Set.Icc (0 : Fin n → ℝ) 1) (a : Fin n) :
    rowDiagMargin (Matrix.of fun k l ↦ MvPolynomial.eval x (hessianPoly f k l)) a ≤
      hessianShiftBound f := by
  rw [rowDiagMargin_def]; simp only [Matrix.of_apply]
  have hoff : ∑ j ∈ Finset.univ.erase a, |MvPolynomial.eval x (hessianPoly f a j)| ≤
      ∑ j ∈ Finset.univ.erase a, coeffL1Norm (hessianPoly f a j) :=
    Finset.sum_le_sum fun j _ ↦ abs_eval_le_coeffL1Norm _ hx
  have hdiag := abs_eval_le_coeffL1Norm (hessianPoly f a a) hx
  have hle := le_finset_fold_max (Finset.univ : Finset (Fin n)) (fun k ↦
    (∑ l ∈ Finset.univ.erase k, coeffL1Norm (hessianPoly f k l)) +
      coeffL1Norm (hessianPoly f k k))
    (Finset.mem_univ a)
  dsimp [hessianShiftBound]; linarith [neg_abs_le (MvPolynomial.eval x (hessianPoly f a a))]

private lemma posSemidef_add_smul_one_of_rowDiagMargin_le {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ}
    (hF : F.IsSymm) {α : ℝ} (hα : ∀ k : Fin n, rowDiagMargin F k ≤ α) :
    (F + α • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  have hherm := Matrix.isHermitian_iff_isSymm.mpr (hF.add (Matrix.isSymm_one.smul α))
  refine hherm.posSemidef_of_isRowDiagDominant (fun k ↦ ?_) (fun k ↦ ?_)
  · have hsum : 0 ≤ ∑ j ∈ Finset.univ.erase k, |F k j| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    rw [RCLike.re_to_real, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]; linarith [hα k, rowDiagMargin_def F k]
  · have hsum : 0 ≤ ∑ j ∈ Finset.univ.erase k, |F k j| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hdiag : 0 ≤ F k k + α := by linarith [hα k, rowDiagMargin_def F k]
    have hoff : (F + α • (1 : Matrix (Fin n) (Fin n) ℝ)).offDiagRowSum k =
        ∑ j ∈ Finset.univ.erase k, |F k j| := by
      rw [Matrix.offDiagRowSum_def]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply_ne (Finset.ne_of_mem_erase hj).symm, Real.norm_eq_abs]
    rw [hoff, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Real.norm_eq_abs, abs_of_nonneg hdiag]; linarith [hα k, rowDiagMargin_def F k]

private noncomputable def linePoly {n : ℕ} (x y : Fin n → ℝ) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] Polynomial ℝ :=
  MvPolynomial.aeval fun i ↦ Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i - x i)

private lemma eval_linePoly {n : ℕ} (x y : Fin n → ℝ) (g : MvPolynomial (Fin n) ℝ) (t : ℝ) :
    (linePoly x y g).eval t = MvPolynomial.eval ((1 - t) • x + t • y) g := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [linePoly]
  | add f g ihf ihg => simp [map_add, Polynomial.eval_add, ihf, ihg]
  | mul_X p i ih =>
    rw [map_mul, Polynomial.eval_mul, ih, map_mul]
    simp only [linePoly, MvPolynomial.aeval_X, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_X, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]; ring

private lemma derivative_linePoly {n : ℕ} (x y : Fin n → ℝ) (g : MvPolynomial (Fin n) ℝ) :
    (linePoly x y g).derivative =
      ∑ k : Fin n, Polynomial.C (y k - x k) * linePoly x y (MvPolynomial.pderiv k g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [linePoly]
  | add f g ihf ihg => simp [map_add, ihf, ihg, mul_add, Finset.sum_add_distrib]
  | mul_X p i ih =>
    simp only [map_mul, map_add, Polynomial.derivative_mul, ih, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X, mul_add, Finset.sum_add_distrib]
    have hXi : (linePoly x y (MvPolynomial.X i)).derivative = Polynomial.C (y i - x i) := by
      simp [linePoly, Polynomial.derivative_add, Polynomial.derivative_mul]
    have hsum : ∑ k : Fin n, Polynomial.C (y k - x k) *
        (linePoly x y p * linePoly x y ((Pi.single k (1 : MvPolynomial (Fin n) ℝ) :
          Fin n → MvPolynomial (Fin n) ℝ) i)) = linePoly x y p * Polynomial.C (y i - x i) := by
      rw [Finset.sum_eq_single i]
      · simp [mul_comm]
      · intro k _ hne; simp [Ne.symm hne]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ i))
    have hcomm : ∑ k : Fin n, Polynomial.C (y k - x k) *
        (linePoly x y (MvPolynomial.pderiv k p) * linePoly x y (MvPolynomial.X i)) =
        (∑ k : Fin n, Polynomial.C (y k - x k) * linePoly x y (MvPolynomial.pderiv k p)) *
          linePoly x y (MvPolynomial.X i) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hXi, hsum, hcomm]

private lemma second_deriv_eval_linePoly {n : ℕ} (x y : Fin n → ℝ) (g : MvPolynomial (Fin n) ℝ)
    (t : ℝ) :
    (deriv^[2] fun s : ℝ ↦ MvPolynomial.eval ((1 - s) • x + s • y) g) t =
      dotProduct (y - x)
        ((Matrix.of fun k l ↦ MvPolynomial.eval ((1 - t) • x + t • y) (hessianPoly g k l)) *ᵥ
          (y - x)) := by
  have hfun : (fun s : ℝ ↦ MvPolynomial.eval ((1 - s) • x + s • y) g) =
      fun s : ℝ ↦ (linePoly x y g).eval s := funext fun s ↦ (eval_linePoly x y g s).symm
  have hd1 : deriv (fun s : ℝ ↦ (linePoly x y g).eval s) =
      fun s : ℝ ↦ (linePoly x y g).derivative.eval s :=
    funext fun _ ↦ Polynomial.deriv (p := linePoly x y g)
  rw [hfun, Function.iterate_succ_apply', Function.iterate_one, hd1,
    Polynomial.deriv (p := (linePoly x y g).derivative), derivative_linePoly,
    Polynomial.derivative_sum]
  simp only [Polynomial.derivative_C_mul, derivative_linePoly, ← Polynomial.coe_evalRingHom,
    map_sum, map_mul]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C, eval_linePoly, hessianPoly,
    dotProduct, mulVec, Matrix.of_apply, Pi.sub_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [MvPolynomial.pderiv_comm l k g]; ring

private lemma convexOn_Icc_of_hessian_posSemidef {n : ℕ} (g : MvPolynomial (Fin n) ℝ)
    (hH : ∀ z ∈ Set.Icc (0 : Fin n → ℝ) 1,
      (Matrix.of fun k l ↦ MvPolynomial.eval z (hessianPoly g k l)).PosSemidef) :
    ConvexOn ℝ (Set.Icc (0 : Fin n → ℝ) 1) (fun x ↦ MvPolynomial.eval x g) := by
  refine ⟨convex_Icc (0 : Fin n → ℝ) 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let φ : ℝ → ℝ := fun t : ℝ ↦ MvPolynomial.eval ((1 - t) • x + t • y) g
  have hφ_eq : φ = fun t : ℝ ↦ (linePoly x y g).eval t :=
    funext fun t ↦ (eval_linePoly x y g t).symm
  have hφ_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) φ := by
    refine convexOn_of_deriv2_nonneg' (convex_Icc (0 : ℝ) 1)
      (hφ_eq ▸ (linePoly x y g).differentiableOn (s := Set.Icc 0 1)) ?_ fun t ht ↦ ?_
    · have hd : deriv φ = fun t : ℝ ↦ (linePoly x y g).derivative.eval t := by
        rw [hφ_eq]; exact funext fun _ ↦ Polynomial.deriv (p := linePoly x y g)
      rw [hd]; exact (linePoly x y g).derivative.differentiableOn (s := Set.Icc 0 1)
    · rw [second_deriv_eval_linePoly]
      have hz := (convex_Icc (0 : Fin n → ℝ) 1) hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
      simpa using (hH _ hz).dotProduct_mulVec_nonneg (y - x)
  have hseg := hφ_conv.2 (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) ha hb hab
  have h0 : φ 0 = MvPolynomial.eval x g := by simp [φ]
  have h1 : φ 1 = MvPolynomial.eval y g := by simp [φ]
  have hab_pt : φ b = MvPolynomial.eval (a • x + b • y) g := by
    have : 1 - b = a := by linarith
    simp [φ, this]
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hseg
  rw [h0, h1, hab_pt] at hseg; simpa [smul_eq_mul] using hseg

private lemma convexOn_Icc_add_quadNormPoly {n : ℕ} (f : MvPolynomial (Fin n) ℝ)
    {α : ℝ} (hα : hessianShiftBound f ≤ α) (c : ℝ) (i : Fin n) :
    ConvexOn ℝ (Set.Icc (0 : Fin n → ℝ) 1)
      (fun x ↦ MvPolynomial.eval x
        (f + MvPolynomial.C α * quadNormPoly n - MvPolynomial.C c * MvPolynomial.X i)) := by
  refine convexOn_Icc_of_hessian_posSemidef _ fun z hz ↦ ?_
  let F : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k l ↦ MvPolynomial.eval z (hessianPoly f k l)
  have hFsymm : F.IsSymm := by ext k l; simp [F, hessianPoly_symm]
  have hMat : (Matrix.of fun k l ↦ MvPolynomial.eval z (hessianPoly
      (f + MvPolynomial.C α * quadNormPoly n - MvPolynomial.C c * MvPolynomial.X i) k l)) =
      F + (2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext k l; simp only [Matrix.of_apply, hessianPoly_sub, hessianPoly_add, hessianPoly_C_mul,
      hessianPoly_quadNormPoly, hessianPoly_X, mul_zero, sub_zero, map_add, map_mul,
      MvPolynomial.eval_C, F, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp [mul_comm]
  rw [hMat]; refine posSemidef_add_smul_one_of_rowDiagMargin_le hFsymm fun a ↦ ?_
  have h0 : 0 ≤ hessianShiftBound f :=
    (add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).trans
      (le_finset_fold_max (Finset.univ : Finset (Fin n)) (fun k ↦ (∑ l ∈ Finset.univ.erase k,
        coeffL1Norm (hessianPoly f k l)) + coeffL1Norm (hessianPoly f k k)) (Finset.mem_univ a))
  linarith [rowDiagMargin_hessian_le f hz a]

private noncomputable def firstTypeMonomialDecomp {n : ℕ} (hn : 1 ≤ n)
    (s : Fin n →₀ ℕ) (c : ℝ) :
    (Fin n → MvPolynomial (Fin n) ℝ) × (Fin n → MvPolynomial (Fin n) ℝ) :=
  if hs : s = 0 then
    (fun i ↦ if i = ⟨0, hn⟩ then MvPolynomial.C c else 0,
     fun i ↦ if i = ⟨0, hn⟩ then MvPolynomial.C c else 0)
  else
    let i₀ : Fin n := (Finsupp.support_nonempty_iff.mpr hs).choose
    (fun i ↦ if i = i₀ then MvPolynomial.monomial (s - Finsupp.single i₀ 1) c else 0, fun _ ↦ 0)

private lemma firstTypeMonomialDecomp_deg {n d : ℕ} (hn : 1 ≤ n) (hd : 3 ≤ d)
    {s : Fin n →₀ ℕ} (hsdeg : s.sum (fun _ k ↦ k) ≤ d) (c : ℝ) (i : Fin n) :
    ((firstTypeMonomialDecomp hn s c).1 i).totalDegree ≤ d - 1 ∧
      ((firstTypeMonomialDecomp hn s c).2 i).totalDegree ≤ d - 1 := by
  dsimp [firstTypeMonomialDecomp]; split_ifs with hs
  · dsimp only; constructor <;> (split_ifs <;> simp)
  · dsimp only; refine ⟨?_, by simp⟩; split_ifs
    · refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
      set i₀ := (Finsupp.support_nonempty_iff.mpr hs).choose
      have hpos : 1 ≤ s i₀ := Nat.one_le_iff_ne_zero.mpr
        (Finsupp.mem_support_iff.mp (Finsupp.support_nonempty_iff.mpr hs).choose_spec)
      have hadd : (s - Finsupp.single i₀ 1) + Finsupp.single i₀ 1 = s :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hpos)
      have hsum : (s - Finsupp.single i₀ 1).sum (fun _ ↦ id) + 1 = s.sum (fun _ k ↦ k) := by
        calc (s - Finsupp.single i₀ 1).sum (fun _ ↦ id) + 1
          _ = ((s - Finsupp.single i₀ 1) + Finsupp.single i₀ 1).sum (fun _ ↦ id) := by
            simp [Finsupp.sum_add_index', Finsupp.sum_single_index]
          _ = s.sum (fun _ k ↦ k) := by rw [hadd]; rfl
      omega
    · simp

private lemma firstTypeMonomialDecomp_eq {n : ℕ} (hn : 1 ≤ n) (s : Fin n →₀ ℕ) (c : ℝ) :
    (∑ i : Fin n, MvPolynomial.X i * (firstTypeMonomialDecomp hn s c).1 i) +
      (∑ i : Fin n, (1 - MvPolynomial.X i) * (firstTypeMonomialDecomp hn s c).2 i) =
      MvPolynomial.monomial s c := by
  dsimp [firstTypeMonomialDecomp]; split_ifs with hs
  · subst hs; simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      MvPolynomial.monomial_zero']; ring
  · set i₀ := (Finsupp.support_nonempty_iff.mpr hs).choose
    have hpos : 1 ≤ s i₀ := Nat.one_le_iff_ne_zero.mpr
      (Finsupp.mem_support_iff.mp (Finsupp.support_nonempty_iff.mpr hs).choose_spec)
    have hadd : Finsupp.single i₀ 1 + (s - Finsupp.single i₀ 1) = s := by
      rw [add_comm]; exact tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hpos)
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const_zero, add_zero, MvPolynomial.X]
    rw [MvPolynomial.monomial_mul_monomial, one_mul, hadd]

/-- **Appendix B, Theorem 8 (`\label{thm:arb_degree_first}`)**: For `1 ≤ n` and `3 ≤ d`, every
multivariate polynomial `p : MvPolynomial (Fin n) ℝ` of total degree `p.totalDegree ≤ d` admits
polynomials `p₁ i, q₁ i : MvPolynomial (Fin n) ℝ` of degree at most `d - 1` that are convex on
`[0, 1]^n` and satisfy $\sum_i x_i p_1^i(x) + \sum_i (1 - x_i) q_1^i(x) = p(x)$ on $\mathbb{R}^n$.
-/
theorem exists_first_type_slc_decomp_arbitrary_degree {n d : ℕ} (hn : 1 ≤ n) (hd : 3 ≤ d)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ d) :
    ∃ (p₁ q₁ : Fin n → MvPolynomial (Fin n) ℝ),
      (∀ i : Fin n, (p₁ i).totalDegree ≤ d - 1) ∧
      (∀ i : Fin n, (q₁ i).totalDegree ≤ d - 1) ∧
      (∀ i : Fin n, ConvexOn ℝ (Set.Icc (0 : Fin n → ℝ) 1)
        (fun x ↦ MvPolynomial.eval x (p₁ i))) ∧
      (∀ i : Fin n, ConvexOn ℝ (Set.Icc (0 : Fin n → ℝ) 1)
        (fun x ↦ MvPolynomial.eval x (q₁ i))) ∧
      ∀ x : Fin n → ℝ,
        (∑ i : Fin n, x i * MvPolynomial.eval x (p₁ i)) +
          (∑ i : Fin n, (1 - x i) * MvPolynomial.eval x (q₁ i)) = MvPolynomial.eval x p := by
  classical
  let p₀ := fun i ↦ ∑ s ∈ p.support, (firstTypeMonomialDecomp hn s (p.coeff s)).1 i
  let q₀ := fun i ↦ ∑ s ∈ p.support, (firstTypeMonomialDecomp hn s (p.coeff s)).2 i
  have hp₀_deg : ∀ i, (p₀ i).totalDegree ≤ d - 1 := fun i ↦ totalDegree_finset_sum_le _ _
    fun s hs ↦ (firstTypeMonomialDecomp_deg hn hd ((Finset.le_sup hs).trans hp) (p.coeff s) i).1
  have hq₀_deg : ∀ i, (q₀ i).totalDegree ≤ d - 1 := fun i ↦ totalDegree_finset_sum_le _ _
    fun s hs ↦ (firstTypeMonomialDecomp_deg hn hd ((Finset.le_sup hs).trans hp) (p.coeff s) i).2
  have hpq₀_eq : (∑ i : Fin n, MvPolynomial.X i * p₀ i) +
      (∑ i : Fin n, (1 - MvPolynomial.X i) * q₀ i) = p := by
    dsimp [p₀, q₀]; simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := p.support),
      ← Finset.sum_add_distrib]
    simp_rw [firstTypeMonomialDecomp_eq]; exact (MvPolynomial.as_sum p).symm
  let α : ℝ := (Finset.univ : Finset (Fin n)).fold max 0 fun i ↦
    max (hessianShiftBound (p₀ i)) (hessianShiftBound (q₀ i))
  have hα_bound : ∀ i, hessianShiftBound (p₀ i) ≤ α ∧ hessianShiftBound (q₀ i) ≤ α := fun i ↦ by
    have hle := le_finset_fold_max (Finset.univ : Finset (Fin n))
      (fun j ↦ max (hessianShiftBound (p₀ j)) (hessianShiftBound (q₀ j))) (Finset.mem_univ i)
    exact ⟨(le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩
  let p₁ := fun i ↦ p₀ i + MvPolynomial.C α * quadNormPoly n -
    MvPolynomial.C (α * (n : ℝ)) * MvPolynomial.X i
  let q₁ := fun i ↦ q₀ i + MvPolynomial.C α * quadNormPoly n
  have hquad_deg : (quadNormPoly n).totalDegree ≤ 2 := totalDegree_finset_sum_le _ _ fun m _ ↦
    (MvPolynomial.totalDegree_pow (MvPolynomial.X m : MvPolynomial (Fin n) ℝ) 2).trans (by simp)
  have hshift_deg : (MvPolynomial.C α * quadNormPoly n).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_mul _ _).trans
      (by simp only [MvPolynomial.totalDegree_C, zero_add]; exact hquad_deg)
  have hneg_deg : ∀ q : MvPolynomial (Fin n) ℝ, (-q).totalDegree ≤ q.totalDegree := fun q ↦
    Finset.sup_le (f := fun s ↦ s.sum fun _ e ↦ e) fun b hb ↦
      Finset.le_sup (f := fun s ↦ s.sum fun _ e ↦ e)
        (MvPolynomial.mem_support_iff.mpr (neg_ne_zero.mp (MvPolynomial.mem_support_iff.mp hb)))
  refine ⟨p₁, q₁, fun i ↦ ?_, fun i ↦ ?_,
    fun i ↦ convexOn_Icc_add_quadNormPoly (p₀ i) (hα_bound i).1 (α * (n : ℝ)) i,
    fun i ↦ by simpa [q₁] using convexOn_Icc_add_quadNormPoly (q₀ i) (hα_bound i).2 0 i,
    fun x ↦ ?_⟩
  · rw [show p₁ i = p₀ i + MvPolynomial.C α * quadNormPoly n +
        -(MvPolynomial.C (α * (n : ℝ)) * MvPolynomial.X i) from sub_eq_add_neg _ _]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hp₀_deg i) (by omega))
    · have hC : (MvPolynomial.C (α * (n : ℝ)) : MvPolynomial (Fin n) ℝ).totalDegree = 0 :=
        MvPolynomial.totalDegree_C _
      have hX : (MvPolynomial.X i : MvPolynomial (Fin n) ℝ).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_X (R := ℝ) i).le
      have hterm : (MvPolynomial.C (α * (n : ℝ)) *
          (MvPolynomial.X i : MvPolynomial (Fin n) ℝ)).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_mul _ _).trans (by omega)
      exact (hneg_deg _).trans (by omega)
  · exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hq₀_deg i) (by omega))
  · have hpoly : (∑ i : Fin n, MvPolynomial.X i * p₁ i) +
        (∑ i : Fin n, (1 - MvPolynomial.X i) * q₁ i) = p := by
      have h1 :
          ∑ i : Fin n, MvPolynomial.X i * (MvPolynomial.C (α * (n : ℝ)) * MvPolynomial.X i) =
          MvPolynomial.C (α * (n : ℝ)) * quadNormPoly n := by
        dsimp [quadNormPoly]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h2 : (∑ i : Fin n, MvPolynomial.X i * (MvPolynomial.C α * quadNormPoly n)) +
          (∑ i : Fin n, (1 - MvPolynomial.X i) * (MvPolynomial.C α * quadNormPoly n)) =
          MvPolynomial.C α * quadNormPoly n *
            ∑ i : Fin n, (MvPolynomial.X i + (1 - MvPolynomial.X i)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      calc (∑ i : Fin n, MvPolynomial.X i * p₁ i) +
              (∑ i : Fin n, (1 - MvPolynomial.X i) * q₁ i)
        _ = ((∑ i : Fin n, MvPolynomial.X i * p₀ i) +
              (∑ i : Fin n, (1 - MvPolynomial.X i) * q₀ i)) +
            ((∑ i : Fin n, MvPolynomial.X i * (MvPolynomial.C α * quadNormPoly n)) +
              (∑ i : Fin n, (1 - MvPolynomial.X i) * (MvPolynomial.C α * quadNormPoly n))) -
            ∑ i : Fin n,
              MvPolynomial.X i * (MvPolynomial.C (α * (n : ℝ)) * MvPolynomial.X i) := by
          dsimp [p₁, q₁]; simp only [mul_sub, mul_add, Finset.sum_add_distrib,
            Finset.sum_sub_distrib]; ring
        _ = p + MvPolynomial.C α * quadNormPoly n * (n : MvPolynomial (Fin n) ℝ) -
              MvPolynomial.C (α * (n : ℝ)) * quadNormPoly n := by rw [hpq₀_eq, h1, h2]; simp
        _ = p := by simp only [map_mul, MvPolynomial.C_eq_algebraMap, map_natCast]; ring
    simpa [map_add, map_sub, map_sum, map_mul] using congr_arg (MvPolynomial.eval x) hpoly

end Papers.arxiv_2507_02120
