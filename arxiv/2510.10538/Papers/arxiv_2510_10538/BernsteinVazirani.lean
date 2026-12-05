module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Te'eni, Yaron Oz, Eliahu Cohen,
   "One-Query Quantum Algorithms for the Index-$q$ Hidden Subgroup Problem", arXiv:2510.10538,
   https://arxiv.org/abs/2510.10538. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.BernsteinVazirani
public import CslibFrontier.Foundations.Quantum.HadamardTransform
public import Papers.arxiv_2510_10538.IndexQHSP

import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The Bernstein–Vazirani Algorithm as an Index-2 Hidden Subgroup Problem

Formalization of Section 5 from Amit Te'eni, Yaron Oz, and Eliahu Cohen,
*One-Query Quantum Algorithms for the Index-$q$ Hidden Subgroup Problem* (`arXiv:2510.10538`),
together with direct bridges to `Cslib.Quantum.hadamardTransform` and
`Cslib.Quantum.bernsteinVazirani` in `CslibFrontier`.

## Main definitions

* `Papers.arxiv_2510_10538.bvFun`, `Papers.arxiv_2510_10538.bvAddHom`,
  `Papers.arxiv_2510_10538.bvLinearMap`: the Bernstein–Vazirani linear functional
  `x ↦ x ⬝ᵥ s` on `K → ZMod 2`.
* `Papers.arxiv_2510_10538.bvSubgroup`: the hidden subgroup `ker (x ↦ x ⬝ᵥ s)`.
* `Papers.arxiv_2510_10538.bvSubgroupEquiv`: the exact bijection between secret vectors
  `s : K → ZMod 2` and subgroups `H ≤ K → ZMod 2` of index `1` or `2`.
* `Papers.arxiv_2510_10538.bvDualEquiv`: canonical dual isomorphism
  `(K → ZMod 2) ≃+ AddChar (K → ZMod 2) ℂ` sending `s ↦ (x ↦ (-1)^{x ⬝ᵥ s})`.
* `Papers.arxiv_2510_10538.zmod2RingEquivBool`, `Papers.arxiv_2510_10538.bitVecEquiv`:
  ring isomorphism `ZMod 2 ≃+* Bool` and coordinatewise identification `(K → ZMod 2) ≃ (K → Bool)`.

## Main results

* `Papers.arxiv_2510_10538.bv_promise_equiv`: equivalence of dot-product, `𝔽₂`-linear, and
  additive-homomorphism formulations of the Bernstein–Vazirani promise (Section 5).
* `Papers.arxiv_2510_10538.hidesSubgroup_bvFun`, `Papers.arxiv_2510_10538.bvSubgroup_index`:
  every BV instance hides `ker f` of index `1` (if `s = 0`) or `2` (if `s ≠ 0`).
* `Papers.arxiv_2510_10538.qftEquiv_zmod2_eq_hadamardTransform`: the QFT on `K → ZMod 2`
  coincides entry-for-entry with `Cslib.Quantum.hadamardTransform`.
* `Papers.arxiv_2510_10538.bv_indexQHSPState`, `Papers.arxiv_2510_10538.bv_cslib_bridge`:
  the index-`2` HSP algorithm recovers `s` (and `ker f`) in a single query with probability `1`,
  agreeing with `Cslib.Quantum.run_bernsteinVazirani`, whereas single-sample Shor–Kitaev succeeds
  with probability `1 / 2` (`bv_sk_singleSample_prob`).
* `Papers.arxiv_2510_10538.intended_domain_nonvacuity`: concrete intended-domain joint
  non-vacuity witnesses for the main theorems.
-/

public section

namespace Papers.arxiv_2510_10538

open Cslib.Quantum Cslib.BitString Cslib.QueryComplexity Finset
open scoped BigOperators

section BVAlgebra

variable {K : Type*} [Fintype K]

/-- The Bernstein–Vazirani function `f_s(x) = x ⬝ᵥ s` on `K → ZMod 2` (Section 5). -/
def bvFun (s : K → ZMod 2) (x : K → ZMod 2) : ZMod 2 :=
  dotProduct x s

/-- `bvFun s` bundled as an additive group homomorphism `(K → ZMod 2) →+ ZMod 2`. -/
def bvAddHom (s : K → ZMod 2) : (K → ZMod 2) →+ ZMod 2 where
  toFun := bvFun s
  map_zero' := zero_dotProduct s
  map_add' x y := add_dotProduct x y s

/-- `bvFun s` bundled as an `𝔽₂`-linear map `(K → ZMod 2) →ₗ[ZMod 2] ZMod 2`. -/
def bvLinearMap (s : K → ZMod 2) : (K → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun := bvFun s
  map_add' x y := add_dotProduct x y s
  map_smul' c x := smul_dotProduct c x s

/-- Evaluation of `bvAddHom s`. -/
theorem bvAddHom_apply (s x : K → ZMod 2) : bvAddHom s x = dotProduct x s := by
  rfl

/-- Evaluation of `bvLinearMap s`. -/
theorem bvLinearMap_apply (s x : K → ZMod 2) : bvLinearMap s x = dotProduct x s := by
  rfl

/-- Every additive group homomorphism `(K → ZMod 2) →+ ZMod 2` is automatically `𝔽₂`-linear
(Section 5, line 443). -/
def addHomToLinearMapZMod2 (φ : (K → ZMod 2) →+ ZMod 2) :
    (K → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun := φ
  map_add' := φ.map_add
  map_smul' c x := by
    rcases (by revert c; decide : c = 0 ∨ c = 1) with rfl | rfl <;> simp

/-- **Equivalence of Bernstein–Vazirani promises** (Section 5, line 443): a function
`f : (K → ZMod 2) → ZMod 2` is of the form `x ↦ x ⬝ᵥ s` iff it is an `𝔽₂`-linear map iff it is an
additive group homomorphism. -/
theorem bv_promise_equiv (f : (K → ZMod 2) → ZMod 2) :
    ((∃ s : K → ZMod 2, f = bvFun s) ↔ ∃ L : (K → ZMod 2) →ₗ[ZMod 2] ZMod 2, ⇑L = f) ∧
    ((∃ L : (K → ZMod 2) →ₗ[ZMod 2] ZMod 2, ⇑L = f) ↔
      ∃ φ : (K → ZMod 2) →+ ZMod 2, ⇑φ = f) := by
  classical
  constructor
  · constructor
    · rintro ⟨s, rfl⟩
      exact ⟨bvLinearMap s, rfl⟩
    · rintro ⟨L, rfl⟩
      refine ⟨fun k ↦ L (Pi.single k 1), funext fun x ↦ ?_⟩
      have hx : x = ∑ k : K, x k • Pi.single k (1 : ZMod 2) := by
        ext j
        simp [Pi.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum]
      simp [bvFun, dotProduct]
  · constructor
    · rintro ⟨L, rfl⟩
      exact ⟨L.toAddMonoidHom, rfl⟩
    · rintro ⟨φ, rfl⟩
      exact ⟨addHomToLinearMapZMod2 φ, rfl⟩

/-- Distinct secret vectors produce distinct Bernstein–Vazirani functions. -/
theorem bvFun_injective : Function.Injective (bvFun (K := K)) := by
  classical
  intro s₁ s₂ h
  funext k
  have hk := congrFun h (Pi.single k (1 : ZMod 2))
  simpa [bvFun, dotProduct, Pi.single_apply] using hk

/-- The hidden subgroup `H_s = ker (x ↦ x ⬝ᵥ s) ≤ (K → ZMod 2)` (Section 5). -/
def bvSubgroup (s : K → ZMod 2) : AddSubgroup (K → ZMod 2) :=
  (bvAddHom s).ker

/-- `bvFun s` hides `bvSubgroup s` (Section 5, line 443). -/
theorem hidesSubgroup_bvFun (s : K → ZMod 2) : HidesSubgroup (bvFun s) (bvSubgroup s) := by
  rw [hidesSubgroup_iff]
  intro x y
  simp [bvSubgroup, AddMonoidHom.mem_ker, bvAddHom_apply, bvFun, sub_dotProduct, sub_eq_zero]

/-- The hidden subgroup `bvSubgroup s` has index `1` if `s = 0` and index `2` if `s ≠ 0`
(Section 5, line 443). -/
theorem bvSubgroup_index (s : K → ZMod 2) :
    (s = 0 → (bvSubgroup s).index = 1) ∧ (s ≠ 0 → (bvSubgroup s).index = 2) := by
  classical
  constructor
  · rintro rfl
    rw [AddSubgroup.index_eq_one]
    ext x
    simp [bvSubgroup, AddMonoidHom.mem_ker, bvAddHom_apply]
  · intro hs
    obtain ⟨k, hk⟩ : ∃ k : K, s k ≠ 0 := by
      by_contra h
      push Not at h
      exact hs (funext h)
    have hsk1 : s k = 1 :=
      (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) (s k) hk
    have hsurj : Function.Surjective (bvAddHom s) := by
      intro b
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) b with rfl | rfl
      · exact ⟨0, by simp⟩
      · refine ⟨Pi.single k (1 : ZMod 2), ?_⟩
        simp [bvAddHom_apply, dotProduct, Pi.single_apply, hsk1]
    let e : (K → ZMod 2) ⧸ bvSubgroup s ≃+ ZMod 2 :=
      QuotientAddGroup.quotientKerEquivOfSurjective (bvAddHom s) hsurj
    rw [AddSubgroup.index, Nat.card_congr e.toEquiv, Nat.card_zmod]

/-- The unique additive homomorphism `(K → ZMod 2) →+ ZMod 2` with kernel `H` for any subgroup
`H` of index `1` or `2` (Section 5, line 443): maps `x` to `0` if `x ∈ H` and to `1` otherwise. -/
noncomputable def indexTwoHom (H : AddSubgroup (K → ZMod 2))
    (hidx : H.index = 1 ∨ H.index = 2) : (K → ZMod 2) →+ ZMod 2 where
  toFun x := by
    classical
    exact if x ∈ H then 0 else 1
  map_zero' := by
    classical
    simp
  map_add' x y := by
    classical
    have hchar := (indexTwoChar H hidx).map_add_eq_mul x y
    by_cases hx : x ∈ H <;> by_cases hy : y ∈ H <;> by_cases hxy : x + y ∈ H
    all_goals simp only [hx, hy, hxy, ite_true, ite_false]
    all_goals
      try rw [indexTwoChar_apply_of_mem hidx hx] at hchar
      try rw [indexTwoChar_apply_of_notMem hidx hx] at hchar
      try rw [indexTwoChar_apply_of_mem hidx hy] at hchar
      try rw [indexTwoChar_apply_of_notMem hidx hy] at hchar
      try rw [indexTwoChar_apply_of_mem hidx hxy] at hchar
      try rw [indexTwoChar_apply_of_notMem hidx hxy] at hchar
    all_goals first | decide | norm_num at hchar

/-- Evaluation of `indexTwoHom H hidx` on elements of `H`. -/
theorem indexTwoHom_apply_of_mem (H : AddSubgroup (K → ZMod 2))
    (hidx : H.index = 1 ∨ H.index = 2) {x : K → ZMod 2} (hx : x ∈ H) :
    indexTwoHom H hidx x = 0 := by
  classical
  change (if x ∈ H then (0 : ZMod 2) else 1) = 0
  rw [ite_eq_left hx]

/-- Evaluation of `indexTwoHom H hidx` outside `H`. -/
theorem indexTwoHom_apply_of_notMem (H : AddSubgroup (K → ZMod 2))
    (hidx : H.index = 1 ∨ H.index = 2) {x : K → ZMod 2} (hx : x ∉ H) :
    indexTwoHom H hidx x = 1 := by
  classical
  change (if x ∈ H then (0 : ZMod 2) else 1) = 1
  rw [ite_eq_right hx]

/-- `indexTwoHom H hidx` has kernel `H` and is the unique homomorphism `(K → ZMod 2) →+ ZMod 2`
with kernel `H` (Section 5, line 443). -/
theorem indexTwoHom_ker_unique (H : AddSubgroup (K → ZMod 2)) (hidx : H.index = 1 ∨ H.index = 2) :
    (indexTwoHom H hidx).ker = H ∧
      ∀ φ : (K → ZMod 2) →+ ZMod 2, φ.ker = H → φ = indexTwoHom H hidx := by
  constructor
  · ext x
    rw [AddMonoidHom.mem_ker]
    by_cases hx : x ∈ H
    · simp [indexTwoHom_apply_of_mem H hidx hx, hx]
    · simp [indexTwoHom_apply_of_notMem H hidx hx, hx]
  · intro φ hφ
    ext x
    by_cases hx : x ∈ H
    · rw [indexTwoHom_apply_of_mem H hidx hx]
      exact (AddMonoidHom.mem_ker.mp (hφ.symm ▸ hx))
    · rw [indexTwoHom_apply_of_notMem H hidx hx]
      have hne : φ x ≠ 0 := fun h0 ↦ hx (hφ ▸ AddMonoidHom.mem_ker.mpr h0)
      have h01 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      exact h01 (φ x) hne

/-- **Bijection between secret vectors `s : K → ZMod 2` and subgroups of index `1` or `2`**
(Section 5, line 443): identifying the Bernstein–Vazirani function `f_s` is equivalent to
identifying its hidden subgroup `ker f_s`. -/
noncomputable def bvSubgroupEquiv :
    (K → ZMod 2) ≃ {H : AddSubgroup (K → ZMod 2) // H.index = 1 ∨ H.index = 2} where
  toFun s := ⟨bvSubgroup s, by
    by_cases hs : s = 0
    · exact Or.inl ((bvSubgroup_index s).1 hs)
    · exact Or.inr ((bvSubgroup_index s).2 hs)⟩
  invFun H :=
    (((bv_promise_equiv (indexTwoHom H.1 H.2)).1.mpr
      ((bv_promise_equiv (indexTwoHom H.1 H.2)).2.mpr ⟨indexTwoHom H.1 H.2, rfl⟩)).choose)
  left_inv s := by
    let H : {H : AddSubgroup (K → ZMod 2) // H.index = 1 ∨ H.index = 2} :=
      ⟨bvSubgroup s, by
        by_cases hs : s = 0
        · exact Or.inl ((bvSubgroup_index s).1 hs)
        · exact Or.inr ((bvSubgroup_index s).2 hs)⟩
    have hchoose := (((bv_promise_equiv (indexTwoHom H.1 H.2)).1.mpr
      ((bv_promise_equiv (indexTwoHom H.1 H.2)).2.mpr ⟨indexTwoHom H.1 H.2, rfl⟩)).choose_spec)
    have huniq := (indexTwoHom_ker_unique H.1 H.2).2 (bvAddHom s) rfl
    apply bvFun_injective
    have h1 : ⇑(bvAddHom s) = ⇑(indexTwoHom H.1 H.2) := congrArg DFunLike.coe huniq
    exact hchoose.symm.trans h1.symm
  right_inv H := by
    have hchoose := (((bv_promise_equiv (indexTwoHom H.1 H.2)).1.mpr
      ((bv_promise_equiv (indexTwoHom H.1 H.2)).2.mpr ⟨indexTwoHom H.1 H.2, rfl⟩)).choose_spec)
    apply Subtype.ext
    ext x
    change bvFun _ x = 0 ↔ x ∈ H.1
    rw [← hchoose]
    exact (AddMonoidHom.mem_ker (f := indexTwoHom H.1 H.2)).symm.trans
      (by rw [(indexTwoHom_ker_unique H.1 H.2).1])

end BVAlgebra

section HadamardAndCslibBridge

variable {K : Type*} [Fintype K]

private theorem altChar_injective : Function.Injective altChar := by
  intro a b h
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) a with rfl | rfl <;>
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) b with rfl | rfl
  · rfl
  · simp only [altChar_apply, ZMod.val_zero, ZMod.val_one, pow_zero, pow_one] at h
    norm_num at h
  · simp only [altChar_apply, ZMod.val_zero, ZMod.val_one, pow_zero, pow_one] at h
    norm_num at h
  · rfl

/-- The additive character `x ↦ (-1)^{x ⬝ᵥ s}` of `K → ZMod 2` associated to `s : K → ZMod 2`. -/
noncomputable def bvChar (s : K → ZMod 2) : AddChar (K → ZMod 2) ℂ :=
  altChar.compAddMonoidHom (bvAddHom s)

/-- Evaluation of `bvChar s`: `bvChar s x = (-1)^{(x ⬝ᵥ s).val}`. -/
theorem bvChar_apply (s x : K → ZMod 2) :
    bvChar s x = (-1 : ℂ) ^ (dotProduct x s).val := by
  rw [bvChar, AddChar.compAddMonoidHom_apply, bvAddHom_apply, altChar_apply]

/-- `bvChar s` is its own inverse character (`-bvChar s = bvChar s`). -/
theorem neg_bvChar (s : K → ZMod 2) : -bvChar s = bvChar s := by
  ext x
  rw [AddChar.neg_apply, bvChar_apply, bvChar_apply, neg_dotProduct]
  have hneg : ∀ a : ZMod 2, -a = a := by decide
  rw [hneg]

/-- The kernel of `bvChar s` is `bvSubgroup s`. -/
theorem addCharKer_bvChar (s : K → ZMod 2) : addCharKer (bvChar s) = bvSubgroup s := by
  ext x
  rw [mem_addCharKer_iff, bvChar, AddChar.compAddMonoidHom_apply, bvSubgroup,
    AddMonoidHom.mem_ker]
  exact ⟨fun h ↦ altChar_injective (h.trans altChar.map_zero_eq_one.symm),
    fun h ↦ by rw [h, altChar.map_zero_eq_one]⟩

private noncomputable def bvCharAddHom : (K → ZMod 2) →+ AddChar (K → ZMod 2) ℂ where
  toFun := bvChar
  map_zero' := by ext x; simp [bvChar_apply]
  map_add' s₁ s₂ := by
    ext x
    simp only [bvChar, AddChar.compAddMonoidHom_apply, bvAddHom_apply, dotProduct_add,
      AddChar.map_add_eq_mul, AddChar.add_apply]

/-- Canonical dual isomorphism `(K → ZMod 2) ≃+ AddChar (K → ZMod 2) ℂ` sending
`s ↦ (x ↦ (-1)^{x ⬝ᵥ s})`. -/
noncomputable def bvDualEquiv : (K → ZMod 2) ≃+ AddChar (K → ZMod 2) ℂ :=
  AddEquiv.ofBijective bvCharAddHom <| by
    classical
    rw [Fintype.bijective_iff_injective_and_card, AddChar.card_eq]
    refine ⟨fun s₁ s₂ h ↦ ?_, rfl⟩
    apply bvFun_injective
    funext x
    have hx := DFunLike.congr_fun h x
    exact altChar_injective hx

/-- Evaluation of `bvDualEquiv`: `bvDualEquiv s = bvChar s`. -/
theorem bvDualEquiv_apply (s : K → ZMod 2) : bvDualEquiv s = bvChar s := by
  rfl

/-- Ring isomorphism `ZMod 2 ≃+* Bool` (using Mathlib's `BooleanRing Bool`). -/
def zmod2RingEquivBool : ZMod 2 ≃+* Bool where
  toFun a := a != 0
  invFun b := if b then 1 else 0
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide
  map_add' := by decide

/-- Coordinatewise equivalence `(K → ZMod 2) ≃ (K → Bool)`. -/
def bitVecEquiv : (K → ZMod 2) ≃ (K → Bool) :=
  Equiv.arrowCongr (Equiv.refl K) zmod2RingEquivBool.toEquiv

/-- `bitVecEquiv` intertwines `ZMod 2` dot products with `Bool` dot products. -/
theorem zmod2RingEquivBool_dotProduct (x s : K → ZMod 2) :
    zmod2RingEquivBool (dotProduct x s) = dotProduct (bitVecEquiv x) (bitVecEquiv s) := by
  simp only [dotProduct, map_sum, map_mul]
  rfl

/-- The alternating character on `ZMod 2` matches `Cslib.BitString.signVal` under
`zmod2RingEquivBool`. -/
theorem altChar_eq_signVal (a : ZMod 2) :
    altChar a = ((signVal (zmod2RingEquivBool a) : ℝ) : ℂ) := by
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) a with rfl | rfl <;>
    simp [altChar_apply, zmod2RingEquivBool, signVal, ZMod.val_one]

/-- **QFT over `(K → ZMod 2)` equals `Cslib.Quantum.hadamardTransform`** (Section 5, lines
438–441): under `bitVecEquiv` and `bvDualEquiv`, the matrix entries of `qftEquiv (K → ZMod 2)`
agree identically with `Cslib.Quantum.hadamardTransform`. -/
theorem qftEquiv_zmod2_eq_hadamardTransform [DecidableEq K] (x z : K → ZMod 2) :
    (qftEquiv (K → ZMod 2) (ket x)).ofLp (bvDualEquiv z) =
      (hadamardTransform (Equiv.prodPUnit (K → Bool)).symm
        (ket (bitVecEquiv x))).ofLp (bitVecEquiv z) := by
  rw [qftEquiv_apply, hadamardTransform_ket]
  simp only [Equiv.prodPUnit_symm_apply, ite_true, ket_apply, mul_ite, mul_one, mul_zero,
    bvDualEquiv_apply, bvChar, AddChar.compAddMonoidHom_apply, bvAddHom_apply, altChar_eq_signVal,
    zmod2RingEquivBool_dotProduct, Fintype.card_fun, ZMod.card, Finset.sum_ite_eq', Finset.mem_univ]
  push_cast
  rfl

/-- **Bernstein–Vazirani as an instance of the index-2 HSP algorithm** (Section 5, lines
445–446): running `indexQHSPState` on `bvFun s` with `altChar` produces the exact basis state
`|bvDualEquiv s⟩`, measuring `bvDualEquiv s` with probability `1` and recovering both `s` and
`H = bvSubgroup s`. -/
theorem bv_indexQHSPState [DecidableEq K] (s : K → ZMod 2) :
    indexQHSPState (bvFun s) altChar = ket (bvDualEquiv s) ∧
      measureProb (indexQHSPState (bvFun s) altChar) {bvDualEquiv s} = 1 ∧
      addCharKer (bvDualEquiv s) = bvSubgroup s := by
  have hst : indexQHSPState (bvFun s) altChar = ket (bvDualEquiv s) := by
    have h := (indexQHSPState_of_char_mul (f := bvFun s) (χ := altChar) (ρ := bvChar s)
      (fun x ↦ by simp [bvChar, bvAddHom_apply, bvFun])).1
    simpa [bvDualEquiv_apply, neg_bvChar, bvFun, zero_dotProduct] using h
  refine ⟨hst, ?_, by rw [bvDualEquiv_apply, addCharKer_bvChar]⟩
  simp [hst, measureProb_ket]

/-- **Direct bridge to `Cslib.Quantum.bernsteinVazirani`**: under `bitVecEquiv` and any
indexing `e : Fin N ≃ (K → Bool)`, the exact 1-query recovery of `s` by `indexQHSPState` matches
`Cslib.Quantum.regProb_run_bernsteinVazirani` on `Cslib.QueryComplexity.linearTable`. -/
theorem bv_cslib_bridge [DecidableEq K] {N : ℕ} (e : Fin N ≃ (K → Bool)) (s : K → ZMod 2) :
    measureProb (indexQHSPState (bvFun s) altChar) {bvDualEquiv s} = 1 ∧
      regProb (run (bernsteinVazirani e) (bernsteinVaziraniInit e)
        (linearTable e (bitVecEquiv s)) 1) (e.symm (bitVecEquiv s)) = 1 :=
  ⟨(bv_indexQHSPState s).2.1, regProb_run_bernsteinVazirani e (bitVecEquiv s)⟩

/-- **Single-sample Shor–Kitaev on Bernstein–Vazirani** (Section 5, line 446): when `s ≠ 0`,
single-sample Shor–Kitaev succeeds with probability `φ(2) / 2 = 1 / 2`, whereas the BV /
index-`2` HSP algorithm succeeds with probability `1`. -/
theorem bv_sk_singleSample_prob [DecidableEq K] {s : K → ZMod 2} (hs : s ≠ 0) (a : K → ZMod 2) :
    measureProb (qftEquiv (K → ZMod 2) (skCosetState (bvSubgroup s) a))
      (kerEqSet (bvSubgroup s)) = 1 / 2 := by
  rw [sk_singleSample_successProb_of_prime Nat.prime_two ((bvSubgroup_index s).2 hs) a]
  norm_num

end HadamardAndCslibBridge

section NonVacuityWitnesses

/-- Joint non-vacuity witness on concrete intended-domain objects:
1. Index-`3` subgroup `{0, 3} ≤ ZMod 6` (`[ZMod 6 : H] = 3`) with exact 1-query identification
   (`measureProb = 1`) and single-sample Shor–Kitaev probability `2 / 3`.
2. Non-cyclic index-`4` quotient `(ZMod 2 × ZMod 2) ⧸ ⊥` with `0` single-sample Shor–Kitaev and
   Section 4 recovery probability.
3. Nontrivial 3-bit Bernstein–Vazirani instance `s = ![1, 0, 1]` on `Fin 3 → ZMod 2`. -/
theorem intended_domain_nonvacuity :
    (∃ (H : AddSubgroup (ZMod 6)) (f : ZMod 6 → ZMod 3),
      HidesSubgroup f H ∧ H.index = 3 ∧
      measureProb (indexQHSPState f ZMod.stdAddChar) (kerEqSet H) = 1 ∧
      measureProb (qftEquiv (ZMod 6) (skCosetState H 0)) (kerEqSet H) = 2 / 3) ∧
    (¬ IsAddCyclic ((ZMod 2 × ZMod 2) ⧸ (⊥ : AddSubgroup (ZMod 2 × ZMod 2))) ∧
      measureProb (qftEquiv (ZMod 2 × ZMod 2) (skCosetState ⊥ 0))
        (kerEqSet (⊥ : AddSubgroup (ZMod 2 × ZMod 2))) = 0) ∧
    (let s : Fin 3 → ZMod 2 := ![1, 0, 1];
      s ≠ 0 ∧ (bvSubgroup s).index = 2 ∧
      measureProb (indexQHSPState (bvFun s) altChar) {bvDualEquiv s} = 1 ∧
      measureProb (qftEquiv (Fin 3 → ZMod 2) (skCosetState (bvSubgroup s) 0))
        (kerEqSet (bvSubgroup s)) = 1 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Witness 1: `ZMod 6 → ZMod 3` (reduction mod 3) hiding `{0, 3}` of index 3.
    let φRing : ZMod 6 →+* ZMod 3 := ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)
    let φ : ZMod 6 →+ ZMod 3 := φRing.toAddMonoidHom
    let H : AddSubgroup (ZMod 6) := φ.ker
    have hsurj : Function.Surjective φ := ZMod.ringHom_surjective φRing
    have hf : HidesSubgroup φ H := by
      rw [hidesSubgroup_iff]
      intro g₁ g₂
      simp [H, AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    have hidx : H.index = 3 := by
      let e := QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj
      rw [AddSubgroup.index, Nat.card_congr e.toEquiv, Nat.card_zmod]
    have hstd_ne : (ZMod.stdAddChar (N := 3)) ≠ 0 := by
      intro h0
      have := ZMod.injective_stdAddChar (N := 3)
        ((DFunLike.congr_fun h0 (1 : ZMod 3)).trans ZMod.stdAddChar.map_zero_eq_one.symm)
      revert this; decide
    refine ⟨H, φ, hf, hidx,
      (indexThree_identification (ZMod.card 3) hf (Or.inr hidx) hstd_ne).2, ?_⟩
    rw [sk_singleSample_successProb_of_prime (by decide : Nat.Prime 3) hidx 0]
    norm_num
  · -- Witness 2: Klein four-group `ZMod 2 × ZMod 2` quotient by `⊥` is non-cyclic.
    have hnc : ¬ IsAddCyclic ((ZMod 2 × ZMod 2) ⧸ (⊥ : AddSubgroup (ZMod 2 × ZMod 2))) := by
      intro hcyc
      have hcyc' : IsAddCyclic (ZMod 2 × ZMod 2) :=
        (QuotientAddGroup.quotientBot (G := ZMod 2 × ZMod 2)).symm.isAddCyclic.mpr hcyc
      obtain ⟨g, hg⟩ := hcyc'.exists_generator
      have h2 : ∀ x : ZMod 2 × ZMod 2, (2 : ℤ) • x = 0 := by
        intro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide
      have hcard : Fintype.card (ZMod 2 × ZMod 2) ≤ 2 := by
        have hsub : (Finset.univ : Finset (ZMod 2 × ZMod 2)) ⊆ {0, g} := by
          intro x _
          obtain ⟨n, rfl⟩ := hg x
          rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · have hzero : (k + k) • g = 0 := by
              rw [← two_mul, mul_comm, mul_zsmul, h2 g, zsmul_zero]
            simp [hzero]
          · have h1 : (2 * k + 1) • g = g := by
              rw [add_zsmul, one_zsmul, mul_comm, mul_zsmul, h2 g, zsmul_zero, zero_add]
            simp [h1]
        exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
      have h4 : Fintype.card (ZMod 2 × ZMod 2) = 4 := by decide
      omega
    exact ⟨hnc, sk_singleSample_successProb_of_not_isAddCyclic hnc 0⟩
  · -- Witness 3: 3-bit BV with `s = ![1, 0, 1]`.
    let s : Fin 3 → ZMod 2 := ![1, 0, 1]
    have hs : s ≠ 0 := by
      intro h
      have h0 := congrFun h 0
      revert h0; decide
    exact ⟨hs, (bvSubgroup_index s).2 hs, (bv_indexQHSPState s).2.1, bv_sk_singleSample_prob hs 0⟩

end NonVacuityWitnesses

end Papers.arxiv_2510_10538
