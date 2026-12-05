/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaithra P, Shushma Rani, R. Venkatesh,
   "Marked multi-colorings and marked chromatic polynomials of hypergraphs and subspace
   arrangements", arXiv:2507.20847 (v2), https://arxiv.org/abs/2507.20847. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20847.DefsArrangement

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2507_20847.BinomialSeries

/-!
# Marked Multi-Colorings and Characteristic Polynomials of Subspace Arrangements

Formalization of Section 6 (and Section 1 Theorem 2) of `arXiv:2507.20847v2` on standard Lean
axioms:

1. **Hyper-graphical arrangements and characteristic polynomials (`L1412–1416`)**:
   `hypergraphArrMatrices`, `hypergraphSubspaceArr`, `hypergraphPowersetPoly`,
   `natCard_intModComplement_hypergraphArr_eq_chromaticCount`,
   `charPolySubspace_hypergraphSubspaceArr_eq`, and
   `eval_charPolySubspace_hypergraphArr_eq_chromaticCount`.
2. **Section 6 support-condition discrepancy (`supp(m) ⊂neq [n]`, `L1441–1442`)**:
   `err1Mat`, `err1Hypergraph`, `markedArrColoringCountLiteral_err1_eq_four`,
   `markedArrColoringCount_err1_eq_two`, `markedChromaticCount_err1Hypergraph_eq_two`, and
   `markedArrColoringCountLiteral_err1_ne_markedArrColoringCount`.
3. **Hyper-graphical marked coloring coincidence (Proposition, `L1487–1493`)**:
   `subspaceSupp_hypergraphArrMat`, `markedArrColoringCount_hypergraphArr_eq`, and
   `markedArrChromaticPoly_hypergraphArr_eq`.
4. **Main theorem for subspace arrangements (`mainthmarrangement`, `L280–288` & `L1646–1674`)**:
   `markedArrColoringCount_eq_sum_clan_complement`,
   `exists_threshold_markedArrColoringCount_eq_eval_markedArrChromaticPoly`,
   `eval_markedArrChromaticPoly_hypergraphArr_eq_markedChromaticCount_of_ringChar_ge`, and
   `markedArrChromaticPoly_hypergraphArr_eq_of_forall_prime_eval_eq`.
5. **Unmarked clan formula and parameterized independence series (Corollary 1, `L1460–1468` &
   `L1678–1685`)**:
   `allOnesPartition`, `markedArrChromaticPoly_empty_eq`, `markedArrChromaticPoly_zero`, and
   `binomialPow_markedArrIndepSeriesAt`.
6. **Rota sign-alternation and `v2` Corollary 2 (`L1694–1704`)**:
   `clanArr_isHyperplane_of_isHyperplane`,
   `sign_eval_neg_markedArrChromaticPoly_nonneg_of_hyperplane`,
   `seriesNonneg_evalNegX_markedArrIndepSeriesAt_neg`, and `nonvacuity_cor2_err1Mat`.

## Source correspondence

- `main-myversionupdatedoct26.tex` (`arXiv:2507.20847v2`): Section 1
  (lines 280–288), Section 6 (lines 1412–1416, 1441–1442, 1460–1468, 1487–1493, 1646–1704).

## Formalization notes

- Definition (`main-myversionupdatedoct26.tex:1441–1442`):
  `markedArrColoringCountLiteral_err1_eq_four` vs. `markedArrColoringCount_err1_eq_two` documents
  the `supp(m) ⊂neq [n]` support-condition discrepancy; the `supp(H_s) ⊆ supp(m)` formulation
  `IsMarkedArrColoring` satisfies `markedArrColoringCount_hypergraphArr_eq`,
  `markedArrChromaticPoly_hypergraphArr_eq`, and
  `exists_threshold_markedArrColoringCount_eq_eval_markedArrChromaticPoly`.
- Corollary 2 (`main-myversionupdatedoct26.tex:1694–1704`): `v2` already states Corollary 2 as
  `I_{-q}(𝒜, -x)^{-q} ≥ 0` for `q ≥ 1` (`main-myversionupdatedoct26.tex:1694–1704`), formalized
  directly via `seriesNonneg_evalNegX_markedArrIndepSeriesAt_neg` (with witness
  `nonvacuity_cor2_err1Mat`) alongside
  `sign_eval_neg_markedArrChromaticPoly_nonneg_of_hyperplane`.
-/

public section

namespace Papers.arxiv_2507_20847

open scoped Hypergraph Finset Polynomial
open HyperplaneArrangement
open Module (finrank)

/-! ### 1. Hyper-Graphical Arrangements and Chromatic Polynomials -/

section HypergraphArrangements

/-- Integer defining-matrix family of the hyper-graphical arrangement `𝒜_H` indexed by the
finite hyperedges of `H`. -/
noncomputable def hypergraphArrMatrices {n : ℕ} (H : Hypergraph (Fin n)) :
    {e : Finset (Fin n) // (e : Set (Fin n)) ∈ E(H)} →
      Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ :=
  fun e ↦ hypergraphArrMat e.1

lemma hypergraphArrMatrices_def {n : ℕ} (H : Hypergraph (Fin n)) :
    hypergraphArrMatrices H = fun e ↦ hypergraphArrMat e.1 := by
  rfl

@[simp] theorem hypergraphArrMatrices_apply {n : ℕ} (H : Hypergraph (Fin n))
    (e : {e : Finset (Fin n) // (e : Set (Fin n)) ∈ E(H)}) :
    hypergraphArrMatrices H e = hypergraphArrMat e.1 := by
  rfl

/-- Hyper-graphical linear subspace arrangement `𝒜_H` over `K` in `Fin n → K`. -/
noncomputable def hypergraphSubspaceArr (K : Type*) [CommRing K] {n : ℕ}
    (H : Hypergraph (Fin n)) : Finset (Submodule K (Fin n → K)) := by
  classical exact intSubspaceArr K Finset.univ (hypergraphArrMatrices H)

lemma hypergraphSubspaceArr_def (K : Type*) [CommRing K] {n : ℕ} (H : Hypergraph (Fin n))
    [Fintype {e : Finset (Fin n) // (e : Set (Fin n)) ∈ E(H)}] :
    hypergraphSubspaceArr K H = intSubspaceArr K Finset.univ (hypergraphArrMatrices H) := by
  classical
  simp only [hypergraphSubspaceArr]
  congr 1
  ext
  simp

@[simp] theorem mem_hypergraphSubspaceArr_iff (K : Type*) [CommRing K] {n : ℕ}
    {H : Hypergraph (Fin n)} {W : Submodule K (Fin n → K)} :
    W ∈ hypergraphSubspaceArr K H ↔
      ∃ e : Finset (Fin n), (e : Set (Fin n)) ∈ E(H) ∧
        intMatrixSubspace K (hypergraphArrMat e).2 = W := by
  classical
  rw [hypergraphSubspaceArr_def, mem_intSubspaceArr_iff]
  exact ⟨fun ⟨e, _, he⟩ ↦ ⟨e.1, e.2, he⟩, fun ⟨e, he, hW⟩ ↦ ⟨⟨e, he⟩, Finset.mem_univ _, hW⟩⟩

/-- Powerset chromatic polynomial `∑_{S ⊆ E(H)} (-1)^{|S|} X^{c(S)}` in `ℤ[X]`. -/
noncomputable def hypergraphPowersetPoly {n : ℕ} (H : Hypergraph (Fin n)) : Polynomial ℤ := by
  classical
  exact ∑ S ∈ (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).powerset.toFinset,
    Polynomial.C ((-1 : ℤ) ^ S.ncard) * Polynomial.X ^ (H.spanningSub S).componentCount

lemma hypergraphPowersetPoly_def {n : ℕ} (H : Hypergraph (Fin n)) :
    hypergraphPowersetPoly H =
      ∑ S ∈ (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).powerset.toFinset,
        Polynomial.C ((-1 : ℤ) ^ S.ncard) *
          Polynomial.X ^ (H.spanningSub S).componentCount := by
  rfl

theorem eval_hypergraphPowersetPoly {n : ℕ} (H : Hypergraph (Fin n)) (q : ℕ) :
    (hypergraphPowersetPoly H).eval (q : ℤ) = (H.chromaticCount q : ℤ) := by
  rw [hypergraphPowersetPoly_def,
    show Polynomial.eval (q : ℤ) _ = Polynomial.eval₂ (RingHom.id ℤ) (q : ℤ) _ from rfl,
    Polynomial.eval₂_finsetSum, H.chromaticCount_eq_sum_powerset (Set.toFinite V(H)) q]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp

private lemma isSimpleHypergraph_card_ge_two {n : ℕ} {H : Hypergraph (Fin n)}
    (hH : IsSimpleHypergraph H) {e : Finset (Fin n)} (he : (e : Set (Fin n)) ∈ E(H)) :
    2 ≤ e.card := by
  have h2 := (isSimpleHypergraph_iff.mp hH).2.1 (e : Set (Fin n)) he
  simpa [Set.ncard_coe_finset] using h2

private lemma isSimpleHypergraph_arr_ne_zero {n : ℕ} {H : Hypergraph (Fin n)}
    (hH : IsSimpleHypergraph H) (e : {e : Finset (Fin n) // (e : Set (Fin n)) ∈ E(H)}) :
    (hypergraphArrMatrices H e).2 ≠ 0 :=
  hypergraphArrMat_ne_zero (isSimpleHypergraph_card_ge_two hH e.2)

/-- Finite-field complement count of the hyper-graphical arrangement `𝒜_H` equals
`H.chromaticCount |F|` for every finite field `F` and simple hypergraph `H`. -/
theorem natCard_intModComplement_hypergraphArr_eq_chromaticCount
    (F : Type*) [Field F] [Fintype F] {n : ℕ} {H : Hypergraph (Fin n)}
    (hH : IsSimpleHypergraph H)
    [Fintype {e : Finset (Fin n) // (e : Set (Fin n)) ∈ E(H)}] :
    Nat.card ↥(intModComplement F Finset.univ (hypergraphArrMatrices H)) =
      H.chromaticCount (Fintype.card F) := by
  classical
  let φ : F ≃ Fin (Fintype.card F) := Fintype.equivFin F
  have hiff : ∀ v : Fin n → F,
      v ∈ intModComplement F Finset.univ (hypergraphArrMatrices H) ↔
        H.IsProperColoring fun i ↦ φ (v i) := by
    intro v
    rw [mem_intModComplement_iff, Hypergraph.isProperColoring_def]
    constructor
    · intro hv e heE
      have heFin : e.Finite := Set.toFinite e
      let ef : Finset (Fin n) := heFin.toFinset
      have hef : (ef : Set (Fin n)) = e := Set.Finite.coe_toFinset heFin
      have hnot := hv ⟨ef, hef.symm ▸ heE⟩ (Finset.mem_univ _)
      rw [hypergraphArrMatrices_apply, mem_intMatrixSubspace_hypergraphArrMat_iff
        (K := F) (isSimpleHypergraph_card_ge_two hH (hef.symm ▸ heE))] at hnot
      push Not at hnot
      obtain ⟨a, ha, b, hb, hab⟩ := hnot
      refine ⟨a, ?_, b, ?_, fun hEq ↦ hab (φ.injective hEq)⟩
      · rwa [← hef]
      · rwa [← hef]
    · intro hprop ⟨e, he⟩ _
      rw [hypergraphArrMatrices_apply,
        mem_intMatrixSubspace_hypergraphArrMat_iff (K := F) (isSimpleHypergraph_card_ge_two hH he)]
      push Not
      obtain ⟨a, ha, b, hb, hab⟩ := hprop (e : Set (Fin n)) he
      exact ⟨a, ha, b, hb, fun hEq ↦ hab (congrArg φ hEq)⟩
  let eEquiv : ↥(intModComplement F Finset.univ (hypergraphArrMatrices H)) ≃
      {c : Fin n → Fin (Fintype.card F) // H.IsProperColoring c} :=
    { toFun := fun v ↦ ⟨fun i ↦ φ (v.1 i), (hiff v.1).mp v.2⟩
      invFun := fun c ↦ ⟨fun i ↦ φ.symm (c.1 i), (hiff _).mpr (by simpa using c.2)⟩
      left_inv := fun v ↦ Subtype.ext <| funext fun i ↦ φ.symm_apply_apply (v.1 i)
      right_inv := fun c ↦ Subtype.ext <| funext fun i ↦ φ.apply_symm_apply (c.1 i) }
  rw [Nat.card_congr eEquiv,
    ← H.chromaticCount_eq_card_isProperColoring (isSimpleHypergraph_iff.mp hH).1 (Fintype.card F)]

/-- Characteristic polynomial of `hypergraphSubspaceArr ℝ H` equals `hypergraphPowersetPoly H`. -/
theorem charPolySubspace_hypergraphSubspaceArr_eq {n : ℕ} {H : Hypergraph (Fin n)}
    (hH : IsSimpleHypergraph H) :
    charPolySubspace (hypergraphSubspaceArr ℝ H) = hypergraphPowersetPoly H := by
  classical
  rw [hypergraphSubspaceArr_def]
  refine charPolySubspace_eq_of_forall_prime_ge Finset.univ (hypergraphArrMatrices H)
    (fun e _ ↦ isSimpleHypergraph_arr_ne_zero hH e) (N₀ := 2) fun p _ _ ↦ ?_
  rw [natCard_intModComplement_hypergraphArr_eq_chromaticCount (ZMod p) hH, ZMod.card,
    eval_hypergraphPowersetPoly]

/-- **Section 6 Theorem (L1412–1426)**: for every simple hypergraph `H` and every `q : ℕ`,
`(charPolySubspace (hypergraphSubspaceArr ℝ H)).eval (q : ℤ) = (H.chromaticCount q : ℤ)`. -/
theorem eval_charPolySubspace_hypergraphArr_eq_chromaticCount {n : ℕ} {H : Hypergraph (Fin n)}
    (hH : IsSimpleHypergraph H) (q : ℕ) :
    (charPolySubspace (hypergraphSubspaceArr ℝ H)).eval (q : ℤ) = (H.chromaticCount q : ℤ) := by
  rw [charPolySubspace_hypergraphSubspaceArr_eq hH, eval_hypergraphPowersetPoly]

end HypergraphArrangements

/-! ### 2. Section 6 Support-Condition Discrepancy: `supp(m) ⊂neq [n]` Counterexample -/

section SupportConditionCounterexample

/-- Single hyperplane `x₀ = x₁` in `ℝ^3`, illustrating the literal support condition in
`IsMarkedArrColoringLiteral` (`main-myversionupdatedoct26.tex:1441–1442`) at `m = ![1, 1, 0]`,
`S = ∅`, `F = ZMod 2`. -/
def err1Mat : Fin 1 → Σ r : ℕ, Matrix (Fin r) (Fin 3) ℤ :=
  fun _ ↦ ⟨1, Matrix.of fun _ j ↦ if (j : ℕ) = 0 then 1 else if (j : ℕ) = 1 then -1 else 0⟩

lemma err1Mat_def :
    err1Mat = fun _ ↦
      ⟨1, Matrix.of fun _ j ↦ if (j : ℕ) = 0 then 1 else if (j : ℕ) = 1 then -1 else 0⟩ := by
  rfl

private lemma mem_intMatrixSubspace_err1Mat_iff (K : Type*) [CommRing K] (v : Fin 3 → K) :
    v ∈ intMatrixSubspace K (err1Mat 0).2 ↔ v 0 = v 1 := by
  rw [mem_intMatrixSubspace_iff_forall]
  change (∀ i : Fin 1, ∑ j : Fin 3, ((err1Mat 0).2 i j : K) * v j = 0) ↔ v 0 = v 1
  rw [Fin.forall_fin_one, Fin.sum_univ_three]
  simp [err1Mat, add_neg_eq_zero]

private lemma subspaceSupp_err1Mat :
    subspaceSupp (intMatrixSubspace ℝ (err1Mat 0).2) = ({0, 1} : Finset (Fin 3)) := by
  ext j
  rw [mem_subspaceSupp_iff, mem_intMatrixSubspace_err1Mat_iff]
  fin_cases j <;> simp

/-- Simple hypergraph on `Fin 3` with single edge `{0, 1}`. -/
def err1Hypergraph : Hypergraph (Fin 3) where
  vertexSet := Set.univ
  edgeSet := {{0, 1}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

lemma err1Hypergraph_def :
    err1Hypergraph =
      { vertexSet := Set.univ
        edgeSet := {{0, 1}}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := by
  rfl

theorem isSimpleHypergraph_err1Hypergraph : IsSimpleHypergraph err1Hypergraph := by
  rw [isSimpleHypergraph_iff]
  refine ⟨rfl, fun e he ↦ ?_, fun e he f hf _ ↦ ?_⟩
  · simp only [err1Hypergraph, Set.mem_singleton_iff] at he
    rw [he, Set.ncard_pair (by decide)]
  · simp only [err1Hypergraph, Set.mem_singleton_iff] at he hf
    rw [he, hf]

private lemma card_tuple_110_iff {α : Type*} (C : Fin 3 → Multiset α) :
    (∀ i : Fin 3, (C i).card = (![1, 1, 0] : Fin 3 → ℕ) i) ↔
      ∃ a b : α, C 0 = {a} ∧ C 1 = {b} ∧ C 2 = 0 := by
  refine ⟨fun hcard ↦ ?_, fun ⟨a, b, h0, h1, h2⟩ i ↦ ?_⟩
  · obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp (hcard 0)
    obtain ⟨b, hb⟩ := Multiset.card_eq_one.mp (hcard 1)
    exact ⟨a, b, ha, hb, Multiset.card_eq_zero.mp (hcard 2)⟩
  · fin_cases i <;> simp [h0, h1, h2]

private lemma nodup_tuple_110 {α : Type*} (a b : α) :
    ∀ i : Fin 3, (![{a}, {b}, (0 : Multiset α)] i).Nodup := fun i ↦ by
  fin_cases i <;> simp

/-- Under the literal definition (`main-myversionupdatedoct26.tex:1441–1442`), every choice of
singletons `C₀, C₁` with `C₂ = 0` satisfies the universal `x j ∈ C j` clause, giving `4`
colorings over `ZMod 2`. -/
theorem markedArrColoringCountLiteral_err1_eq_four :
    markedArrColoringCountLiteral (ZMod 2) err1Mat ∅ ![1, 1, 0] = 4 := by
  classical
  let f : ZMod 2 × ZMod 2 → {C : Fin 3 → Multiset (ZMod 2) //
      IsMarkedArrColoringLiteral (ZMod 2) err1Mat ∅ ![1, 1, 0] C} :=
    fun p ↦ ⟨![{p.1}, {p.2}, 0], (isMarkedArrColoringLiteral_def _ _ _ _ _).mpr
      ⟨fun i _ ↦ nodup_tuple_110 p.1 p.2 i,
        (card_tuple_110_iff _).mpr ⟨p.1, p.2, rfl, rfl, rfl⟩,
        fun _ ⟨x, hx, _⟩ ↦ by simpa using hx 2⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun p q hpq ↦ ?_, fun ⟨C, hC⟩ ↦ ?_⟩
    · have h0 := congrFun (congrArg Subtype.val hpq) 0
      have h1 := congrFun (congrArg Subtype.val hpq) 1
      simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Multiset.singleton_inj] at h0 h1
      exact Prod.ext h0 h1
    · obtain ⟨_, hcard, _⟩ := (isMarkedArrColoringLiteral_def _ _ _ _ _).mp hC
      obtain ⟨a, b, h0, h1, h2⟩ := (card_tuple_110_iff C).mp hcard
      refine ⟨(a, b), Subtype.ext <| funext fun i ↦ ?_⟩
      fin_cases i <;> simp [f, h0, h1, h2]
  rw [markedArrColoringCountLiteral_def, ← Nat.card_congr (Equiv.ofBijective f hbij),
    Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card]

/-- Under the repaired definition `IsMarkedArrColoring`, `err1Mat` admits `2` colorings over
`ZMod 2` for `m = ![1, 1, 0]`, `S = ∅`. -/
theorem markedArrColoringCount_err1_eq_two :
    markedArrColoringCount (ZMod 2) err1Mat ∅ ![1, 1, 0] = 2 := by
  classical
  have hsupp : supp (![1, 1, 0] : Fin 3 → ℕ) = {0, 1} := by
    ext j; fin_cases j <;> simp
  let f : ZMod 2 → {C : Fin 3 → Multiset (ZMod 2) //
      IsMarkedArrColoring (ZMod 2) err1Mat ∅ ![1, 1, 0] C} :=
    fun a ↦ ⟨![{a}, {a + 1}, 0], (isMarkedArrColoring_iff).mpr
      ⟨fun i _ ↦ nodup_tuple_110 a (a + 1) i,
        (card_tuple_110_iff _).mpr ⟨a, a + 1, rfl, rfl, rfl⟩,
        fun s _ ⟨x, hx, hxsub⟩ ↦ by
          rw [Fin.eq_zero s, mem_intMatrixSubspace_err1Mat_iff] at hxsub
          have hx0 : x 0 = a := by simpa using hx 0 (by rw [hsupp]; simp)
          have hx1 : x 1 = a + 1 := by simpa using hx 1 (by rw [hsupp]; simp)
          have hbad : a = a + 1 := hx0.symm.trans (hxsub.trans hx1)
          exact one_ne_zero (add_left_cancel (a := a) (by simpa using hbad.symm))⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun a b hab ↦ ?_, fun ⟨C, hC⟩ ↦ ?_⟩
    · have h0 := congrFun (congrArg Subtype.val hab) 0
      simpa [f] using h0
    · obtain ⟨_, hcard, hcol⟩ := isMarkedArrColoring_iff.mp hC
      obtain ⟨a, b, h0, h1, h2⟩ := (card_tuple_110_iff C).mp hcard
      have hne : a ≠ b := fun hab ↦ by
        subst hab
        refine hcol 0 (by rw [subspaceSupp_err1Mat, hsupp]) ⟨![a, a, 0], fun j hj ↦ ?_, ?_⟩
        · rw [hsupp] at hj; rcases Finset.mem_insert.mp hj with rfl | hj1
          · simp [h0]
          · rw [Finset.mem_singleton.mp hj1]; simp [h1]
        · rw [mem_intMatrixSubspace_err1Mat_iff]; rfl
      have hb : b = a + 1 := by
        fin_cases a <;> fin_cases b <;> first | rfl | exact absurd rfl hne
      refine ⟨a, Subtype.ext <| funext fun i ↦ ?_⟩
      fin_cases i <;> simp [f, h0, hb ▸ h1, h2]
  rw [markedArrColoringCount_def, ← Nat.card_congr (Equiv.ofBijective f hbij),
    Nat.card_eq_fintype_card, ZMod.card]

/-- The hypergraph `err1Hypergraph` also has `2` colorings for `m = ![1, 1, 0]`, `q = 2`. -/
theorem markedChromaticCount_err1Hypergraph_eq_two :
    markedChromaticCount ∅ err1Hypergraph ![1, 1, 0] 2 = 2 := by
  classical
  let f : Fin 2 → {g : Fin 3 → Multiset (Fin 2) //
      IsMarkedColoring ∅ err1Hypergraph ![1, 1, 0] 2 g} :=
    fun a ↦ ⟨![{a}, {1 - a}, 0], isMarkedColoring_iff.mpr
      ⟨fun v _ ↦ nodup_tuple_110 a (1 - a) v,
        (card_tuple_110_iff _).mpr ⟨a, 1 - a, rfl, rfl, rfl⟩,
        fun e he ⟨c, hc⟩ ↦ by
          simp only [err1Hypergraph, Set.mem_singleton_iff] at he
          subst he
          have hc0 : c = a := by simpa using hc 0 (by simp)
          have hc1 : c = 1 - a := by simpa using hc 1 (by simp)
          have hbad : a = 1 - a := hc0.symm.trans hc1
          omega⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun a b hab ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
    · have h0 := congrFun (congrArg Subtype.val hab) 0
      simpa [f] using h0
    · obtain ⟨_, hcard, hcol⟩ := isMarkedColoring_iff.mp hg
      obtain ⟨a, b, h0, h1, h2⟩ := (card_tuple_110_iff g).mp hcard
      have hne : a ≠ b := fun hab ↦ by
        subst hab
        refine hcol {0, 1} rfl ⟨a, fun v hv ↦ ?_⟩
        rcases hv with rfl | rfl <;> simp [h0, h1]
      have hb : b = 1 - a := by omega
      refine ⟨a, Subtype.ext <| funext fun i ↦ ?_⟩
      fin_cases i <;> simp [f, h0, hb ▸ h1, h2]
  rw [markedChromaticCount_def, ← Nat.card_congr (Equiv.ofBijective f hbij),
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Disproof separating literal `IsMarkedArrColoringLiteral` (`4`) from `IsMarkedArrColoring`
(`2`) at `err1Mat`, `m = ![1, 1, 0]`, `S = ∅`, `F = ZMod 2`. -/
theorem markedArrColoringCountLiteral_err1_ne_markedArrColoringCount :
    markedArrColoringCountLiteral (ZMod 2) err1Mat ∅ ![1, 1, 0] ≠
      markedArrColoringCount (ZMod 2) err1Mat ∅ ![1, 1, 0] := by
  rw [markedArrColoringCountLiteral_err1_eq_four, markedArrColoringCount_err1_eq_two]
  decide

end SupportConditionCounterexample

/-! ### 3. Hyper-Graphical Marked Coloring Coincidence (Proposition, L1487–1493) -/

section HypergraphMarkedCoincidence

/-- For `2 ≤ e.card`, the coordinate support of `ker(hypergraphArrMat e)` in `ℝ^n` is `e`. -/
theorem subspaceSupp_hypergraphArrMat {n : ℕ} {e : Finset (Fin n)} (he : 2 ≤ e.card) :
    subspaceSupp (intMatrixSubspace ℝ (hypergraphArrMat e).2) = e := by
  ext j
  rw [mem_subspaceSupp_iff, mem_intMatrixSubspace_hypergraphArrMat_iff (K := ℝ) he]
  constructor
  · intro hnot
    by_contra hj
    apply hnot
    intro a ha b hb
    have haj : a ≠ j := fun h ↦ hj (h ▸ ha)
    have hbj : b ≠ j := fun h ↦ hj (h ▸ hb)
    simp [Pi.single_eq_of_ne haj, Pi.single_eq_of_ne hbj]
  · intro hj hall
    have hlt : 1 < (e.erase j).card + 1 := by
      rw [Finset.card_erase_add_one hj]; exact he
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (e.erase j).card)
    obtain ⟨hbj, hbe⟩ := Finset.mem_erase.mp hb
    have heq := hall j hj b hbe
    simp [Pi.single_eq_same, Pi.single_eq_of_ne hbj] at heq

/-- **Section 6 Proposition (L1487–1493)**: for any simple hypergraph `H` and finite field `F`,
repaired `S`-marked `F`-colorings of the hyper-graphical arrangement `𝒜_H` are equinumerous
with `S`-marked `|F|`-colorings of `H`. -/
theorem markedArrColoringCount_hypergraphArr_eq (F : Type*) [Field F] [Fintype F] {p n : ℕ}
    {H : Hypergraph (Fin n)} (hH : IsSimpleHypergraph H)
    (eIdx : Fin p ≃ {e : Finset (Fin n) // (e : Set (Fin n)) ∈ E(H)})
    (S : Finset (Fin n)) (m : Fin n → ℕ) :
    markedArrColoringCount F (fun s ↦ hypergraphArrMat (eIdx s).1) S m =
      markedChromaticCount S H m (Fintype.card F) := by
  classical
  let φ : F ≃ Fin (Fintype.card F) := Fintype.equivFin F
  let M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ := fun s ↦ hypergraphArrMat (eIdx s).1
  have hiff : ∀ C : Fin n → Multiset F,
      IsMarkedArrColoring F M S m C ↔
        IsMarkedColoring S H m (Fintype.card F) fun i ↦ (C i).map φ := by
    intro C
    rw [isMarkedArrColoring_iff, isMarkedColoring_iff]
    simp only [Multiset.card_map]
    refine and_congr
      (forall₂_congr fun i _ ↦ (Multiset.nodup_map_iff_of_injective φ.injective).symm)
      (and_congr_right fun hcard ↦ ?_)
    constructor
    · intro hC e heE ⟨c, hc⟩
      have heFin : e.Finite := Set.toFinite e
      let ef : Finset (Fin n) := heFin.toFinset
      have hef : (ef : Set (Fin n)) = e := Set.Finite.coe_toFinset heFin
      let s : Fin p := eIdx.symm ⟨ef, hef.symm ▸ heE⟩
      have hes : (eIdx s).1 = ef := congrArg Subtype.val (eIdx.apply_symm_apply _)
      have h2 : 2 ≤ (eIdx s).1.card := isSimpleHypergraph_card_ge_two hH (eIdx s).2
      have he_sub : (eIdx s).1 ⊆ supp m := fun v hv ↦ by
        rw [mem_supp_iff, ← hcard v]
        have hve : v ∈ e := by rw [← hef, ← hes]; exact hv
        have hpos : 0 < ((C v).map φ).card :=
          Multiset.card_pos_iff_exists_mem.mpr ⟨c, hc v hve⟩
        rw [Multiset.card_map] at hpos
        exact hpos.ne'
      have hsupp_sub : subspaceSupp (intMatrixSubspace ℝ (M s).2) ⊆ supp m := by
        dsimp only [M]; rw [subspaceSupp_hypergraphArrMat h2]; exact he_sub
      refine hC s hsupp_sub ⟨fun j ↦ if hj : j ∈ supp m then
          if j ∈ (eIdx s).1 then φ.symm c else Classical.choose
            (Multiset.card_pos_iff_exists_mem.mp (by
              rw [hcard j]; exact Nat.pos_of_ne_zero (mem_supp_iff.mp hj)))
        else 0, fun j hj ↦ ?_, ?_⟩
      · simp only [hj, ↓reduceDIte]
        split_ifs with hj'
        · have hj_e : j ∈ e := by rw [← hef, ← hes]; exact hj'
          obtain ⟨x, hx, hxc⟩ := Multiset.mem_map.mp (hc j hj_e)
          rw [← hxc, Equiv.symm_apply_apply]
          exact hx
        · exact Classical.choose_spec (Multiset.card_pos_iff_exists_mem.mp (by
            rw [hcard j]; exact Nat.pos_of_ne_zero (mem_supp_iff.mp hj)))
      · dsimp only [M]
        rw [mem_intMatrixSubspace_hypergraphArrMat_iff (K := F) h2]
        intro a ha b hb
        simp [he_sub ha, he_sub hb, ha, hb]
    · intro hC s hs ⟨x, hx, hxsub⟩
      have h2 : 2 ≤ (eIdx s).1.card := isSimpleHypergraph_card_ge_two hH (eIdx s).2
      dsimp only [M] at hs hxsub
      rw [subspaceSupp_hypergraphArrMat h2] at hs
      rw [mem_intMatrixSubspace_hypergraphArrMat_iff (K := F) h2] at hxsub
      obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < (eIdx s).1.card)
      refine hC ((eIdx s).1 : Set (Fin n)) (eIdx s).2 ⟨φ (x a₀), fun v hv ↦ ?_⟩
      have hve : v ∈ (eIdx s).1 := hv
      rw [← hxsub v hve a₀ ha₀]
      exact Multiset.mem_map_of_mem φ (hx v (hs hve))
  let eEquiv : {C : Fin n → Multiset F // IsMarkedArrColoring F M S m C} ≃
      {f : Fin n → Multiset (Fin (Fintype.card F)) //
        IsMarkedColoring S H m (Fintype.card F) f} :=
    { toFun := fun C ↦ ⟨fun i ↦ (C.1 i).map φ, (hiff C.1).mp C.2⟩
      invFun := fun f ↦ ⟨fun i ↦ (f.1 i).map φ.symm, (hiff _).mpr (by
        have hmap : (fun i ↦ ((f.1 i).map φ.symm).map φ) = f.1 := by
          ext i c; simp [Multiset.map_map]
        simpa [hmap] using f.2)⟩
      left_inv := fun C ↦ Subtype.ext <| funext fun i ↦ by simp [Multiset.map_map]
      right_inv := fun f ↦ Subtype.ext <| funext fun i ↦ by simp [Multiset.map_map] }
  rw [markedArrColoringCount_def, markedChromaticCount_def, Nat.card_congr eEquiv]

end HypergraphMarkedCoincidence

/-! ### 4. Main Theorem for Marked Arrangement Polynomials (`mainthmarrangement`) -/

section MainArrangementTheorem

private noncomputable def partitionOfMultiset {α : Type*} [DecidableEq α] (s : Multiset α)
    (k : ℕ) (hk : s.card = k) : Nat.Partition k where
  parts := s.toFinset.val.map fun a ↦ s.count a
  parts_pos hi := by
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hi
    exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (Finset.mem_def.mpr ha))
  parts_sum := by
    rw [← hk]
    exact Multiset.toFinset_sum_count_eq s

private lemma parts_partitionOfMultiset_of_nodup {α : Type*} [DecidableEq α] {s : Multiset α}
    (k : ℕ) (hk : s.card = k) (hs : s.Nodup) :
    (partitionOfMultiset s k hk).parts = Multiset.replicate k 1 := by
  have h1 : ∀ a ∈ s.toFinset.val, s.count a = 1 := fun a ha ↦
    Multiset.nodup_iff_count_eq_one.mp hs a (Multiset.mem_toFinset.mp (Finset.mem_def.mpr ha))
  rw [show (partitionOfMultiset s k hk).parts = s.toFinset.val.map fun a ↦ s.count a from rfl,
    Multiset.map_congr rfl h1, Multiset.map_const', ← hk]
  change Multiset.replicate s.toFinset.card 1 = Multiset.replicate s.card 1
  rw [Multiset.toFinset_card_of_nodup hs]

private noncomputable def partFun {n : ℕ} {m : Fin n → ℕ}
    (lam : ∀ i : Fin n, Nat.Partition (m i)) (i : Fin n) (r : Fin (lam i).parts.card) : ℕ :=
  ((lam i).parts.sort (· ≥ ·)).get (r.cast (Multiset.length_sort (· ≥ ·)).symm)

private lemma multiset_map_partFun {n : ℕ} {m : Fin n → ℕ}
    (lam : ∀ i : Fin n, Nat.Partition (m i)) (i : Fin n) :
    Finset.univ.val.map (partFun lam i) = (lam i).parts := by
  let L := (lam i).parts.sort (· ≥ ·)
  have hlen : L.length = (lam i).parts.card := Multiset.length_sort (· ≥ ·)
  have hL : (L : Multiset ℕ) = (lam i).parts := Multiset.sort_eq _ _
  suffices h : (Finset.univ : Finset (Fin (lam i).parts.card)).val.map (partFun lam i) =
      (L : Multiset ℕ) from h.trans hL
  have hfin : (Finset.univ : Finset (Fin (lam i).parts.card)).val.map (partFun lam i) =
      ((List.finRange L.length).map L.get : Multiset ℕ) := by
    have hr : (Finset.univ : Finset (Fin (lam i).parts.card)).val =
        (List.finRange (lam i).parts.card : Multiset (Fin (lam i).parts.card)) := rfl
    rw [hr, Multiset.map_coe]
    congr 1
    refine List.ext_getElem (by simp [hlen]) fun j hj1 hj2 ↦ ?_
    simp [partFun, L, List.get_eq_getElem]
  simpa [List.map_get_finRange] using hfin

private lemma partFun_pos {n : ℕ} {m : Fin n → ℕ} (lam : ∀ i : Fin n, Nat.Partition (m i))
    (i : Fin n) (r : Fin (lam i).parts.card) : 0 < partFun lam i r := by
  have hmem : partFun lam i r ∈ (lam i).parts := by
    rw [← multiset_map_partFun lam i]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ r)
  exact (lam i).parts_pos hmem

private lemma partFun_le {n : ℕ} {m : Fin n → ℕ} (lam : ∀ i : Fin n, Nat.Partition (m i))
    (i : Fin n) (r : Fin (lam i).parts.card) : partFun lam i r ≤ m i := by
  have hmem : partFun lam i r ∈ (lam i).parts := by
    rw [← multiset_map_partFun lam i]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ r)
  exact (lam i).le_of_mem_parts hmem

private lemma sum_partFun {n : ℕ} {m : Fin n → ℕ} (lam : ∀ i : Fin n, Nat.Partition (m i))
    (i : Fin n) : ∑ r : Fin (lam i).parts.card, partFun lam i r = m i := by
  change (Finset.univ.val.map (partFun lam i)).sum = m i
  rw [multiset_map_partFun lam i, (lam i).parts_sum]

private noncomputable def coloringOfVec {F : Type*} {n : ℕ} {m : Fin n → ℕ}
    (lam : ∀ i : Fin n, Nat.Partition (m i)) (v : Fin (clanDim lam) → F) :
    Fin n → Multiset F :=
  fun i ↦ ∑ r : Fin (lam i).parts.card,
    Multiset.replicate (partFun lam i r) (v (finSigmaFinEquiv ⟨i, r⟩))

private lemma count_coloringOfVec_of_inj {F : Type*} [DecidableEq F] {n : ℕ} {m : Fin n → ℕ}
    (lam : ∀ i : Fin n, Nat.Partition (m i)) {v : Fin (clanDim lam) → F}
    {i : Fin n} (hinj : Function.Injective fun r ↦ v (finSigmaFinEquiv ⟨i, r⟩))
    (r : Fin (lam i).parts.card) :
    (coloringOfVec lam v i).count (v (finSigmaFinEquiv ⟨i, r⟩)) = partFun lam i r := by
  rw [coloringOfVec, Multiset.count_sum']
  rw [Finset.sum_eq_single r]
  · simp
  · intro s _ hsr
    have hne : v (finSigmaFinEquiv ⟨i, s⟩) ≠ v (finSigmaFinEquiv ⟨i, r⟩) :=
      fun h ↦ hsr (hinj h)
    simp [Multiset.count_replicate, hne]
  · intro hr; exact (hr (Finset.mem_univ r)).elim

private lemma mem_coloringOfVec_iff {F : Type*} {n : ℕ} {m : Fin n → ℕ}
    (lam : ∀ i : Fin n, Nat.Partition (m i)) (v : Fin (clanDim lam) → F)
    (i : Fin n) (c : F) :
    c ∈ coloringOfVec lam v i ↔ ∃ r : Fin (lam i).parts.card, v (finSigmaFinEquiv ⟨i, r⟩) = c := by
  classical
  simp only [coloringOfVec, Multiset.mem_sum, Finset.mem_univ, true_and, Multiset.mem_replicate]
  exact ⟨fun ⟨r, _, hr⟩ ↦ ⟨r, hr.symm⟩, fun ⟨r, hr⟩ ↦ ⟨r, (partFun_pos lam i r).ne', hr.symm⟩⟩

private lemma card_coloringOfVec {F : Type*} {n : ℕ} {m : Fin n → ℕ}
    (lam : ∀ i : Fin n, Nat.Partition (m i)) (v : Fin (clanDim lam) → F) (i : Fin n) :
    (coloringOfVec lam v i).card = m i := by
  simp [coloringOfVec, Multiset.card_sum, sum_partFun lam i]

private lemma inj_of_mem_intModComplement {F : Type*} [CommRing F] {p n : ℕ}
    {M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ} {m : Fin n → ℕ}
    {lam : ∀ i : Fin n, Nat.Partition (m i)} {v : Fin (clanDim lam) → F}
    (hv : v ∈ intModComplement F Finset.univ (clanArrMatrices M m lam)) (i : Fin n) :
    Function.Injective fun r ↦ v (finSigmaFinEquiv ⟨i, r⟩) := by
  rw [mem_intModComplement_iff] at hv
  intro r s hrs
  rcases lt_trichotomy r s with hlt | heq | hgt
  · exact absurd ((mem_intMatrixSubspace_clanArrMatrices_inl_iff F M m lam i hlt v).mpr hrs)
      (hv (Sum.inl ⟨i, ⟨⟨r, s⟩, hlt⟩⟩) (Finset.mem_univ _))
  · exact heq
  · exact absurd
      ((mem_intMatrixSubspace_clanArrMatrices_inl_iff F M m lam i hgt v).mpr hrs.symm)
      (hv (Sum.inl ⟨i, ⟨⟨s, r⟩, hgt⟩⟩) (Finset.mem_univ _))

private lemma isMarkedArrColoring_coloringOfVec (F : Type*) [Field F] {p n : ℕ}
    {M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ} {S : Finset (Fin n)} {m : Fin n → ℕ}
    {lam : ∀ i : Fin n, Nat.Partition (m i)} (hlam : lam ∈ markedPartitionSet S m)
    {v : Fin (clanDim lam) → F}
    (hv : v ∈ intModComplement F Finset.univ (clanArrMatrices M m lam)) :
    IsMarkedArrColoring F M S m (coloringOfVec lam v) := by
  classical
  have hinj := inj_of_mem_intModComplement hv
  refine isMarkedArrColoring_iff.mpr ⟨fun i hiS ↦ ?_, card_coloringOfVec lam v, ?_⟩
  · rw [Multiset.nodup_iff_count_le_one]
    intro c
    by_cases hc : c ∈ coloringOfVec lam v i
    · obtain ⟨r, rfl⟩ := (mem_coloringOfVec_iff lam v i c).mp hc
      rw [count_coloringOfVec_of_inj lam (hinj i) r]
      have hmem : partFun lam i r ∈ (lam i).parts := by
        rw [← multiset_map_partFun lam i]
        exact Multiset.mem_map_of_mem _ (Finset.mem_univ r)
      rw [(mem_markedPartitionSet_iff.mp hlam) i hiS, Multiset.mem_replicate] at hmem
      omega
    · rw [Multiset.count_eq_zero.mpr hc]; omega
  · intro s hs ⟨x, hx, hxsub⟩
    have hch : ∀ j : Fin n, j ∈ supp m →
        ∃ r : Fin (lam j).parts.card, v (finSigmaFinEquiv ⟨j, r⟩) = x j :=
      fun j hj ↦ (mem_coloringOfVec_iff lam v j (x j)).mp (hx j hj)
    let k : (j : Fin n) → j ∈ supp m → Fin (lam j).parts.card :=
      fun j hj ↦ Classical.choose (hch j hj)
    have hk : ∀ j (hj : j ∈ supp m), v (finSigmaFinEquiv ⟨j, k j hj⟩) = x j :=
      fun j hj ↦ Classical.choose_spec (hch j hj)
    have hxin : (fun j : Fin n ↦
        if hj : j ∈ supp m then v (finSigmaFinEquiv ⟨j, k j hj⟩) else 0) ∈
        intMatrixSubspace F (M s).2 := by
      rw [mem_intMatrixSubspace_iff_forall] at hxsub ⊢
      intro row
      rw [← hxsub row]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j ∈ supp m
      · simp [hj, hk j hj]
      · have hM0 : (M s).2 row j = 0 := by
          by_contra hnz
          exact hj (hs ((mem_subspaceSupp_intMatrixSubspace_iff (M s).2 j).mpr ⟨row, hnz⟩))
        simp [hM0]
    exact (mem_intModComplement_iff.mp hv) (Sum.inr ⟨⟨s, hs⟩, k⟩) (Finset.mem_univ _)
      ((mem_intMatrixSubspace_clanArrMatrices_inr_iff F M m lam hs k v).mpr hxin)

private lemma partitionOfMultiset_coloringOfVec {F : Type*} [DecidableEq F] {n : ℕ} {m : Fin n → ℕ}
    (lam : ∀ i : Fin n, Nat.Partition (m i)) {v : Fin (clanDim lam) → F}
    (hinj : ∀ i : Fin n, Function.Injective fun r ↦ v (finSigmaFinEquiv ⟨i, r⟩)) (i : Fin n) :
    partitionOfMultiset (coloringOfVec lam v i) (m i) (card_coloringOfVec lam v i) = lam i := by
  ext1
  rw [← multiset_map_partFun lam i]
  have htf : (coloringOfVec lam v i).toFinset =
      Finset.univ.image fun r : Fin (lam i).parts.card ↦ v (finSigmaFinEquiv ⟨i, r⟩) := by
    ext c
    simp only [Multiset.mem_toFinset, mem_coloringOfVec_iff, Finset.mem_image, Finset.mem_univ,
      true_and]
  change (coloringOfVec lam v i).toFinset.val.map (coloringOfVec lam v i).count = _
  rw [htf, Finset.image_val, Multiset.dedup_map_of_injective (hinj i),
    (Finset.univ : Finset (Fin (lam i).parts.card)).nodup.dedup, Multiset.map_map]
  exact Multiset.map_congr rfl fun r _ ↦ count_coloringOfVec_of_inj lam (hinj i) r

private lemma mem_fiber_iff {F : Type*} [Field F] [DecidableEq F] {p n : ℕ}
    {M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ} {S : Finset (Fin n)} {m : Fin n → ℕ}
    (lam : ∀ i : Fin n, Nat.Partition (m i))
    {C : Fin n → Multiset F} (hC : IsMarkedArrColoring F M S m C)
    (v : Fin (clanDim lam) → F) :
    (v ∈ intModComplement F Finset.univ (clanArrMatrices M m lam) ∧
        coloringOfVec lam v = C) ↔
      ∀ i : Fin n, Function.Injective (fun r ↦ v (finSigmaFinEquiv ⟨i, r⟩)) ∧
        ∀ r : Fin (lam i).parts.card,
          (C i).count (v (finSigmaFinEquiv ⟨i, r⟩)) = partFun lam i r := by
  classical
  have hC' := isMarkedArrColoring_iff.mp hC
  constructor
  · rintro ⟨hv, hcol⟩ i
    have hinj := inj_of_mem_intModComplement hv i
    refine ⟨hinj, fun r ↦ ?_⟩
    rw [← hcol]
    exact count_coloringOfVec_of_inj lam hinj r
  · intro hv
    have hcol : coloringOfVec lam v = C := by
      funext i
      ext c
      have hsub : Finset.univ.image (fun r : Fin (lam i).parts.card ↦
          v (finSigmaFinEquiv ⟨i, r⟩)) ⊆ (C i).toFinset := by
        intro x hx
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
        rw [Multiset.mem_toFinset, ← Multiset.count_pos, (hv i).2 r]
        exact partFun_pos lam i r
      have hsum_img : ∑ x ∈ Finset.univ.image (fun r : Fin (lam i).parts.card ↦
          v (finSigmaFinEquiv ⟨i, r⟩)), (C i).count x = (C i).card := by
        rw [Finset.sum_image (fun a _ b _ hab ↦ (hv i).1 hab)]
        simp_rw [(hv i).2]
        rw [sum_partFun lam i, hC'.2.1 i]
      have hsum_tf : ∑ x ∈ (C i).toFinset, (C i).count x = (C i).card :=
        Multiset.toFinset_sum_count_eq (C i)
      have hdiff0 : ∑ x ∈ (C i).toFinset \ Finset.univ.image (fun r : Fin (lam i).parts.card ↦
          v (finSigmaFinEquiv ⟨i, r⟩)), (C i).count x = 0 := by
        have hs := Finset.sum_sdiff hsub (f := (C i).count)
        omega
      have htf_eq : (C i).toFinset =
          Finset.univ.image (fun r : Fin (lam i).parts.card ↦ v (finSigmaFinEquiv ⟨i, r⟩)) := by
        refine Finset.Subset.antisymm ?_ hsub
        intro x hx
        by_contra hxnot
        have hmem_sdiff : x ∈ (C i).toFinset \ Finset.univ.image (fun r ↦
            v (finSigmaFinEquiv ⟨i, r⟩)) := Finset.mem_sdiff.mpr ⟨hx, hxnot⟩
        have hpos : 0 < (C i).count x := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx)
        have hle : (C i).count x ≤ ∑ y ∈ (C i).toFinset \ Finset.univ.image (fun r ↦
            v (finSigmaFinEquiv ⟨i, r⟩)), (C i).count y :=
          Finset.single_le_sum (f := (C i).count) (fun _ _ ↦ Nat.zero_le _) hmem_sdiff
        omega
      by_cases hc : c ∈ C i
      · have hc' : c ∈ Finset.univ.image (fun r : Fin (lam i).parts.card ↦
            v (finSigmaFinEquiv ⟨i, r⟩)) := htf_eq ▸ Multiset.mem_toFinset.mpr hc
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hc'
        rw [count_coloringOfVec_of_inj lam (hv i).1 r, (hv i).2 r]
      · have hcnot : c ∉ coloringOfVec lam v i := by
          rw [mem_coloringOfVec_iff]
          rintro ⟨r, rfl⟩
          exact hc (Multiset.mem_toFinset.mp (hsub (Finset.mem_image_of_mem _ (Finset.mem_univ r))))
        rw [Multiset.count_eq_zero.mpr hc, Multiset.count_eq_zero.mpr hcnot]
    refine ⟨mem_intModComplement_iff.mpr fun idx _ ↦ ?_, hcol⟩
    rcases idx with ⟨i, ⟨⟨r, s⟩, hrs⟩⟩ | ⟨⟨s, hs⟩, k⟩
    · rw [mem_intMatrixSubspace_clanArrMatrices_inl_iff]
      exact fun heq ↦ hrs.ne ((hv i).1 heq)
    · rw [mem_intMatrixSubspace_clanArrMatrices_inr_iff]
      intro hmem
      refine hC'.2.2 s hs ⟨fun i ↦
        if hi : i ∈ supp m then v (finSigmaFinEquiv ⟨i, k i hi⟩) else 0, fun i hi ↦ ?_, hmem⟩
      simp only [hi, ↓reduceDIte, ← Multiset.count_pos, (hv i).2 (k i hi)]
      exact partFun_pos lam i (k i hi)

private lemma natCard_fiber_eq_partMultDenom {F : Type*} [Field F] [Finite F]
    [DecidableEq F] {p n : ℕ}
    {M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ} {S : Finset (Fin n)} {m : Fin n → ℕ}
    (lam : ∀ i : Fin n, Nat.Partition (m i))
    {C : Fin n → Multiset F} (hC : IsMarkedArrColoring F M S m C)
    (hpart : ∀ i : Fin n,
      partitionOfMultiset (C i) (m i) ((isMarkedArrColoring_iff.mp hC).2.1 i) = lam i) :
    Nat.card {v : Fin (clanDim lam) → F //
      v ∈ intModComplement F Finset.univ (clanArrMatrices M m lam) ∧ coloringOfVec lam v = C} =
      partMultDenom lam := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hC' := isMarkedArrColoring_iff.mp hC
  let e0 : {v : Fin (clanDim lam) → F //
      v ∈ intModComplement F Finset.univ (clanArrMatrices M m lam) ∧ coloringOfVec lam v = C} ≃
      ∀ i : Fin n, {g : Fin (lam i).parts.card → F //
        Function.Injective g ∧ ∀ r, (C i).count (g r) = partFun lam i r} :=
    { toFun := fun v i ↦ ⟨fun r ↦ v.1 (finSigmaFinEquiv ⟨i, r⟩),
        ((mem_fiber_iff lam hC v.1).mp v.2) i⟩
      invFun := fun g ↦ ⟨fun j ↦ (g (finSigmaFinEquiv.symm j).1).1 (finSigmaFinEquiv.symm j).2,
        (mem_fiber_iff lam hC _).mpr fun i ↦ by
          have hpt : ∀ r : Fin (lam i).parts.card,
              (g ((finSigmaFinEquiv (n := fun j ↦ (lam j).parts.card)).symm
                (finSigmaFinEquiv (n := fun j ↦ (lam j).parts.card) ⟨i, r⟩)).1).1
              ((finSigmaFinEquiv (n := fun j ↦ (lam j).parts.card)).symm
                (finSigmaFinEquiv (n := fun j ↦ (lam j).parts.card) ⟨i, r⟩)).2 =
              (g i).1 r := fun r ↦ by
            have hse := Equiv.symm_apply_apply
              (finSigmaFinEquiv (n := fun j ↦ (lam j).parts.card)) ⟨i, r⟩
            rw [hse]
          simpa [hpt] using (g i).2⟩
      left_inv := fun v ↦ Subtype.ext <| funext fun j ↦ by
        dsimp only; rw [Equiv.apply_symm_apply]
      right_inv := fun g ↦ funext fun i ↦ Subtype.ext <| funext fun r ↦ by
        dsimp only
        have hr := Equiv.symm_apply_apply
          (finSigmaFinEquiv (n := fun i ↦ (lam i).parts.card)) ⟨i, r⟩
        rw [hr] }
  rw [Nat.card_congr e0, Nat.card_pi]
  have hfac : ∀ i : Fin n,
      Nat.card {g : Fin (lam i).parts.card → F //
        Function.Injective g ∧ ∀ r, (C i).count (g r) = partFun lam i r} =
        ∏ k ∈ Finset.Icc 1 (m i), Nat.factorial ((lam i).parts.count k) := by
    intro i
    let A (k : ↥(Finset.Icc 1 (m i))) := {r : Fin (lam i).parts.card // partFun lam i r = k.1}
    let B (k : ↥(Finset.Icc 1 (m i))) := {c : F // (C i).count c = k.1}
    have hcardA : ∀ k : ↥(Finset.Icc 1 (m i)),
        Fintype.card (A k) = (lam i).parts.count k.1 := fun k ↦ by
      have hcnt : (lam i).parts.count k.1 =
          (Finset.univ.val.map (partFun lam i)).count k.1 := by
        rw [multiset_map_partFun lam i]
      rw [Fintype.card_subtype, hcnt, Multiset.count_map,
        ← Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter]
      change (Finset.univ.filter fun r ↦ partFun lam i r = k.1).card =
        (Finset.univ.filter fun r ↦ k.1 = partFun lam i r).card
      congr 1
      ext r
      simp [eq_comm]
    have hcardB : ∀ k : ↥(Finset.Icc 1 (m i)),
        Fintype.card (B k) = (lam i).parts.count k.1 := fun k ↦ by
      have hkpos : 0 < k.1 := (Finset.mem_Icc.mp k.2).1
      rw [← hpart i, Fintype.card_subtype]
      change (Finset.univ.filter fun c : F ↦ (C i).count c = k.1).card =
        Multiset.count k.1 ((C i).toFinset.val.map (C i).count)
      rw [Multiset.count_map, ← Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter,
        ← Finset.filter_val, Finset.card_val]
      congr 1
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Multiset.mem_toFinset,
        ← Multiset.count_pos]
      exact ⟨fun hc ↦ ⟨hc ▸ hkpos, hc.symm⟩, fun hc ↦ hc.2.symm⟩
    have hpart_icc : ∀ r : Fin (lam i).parts.card, partFun lam i r ∈ Finset.Icc 1 (m i) :=
      fun r ↦ Finset.mem_Icc.mpr ⟨partFun_pos lam i r, partFun_le lam i r⟩
    let eFiber : {g : Fin (lam i).parts.card → F //
        Function.Injective g ∧ ∀ r, (C i).count (g r) = partFun lam i r} ≃
        ∀ k : ↥(Finset.Icc 1 (m i)), A k ≃ B k :=
      { toFun := fun g k ↦
          Equiv.ofBijective (fun r : A k ↦ ⟨g.1 r.1, (g.2.2 r.1).trans r.2⟩)
            ((Fintype.bijective_iff_injective_and_card _).mpr
              ⟨fun _ _ h ↦ Subtype.ext (g.2.1 (congrArg Subtype.val h)),
                (hcardA k).trans (hcardB k).symm⟩)
        invFun := fun ψ ↦
          ⟨fun r ↦ (ψ ⟨partFun lam i r, hpart_icc r⟩ ⟨r, rfl⟩).1,
            fun r s hrs ↦ by
              have hcnt : partFun lam i r = partFun lam i s := by
                have h1 := (ψ ⟨partFun lam i r, hpart_icc r⟩ ⟨r, rfl⟩).2
                have h2 := (ψ ⟨partFun lam i s, hpart_icc s⟩ ⟨s, rfl⟩).2
                dsimp only at h1 h2 hrs
                rw [← h1, ← h2, hrs]
              have hkeq : (⟨partFun lam i r, hpart_icc r⟩ : ↥(Finset.Icc 1 (m i))) =
                  ⟨partFun lam i s, hpart_icc s⟩ := Subtype.ext hcnt
              have hr_eq : (⟨r, rfl⟩ : A ⟨partFun lam i r, hpart_icc r⟩).1 =
                  (⟨s, rfl⟩ : A ⟨partFun lam i s, hpart_icc s⟩).1 := by
                have hψ : ∀ {k₁ k₂} (hk : k₁ = k₂) (x₁ : A k₁) (x₂ : A k₂),
                    (ψ k₁ x₁).1 = (ψ k₂ x₂).1 → x₁.1 = x₂.1 := by
                  rintro k₁ _ rfl x₁ x₂ hx
                  exact congrArg Subtype.val ((ψ k₁).injective (Subtype.ext hx))
                exact hψ hkeq ⟨r, rfl⟩ ⟨s, rfl⟩ hrs
              exact hr_eq,
            fun r ↦ (ψ ⟨partFun lam i r, hpart_icc r⟩ ⟨r, rfl⟩).2⟩
        left_inv := fun g ↦ Subtype.ext (funext fun r ↦ rfl)
        right_inv := fun ψ ↦ funext fun k ↦ Equiv.ext fun r ↦ Subtype.ext (by
          dsimp only
          have hcongr : ∀ {k₁ k₂} (hk : k₁ = k₂) (x₁ : A k₁) (x₂ : A k₂),
              x₁.1 = x₂.1 → (ψ k₁ x₁).1 = (ψ k₂ x₂).1 := by
            rintro k₁ _ rfl x₁ x₂ hx; cases Subtype.ext hx; rfl
          exact hcongr (k₁ := ⟨partFun lam i r.1, hpart_icc r.1⟩)
            (Subtype.ext r.2) ⟨r.1, rfl⟩ r rfl) }
    rw [Nat.card_congr eFiber, Nat.card_pi, ← Finset.prod_coe_sort (Finset.Icc 1 (m i))]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    let ek := Fintype.equivOfCardEq ((hcardA k).trans (hcardB k).symm)
    rw [Nat.card_eq_fintype_card, Fintype.card_equiv ek, hcardA k]
  simp_rw [hfac]
  rw [partMultDenom_def]
  symm
  refine Finset.prod_subset (Finset.subset_univ (supp m)) fun i _ hi ↦ ?_
  have hm0 : m i = 0 := by simpa [mem_supp_iff] using hi
  simp [hm0]

/-- Exact finite-field fiber-counting identity (proof of `mainthmarrangement` over any finite
field `F`): `markedArrColoringCount F M S m` equals the weighted sum of `intModComplement`
sizes of clan arrangements `𝒜(lam, m)` over `lam ∈ markedPartitionSet S m`. -/
theorem markedArrColoringCount_eq_sum_clan_complement (F : Type*) [Field F] [Finite F]
    {p n : ℕ} (M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n))
    (m : Fin n → ℕ) :
    (markedArrColoringCount F M S m : ℚ) =
      ∑ lam ∈ markedPartitionSet S m,
        ((partMultDenom lam : ℚ)⁻¹) *
          (Nat.card ↥(intModComplement F Finset.univ (clanArrMatrices M m lam)) : ℚ) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let Coloring := {C : Fin n → Multiset F // IsMarkedArrColoring F M S m C}
  have _ : Finite Coloring := finite_isMarkedArrColoring F M S m
  let _ : Fintype Coloring := Fintype.ofFinite Coloring
  let partOf (C : Coloring) : ∀ i : Fin n, Nat.Partition (m i) :=
    fun i ↦ partitionOfMultiset (C.1 i) (m i) ((isMarkedArrColoring_iff.mp C.2).2.1 i)
  have hpartOf_mem : ∀ C : Coloring, partOf C ∈ markedPartitionSet S m := fun C ↦ by
    rw [mem_markedPartitionSet_iff]
    intro i hiS
    have hC' := isMarkedArrColoring_iff.mp C.2
    exact parts_partitionOfMultiset_of_nodup (m i) (hC'.2.1 i) (hC'.1 i hiS)
  have hterm : ∀ lam ∈ markedPartitionSet S m,
      (Nat.card ↥(intModComplement F Finset.univ (clanArrMatrices M m lam)) : ℚ) =
        (partMultDenom lam : ℚ) * (Nat.card {C : Coloring // partOf C = lam} : ℚ) := by
    intro lam hlam
    let eTotal : ↥(intModComplement F Finset.univ (clanArrMatrices M m lam)) ≃
        Σ C : {C : Coloring // partOf C = lam},
          {v : Fin (clanDim lam) → F //
            v ∈ intModComplement F Finset.univ (clanArrMatrices M m lam) ∧
              coloringOfVec lam v = C.1.1} :=
      { toFun := fun v ↦
          let C₀ : Coloring := ⟨coloringOfVec lam v.1, isMarkedArrColoring_coloringOfVec F hlam v.2⟩
          have hC₀ : partOf C₀ = lam := funext fun i ↦
            partitionOfMultiset_coloringOfVec lam (inj_of_mem_intModComplement v.2) i
          ⟨⟨C₀, hC₀⟩, ⟨v.1, v.2, rfl⟩⟩
        invFun := fun ⟨_, v⟩ ↦ ⟨v.1, v.2.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨⟨C, hC_mark⟩, hC⟩, ⟨v, hv1, hv2⟩⟩ ↦ by
          dsimp only at hv2
          have hpair : (⟨⟨coloringOfVec lam v, isMarkedArrColoring_coloringOfVec F hlam hv1⟩,
              funext fun i ↦
                partitionOfMultiset_coloringOfVec lam (inj_of_mem_intModComplement hv1) i⟩ :
                {C : Coloring // partOf C = lam}) =
              ⟨⟨C, hC_mark⟩, hC⟩ :=
            Subtype.ext (Subtype.ext hv2)
          refine Sigma.ext hpair ?_
          have hsub : ∀ {C₁ C₂ : Fin n → Multiset F} (_ : C₁ = C₂)
              (x₁ : {w : Fin (clanDim lam) → F //
                w ∈ intModComplement F Finset.univ (clanArrMatrices M m lam) ∧
                  coloringOfVec lam w = C₁})
              (x₂ : {w : Fin (clanDim lam) → F //
                w ∈ intModComplement F Finset.univ (clanArrMatrices M m lam) ∧
                  coloringOfVec lam w = C₂}),
              x₁.1 = x₂.1 → HEq x₁ x₂ := by
            rintro C₁ _ rfl x₁ x₂ hx
            exact heq_of_eq (Subtype.ext hx)
          exact hsub hv2 _ _ rfl }
    have hcard_total :
        Nat.card ↥(intModComplement F Finset.univ (clanArrMatrices M m lam)) =
          ∑ C : {C : Coloring // partOf C = lam}, partMultDenom lam := by
      rw [Nat.card_congr eTotal, Nat.card_eq_fintype_card, Fintype.card_sigma]
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      rw [← Nat.card_eq_fintype_card]
      exact natCard_fiber_eq_partMultDenom lam C.1.2 fun i ↦ congrFun C.2 i
    rw [hcard_total, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      smul_eq_mul, mul_comm]
    norm_cast
  have hsum_part : (markedArrColoringCount F M S m : ℚ) =
      ∑ lam ∈ markedPartitionSet S m, (Nat.card {C : Coloring // partOf C = lam} : ℚ) := by
    rw [markedArrColoringCount_def]
    let eSplit : Coloring ≃ Σ lam : ↥(markedPartitionSet S m), {C : Coloring // partOf C = lam.1} :=
      { toFun := fun C ↦ ⟨⟨partOf C, hpartOf_mem C⟩, ⟨C, rfl⟩⟩
        invFun := fun ⟨_, C⟩ ↦ C.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨lam, hlam⟩, ⟨C, hC⟩⟩ ↦ by cases hC; rfl }
    have hnat : Nat.card Coloring =
        ∑ lam ∈ markedPartitionSet S m, Nat.card {C : Coloring // partOf C = lam} := by
      rw [Nat.card_congr eSplit, Nat.card_eq_fintype_card, Fintype.card_sigma,
        ← Finset.sum_coe_sort (markedPartitionSet S m)]
      refine Finset.sum_congr rfl fun lam _ ↦ ?_
      rw [Nat.card_eq_fintype_card]
    rw [hnat]
    push_cast
    rfl
  rw [hsum_part]
  refine Finset.sum_congr rfl fun lam hlam ↦ ?_
  rw [hterm lam hlam, ← mul_assoc, inv_mul_cancel₀
    (Nat.cast_ne_zero.mpr (partMultDenom_pos lam).ne'), one_mul]

/-- **Section 6 Theorem `mainthmarrangement` & Section 1 Theorem 2 (L280–288, L1646–1674)**:
when every matrix `(M s).2` is nonzero, there exists a characteristic threshold `P₀ : ℕ` such that
for every finite field `F` with `P₀ ≤ ringChar F`, `markedArrColoringCount F M S m` equals
`(markedArrChromaticPoly M S m).eval |F|`. -/
theorem exists_threshold_markedArrColoringCount_eq_eval_markedArrChromaticPoly.{u} {p n : ℕ}
    {M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ} (hne : ∀ s : Fin p, (M s).2 ≠ 0)
    (S : Finset (Fin n)) (m : Fin n → ℕ) :
    ∃ P₀ : ℕ, ∀ (F : Type u) [Field F] [Fintype F], P₀ ≤ ringChar F →
      (markedArrColoringCount F M S m : ℚ) =
        (markedArrChromaticPoly M S m).eval (Fintype.card F : ℚ) := by
  classical
  have hlam : ∀ lam : ↥(markedPartitionSet S m),
      ∃ P : ℕ, ∀ (F : Type u) [Field F] [Fintype F], P ≤ ringChar F →
        (charPolySubspace (intSubspaceArr ℝ Finset.univ (clanArrMatrices M m lam.1))).eval
            (Fintype.card F : ℤ) =
          (Nat.card ↥(intModComplement F Finset.univ (clanArrMatrices M m lam.1)) : ℤ) :=
    fun lam ↦ exists_charPolySubspace_eval_eq_natCard_modComplement_of_ringChar_ge.{u}
      Finset.univ (clanArrMatrices M m lam.1) fun idx _ ↦ clanArrMatrices_ne_zero hne m lam.1 idx
  choose P hP using hlam
  refine ⟨(markedPartitionSet S m).attach.sup P, fun F _ _ hch ↦ ?_⟩
  rw [markedArrColoringCount_eq_sum_clan_complement F M S m, markedArrChromaticPoly_def,
    show Polynomial.eval (Fintype.card F : ℚ) _ =
      Polynomial.eval₂ (RingHom.id ℚ) (Fintype.card F : ℚ) _ from rfl,
    Polynomial.eval₂_finsetSum]
  refine Finset.sum_congr rfl fun lam hlam_mem ↦ ?_
  have hPle : P ⟨lam, hlam_mem⟩ ≤ ringChar F :=
    le_trans (Finset.le_sup (Finset.mem_attach _ ⟨lam, hlam_mem⟩)) hch
  have heval := hP ⟨lam, hlam_mem⟩ F hPle
  simp only [Polynomial.smul_eq_C_mul, Polynomial.eval₂_mul, Polynomial.eval₂_C, RingHom.id_apply]
  change _ = ((partMultDenom lam : ℚ)⁻¹) *
    ((charPolySubspace (intSubspaceArr ℝ Finset.univ (clanArrMatrices M m lam))).map
      (Int.castRingHom ℚ)).eval (Fintype.card F : ℚ)
  rw [Polynomial.eval_map, show (Fintype.card F : ℚ) = ((Fintype.card F : ℤ) : ℚ) by simp,
    Polynomial.eval₂_at_intCast]
  simp only [Int.cast_id]
  dsimp only at heval
  rw [heval]
  simp

/-- For a simple hypergraph `H`, `markedArrChromaticPoly M_H S m` agrees with
`markedChromaticCount S H m |F|` for all finite fields `F` of sufficiently large characteristic. -/
theorem eval_markedArrChromaticPoly_hypergraphArr_eq_markedChromaticCount_of_ringChar_ge.{u}
    {p n : ℕ} {H : Hypergraph (Fin n)} (hH : IsSimpleHypergraph H)
    (eIdx : Fin p ≃ {e : Finset (Fin n) // (e : Set (Fin n)) ∈ E(H)})
    (S : Finset (Fin n)) (m : Fin n → ℕ) :
    ∃ P₀ : ℕ, ∀ (F : Type u) [Field F] [Fintype F], P₀ ≤ ringChar F →
      (markedArrChromaticPoly (fun s ↦ hypergraphArrMat (eIdx s).1) S m).eval
          (Fintype.card F : ℚ) =
        (markedChromaticCount S H m (Fintype.card F) : ℚ) := by
  have hne : ∀ s : Fin p, (hypergraphArrMat (eIdx s).1).2 ≠ 0 := fun s ↦
    hypergraphArrMat_ne_zero (isSimpleHypergraph_card_ge_two hH (eIdx s).2)
  obtain ⟨P₀, hP₀⟩ :=
    exists_threshold_markedArrColoringCount_eq_eval_markedArrChromaticPoly.{u} hne S m
  refine ⟨P₀, fun F _ _ hch ↦ ?_⟩
  rw [← hP₀ F hch, markedArrColoringCount_hypergraphArr_eq F hH eIdx S m]

/-- Any polynomial `P : ℚ[X]` evaluating to `markedChromaticCount S H m q` for all sufficiently
large primes `q` equals `markedArrChromaticPoly M_H S m`. -/
theorem markedArrChromaticPoly_hypergraphArr_eq_of_forall_prime_eval_eq {p n : ℕ}
    {H : Hypergraph (Fin n)} (hH : IsSimpleHypergraph H)
    (eIdx : Fin p ≃ {e : Finset (Fin n) // (e : Set (Fin n)) ∈ E(H)})
    (S : Finset (Fin n)) (m : Fin n → ℕ) {P : Polynomial ℚ} {N₀ : ℕ}
    (hP : ∀ (q : ℕ) [Fact q.Prime], N₀ ≤ q →
      P.eval (q : ℚ) = (markedChromaticCount S H m q : ℚ)) :
    markedArrChromaticPoly (fun s ↦ hypergraphArrMat (eIdx s).1) S m = P := by
  obtain ⟨P₀, hP₀⟩ :=
    eval_markedArrChromaticPoly_hypergraphArr_eq_markedChromaticCount_of_ringChar_ge.{0}
      hH eIdx S m
  let K₀ := max N₀ P₀
  let S_inf : Set ℕ := {q : ℕ | q.Prime ∧ K₀ ≤ q}
  have hS_inf : S_inf.Infinite := Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ ↦ by
    obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max K₀ (B + 1))
    have hq_le : q ≤ B := hB ⟨hq_prime, le_trans (le_max_left K₀ (B + 1)) hq_ge⟩
    have hB_lt : B + 1 ≤ q := le_trans (le_max_right K₀ (B + 1)) hq_ge
    omega
  refine Polynomial.eq_of_infinite_eval_eq _ P
    ((hS_inf.image Nat.cast_injective.injOn).mono ?_)
  rintro _ ⟨q, ⟨hq_prime, hqK⟩, rfl⟩
  have _ : Fact q.Prime := ⟨hq_prime⟩
  have hch : P₀ ≤ ringChar (ZMod q) := by
    rw [ZMod.ringChar_zmod_n]; exact le_trans (le_max_right N₀ P₀) hqK
  have h1 := hP₀ (ZMod q) hch
  rw [ZMod.card] at h1
  exact h1.trans (hP q (le_trans (le_max_left N₀ P₀) hqK)).symm

/-- **Section 6 Proposition (`L1487–1493`)**: for every simple hypergraph `H` on `Fin n`, special
subset `S`, and multiplicity tuple `m`, the marked chromatic polynomial of the hyper-graphical
arrangement `𝒜_H` equals `{}_{m}Π^{mark}_{H}(q)`. -/
theorem markedArrChromaticPoly_hypergraphArr_eq {p n : ℕ} {H : Hypergraph (Fin n)}
    (hH : IsSimpleHypergraph H)
    (eIdx : Fin p ≃ {e : Finset (Fin n) // (e : Set (Fin n)) ∈ E(H)})
    (S : Finset (Fin n)) (m : Fin n → ℕ) :
    markedArrChromaticPoly (fun s ↦ hypergraphArrMat (eIdx s).1) S m =
      markedChromaticPoly S H m := by
  refine markedArrChromaticPoly_hypergraphArr_eq_of_forall_prime_eval_eq hH eIdx S m (N₀ := 0)
    fun q _ _ ↦ ?_
  exact (markedChromaticCount_eq_eval_markedChromaticPoly S hH.hasNonemptyEdges m q).symm

end MainArrangementTheorem

/-! ### 5. Unmarked Clan Formula (Corollary 1, L1678–1685) -/

section UnmarkedClanCorollary

/-- All-ones partition tuple `(1^{m_i})_{i ∈ Fin n}`, the unique element of
`markedPartitionSet ∅ m`. -/
def allOnesPartition {n : ℕ} (m : Fin n → ℕ) : ∀ i : Fin n, Nat.Partition (m i) :=
  fun i ↦
    { parts := Multiset.replicate (m i) 1
      parts_pos := fun h ↦ by simp [Multiset.mem_replicate.mp h]
      parts_sum := by simp }

lemma allOnesPartition_def {n : ℕ} (m : Fin n → ℕ) :
    allOnesPartition m = fun i ↦
      { parts := Multiset.replicate (m i) 1
        parts_pos := fun h ↦ by simp [Multiset.mem_replicate.mp h]
        parts_sum := by simp } := by
  rfl

@[simp] theorem allOnesPartition_parts {n : ℕ} (m : Fin n → ℕ) (i : Fin n) :
    (allOnesPartition m i).parts = Multiset.replicate (m i) 1 := by
  rfl

@[simp] theorem markedPartitionSet_empty {n : ℕ} (m : Fin n → ℕ) :
    markedPartitionSet (∅ : Finset (Fin n)) m = {allOnesPartition m} := by
  ext lam
  simp only [mem_markedPartitionSet_iff, Finset.notMem_empty, not_false_eq_true, forall_true_left,
    Finset.mem_singleton]
  constructor
  · intro h; funext i; ext; simp [h i]
  · intro h i; subst h; simp

@[simp] theorem clanDim_allOnesPartition {n : ℕ} (m : Fin n → ℕ) :
    clanDim (allOnesPartition m) = weight m := by
  simp [clanDim_def, weight_def]

@[simp] theorem partMultDenom_allOnesPartition {n : ℕ} (m : Fin n → ℕ) :
    partMultDenom (allOnesPartition m) = ∏ i ∈ supp m, (m i).factorial := by
  rw [partMultDenom_def]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have h1 : 1 ∈ Finset.Icc 1 (m i) := Finset.mem_Icc.mpr ⟨le_rfl,
    Nat.succ_le_of_lt (Nat.pos_of_ne_zero (mem_supp_iff.mp hi))⟩
  rw [Finset.prod_eq_single 1]
  · simp [allOnesPartition_parts]
  · intro k _ hk1
    simp [allOnesPartition_parts, Multiset.count_replicate, Ne.symm hk1]
  · intro h; exact (h h1).elim

/-- **Section 6 Corollary 1 (L1678–1685)**: for `S = ∅`,
`markedArrChromaticPoly M ∅ m = (∏ i ∈ supp m, m_i!)⁻¹ • χ_{𝒜((1^{m_i}), m)}`. -/
theorem markedArrChromaticPoly_empty_eq {p n : ℕ}
    (M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ) (m : Fin n → ℕ) :
    markedArrChromaticPoly M ∅ m =
      ((∏ i ∈ supp m, (m i).factorial : ℚ)⁻¹) •
        (charPolySubspace (intSubspaceArr ℝ Finset.univ
          (clanArrMatrices M m (allOnesPartition m)))).map (Int.castRingHom ℚ) := by
  rw [markedArrChromaticPoly_def, markedPartitionSet_empty, Finset.sum_singleton,
    partMultDenom_allOnesPartition]
  push_cast
  rfl

/-- Constant-term normalization (`m = 0`): when every defining matrix `(M s).2` is nonzero,
`markedArrChromaticPoly M S 0 = 1`. -/
theorem markedArrChromaticPoly_zero {p n : ℕ}
    {M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ}
    (hne : ∀ s : Fin p, (M s).2 ≠ 0) (S : Finset (Fin n)) :
    markedArrChromaticPoly M S 0 = 1 := by
  classical
  have hpart : markedPartitionSet S (0 : Fin n → ℕ) = {allOnesPartition 0} := by
    ext lam
    simp only [mem_markedPartitionSet_iff, Finset.mem_singleton]
    refine ⟨fun _ ↦ funext fun i ↦ Nat.Partition.ext ?_, fun h i _ ↦ by subst h; simp⟩
    rw [allOnesPartition_parts]
    change (lam i).parts = 0
    exact Multiset.eq_zero_of_forall_notMem fun a ha ↦ by
      have hpos := (lam i).parts_pos ha
      have hle := (lam i).le_of_mem_parts ha
      change a ≤ 0 at hle
      omega
  have hsupp0 : supp (0 : Fin n → ℕ) = ∅ := by
    ext i; simp
  have hemp : IsEmpty (ClanArrIdx M 0 (allOnesPartition 0)) := by
    refine ⟨fun idx ↦ ?_⟩
    rcases idx with ⟨i, ⟨⟨r, _⟩, _⟩⟩ | ⟨⟨s, hs⟩, _⟩
    · have hcard : (allOnesPartition (0 : Fin n → ℕ) i).parts.card = 0 := by
        simp
      exact Fin.elim0 (r.cast hcard)
    · have hnz : ∃ row j, (M s).2 row j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hne s (Matrix.ext fun row j ↦ hall row j)
      obtain ⟨row, j, hrow⟩ := hnz
      have hj : j ∈ supp (0 : Fin n → ℕ) :=
        hs ((mem_subspaceSupp_intMatrixSubspace_iff (M s).2 j).mpr ⟨row, hrow⟩)
      rw [hsupp0] at hj
      exact Finset.notMem_empty j hj
  have harr :
      intSubspaceArr ℝ Finset.univ (clanArrMatrices M 0 (allOnesPartition 0)) = ∅ := by
    rw [intSubspaceArr_def, Finset.univ_eq_empty, Finset.image_empty]
  rw [markedArrChromaticPoly_def, hpart, Finset.sum_singleton, harr,
    partMultDenom_allOnesPartition, hsupp0, Finset.prod_empty, Nat.cast_one, inv_one, one_smul,
    charPolySubspace_empty, Module.finrank_fin_fun, clanDim_allOnesPartition, weight_zero,
    pow_zero, Polynomial.map_one]

/-- **Section 6 Definition (`L1460–1468`)**: when every defining matrix `(M s).2` is nonzero and
`q : ℤ` is nonzero, `I^{mark}_q(𝒜, x)^q = ∑_{m ≥ 0} {}_{m}Π^{mark}_{𝒜}(q) x^m`. -/
theorem binomialPow_markedArrIndepSeriesAt {p n : ℕ}
    {M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ}
    (hne : ∀ s : Fin p, (M s).2 ≠ 0) (S : Finset (Fin n)) {q : ℤ} (hq : q ≠ 0) :
    MvPowerSeries.binomialPow q (markedArrIndepSeriesAt M S (q : ℚ) - 1) =
      markedArrGenSeries M S (q : ℚ) := by
  have hf : MvPowerSeries.constantCoeff (markedArrGenSeries M S (q : ℚ) - 1) = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, map_sub, coeff_markedArrGenSeries,
      MvPowerSeries.coeff_zero_one]
    change (markedArrChromaticPoly M S 0).eval (q : ℚ) - 1 = 0
    rw [markedArrChromaticPoly_zero hne S, Polynomial.eval_one, sub_self]
  have hind : MvPowerSeries.constantCoeff (markedArrIndepSeriesAt M S (q : ℚ) - 1) = 0 := by
    rw [markedArrIndepSeriesAt_def, map_sub,
      MvPowerSeries.constantCoeff_formalBinom ((q : ℚ)⁻¹) hf, map_one, sub_self]
  rw [MvPowerSeries.binomialPow_eq_formalBinom q hind, eq_intCast, markedArrIndepSeriesAt_def,
    ← MvPowerSeries.formalBinom_mul ((q : ℚ)⁻¹) (q : ℚ) hf,
    inv_mul_cancel₀ (Int.cast_ne_zero.mpr hq), MvPowerSeries.formalBinom_one hf, add_sub_cancel]

end UnmarkedClanCorollary

/-! ### 6. Rota Sign-Alternation and v2 Corollary 2 (Corollary 2, L1694–1704) -/

section RotaSignAlternation

/-- If every defining matrix `(M s).2` cuts out a hyperplane (or `⊤`), then every subspace in
the clan arrangement `𝒜(lam, m)` over `ℝ` also has codimension `≤ 1` (`W = ⊤ ∨ finrank = 1`). -/
theorem clanArr_isHyperplane_of_isHyperplane {p n : ℕ}
    {M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ}
    (hM : ∀ s : Fin p, intMatrixSubspace ℝ (M s).2 = ⊤ ∨
      finrank ℝ ((Fin n → ℝ) ⧸ intMatrixSubspace ℝ (M s).2) = 1)
    (m : Fin n → ℕ) (lam : ∀ i : Fin n, Nat.Partition (m i)) :
    ∀ W ∈ intSubspaceArr ℝ Finset.univ (clanArrMatrices M m lam),
      W = ⊤ ∨ finrank ℝ ((Fin (clanDim lam) → ℝ) ⧸ W) = 1 := by
  intro W hW
  rw [mem_intSubspaceArr_iff] at hW
  obtain ⟨idx, _, rfl⟩ := hW
  rcases idx with ⟨i, ⟨⟨r, s⟩, hrs⟩⟩ | ⟨⟨s, hs⟩, k⟩
  · right
    let jr : Fin (clanDim lam) := finSigmaFinEquiv ⟨i, r⟩
    let js : Fin (clanDim lam) := finSigmaFinEquiv ⟨i, s⟩
    have hne : jr ≠ js := fun heq ↦ by
      have hsub := finSigmaFinEquiv.injective heq
      exact hrs.ne (eq_of_heq (Sigma.mk.inj hsub).2)
    let φ : (Fin (clanDim lam) → ℝ) →ₗ[ℝ] ℝ :=
      LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) jr -
        LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) js
    have hker : LinearMap.ker φ =
        intMatrixSubspace ℝ (clanArrMatrices M m lam (Sum.inl ⟨i, ⟨⟨r, s⟩, hrs⟩⟩)).2 := by
      ext v
      rw [LinearMap.mem_ker, mem_intMatrixSubspace_clanArrMatrices_inl_iff]
      simp [φ, jr, js, sub_eq_zero]
    have hsurj : Function.Surjective φ := fun c ↦
      ⟨Pi.single jr c, by simp [φ, Pi.single_eq_same, Pi.single_eq_of_ne hne.symm]⟩
    rw [← hker, (LinearMap.quotKerEquivOfSurjective φ hsurj).finrank_eq, Module.finrank_self]
  · let π : (Fin (clanDim lam) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun v i ↦ if hi : i ∈ supp m then v (finSigmaFinEquiv ⟨i, k i hi⟩) else 0
        map_add' := fun v w ↦ funext fun i ↦ by
          by_cases hi : i ∈ supp m <;> simp only [hi, ↓reduceDIte, Pi.add_apply, add_zero]
        map_smul' := fun c v ↦ funext fun i ↦ by
          by_cases hi : i ∈ supp m <;>
            simp only [hi, ↓reduceDIte, Pi.smul_apply, smul_zero, RingHom.id_apply] }
    let U := intMatrixSubspace ℝ (M s).2
    have hker : LinearMap.ker (U.mkQ.comp π) =
        intMatrixSubspace ℝ (clanArrMatrices M m lam (Sum.inr ⟨⟨s, hs⟩, k⟩)).2 := by
      ext v
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, mem_intMatrixSubspace_clanArrMatrices_inr_iff]
      rfl
    rcases hM s with htop | h1
    · left
      rw [← hker, LinearMap.ker_eq_top]
      refine LinearMap.ext fun v ↦ ?_
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      change π v ∈ intMatrixSubspace ℝ (M s).2
      rw [htop]
      trivial
    · have hfin_le : finrank ℝ ((Fin (clanDim lam) → ℝ) ⧸
          intMatrixSubspace ℝ (clanArrMatrices M m lam (Sum.inr ⟨⟨s, hs⟩, k⟩)).2) ≤ 1 := by
        rw [← hker, (LinearMap.quotKerEquivRange (U.mkQ.comp π)).finrank_eq, ← h1]
        exact Submodule.finrank_le _
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hfin_le with h0 | h1'
      · left
        have _ : Module.Finite ℝ ((Fin (clanDim lam) → ℝ) ⧸
            intMatrixSubspace ℝ (clanArrMatrices M m lam (Sum.inr ⟨⟨s, hs⟩, k⟩)).2) :=
          Module.Finite.quotient ℝ _
        have hsub : Subsingleton ((Fin (clanDim lam) → ℝ) ⧸
            intMatrixSubspace ℝ (clanArrMatrices M m lam (Sum.inr ⟨⟨s, hs⟩, k⟩)).2) :=
          Module.finrank_zero_iff.mp h0
        exact Submodule.Quotient.subsingleton_iff.mp hsub
      · exact Or.inr h1'

/-- **Rota Sign-Alternation and v2 Corollary 2 (`main-myversionupdatedoct26.tex:1694–1704`)**:
for any hyperplane arrangement `M`, any `m : Fin n → ℕ`, and any `q : ℤ` with `0 ≤ q`,
`0 ≤ (-1)^|m| * (markedArrChromaticPoly M ∅ m).eval (-q)` (used in `v2` Corollary 2, which
states `I_{-q}(𝒜, -x)^{-q} ≥ 0` for `q ≥ 1`). -/
theorem sign_eval_neg_markedArrChromaticPoly_nonneg_of_hyperplane {p n : ℕ}
    {M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ}
    (hM : ∀ s : Fin p, intMatrixSubspace ℝ (M s).2 = ⊤ ∨
      finrank ℝ ((Fin n → ℝ) ⧸ intMatrixSubspace ℝ (M s).2) = 1)
    (m : Fin n → ℕ) {q : ℤ} (hq : 0 ≤ q) :
    0 ≤ (-1 : ℚ) ^ weight m * (markedArrChromaticPoly M ∅ m).eval (-q : ℚ) := by
  rw [markedArrChromaticPoly_empty_eq]
  set A := intSubspaceArr ℝ Finset.univ (clanArrMatrices M m (allOnesPartition m))
  have hsign := sign_eval_neg_charPolySubspace_nonneg A
    (clanArr_isHyperplane_of_isHyperplane hM m (allOnesPartition m)) hq
  have hdim : finrank ℝ (Fin (clanDim (allOnesPartition m)) → ℝ) = weight m := by
    rw [Module.finrank_fin_fun, clanDim_allOnesPartition]
  rw [hdim] at hsign
  have hsignQ : (0 : ℚ) ≤ (-1 : ℚ) ^ weight m *
      ((charPolySubspace A).map (Int.castRingHom ℚ)).eval (-q : ℚ) := by
    rw [Polynomial.eval_map, show (-q : ℚ) = (( (-q : ℤ) : ℚ)) by simp,
      Polynomial.eval₂_at_intCast]
    have hcast : (0 : ℚ) ≤ (((-1 : ℤ) ^ weight m * (charPolySubspace A).eval (-q) : ℤ) : ℚ) :=
      Int.cast_nonneg_iff.mpr hsign
    simpa using hcast
  have hden : (0 : ℚ) ≤ (∏ i ∈ supp m, (m i).factorial : ℚ)⁻¹ :=
    inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  rw [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
  have hrew : (-1 : ℚ) ^ weight m * ((∏ i ∈ supp m, (m i).factorial : ℚ)⁻¹ *
        ((charPolySubspace A).map (Int.castRingHom ℚ)).eval (-q : ℚ)) =
      (∏ i ∈ supp m, (m i).factorial : ℚ)⁻¹ *
        ((-1 : ℚ) ^ weight m * ((charPolySubspace A).map (Int.castRingHom ℚ)).eval (-q : ℚ)) := by
    ring
  rw [hrew]
  exact mul_nonneg hden hsignQ

/-- **Section 6 Corollary 2 (`main-myversionupdatedoct26.tex:1694–1704`)**: for any hyperplane
arrangement `M` in `ℝ^n` (`finrank ℝ ((Fin n → ℝ) ⧸ intMatrixSubspace ℝ (M s).2) = 1` for all
`s`) and any `q : ℤ` with `1 ≤ q`, the negated inverse power series `I_{-q}(𝒜, -x)^{-q}` has all
nonnegative coefficients. -/
theorem seriesNonneg_evalNegX_markedArrIndepSeriesAt_neg {p n : ℕ}
    {M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ}
    (hM : ∀ s : Fin p, finrank ℝ ((Fin n → ℝ) ⧸ intMatrixSubspace ℝ (M s).2) = 1)
    {q : ℤ} (hq : 1 ≤ q) :
    SeriesNonneg (evalNegX (MvPowerSeries.binomialPow (-q : ℤ)
      (markedArrIndepSeriesAt M ∅ (-q : ℚ) - 1))) := by
  have hne : ∀ s : Fin p, (M s).2 ≠ 0 := by
    intro s hs
    have htop : intMatrixSubspace ℝ (M s).2 = ⊤ := intMatrixSubspace_eq_top_iff.mpr hs
    have hsub : Subsingleton ((Fin n → ℝ) ⧸ intMatrixSubspace ℝ (M s).2) :=
      Submodule.Quotient.subsingleton_iff.mpr htop
    have h0 : finrank ℝ ((Fin n → ℝ) ⧸ intMatrixSubspace ℝ (M s).2) = 0 :=
      Module.finrank_zero_of_subsingleton
    have h1 := hM s
    omega
  have hq0 : (-q : ℤ) ≠ 0 := by omega
  have hpow := binomialPow_markedArrIndepSeriesAt hne ∅ hq0
  rw [Int.cast_neg] at hpow
  rw [show (-q : ℚ) = -(q : ℚ) from Int.cast_neg q, hpow, seriesNonneg_iff]
  intro d
  rw [coeff_evalNegX, coeff_markedArrGenSeries, ← monomDeg_fun_apply d, degree_monomDeg,
    monomDeg_fun_apply]
  exact sign_eval_neg_markedArrChromaticPoly_nonneg_of_hyperplane (fun s ↦ Or.inr (hM s))
    (fun i ↦ d i) (by omega : 0 ≤ q)

/-- Non-vacuity witness for `seriesNonneg_evalNegX_markedArrIndepSeriesAt_neg` on the single
hyperplane `x₀ = x₁` in `ℝ^3` (`err1Mat`) at `q = 1`. -/
theorem nonvacuity_cor2_err1Mat :
    (∀ s : Fin 1, finrank ℝ ((Fin 3 → ℝ) ⧸ intMatrixSubspace ℝ (err1Mat s).2) = 1) ∧
      SeriesNonneg (evalNegX (MvPowerSeries.binomialPow (-1 : ℤ)
        (markedArrIndepSeriesAt err1Mat ∅ (-1 : ℚ) - 1))) := by
  have hM : ∀ s : Fin 1, finrank ℝ ((Fin 3 → ℝ) ⧸ intMatrixSubspace ℝ (err1Mat s).2) = 1 := by
    intro s
    rw [Fin.eq_zero s]
    let φ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
      LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0 - LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 1
    have hker : LinearMap.ker φ = intMatrixSubspace ℝ (err1Mat 0).2 := by
      ext v
      rw [LinearMap.mem_ker, mem_intMatrixSubspace_err1Mat_iff]
      simp [φ, sub_eq_zero]
    have hsurj : Function.Surjective φ := fun c ↦
      ⟨Pi.single 0 c, by simp [φ, Pi.single_eq_same]⟩
    rw [← hker, (LinearMap.quotKerEquivOfSurjective φ hsurj).finrank_eq, Module.finrank_self]
  refine ⟨hM, ?_⟩
  simpa using seriesNonneg_evalNegX_markedArrIndepSeriesAt_neg hM (by decide : (1 : ℤ) ≤ 1)

end RotaSignAlternation

end Papers.arxiv_2507_20847
