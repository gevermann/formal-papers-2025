module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Rubiano, "Smooth geometry of graded
   skew Clifford algebras", arXiv:2511.15113 (v1), https://arxiv.org/abs/2511.15113. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.QuantumGroup.QuantumAffineSpace.Basic
public import PaperLib.RingTheory.FilteredAlgebra.GelfandKirillov
public import Mathlib.RingTheory.Finiteness.Basic
public import Papers.arxiv_2511_15113.IntegrableCalculus
public import Papers.arxiv_2511_15113.SkewClifford

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantum Affine Gelfand–Kirillov Rigidity and Diagonal Skew Clifford Realizations

This module formalizes under standard Lean axioms two algebraic pillars for the smooth geometry of
graded skew Clifford algebras:
1. Finite generation (`finiteType_quantumAffineSpace`), exact Gelfand–Kirillov dimension
   (`gkDim_quantumAffineSpace`), and Gelfand–Kirillov quotient rigidity
   (`bijective_of_surjective_quantumAffineSpace`) of multi-parameter quantum affine spaces
   `QuantumAffineSpace q`.
2. Diagonal graded skew Clifford realizations (`cliffordToQuantumParam`, `diagTwoMatrix`,
   `isGradedSkewCliffordAlgebra_quantumAffineSpace`, `quantumPlanePresentedAlgEquiv`,
   `isGradedSkewCliffordAlgebra_quantumPlane`), canonical lifts to diagonal graded skew Clifford
   algebras (`diagSkewCliffordLift`, `diagSkewCliffordLift_surjective`), and the universal diagonal
   graded Clifford algebra isomorphism and Gelfand–Kirillov dimension (`diagGradedCliffordAlgEquiv`,
   `gkDim_diagGradedCliffordAlgebra`).

## Main declarations

- `Papers.arxiv_2511_15113.finiteType_quantumAffineSpace`,
  `Papers.arxiv_2511_15113.gkDim_quantumAffineSpace`,
  `Papers.arxiv_2511_15113.bijective_of_surjective_quantumAffineSpace`: finite generation,
  exact Gelfand–Kirillov dimension `n`, and quotient rigidity of `QuantumAffineSpace q`.
- `Papers.arxiv_2511_15113.cliffordToQuantumParam`,
  `Papers.arxiv_2511_15113.isMultAntisymmetric_cliffordToQuantumParam`,
  `Papers.arxiv_2511_15113.diagTwoMatrix`,
  `Papers.arxiv_2511_15113.isDiag_diagTwoMatrix`,
  `Papers.arxiv_2511_15113.linearIndependent_diagTwoMatrix`: parameter conversion from skew
  Clifford matrices `μ` to quantum affine matrices `q` and the diagonal basis `2 E_{ll}`.
- `Papers.arxiv_2511_15113.isGradedSkewCliffordAlgebra_quantumAffineSpace`,
  `Papers.arxiv_2511_15113.quantumPlanePresentedAlgEquiv`,
  `Papers.arxiv_2511_15113.isGradedSkewCliffordAlgebra_quantumPlane`: realization of
  `QuantumAffineSpace (cliffordToQuantumParam μ)` and the two-variable quantum plane quotient as
  graded skew Clifford algebras.
- `Papers.arxiv_2511_15113.diagSkewCliffordLift`,
  `Papers.arxiv_2511_15113.diagSkewCliffordLift_surjective`,
  `Papers.arxiv_2511_15113.diagGradedCliffordAlgEquiv`,
  `Papers.arxiv_2511_15113.gkDim_diagGradedCliffordAlgebra`: canonical algebra homomorphisms from
  `QuantumAffineSpace` to diagonal graded skew Clifford algebras, surjectivity under matrix linear
  independence, and the universal diagonal `GradedCliffordAlgebra` isomorphism.

## Source correspondence

- `main.tex` (`arXiv:2511.15113v1`):
  - Section 2.2 (`\label{E1115}`, lines 516–529): `cliffordToQuantumParam`,
    `isMultAntisymmetric_cliffordToQuantumParam`, `diagTwoMatrix`, `isDiag_diagTwoMatrix`,
    `linearIndependent_diagTwoMatrix`, `isGradedSkewCliffordAlgebra_quantumAffineSpace`,
    `quantumPlanePresentedAlgEquiv`, `isGradedSkewCliffordAlgebra_quantumPlane`.
  - Section 3 (`\label{Theo1}`, lines 544–721): `finiteType_quantumAffineSpace`,
    `gkDim_quantumAffineSpace`, `bijective_of_surjective_quantumAffineSpace`,
    `diagSkewCliffordLift`, `diagSkewCliffordLift_surjective`, `diagGradedCliffordAlgEquiv`,
    `gkDim_diagGradedCliffordAlgebra`.

## Formalization Notes

None in this module.
-/

public section

open scoped DirectSum Matrix

namespace Papers.arxiv_2511_15113

attribute [local instance] DifferentialCalculus.instRing DifferentialCalculus.instAlgebra
/-! ### 1. Gelfand–Kirillov Dimension and Quotient Rigidity of `QuantumAffineSpace` -/

section QuantumAffineGK

private noncomputable def spanMonomials {k : Type*} [CommSemiring k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) k) (S : Set (Fin n → ℕ)) : Submodule k (QuantumAffineSpace q) :=
  Submodule.span k (QuantumAffineSpace.basis '' S)

private noncomputable def basisSpanMonomials {k : Type*} [CommSemiring k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) k) (S : Set (Fin n → ℕ)) :
    Module.Basis S k (spanMonomials q S) := by
  have hli : LinearIndependent k (fun s : S ↦ (QuantumAffineSpace.basis s.1 :
      QuantumAffineSpace q)) := by
    have hcomp := (QuantumAffineSpace.basisMonomials q).linearIndependent.comp
      (Subtype.val : S → Fin n → ℕ) Subtype.val_injective
    have hfun : (⇑(QuantumAffineSpace.basisMonomials q) ∘ (Subtype.val : S → Fin n → ℕ)) =
        fun s : S ↦ (QuantumAffineSpace.basis s.1 : QuantumAffineSpace q) :=
      funext fun s ↦ QuantumAffineSpace.basisMonomials_apply q s.1
    exact hfun ▸ hcomp
  exact (Module.Basis.span hli).map
    (LinearEquiv.ofEq _ _ (by rw [spanMonomials, ← Set.image_eq_range]))

private lemma mem_spanMonomials_iff {k : Type*} [CommSemiring k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) k) (S : Set (Fin n → ℕ)) (f : QuantumAffineSpace q) :
    f ∈ spanMonomials q S ↔ ∀ α : Fin n → ℕ, α ∉ S → QuantumAffineSpace.coeff α f = 0 := by
  rw [spanMonomials]
  refine ⟨fun hf ↦ Submodule.span_induction
      (p := fun x _ ↦ ∀ α ∉ S, QuantumAffineSpace.coeff α x = 0)
      (fun _ h α hα ↦ by
        rcases h with ⟨β, hβ, rfl⟩
        exact QuantumAffineSpace.coeff_basis_of_ne (fun hEq ↦ hα (hEq ▸ hβ)))
      (fun _ _ ↦ map_zero _)
      (fun _ _ _ _ hu hv α hα ↦ by rw [map_add, hu α hα, hv α hα, add_zero])
      (fun _ _ _ hu α hα ↦ by rw [map_smul, hu α hα, smul_zero]) hf, fun hf ↦ ?_⟩
  rw [QuantumAffineSpace.eq_sum_toFinsupp f, Finsupp.sum]
  exact Submodule.sum_mem _ fun α hα ↦ Submodule.smul_mem _ _ <|
    Submodule.subset_span <| Set.mem_image_of_mem _
      (by_contra fun hn ↦ (Finsupp.mem_support_iff.mp hα) (hf α hn))

private lemma adjoin_range_gen_eq_top {k : Type*} [CommSemiring k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) k) :
    Algebra.adjoin k (Set.range (QuantumAffineSpace.gen (q := q))) = ⊤ := by
  rw [eq_top_iff]; rintro f -
  refine QuantumAffineSpace.induction_on f (zero_mem _) (fun α r ↦ ?_) (fun _ _ ↦ add_mem)
  rw [Algebra.smul_def, QuantumAffineSpace.basis_eq_list_prod]
  refine mul_mem (Subalgebra.algebraMap_mem _ r) (Subalgebra.list_prod_mem _ fun x hx ↦ ?_)
  rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
  exact pow_mem (Algebra.subset_adjoin (Set.mem_range_self i)) (α i)

/-- Every multi-parameter quantum affine space `QuantumAffineSpace q` is a finitely generated
`k`-algebra. -/
theorem finiteType_quantumAffineSpace {k : Type*} [CommSemiring k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) k) : Algebra.FiniteType k (QuantumAffineSpace q) := by
  classical
  refine ⟨⟨Finset.univ.image (QuantumAffineSpace.gen (q := q)), ?_⟩⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact adjoin_range_gen_eq_top q

private noncomputable def qasDegFiltration {k : Type*} [CommSemiring k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) k) (m : ℕ) : Submodule k (QuantumAffineSpace q) :=
  spanMonomials q {α : Fin n → ℕ | QuantumAffineSpace.totalDeg α ≤ m}

private lemma qasDegFiltration_mono {k : Type*} [CommSemiring k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) k) : Monotone (qasDegFiltration q) :=
  fun _ _ hmn ↦ Submodule.span_mono <| Set.image_mono fun _ hα ↦ le_trans hα hmn

private lemma qasDegFiltration_one_mem {k : Type*} [CommSemiring k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) k) : (1 : QuantumAffineSpace q) ∈ qasDegFiltration q 0 := by
  rw [QuantumAffineSpace.one_def]
  exact Submodule.subset_span (Set.mem_image_of_mem _ (Set.mem_ofPred.mpr (by simp)))

private lemma qasDegFiltration_mul_mem {k : Type*} [CommSemiring k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) k) {i j : ℕ} {u v : QuantumAffineSpace q}
    (hu : u ∈ qasDegFiltration q i) (hv : v ∈ qasDegFiltration q j) :
    u * v ∈ qasDegFiltration q (i + j) := by
  refine (?_ : qasDegFiltration q i * qasDegFiltration q j ≤ qasDegFiltration q (i + j))
    (Submodule.mul_mem_mul hu hv)
  rw [qasDegFiltration, qasDegFiltration, spanMonomials, spanMonomials,
    Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨α, hα, rfl⟩, _, ⟨β, hβ, rfl⟩, rfl⟩; dsimp only
  rw [QuantumAffineSpace.basis_mul_basis]
  refine Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_image_of_mem _ (Set.mem_ofPred.mpr ?_)))
  rw [QuantumAffineSpace.totalDeg_add]; exact add_le_add hα hβ

private lemma qasDegFiltration_isRingFiltration {k : Type*} [CommRing k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) k) :
    IsRingFiltration (qasDegFiltration q) (Algebra.Filtration.prev (qasDegFiltration q)) := by
  have hGM : SetLike.GradedMonoid (qasDegFiltration q) :=
    { one_mem := qasDegFiltration_one_mem q
      mul_mem := fun {_ _ _ _} hu hv ↦ qasDegFiltration_mul_mem q hu hv }
  exact Algebra.Filtration.isRingFiltration (qasDegFiltration_mono q)

private lemma qasDegFiltration_exists_mem {k : Type*} [CommSemiring k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) k) (f : QuantumAffineSpace q) :
    ∃ m : ℕ, f ∈ qasDegFiltration q m :=
  ⟨f.toFinsupp.support.sup QuantumAffineSpace.totalDeg,
    (mem_spanMonomials_iff q _ f).mpr fun _ hα ↦
      by_contra fun hne ↦ hα (Finset.le_sup (f := QuantumAffineSpace.totalDeg)
        (Finsupp.mem_support_iff.mpr hne))⟩

private lemma list_prod_gen_pow_mem_filtration_pow {k : Type*} [CommRing k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) k) (α : Fin n → ℕ) :
    ∀ l : List (Fin n),
      (l.map fun i ↦ (QuantumAffineSpace.gen i : QuantumAffineSpace q) ^ α i).prod ∈
        qasDegFiltration q 1 ^ (l.map α).sum
  | [] => by simpa [Submodule.mem_one] using ⟨(1 : k), map_one _⟩
  | a :: t => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
    have hgen : (QuantumAffineSpace.gen a : QuantumAffineSpace q) ∈ qasDegFiltration q 1 := by
      rw [QuantumAffineSpace.gen_def]
      exact Submodule.subset_span (Set.mem_image_of_mem _ (Set.mem_ofPred.mpr (by simp)))
    exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ hgen (α a))
      (list_prod_gen_pow_mem_filtration_pow q α t)

private lemma qasDegFiltration_one_pow {k : Type*} [CommRing k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) k) (m : ℕ) : qasDegFiltration q 1 ^ m = qasDegFiltration q m := by
  have hRF := qasDegFiltration_isRingFiltration q
  refine le_antisymm (Algebra.Filtration.pow_one_le (qasDegFiltration q) m) ?_
  rw [qasDegFiltration, spanMonomials, Submodule.span_le, Set.image_subset_iff]
  intro α hα
  have h1 : (1 : Submodule k (QuantumAffineSpace q)) ≤ qasDegFiltration q 1 :=
    Submodule.one_le.mpr (Algebra.Filtration.one_mem_step (qasDegFiltration q) 1)
  have hsum : ((List.finRange n).map α).sum = QuantumAffineSpace.totalDeg α := by
    rw [QuantumAffineSpace.totalDeg_def, ← List.sum_toFinset _ (List.nodup_finRange n),
      show (List.finRange n).toFinset = Finset.univ by ext i; simp]
  have hmem : (QuantumAffineSpace.basis α : QuantumAffineSpace q) ∈
      qasDegFiltration q 1 ^ QuantumAffineSpace.totalDeg α := by
    rw [QuantumAffineSpace.basis_eq_list_prod, ← hsum]
    exact list_prod_gen_pow_mem_filtration_pow q α (List.finRange n)
  exact pow_le_pow_right' h1 hα hmem

private lemma finite_totalDeg_le (n m : ℕ) :
    Finite {α : Fin n → ℕ // QuantumAffineSpace.totalDeg α ≤ m} :=
  Finite.of_injective (fun (α : {α : Fin n → ℕ // QuantumAffineSpace.totalDeg α ≤ m}) (i : Fin n) ↦
      (⟨α.1 i, Nat.lt_succ_of_le <|
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans α.2⟩ :
        Fin (m + 1)))
    fun _ _ h ↦ Subtype.ext <| funext fun i ↦ congrArg Fin.val (congrFun h i)

private lemma qasDegFiltration_finite {k : Type*} [Field k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) k) (m : ℕ) : Module.Finite k (qasDegFiltration q m) := by
  have hFin := finite_totalDeg_le n m
  exact Module.Finite.of_basis (basisSpanMonomials q _)

private lemma finrank_qasDegFiltration_bounds {k : Type*} [Field k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) k) (m : ℕ) :
    (m / n + 1) ^ n ≤ Module.finrank k (qasDegFiltration q m) ∧
      Module.finrank k (qasDegFiltration q m) ≤ (m + 1) ^ n := by
  have hFin := finite_totalDeg_le n m
  rw [qasDegFiltration, Module.finrank_eq_nat_card_basis (basisSpanMonomials q _)]
  let f : {α : Fin n → ℕ // QuantumAffineSpace.totalDeg α ≤ m} → (Fin n → Fin (m + 1)) :=
    fun α i ↦ ⟨α.1 i, Nat.lt_succ_of_le <|
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans α.2⟩
  let g : (Fin n → Fin (m / n + 1)) → {α : Fin n → ℕ // QuantumAffineSpace.totalDeg α ≤ m} :=
    fun u ↦ ⟨fun i ↦ (u i : ℕ), by
      rw [QuantumAffineSpace.totalDeg_def]
      calc ∑ i : Fin n, (u i : ℕ)
          ≤ ∑ _i : Fin n, (m / n) := Finset.sum_le_sum fun i _ ↦ Nat.le_of_lt_succ (u i).isLt
        _ = n * (m / n) := by simp
        _ ≤ m := Nat.mul_div_le m n⟩
  refine ⟨?_, ?_⟩
  · calc (m / n + 1) ^ n = Nat.card (Fin n → Fin (m / n + 1)) := by
          rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      _ ≤ _ := Nat.card_le_card_of_injective g fun _ _ h ↦
          funext fun i ↦ Fin.ext (congrFun (congrArg Subtype.val h) i)
  · calc _ ≤ Nat.card (Fin n → Fin (m + 1)) := Nat.card_le_card_of_injective f fun _ _ h ↦
          Subtype.ext (funext fun i ↦ congrArg Fin.val (congrFun h i))
      _ = (m + 1) ^ n := by
          rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Every multi-parameter quantum affine space `QuantumAffineSpace q` in `n` variables over a field
`k` has Gelfand–Kirillov dimension `n`. -/
theorem gkDim_quantumAffineSpace {k : Type*} [Field k] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) k) : Algebra.gkDim k (QuantumAffineSpace q) = (n : EReal) := by
  have hRF := qasDegFiltration_isRingFiltration q
  have hExh : Algebra.Filtration.IsExhaustive (qasDegFiltration q) :=
    (Algebra.Filtration.isExhaustive_iff_forall_exists_mem (qasDegFiltration_mono q)).mpr
      (qasDegFiltration_exists_mem q)
  have hF_fin := qasDegFiltration_finite q
  have hFin1 := hF_fin 1
  have hupper : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      (Module.finrank k (qasDegFiltration q m) : ℝ) ≤ C * (m : ℝ) ^ (n : ℝ) := by
    refine ⟨(2 : ℝ) ^ n, pow_pos (by norm_num) n, fun m hm ↦ ?_⟩
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    calc (Module.finrank k (qasDegFiltration q m) : ℝ)
        ≤ ((m + 1 : ℕ) : ℝ) ^ n := by exact_mod_cast (finrank_qasDegFiltration_bounds q m).2
      _ ≤ (2 * (m : ℝ)) ^ n := by gcongr; push_cast; linarith
      _ = (2 : ℝ) ^ n * (m : ℝ) ^ (n : ℝ) := by rw [mul_pow, Real.rpow_natCast]
  let C_low : ℝ := ((max (n : ℝ) 1) ^ n)⁻¹
  have hmax_pos : (0 : ℝ) < max (n : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlower : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      C * (m : ℝ) ^ (n : ℝ) ≤ (Module.finrank k ↑(qasDegFiltration q 1 ^ m) : ℝ) := by
    refine ⟨C_low, inv_pos.mpr (pow_pos hmax_pos n), fun m _ ↦ ?_⟩
    rw [qasDegFiltration_one_pow q m]
    have hlow : ((m / n + 1 : ℕ) : ℝ) ^ n ≤ (Module.finrank k (qasDegFiltration q m) : ℝ) := by
      exact_mod_cast (finrank_qasDegFiltration_bounds q m).1
    refine (?_ : C_low * (m : ℝ) ^ (n : ℝ) ≤ ((m / n + 1 : ℕ) : ℝ) ^ n).trans hlow
    cases n with
    | zero => simp [C_low]
    | succ d =>
      have hd_pos : 0 < d + 1 := Nat.succ_pos d
      have hd_ge1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr hd_pos
      have hlt_r : (m : ℝ) < ((d + 1 : ℕ) : ℝ) * ((m / (d + 1) + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_mul_div_succ m hd_pos
      have hdiv : (m : ℝ) / max ((d + 1 : ℕ) : ℝ) 1 ≤ ((m / (d + 1) + 1 : ℕ) : ℝ) := by
        rw [max_eq_left hd_ge1]
        exact (div_le_iff₀ (zero_lt_one.trans_le hd_ge1)).mpr (by linarith)
      dsimp only [C_low]
      rw [Real.rpow_natCast, ← inv_pow, mul_comm, ← mul_pow, ← div_eq_mul_inv]
      exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg m) hmax_pos.le) hdiv (d + 1)
  simpa using Algebra.gkDim_eq_of_filtration (qasDegFiltration q) hF_fin (qasDegFiltration q 1)
    (Algebra.Filtration.one_mem_step (qasDegFiltration q) 1) (Nat.cast_nonneg n) hupper hlower

private def degLexLt {n : ℕ} (α β : Fin n → ℕ) : Prop :=
  QuantumAffineSpace.totalDeg α < QuantumAffineSpace.totalDeg β ∨
    (QuantumAffineSpace.totalDeg α = QuantumAffineSpace.totalDeg β ∧
      ∃ i : Fin n, (∀ j : Fin n, j < i → α j = β j) ∧ α i < β i)

private lemma degLexLt_irrefl {n : ℕ} (α : Fin n → ℕ) : ¬degLexLt α α := by
  rintro (h | ⟨_, _, _, hi⟩) <;> exact lt_irrefl _ (by assumption)

private lemma degLexLt_trans {n : ℕ} {α β γ : Fin n → ℕ}
    (h₁ : degLexLt α β) (h₂ : degLexLt β γ) : degLexLt α γ := by
  rcases h₁ with hd₁ | ⟨hd₁, i, hi_eq, hi_lt⟩
  · rcases h₂ with hd₂ | ⟨hd₂, _⟩
    · exact Or.inl (hd₁.trans hd₂)
    · exact Or.inl (hd₂ ▸ hd₁)
  · rcases h₂ with hd₂ | ⟨hd₂, j, hj_eq, hj_lt⟩
    · exact Or.inl (hd₁.symm ▸ hd₂)
    · refine Or.inr ⟨hd₁.trans hd₂, ?_⟩
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact ⟨i, fun r hr ↦ (hi_eq r hr).trans (hj_eq r (hr.trans hij)), (hj_eq i hij) ▸ hi_lt⟩
      · exact ⟨i, fun r hr ↦ (hi_eq r hr).trans (hj_eq r hr), hi_lt.trans hj_lt⟩
      · exact ⟨j, fun r hr ↦ (hi_eq r (hr.trans hji)).trans (hj_eq r hr),
          (hi_eq j hji).symm ▸ hj_lt⟩

private lemma degLexLt_total {n : ℕ} (α β : Fin n → ℕ) (hne : α ≠ β) :
    degLexLt α β ∨ degLexLt β α := by
  classical
  rcases lt_trichotomy (QuantumAffineSpace.totalDeg α) (QuantumAffineSpace.totalDeg β) with
    h | hdeg | h
  · exact Or.inl (Or.inl h)
  · have hne_idx : (Finset.univ.filter fun i : Fin n ↦ α i ≠ β i).Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
      refine hne (funext fun i ↦ by_contra fun hne' ↦ ?_)
      have hm : i ∈ Finset.univ.filter fun i : Fin n ↦ α i ≠ β i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne'⟩
      rw [he] at hm; exact Finset.notMem_empty i hm
    let i := (Finset.univ.filter fun i : Fin n ↦ α i ≠ β i).min' hne_idx
    have hlt_eq : ∀ j : Fin n, j < i → α j = β j := fun j hj ↦ by_contra fun hne' ↦
      not_le_of_gt hj (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne'⟩))
    rcases lt_or_gt_of_ne (Finset.mem_filter.mp (Finset.min'_mem _ hne_idx)).2 with hlt | hgt
    · exact Or.inl (Or.inr ⟨hdeg, i, hlt_eq, hlt⟩)
    · exact Or.inr (Or.inr ⟨hdeg.symm, i, fun j hj ↦ (hlt_eq j hj).symm, hgt⟩)
  · exact Or.inr (Or.inl h)

private lemma degLexLt_wf (n : ℕ) : WellFounded (degLexLt (n := n)) := by
  refine ⟨fun β ↦ ?_⟩
  let m := QuantumAffineSpace.totalDeg β
  let S := {α : Fin n → ℕ // QuantumAffineSpace.totalDeg α ≤ m}
  have hFinS : Finite S := finite_totalDeg_le n m
  let rS : S → S → Prop := fun a b ↦ degLexLt a.1 b.1
  have hIrr : Std.Irrefl rS := ⟨fun a ↦ degLexLt_irrefl a.1⟩
  have hTrans : IsTrans S rS := ⟨fun _ _ _ ↦ degLexLt_trans⟩
  have hacc : ∀ a : S, Acc degLexLt a.1 := fun a ↦
    (Finite.wellFounded_of_trans_of_irrefl rS).induction (C := fun s : S ↦ Acc degLexLt s.1) a
      fun a ih ↦ ⟨a.1, fun γ hγ ↦ ih ⟨γ, (hγ.elim le_of_lt (fun h ↦ h.1.le)).trans a.2⟩ hγ⟩
  exact hacc ⟨β, le_rfl⟩

private lemma degLexLt_add_right {n : ℕ} {α β : Fin n → ℕ} (γ : Fin n → ℕ) (h : degLexLt α β) :
    degLexLt (α + γ) (β + γ) := by
  rcases h with hd | ⟨hd, i, hi_eq, hi_lt⟩
  · exact Or.inl (by simp only [QuantumAffineSpace.totalDeg_add]; omega)
  · exact Or.inr ⟨by simp only [QuantumAffineSpace.totalDeg_add, hd], i,
      fun j hj ↦ by simp only [Pi.add_apply, hi_eq j hj], by simp only [Pi.add_apply]; omega⟩

private lemma finset_exists_degLexMax {n : ℕ} (s : Finset (Fin n → ℕ)) (hs : s.Nonempty) :
    ∃ α₀ ∈ s, ∀ α ∈ s.erase α₀, degLexLt α α₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t ha ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨b, hb_mem, hb_max⟩ := ih ht
      rcases degLexLt_total a b (fun h ↦ ha (h ▸ hb_mem)) with hlt | hgt
      · refine ⟨b, Finset.mem_insert_of_mem hb_mem, fun α hα ↦ ?_⟩
        rcases Finset.mem_erase.mp hα with ⟨hαb, hα_ins⟩
        rcases Finset.mem_insert.mp hα_ins with rfl | hαt
        · exact hlt
        · exact hb_max α (Finset.mem_erase.mpr ⟨hαb, hαt⟩)
      · refine ⟨a, Finset.mem_insert_self a t, fun α hα ↦ ?_⟩
        rcases Finset.mem_erase.mp hα with ⟨hαa, hα_ins⟩
        have hαt : α ∈ t := (Finset.mem_insert.mp hα_ins).resolve_left hαa
        by_cases hαb : α = b
        · exact hαb ▸ hgt
        · exact degLexLt_trans (hb_max α (Finset.mem_erase.mpr ⟨hαb, hαt⟩)) hgt
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
      exact ⟨a, Finset.mem_singleton_self a, fun _ hα ↦ by simp at hα⟩

private lemma isUnit_finset_prod {R ι : Type*} [CommMonoid R] (s : Finset ι) (f : ι → R)
    (hf : ∀ i ∈ s, IsUnit (f i)) : IsUnit (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma mulFactor_ne_zero {k : Type*} [CommRing k] [Nontrivial k] {n : ℕ}
    {q : Matrix (Fin n) (Fin n) k} (hq : q.IsMultAntisymmetric) (α β : Fin n → ℕ) :
    QuantumAffineSpace.mulFactor q α β ≠ 0 := by
  rw [QuantumAffineSpace.mulFactor_def]
  exact (isUnit_finset_prod _ _ fun i _ ↦ isUnit_finset_prod _ _ fun j _ ↦
    (hq.isUnit i j).pow _).ne_zero

private lemma card_avoid_cone_le (d : ℕ) (α₀ : Fin (d + 1) → ℕ) (m : ℕ) :
    Finite {δ : Fin (d + 1) → ℕ //
      QuantumAffineSpace.totalDeg δ ≤ m ∧ ¬ ∀ i : Fin (d + 1), α₀ i ≤ δ i} ∧
    Nat.card {δ : Fin (d + 1) → ℕ //
      QuantumAffineSpace.totalDeg δ ≤ m ∧ ¬ ∀ i : Fin (d + 1), α₀ i ≤ δ i} ≤
      (d + 1) * Finset.univ.sup α₀ * (m + 1) ^ d := by
  classical
  let S := {δ : Fin (d + 1) → ℕ //
    QuantumAffineSpace.totalDeg δ ≤ m ∧ ¬ ∀ i : Fin (d + 1), α₀ i ≤ δ i}
  let M₀ : ℕ := Finset.univ.sup α₀
  have hex (δ : S) : ∃ i : Fin (d + 1), δ.1 i < α₀ i := by
    have h := δ.2.2; push Not at h; exact h
  let φ : S → Fin (d + 1) × Fin M₀ × (Fin d → Fin (m + 1)) := fun δ ↦
    let i₀ := Classical.choose (hex δ)
    (i₀, ⟨δ.1 i₀, lt_of_lt_of_le (Classical.choose_spec (hex δ))
      (Finset.le_sup (Finset.mem_univ i₀))⟩,
      fun j ↦ ⟨δ.1 (i₀.succAbove j), Nat.lt_succ_of_le <|
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)).trans δ.2.1⟩)
  have hφ_inj : Function.Injective φ := fun δ₁ δ₂ hEq ↦ by
    have hi : Classical.choose (hex δ₁) = Classical.choose (hex δ₂) := congrArg Prod.fst hEq
    let i₀ := Classical.choose (hex δ₁)
    have hval0 : δ₁.1 i₀ = δ₂.1 i₀ := by
      have h2 := congrArg (fun p ↦ p.2.1.val) hEq; dsimp only [φ] at h2; rwa [← hi] at h2
    have hrest : ∀ j : Fin d, δ₁.1 (i₀.succAbove j) = δ₂.1 (i₀.succAbove j) := fun j ↦ by
      have h3 := congrArg (fun p ↦ (p.2.2 j).val) hEq; dsimp only [φ] at h3; rwa [← hi] at h3
    refine Subtype.ext (funext fun r ↦ ?_)
    by_cases hri : r = i₀
    · subst hri; exact hval0
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hri; exact hrest j
  refine ⟨Finite.of_injective φ hφ_inj, ?_⟩
  calc Nat.card S ≤ Nat.card (Fin (d + 1) × Fin M₀ × (Fin d → Fin (m + 1))) :=
        Nat.card_le_card_of_injective φ hφ_inj
    _ = (d + 1) * M₀ * (m + 1) ^ d := by
        rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, mul_assoc]

private lemma basis_mem_span_avoid_cone {k : Type*} [Field k] {n : ℕ}
    {q : Matrix (Fin n) (Fin n) k} (hq : q.IsMultAntisymmetric) {C : Type*} [Ring C]
    [Algebra k C] (Φ : QuantumAffineSpace q →ₐ[k] C) {f : QuantumAffineSpace q} (hf0 : Φ f = 0)
    {α₀ : Fin n → ℕ} (hα₀_mem : α₀ ∈ f.toFinsupp.support)
    (hlt_α₀ : ∀ α ∈ f.toFinsupp.support.erase α₀, degLexLt α α₀) (β : Fin n → ℕ) :
    Φ (QuantumAffineSpace.basis β) ∈
      Submodule.span k (Φ '' (QuantumAffineSpace.basis ''
        {δ : Fin n → ℕ | QuantumAffineSpace.totalDeg δ ≤ QuantumAffineSpace.totalDeg β ∧
          ¬ ∀ i : Fin n, α₀ i ≤ δ i})) := by
  classical
  have hα₀_coeff : QuantumAffineSpace.coeff α₀ f ≠ 0 := Finsupp.mem_support_iff.mp hα₀_mem
  have hf_decomp : f = QuantumAffineSpace.coeff α₀ f • QuantumAffineSpace.basis α₀ +
      ∑ α ∈ f.toFinsupp.support.erase α₀,
        QuantumAffineSpace.coeff α f • QuantumAffineSpace.basis α := by
    conv_lhs => rw [QuantumAffineSpace.eq_sum_toFinsupp f, Finsupp.sum]
    rw [← Finset.add_sum_erase _ _ hα₀_mem]; rfl
  have hstep : ∀ γ : Fin n → ℕ, Φ (QuantumAffineSpace.basis (α₀ + γ)) =
      -((QuantumAffineSpace.coeff α₀ f * QuantumAffineSpace.mulFactor q α₀ γ)⁻¹ •
        ∑ α ∈ f.toFinsupp.support.erase α₀,
          (QuantumAffineSpace.coeff α f * QuantumAffineSpace.mulFactor q α γ) •
            Φ (QuantumAffineSpace.basis (α + γ))) := fun γ ↦ by
    have hmul0 : Φ (f * QuantumAffineSpace.basis γ) = 0 := by rw [map_mul, hf0, zero_mul]
    rw [hf_decomp, add_mul, Finset.sum_mul, smul_mul_assoc, QuantumAffineSpace.basis_mul_basis,
      smul_smul, map_add, map_smul, map_sum] at hmul0
    have hsum_eq : (∑ x ∈ f.toFinsupp.support.erase α₀,
        Φ (QuantumAffineSpace.coeff x f • QuantumAffineSpace.basis x *
          QuantumAffineSpace.basis γ)) =
        ∑ α ∈ f.toFinsupp.support.erase α₀,
          (QuantumAffineSpace.coeff α f * QuantumAffineSpace.mulFactor q α γ) •
            Φ (QuantumAffineSpace.basis (α + γ)) := Finset.sum_congr rfl fun α _ ↦ by
      rw [smul_mul_assoc, QuantumAffineSpace.basis_mul_basis, smul_smul, map_smul]
    rw [hsum_eq] at hmul0
    have hc_ne : QuantumAffineSpace.coeff α₀ f * QuantumAffineSpace.mulFactor q α₀ γ ≠ 0 :=
      mul_ne_zero hα₀_coeff (mulFactor_ne_zero hq α₀ γ)
    have hinv := congrArg ((QuantumAffineSpace.coeff α₀ f *
      QuantumAffineSpace.mulFactor q α₀ γ)⁻¹ • ·) (eq_neg_of_add_eq_zero_left hmul0)
    simpa only [inv_smul_smul₀ hc_ne, smul_neg] using hinv
  let Red : Set (Fin n → ℕ) := {δ | ¬ ∀ i : Fin n, α₀ i ≤ δ i}
  exact (degLexLt_wf n).induction (C := fun β ↦ Φ (QuantumAffineSpace.basis β) ∈
    Submodule.span k (Φ '' (QuantumAffineSpace.basis ''
      {δ : Fin n → ℕ | QuantumAffineSpace.totalDeg δ ≤
        QuantumAffineSpace.totalDeg β ∧ δ ∈ Red}))) β fun β ih ↦ by
    by_cases hβ : β ∈ Red
    · exact Submodule.subset_span
        (Set.mem_image_of_mem _ (Set.mem_image_of_mem _ (Set.mem_ofPred.mpr ⟨le_rfl, hβ⟩)))
    · have hle : ∀ i : Fin n, α₀ i ≤ β i := by by_contra hnot; exact hβ hnot
      let γ : Fin n → ℕ := fun i ↦ β i - α₀ i
      have hβ_eq : α₀ + γ = β := funext fun i ↦ Nat.add_sub_of_le (hle i)
      rw [← hβ_eq, hstep γ]
      refine neg_mem (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun α hα ↦ ?_))
      have hlt_γ : degLexLt (α + γ) (α₀ + γ) := degLexLt_add_right γ (hlt_α₀ α hα)
      have hdeg_le : QuantumAffineSpace.totalDeg (α + γ) ≤
          QuantumAffineSpace.totalDeg (α₀ + γ) := hlt_γ.elim le_of_lt (fun h ↦ h.1.le)
      refine Submodule.smul_mem _ _ ?_
      refine Submodule.span_mono ?_ (ih (α + γ) (hβ_eq ▸ hlt_γ))
      exact Set.image_mono (Set.image_mono fun δ hδ ↦
        ⟨(Set.mem_ofPred.mp hδ).1.trans hdeg_le, (Set.mem_ofPred.mp hδ).2⟩)

/-- **GK-dimension quotient rigidity**: for multiplicatively antisymmetric `q`, every surjective
`k`-algebra homomorphism from `QuantumAffineSpace q` onto a nontrivial `k`-algebra `C` of
Gelfand–Kirillov dimension `n` is bijective. -/
theorem bijective_of_surjective_quantumAffineSpace {k : Type*} [Field k] {n : ℕ}
    {q : Matrix (Fin n) (Fin n) k} (hq : q.IsMultAntisymmetric) {C : Type*} [Ring C]
    [Algebra k C] [Nontrivial C] (Φ : QuantumAffineSpace q →ₐ[k] C)
    (hsurj : Function.Surjective Φ) (hgk : Algebra.gkDim k C = (n : EReal)) :
    Function.Bijective Φ := by
  classical
  refine ⟨?_, hsurj⟩
  rw [injective_iff_map_eq_zero]; intro f hf0; by_contra hf_ne
  have hsupp_ne : f.toFinsupp.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h0 ↦ hf_ne (QuantumAffineSpace.ext h0)
  obtain ⟨α₀, hα₀_mem, hlt_α₀⟩ := finset_exists_degLexMax f.toFinsupp.support hsupp_ne
  have hα₀_coeff : QuantumAffineSpace.coeff α₀ f ≠ 0 := Finsupp.mem_support_iff.mp hα₀_mem
  have hα₀_ne_zero : α₀ ≠ 0 := by
    intro h0; subst h0
    have hf_decomp : f = QuantumAffineSpace.coeff 0 f • QuantumAffineSpace.basis 0 +
        ∑ α ∈ f.toFinsupp.support.erase 0,
          QuantumAffineSpace.coeff α f • QuantumAffineSpace.basis α := by
      conv_lhs => rw [QuantumAffineSpace.eq_sum_toFinsupp f, Finsupp.sum]
      rw [← Finset.add_sum_erase _ _ hα₀_mem]; rfl
    have herase : f.toFinsupp.support.erase 0 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro α hα
      have hd : QuantumAffineSpace.totalDeg α ≤ QuantumAffineSpace.totalDeg (0 : Fin n → ℕ) :=
        (hlt_α₀ α hα).elim le_of_lt (fun h ↦ h.1.le)
      rw [QuantumAffineSpace.totalDeg_zero, Nat.le_zero,
        QuantumAffineSpace.totalDeg_eq_zero_iff] at hd
      exact (Finset.mem_erase.mp hα).1 hd
    rw [herase, Finset.sum_empty, add_zero, QuantumAffineSpace.basis_zero] at hf_decomp
    have hΦ1 : QuantumAffineSpace.coeff 0 f • (1 : C) = 0 := by
      have h1 := congrArg Φ hf_decomp; rw [hf0, map_smul, map_one] at h1; exact h1.symm
    rcases smul_eq_zero.mp hΦ1 with hc | h10
    · exact hα₀_coeff hc
    · exact one_ne_zero h10
  have hn_pos : 0 < n := by
    cases n with
    | zero => exact absurd (Subsingleton.elim α₀ 0) hα₀_ne_zero
    | succ d => exact Nat.succ_pos d
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn_pos)
  let FC : ℕ → Submodule k C := fun m ↦ (qasDegFiltration q m).map Φ.toLinearMap
  have hFC_mono : Monotone FC := fun _ _ hmn ↦ Submodule.map_mono (qasDegFiltration_mono q hmn)
  have hFC_gm : SetLike.GradedMonoid FC :=
    { one_mem := ⟨1, qasDegFiltration_one_mem q, map_one Φ⟩
      mul_mem := fun {_ _ _ _} ⟨u, hu, huE⟩ ⟨v, hv, hvE⟩ ↦
        ⟨u * v, qasDegFiltration_mul_mem q hu hv, by rw [← huE, ← hvE]; exact map_mul Φ u v⟩ }
  have hFC_rf : IsRingFiltration FC (Algebra.Filtration.prev FC) :=
    Algebra.Filtration.isRingFiltration hFC_mono
  have hFC_exh : Algebra.Filtration.IsExhaustive FC :=
    (Algebra.Filtration.isExhaustive_iff_forall_exists_mem hFC_mono).mpr fun c ↦ by
      obtain ⟨u, rfl⟩ := hsurj c; obtain ⟨m, hm⟩ := qasDegFiltration_exists_mem q u
      exact ⟨m, u, hm, rfl⟩
  have hFC_fin : ∀ m : ℕ, Module.Finite k (FC m) := fun m ↦ by
    have hq_fin := qasDegFiltration_finite q m
    exact Module.Finite.map _ Φ.toLinearMap
  let M₀ : ℕ := Finset.univ.sup α₀
  have hM₀_pos : 1 ≤ M₀ := by
    have ⟨i, hi⟩ : ∃ i : Fin (d + 1), α₀ i ≠ 0 := by
      by_contra hall; push Not at hall; exact hα₀_ne_zero (funext hall)
    exact Nat.succ_le_of_lt (lt_of_lt_of_le (Nat.pos_of_ne_zero hi)
      (Finset.le_sup (Finset.mem_univ i)))
  have hFC_rank : ∀ m : ℕ, Module.finrank k (FC m) ≤ (d + 1) * M₀ * (m + 1) ^ d := fun m ↦ by
    let Sm : Set (Fin (d + 1) → ℕ) :=
      {δ | QuantumAffineSpace.totalDeg δ ≤ m ∧ ¬ ∀ i : Fin (d + 1), α₀ i ≤ δ i}
    obtain ⟨hFin_Sm, hcard_Sm⟩ := card_avoid_cone_le d α₀ m
    let W : Submodule k C := (spanMonomials q Sm).map Φ.toLinearMap
    have hle_W : FC m ≤ W := by
      dsimp only [FC, W, qasDegFiltration, spanMonomials]
      rw [Submodule.map_span, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
      refine (Submodule.span_mono ?_) (basis_mem_span_avoid_cone hq Φ hf0 hα₀_mem hlt_α₀ β)
      rintro _ ⟨_, ⟨δ, ⟨hδ1, hδ2⟩, rfl⟩, rfl⟩
      exact ⟨QuantumAffineSpace.basis δ, ⟨δ, ⟨hδ1.trans hβ, hδ2⟩, rfl⟩, rfl⟩
    have hFin_span : Module.Finite k (spanMonomials q Sm) :=
      Module.Finite.of_basis (basisSpanMonomials q Sm)
    have hFin_W : Module.Finite k W := Module.Finite.map _ Φ.toLinearMap
    calc Module.finrank k (FC m) ≤ Module.finrank k W := Submodule.finrank_mono hle_W
      _ ≤ Module.finrank k (spanMonomials q Sm) := Submodule.finrank_map_le Φ.toLinearMap _
      _ = Nat.card Sm := Module.finrank_eq_nat_card_basis (basisSpanMonomials q Sm)
      _ ≤ (d + 1) * M₀ * (m + 1) ^ d := hcard_Sm
  let C_up : ℝ := ((d + 1 : ℕ) : ℝ) * (M₀ : ℝ) * (2 : ℝ) ^ d
  have hgk_le : Algebra.gkDim k C ≤ ((d : ℝ) : EReal) :=
    Algebra.gkDim_le_of_filtration FC hFC_fin (Nat.cast_nonneg d)
      ⟨C_up, mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos d)) (Nat.cast_pos.mpr hM₀_pos))
        (pow_pos (by norm_num) d), fun m hm ↦ by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
        calc (Module.finrank k (FC m) : ℝ)
            ≤ (((d + 1) * M₀ * (m + 1) ^ d : ℕ) : ℝ) := Nat.cast_le.mpr (hFC_rank m)
          _ = ((d + 1 : ℕ) : ℝ) * (M₀ : ℝ) * ((m + 1 : ℕ) : ℝ) ^ d := by push_cast; ring
          _ ≤ ((d + 1 : ℕ) : ℝ) * (M₀ : ℝ) * (2 * (m : ℝ)) ^ d := by gcongr; push_cast; linarith
          _ = C_up * (m : ℝ) ^ (d : ℝ) := by
              dsimp only [C_up]; rw [mul_pow, Real.rpow_natCast]; ring⟩
  rw [hgk] at hgk_le
  have hlt_ereal : ((d : ℝ) : EReal) < (((d + 1 : ℕ) : ℝ) : EReal) :=
    EReal.coe_lt_coe_iff.mpr (by push_cast; linarith)
  exact not_lt_of_ge hgk_le (by simpa using hlt_ereal)

end QuantumAffineGK

/-! ### 2. Diagonal Graded Skew Clifford Realization and Universal Diagonal Isomorphism -/

section DiagonalSkewClifford

/-- Conversion from a skew-Clifford parameter matrix `μ` to the `QuantumAffineSpace` parameter
matrix `q`: `1` on the diagonal and `-μ j i` off the diagonal. -/
def cliffordToQuantumParam {k : Type*} [Ring k] {n : ℕ}
    (μ : Matrix (Fin n) (Fin n) k) : Matrix (Fin n) (Fin n) k :=
  Matrix.of fun i j ↦ if i = j then 1 else -μ j i

/-- Definitional unfolding of `cliffordToQuantumParam`. -/
theorem cliffordToQuantumParam_def {k : Type*} [Ring k] {n : ℕ} (μ : Matrix (Fin n) (Fin n) k) :
    cliffordToQuantumParam μ = Matrix.of fun i j ↦ if i = j then 1 else -μ j i := by rfl

@[simp, grind =]
theorem cliffordToQuantumParam_apply {k : Type*} [Ring k] {n : ℕ}
    (μ : Matrix (Fin n) (Fin n) k) (i j : Fin n) :
    cliffordToQuantumParam μ i j = if i = j then 1 else -μ j i := by rfl

/-- Every skew parameter matrix `μ` maps under `cliffordToQuantumParam` to a multiplicatively
antisymmetric matrix. -/
theorem isMultAntisymmetric_cliffordToQuantumParam {k : Type*} [CommRing k] {n : ℕ}
    {μ : Matrix (Fin n) (Fin n) k} (hμ : IsSkewParamMatrix μ) :
    (cliffordToQuantumParam μ).IsMultAntisymmetric := by
  refine ⟨fun i ↦ by simp, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij, hμ.mul_symm j i]

/-- Diagonal elementary matrix `2 E_{ll}` with `2` in entry `(l, l)` and `0` elsewhere. -/
def diagTwoMatrix (k : Type*) [Ring k] {n : ℕ} (l : Fin n) : Matrix (Fin n) (Fin n) k :=
  Matrix.of fun i j ↦ if i = l ∧ j = l then 2 else 0

/-- Definitional unfolding of `diagTwoMatrix`. -/
theorem diagTwoMatrix_def (k : Type*) [Ring k] {n : ℕ} (l : Fin n) :
    diagTwoMatrix k l = Matrix.of fun i j ↦ if i = l ∧ j = l then 2 else 0 := by rfl

@[simp, grind =]
theorem diagTwoMatrix_apply (k : Type*) [Ring k] {n : ℕ} (l i j : Fin n) :
    diagTwoMatrix k l i j = if i = l ∧ j = l then 2 else 0 := by rfl

/-- Every matrix `diagTwoMatrix k l` is diagonal. -/
theorem isDiag_diagTwoMatrix (k : Type*) [Ring k] {n : ℕ} (l : Fin n) :
    (diagTwoMatrix k l).IsDiag := fun _ _ hij ↦ by
  change diagTwoMatrix k l _ _ = 0; rw [diagTwoMatrix_apply]
  exact ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (h1.trans h2.symm) hij

/-- Over a field of characteristic not `2`, the diagonal matrices `diagTwoMatrix k` are `k`-linearly
independent. -/
theorem linearIndependent_diagTwoMatrix (k : Type*) [Field k] [NeZero (2 : k)] (n : ℕ) :
    LinearIndependent k (diagTwoMatrix k (n := n)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc l
  have hll := congrArg (fun A : Matrix (Fin n) (Fin n) k ↦ A l l) hc
  simp only [Matrix.sum_apply, Matrix.smul_apply, diagTwoMatrix_apply, smul_eq_mul,
    Matrix.zero_apply] at hll
  rw [Finset.sum_eq_single l (fun _ _ hml ↦ by simp [Ne.symm hml])
    (absurd (Finset.mem_univ l))] at hll
  simp only [and_self, ↓reduceIte] at hll
  exact (mul_eq_zero.mp hll).resolve_right (NeZero.ne (2 : k))

/-- Over any field `k` and skew parameter matrix `μ`,
`QuantumAffineSpace (cliffordToQuantumParam μ)` equipped with
`natToIntGrading (QuantumAffineSpace.grade _)`, `x i = gen i`, and `y l = gen l ^ 2` is a graded
skew Clifford algebra for `μ` and `diagTwoMatrix k`. -/
theorem isGradedSkewCliffordAlgebra_quantumAffineSpace {k : Type*} [Field k] {n : ℕ}
    {μ : Matrix (Fin n) (Fin n) k} (hμ : IsSkewParamMatrix μ) :
    IsGradedSkewCliffordAlgebra k μ (diagTwoMatrix k)
      (natToIntGrading (QuantumAffineSpace.grade (cliffordToQuantumParam μ)))
      (QuantumAffineSpace.gen (q := cliffordToQuantumParam μ))
      (fun l ↦ (QuantumAffineSpace.gen (q := cliffordToQuantumParam μ) l) ^ 2) := by
  let q := cliffordToQuantumParam μ
  have hq : q.IsMultAntisymmetric := isMultAntisymmetric_cliffordToQuantumParam hμ
  refine
    { isSkewParam := hμ
      isMuSymm := fun l ↦ isMuSymmetric_of_isDiag hμ.diag_eq_one (isDiag_diagTwoMatrix k l)
      x_mem := fun i ↦ by
        change _ ∈ natToIntGrading (QuantumAffineSpace.grade q) ((1 : ℕ) : ℤ)
        rw [natToIntGrading_natCast]; exact QuantumAffineSpace.gen_mem_grade_one q i
      y_mem := fun l ↦ by
        change _ ∈ natToIntGrading (QuantumAffineSpace.grade q) ((2 : ℕ) : ℤ)
        rw [natToIntGrading_natCast, QuantumAffineSpace.gen_pow]
        simpa using QuantumAffineSpace.basis_mem_grade q (Pi.single l 2)
      adjoin_eq_top := eq_top_iff.mpr <| by
        rw [← adjoin_range_gen_eq_top q]; exact Algebra.adjoin_mono Set.subset_union_left
      skew_rel := fun i j ↦ by
        by_cases hij : i = j
        · subst hij; rw [hμ.diag_eq_one i, one_smul, ← sq, ← two_smul k]; symm
          rw [Finset.sum_eq_single i (fun _ _ hli ↦ by simp [Ne.symm hli])
            (absurd (Finset.mem_univ i))]; simp
        · rw [QuantumAffineSpace.gen_mul_gen hq i j, smul_smul,
            show q i j = -μ j i by simp [q, hij], mul_neg, hμ.mul_symm i j, neg_one_smul,
            add_neg_cancel]
          exact (Finset.sum_eq_zero fun l _ ↦ by
            rw [diagTwoMatrix_apply, ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦
              absurd (h1.trans h2.symm) hij, zero_smul]).symm
      exists_normalizing := ⟨fun l ↦ (QuantumAffineSpace.gen (q := q) l) ^ 2, ?_, rfl⟩ }
  refine isNormalizingSequence_of_skewCommute_generators (adjoin_range_gen_eq_top q) ?_
  rintro m _ ⟨i, rfl⟩
  refine ⟨((hq.isUnit i m).pow 2).unit, ?_⟩
  rw [IsUnit.unit_spec, sq, mul_assoc, QuantumAffineSpace.gen_mul_gen hq i m, mul_smul_comm,
    ← mul_assoc, QuantumAffineSpace.gen_mul_gen hq i m, smul_mul_assoc, smul_smul, ← sq, mul_assoc]

private lemma quantumPlaneRelIdeal_eq {k : Type*} [CommRing k]
    {μ : Matrix (Fin 2) (Fin 2) k} (hμ : IsSkewParamMatrix μ) :
    (TwoSidedIdeal.span
      {FreeAlgebra.ι k 0 * FreeAlgebra.ι k 1 +
        μ 0 1 • (FreeAlgebra.ι k 1 * FreeAlgebra.ι k 0)}).asIdeal =
      (QuantumAffineSpace.relIdeal (cliffordToQuantumParam μ)).asIdeal := by
  let q := cliffordToQuantumParam μ
  let r₀₁ : FreeAlgebra k (Fin 2) :=
    FreeAlgebra.ι k 0 * FreeAlgebra.ι k 1 + μ 0 1 • (FreeAlgebra.ι k 1 * FreeAlgebra.ι k 0)
  rw [QuantumAffineSpace.relIdeal_def]
  refine congrArg TwoSidedIdeal.asIdeal (le_antisymm (TwoSidedIdeal.span_le.mpr ?_)
    (TwoSidedIdeal.span_le.mpr ?_))
  · rintro _ rfl
    have hmem : FreeAlgebra.ι k 0 * FreeAlgebra.ι k 1 -
        q 1 0 • (FreeAlgebra.ι k 1 * FreeAlgebra.ι k 0) ∈
          TwoSidedIdeal.span (QuantumAffineSpace.relSet q) :=
      TwoSidedIdeal.subset_span ((QuantumAffineSpace.mem_relSet_iff q _).mpr ⟨1, 0, rfl⟩)
    rwa [show q 1 0 = -μ 0 1 by simp [q], neg_smul, sub_neg_eq_add] at hmem
  · intro x hx
    rcases (QuantumAffineSpace.mem_relSet_iff q x).mp hx with ⟨i, j, rfl⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · rw [show q 0 0 = 1 by simp [q], one_smul, sub_self]; exact TwoSidedIdeal.zero_mem _
    · rw [show FreeAlgebra.ι k 1 * FreeAlgebra.ι k 0 -
          q 0 1 • (FreeAlgebra.ι k 0 * FreeAlgebra.ι k 1) =
            algebraMap k (FreeAlgebra k (Fin 2)) (μ 1 0) * r₀₁ by
        rw [← Algebra.smul_def, show q 0 1 = -μ 1 0 by simp [q], neg_smul, sub_neg_eq_add,
          smul_add, smul_smul, hμ.mul_symm 1 0, one_smul, add_comm]]
      exact TwoSidedIdeal.mul_mem_left (TwoSidedIdeal.span {r₀₁}) _ _
        (TwoSidedIdeal.subset_span (Set.mem_singleton _))
    · rw [show FreeAlgebra.ι k 0 * FreeAlgebra.ι k 1 -
          q 1 0 • (FreeAlgebra.ι k 1 * FreeAlgebra.ι k 0) = r₀₁ by
        rw [show q 1 0 = -μ 0 1 by simp [q], neg_smul, sub_neg_eq_add]]
      exact TwoSidedIdeal.subset_span (Set.mem_singleton _)
    · rw [show q 1 1 = 1 by simp [q], one_smul, sub_self]; exact TwoSidedIdeal.zero_mem _

/-- Two-variable quantum-plane free-algebra presentation: for any skew parameter matrix
`μ : Matrix (Fin 2) (Fin 2) k`, `k⟨x_0, x_1⟩ / ⟨x_0 x_1 + μ 0 1 • x_1 x_0⟩ ≃ₐ[k]
QuantumAffineSpace (cliffordToQuantumParam μ)`. -/
noncomputable def quantumPlanePresentedAlgEquiv {k : Type*} [CommRing k]
    {μ : Matrix (Fin 2) (Fin 2) k} (hμ : IsSkewParamMatrix μ) :
    (FreeAlgebra k (Fin 2) ⧸
      (TwoSidedIdeal.span
        {FreeAlgebra.ι k 0 * FreeAlgebra.ι k 1 +
          μ 0 1 • (FreeAlgebra.ι k 1 * FreeAlgebra.ι k 0)}).asIdeal) ≃ₐ[k]
      QuantumAffineSpace (cliffordToQuantumParam μ) :=
  (Ideal.quotientEquivAlgOfEq k (quantumPlaneRelIdeal_eq hμ)).trans
    (QuantumAffineSpace.presentedAlgEquiv (isMultAntisymmetric_cliffordToQuantumParam hμ))

@[simp, grind =]
theorem quantumPlanePresentedAlgEquiv_mk_ι {k : Type*} [CommRing k]
    {μ : Matrix (Fin 2) (Fin 2) k} (hμ : IsSkewParamMatrix μ) (i : Fin 2) :
    quantumPlanePresentedAlgEquiv hμ
      (Ideal.Quotient.mk
        (TwoSidedIdeal.span
          {FreeAlgebra.ι k 0 * FreeAlgebra.ι k 1 +
            μ 0 1 • (FreeAlgebra.ι k 1 * FreeAlgebra.ι k 0)}).asIdeal
        (FreeAlgebra.ι k i)) =
      QuantumAffineSpace.gen i := by
  simp [quantumPlanePresentedAlgEquiv]

@[simp, grind =]
theorem quantumPlanePresentedAlgEquiv_symm_gen {k : Type*} [CommRing k]
    {μ : Matrix (Fin 2) (Fin 2) k} (hμ : IsSkewParamMatrix μ) (i : Fin 2) :
    (quantumPlanePresentedAlgEquiv hμ).symm (QuantumAffineSpace.gen i) =
      Ideal.Quotient.mk
        (TwoSidedIdeal.span
          {FreeAlgebra.ι k 0 * FreeAlgebra.ι k 1 +
            μ 0 1 • (FreeAlgebra.ι k 1 * FreeAlgebra.ι k 0)}).asIdeal
        (FreeAlgebra.ι k i) := by
  apply (quantumPlanePresentedAlgEquiv hμ).injective
  rw [AlgEquiv.apply_symm_apply, quantumPlanePresentedAlgEquiv_mk_ι]

/-- Two-variable quantum affine plane graded skew Clifford specialization for `M_0 = diag(2, 0)`
and `M_1 = diag(0, 2)`. -/
theorem isGradedSkewCliffordAlgebra_quantumPlane {k : Type*} [Field k]
    {μ : Matrix (Fin 2) (Fin 2) k} (hμ : IsSkewParamMatrix μ) :
    let q := cliffordToQuantumParam μ
    let x : Fin 2 → QuantumAffineSpace q := QuantumAffineSpace.gen
    let y : Fin 2 → QuantumAffineSpace q := fun l ↦ (QuantumAffineSpace.gen l) ^ 2
    IsGradedSkewCliffordAlgebra k μ (diagTwoMatrix k)
      (natToIntGrading (QuantumAffineSpace.grade q)) x y ∧
      2 • x 0 ^ 2 = 2 • y 0 ∧ 2 • x 1 ^ 2 = 2 • y 1 ∧ x 0 * x 1 + μ 0 1 • (x 1 * x 0) = 0 := by
  refine ⟨isGradedSkewCliffordAlgebra_quantumAffineSpace hμ, rfl, rfl, ?_⟩
  simpa [Fin.sum_univ_two] using
    (isGradedSkewCliffordAlgebra_quantumAffineSpace hμ).skew_rel 0 1

/-- Canonical `k`-algebra homomorphism from `QuantumAffineSpace (cliffordToQuantumParam μ)` into any
graded skew Clifford algebra `(C, μ, M, 𝒜, x, y)` whose defining matrices `M l` are all diagonal,
sending `gen i ↦ x i`. -/
noncomputable def diagSkewCliffordLift {k C : Type*} [Field k] [Ring C] [Algebra k C] {n : ℕ}
    {μ : Matrix (Fin n) (Fin n) k} {M : Fin n → Matrix (Fin n) (Fin n) k}
    {𝒜 : ℤ → Submodule k C} [GradedAlgebra 𝒜] {x y : Fin n → C}
    (h : IsGradedSkewCliffordAlgebra k μ M 𝒜 x y) (hDiag : ∀ l : Fin n, (M l).IsDiag) :
    QuantumAffineSpace (cliffordToQuantumParam μ) →ₐ[k] C :=
  QuantumAffineSpace.lift x fun i j hij ↦ by
    have hrel := h.skew_rel j i
    rw [Finset.sum_eq_zero fun l _ ↦ by rw [hDiag l (ne_of_gt hij), zero_smul]] at hrel
    have hji : x j * x i = (-μ j i) • (x i * x j) := by
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hrel
    simpa [cliffordToQuantumParam_apply, ne_of_lt hij] using hji

@[simp, grind =]
theorem diagSkewCliffordLift_gen {k C : Type*} [Field k] [Ring C] [Algebra k C]
    {n : ℕ} {μ : Matrix (Fin n) (Fin n) k} {M : Fin n → Matrix (Fin n) (Fin n) k}
    {𝒜 : ℤ → Submodule k C} [GradedAlgebra 𝒜] {x y : Fin n → C}
    (h : IsGradedSkewCliffordAlgebra k μ M 𝒜 x y) (hDiag : ∀ l : Fin n, (M l).IsDiag)
    (i : Fin n) : diagSkewCliffordLift h hDiag (QuantumAffineSpace.gen i) = x i :=
  QuantumAffineSpace.lift_gen _ _ i

private noncomputable def diagCoeffInvLinearMap {k : Type*} [Field k] {n : ℕ}
    (M : Fin n → Matrix (Fin n) (Fin n) k) (hDiag : ∀ l : Fin n, (M l).IsDiag)
    (hIndep : LinearIndependent k M) :
    { L : (Fin n → k) →ₗ[k] (Fin n → k) //
      (∀ m l : Fin n, ∑ i : Fin n, M m i i * L (Pi.single i 1) l =
        (Pi.single m (1 : k) : Fin n → k) l) ∧
      (∀ r i : Fin n, ∑ l : Fin n, M l i i * L (Pi.single r 1) l =
        (Pi.single r (1 : k) : Fin n → k) i) } := by
  let T : (Fin n → k) →ₗ[k] (Fin n → k) :=
    { toFun := fun c i ↦ ∑ m : Fin n, c m * M m i i
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [Finset.mul_sum, mul_assoc] }
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc; funext l; refine Fintype.linearIndependent_iff.mp hIndep c ?_ l
    ext i j
    by_cases hij : i = j
    · subst hij
      simpa only [T, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.zero_apply, Pi.zero_apply] using congrFun hc i
    · rw [Matrix.sum_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun m _ ↦ by rw [Matrix.smul_apply, hDiag m hij, smul_zero]
  let e : (Fin n → k) ≃ₗ[k] (Fin n → k) :=
    LinearEquiv.ofInjectiveEndo T hinj
  refine ⟨e.symm.toLinearMap, fun m l ↦ ?_, fun r i ↦ ?_⟩
  · have hu : T (Pi.single m (1 : k)) =
        ∑ i : Fin n, M m i i • (Pi.single i (1 : k) : Fin n → k) := by
      ext j; simp [T, Pi.single_apply]
    have hLm := congrFun (e.symm_apply_apply (Pi.single m (1 : k))) l
    change e.symm (T (Pi.single m (1 : k))) l = (Pi.single m (1 : k) : Fin n → k) l at hLm
    rw [hu, map_sum] at hLm
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul] at hLm
    exact hLm
  · have hTr := congrFun (e.apply_symm_apply (Pi.single r (1 : k))) i
    change ∑ m : Fin n, e.symm (Pi.single r (1 : k)) m * M m i i =
      (Pi.single r (1 : k) : Fin n → k) i at hTr
    simp only [mul_comm] at hTr
    exact hTr

/-- Over any field `k`, if `(C, μ, M, 𝒜, x, y)` is a graded skew Clifford algebra whose matrices
`M` are diagonal and `k`-linearly independent, then `diagSkewCliffordLift h hDiag` is
surjective. -/
theorem diagSkewCliffordLift_surjective {k C : Type*} [Field k] [Ring C]
    [Algebra k C] {n : ℕ} {μ : Matrix (Fin n) (Fin n) k} {M : Fin n → Matrix (Fin n) (Fin n) k}
    {𝒜 : ℤ → Submodule k C} [GradedAlgebra 𝒜] {x y : Fin n → C}
    (h : IsGradedSkewCliffordAlgebra k μ M 𝒜 x y) (hDiag : ∀ l : Fin n, (M l).IsDiag)
    (hIndep : LinearIndependent k M) : Function.Surjective (diagSkewCliffordLift h hDiag) := by
  rw [← AlgHom.range_eq_top, eq_top_iff, ← h.adjoin_eq_top, Algebra.adjoin_le_iff]
  rintro _ (⟨i, rfl⟩ | ⟨l, rfl⟩)
  · exact ⟨QuantumAffineSpace.gen i, diagSkewCliffordLift_gen h hDiag i⟩
  · obtain ⟨L, hL₁, _⟩ := diagCoeffInvLinearMap M hDiag hIndep
    have hdiag_rel : ∀ i : Fin n, ∑ m : Fin n, M m i i • y m = (2 : k) • x i ^ 2 := fun i ↦ by
      have hrel := h.skew_rel i i
      rw [h.isSkewParam.diag_eq_one i, one_smul, ← sq, ← two_smul k] at hrel; exact hrel.symm
    have hy_eq : y l = ∑ i : Fin n, (2 * L (Pi.single i 1) l) • x i ^ 2 := by
      have hsum : (∑ i : Fin n, L (Pi.single i 1) l • ∑ m : Fin n, M m i i • y m) = y l := by
        simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
        calc _ = ∑ m : Fin n, (∑ i : Fin n, M m i i * L (Pi.single i 1) l) • y m :=
              Finset.sum_congr rfl fun m _ ↦ by
                rw [← Finset.sum_smul]
                exact congrArg (· • y m) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
          _ = ∑ m : Fin n, (Pi.single m (1 : k) : Fin n → k) l • y m := by simp_rw [hL₁]
          _ = y l := by simp [Pi.single_apply]
      rw [← hsum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hdiag_rel i, smul_smul, mul_comm]
    refine ⟨∑ i : Fin n, (2 * L (Pi.single i 1) l) • (QuantumAffineSpace.gen i) ^ 2, ?_⟩
    change diagSkewCliffordLift h hDiag _ = y l
    rw [map_sum, hy_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, map_pow, diagSkewCliffordLift_gen]

private lemma gen_sq_comm_allOnesQuantumParam {k : Type*} [CommRing k] {n : ℕ} (r : Fin n)
    (u : QuantumAffineSpace (cliffordToQuantumParam (Matrix.of fun _ _ : Fin n ↦ (1 : k)))) :
    (QuantumAffineSpace.gen
        (q := cliffordToQuantumParam (Matrix.of fun _ _ : Fin n ↦ (1 : k))) r) ^ 2 * u =
      u * (QuantumAffineSpace.gen
        (q := cliffordToQuantumParam (Matrix.of fun _ _ : Fin n ↦ (1 : k))) r) ^ 2 := by
  let q₁ := cliffordToQuantumParam (Matrix.of fun _ _ : Fin n ↦ (1 : k))
  have hq₁ : q₁.IsMultAntisymmetric :=
    isMultAntisymmetric_cliffordToQuantumParam isSkewParamMatrix_one
  have hcg : ∀ i : Fin n, (QuantumAffineSpace.gen (q := q₁) r) ^ 2 * QuantumAffineSpace.gen i =
      QuantumAffineSpace.gen i * (QuantumAffineSpace.gen (q := q₁) r) ^ 2 := fun i ↦ by
    rw [sq, mul_assoc, QuantumAffineSpace.gen_mul_gen hq₁ i r, mul_smul_comm, ← mul_assoc,
      QuantumAffineSpace.gen_mul_gen hq₁ i r, smul_mul_assoc, smul_smul, ← sq, mul_assoc]
    have hsq1 : q₁ i r ^ 2 = 1 := by
      by_cases hir : i = r <;> simp [q₁, hir]
    rw [hsq1, one_smul]
  let Z : Subalgebra k (QuantumAffineSpace q₁) :=
    { carrier := {w | (QuantumAffineSpace.gen (q := q₁) r) ^ 2 * w =
        w * (QuantumAffineSpace.gen (q := q₁) r) ^ 2}
      mul_mem' := fun {a b} ha hb ↦ by
        change _ * (a * b) = (a * b) * _; rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
      one_mem' := by change _ * 1 = 1 * _; rw [mul_one, one_mul]
      add_mem' := fun {a b} ha hb ↦ by
        change _ * (a + b) = (a + b) * _; rw [mul_add, add_mul, ha, hb]
      zero_mem' := by change _ * 0 = 0 * _; rw [mul_zero, zero_mul]
      algebraMap_mem' := fun c ↦ (Algebra.commutes c _).symm }
  have htop : (⊤ : Subalgebra k (QuantumAffineSpace q₁)) ≤ Z := by
    rw [← adjoin_range_gen_eq_top q₁, Algebra.adjoin_le_iff]; rintro _ ⟨i, rfl⟩; exact hcg i
  exact htop (by trivial : u ∈ (⊤ : Subalgebra k (QuantumAffineSpace q₁)))

private noncomputable def diagGradedCliffordInvHom {k : Type*} [Field k] {n : ℕ}
    (M : Fin n → Matrix (Fin n) (Fin n) k) (hDiag : ∀ l : Fin n, (M l).IsDiag)
    (hIndep : LinearIndependent k M) :
    GradedCliffordAlgebra k M →ₐ[k]
      QuantumAffineSpace (cliffordToQuantumParam (Matrix.of fun _ _ : Fin n ↦ (1 : k))) :=
  let q₁ := cliffordToQuantumParam (Matrix.of fun _ _ : Fin n ↦ (1 : k))
  let L := (diagCoeffInvLinearMap M hDiag hIndep).1
  let yTarget : Fin n → QuantumAffineSpace q₁ := fun l ↦
    ∑ r : Fin n, (2 * L (Pi.single r 1) l) • (QuantumAffineSpace.gen (q := q₁) r) ^ 2
  have hy_comm : ∀ (l : Fin n) (u : QuantumAffineSpace q₁), yTarget l * u = u * yTarget l :=
    fun l u ↦ by
      dsimp only [yTarget]; rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [smul_mul_assoc, mul_smul_comm, gen_sq_comm_allOnesQuantumParam r u]
  GradedCliffordAlgebra.liftAlgHom M (QuantumAffineSpace.gen (q := q₁)) yTarget
    (fun i j ↦ by
      have hq₁ : q₁.IsMultAntisymmetric :=
        isMultAntisymmetric_cliffordToQuantumParam isSkewParamMatrix_one
      have hL₂ := (diagCoeffInvLinearMap M hDiag hIndep).2.2
      by_cases hij : i = j
      · subst hij; rw [← sq, ← two_smul k]
        dsimp only [yTarget]; simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
        calc (2 : k) • (QuantumAffineSpace.gen (q := q₁) i) ^ 2
            = ∑ r : Fin n, (2 * (Pi.single r (1 : k) : Fin n → k) i) •
                (QuantumAffineSpace.gen (q := q₁) r) ^ 2 := by
              rw [Finset.sum_eq_single i (fun _ _ hri ↦ by simp [Pi.single_eq_of_ne hri.symm])
                (absurd (Finset.mem_univ i))]; simp
          _ = ∑ r : Fin n, (∑ l : Fin n, M l i i * (2 * L (Pi.single r 1) l)) •
                (QuantumAffineSpace.gen (q := q₁) r) ^ 2 :=
              Finset.sum_congr rfl fun r _ ↦ congrArg (· • _) <| by
                rw [← hL₂ r i, Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = ∑ r : Fin n, ∑ l : Fin n, (M l i i * (2 * L (Pi.single r 1) l)) •
                (QuantumAffineSpace.gen (q := q₁) r) ^ 2 :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_smul
      · have hqij : q₁ i j = -1 := by simp [q₁, hij]
        rw [QuantumAffineSpace.gen_mul_gen hq₁ i j, hqij, neg_one_smul, add_neg_cancel]
        exact (Finset.sum_eq_zero fun l _ ↦ by rw [hDiag l hij, zero_smul]).symm)
    (fun l _ ↦ hy_comm l _) (fun l _ ↦ hy_comm l _)

/-- **Universal diagonal graded Clifford isomorphism**: over any field `k`, for any `k`-linearly
independent family `M` of diagonal `n × n` matrices, `GradedCliffordAlgebra k M` is canonically
isomorphic as a `k`-algebra to
`QuantumAffineSpace (cliffordToQuantumParam (Matrix.of fun _ _ ↦ 1))`. -/
noncomputable def diagGradedCliffordAlgEquiv {k : Type*} [Field k] {n : ℕ}
    (M : Fin n → Matrix (Fin n) (Fin n) k) (hDiag : ∀ l : Fin n, (M l).IsDiag)
    (hIndep : LinearIndependent k M) :
    QuantumAffineSpace (cliffordToQuantumParam (Matrix.of fun _ _ : Fin n ↦ (1 : k))) ≃ₐ[k]
      GradedCliffordAlgebra k M :=
  let hG : IsGradedSkewCliffordAlgebra k (Matrix.of fun _ _ : Fin n ↦ (1 : k)) M
      (gradedCliffordGrading k M) (cliffordX k M) (cliffordY k M) :=
    (isGradedCliffordAlgebra_universal k M fun l ↦ (hDiag l).isSymm).toIsGradedSkewCliffordAlgebra
  let φ := diagSkewCliffordLift hG hDiag
  let ψ := diagGradedCliffordInvHom M hDiag hIndep
  have hleft : ψ.comp φ = AlgHom.id k _ :=
    QuantumAffineSpace.algHom_ext fun i ↦
      (congrArg ψ (diagSkewCliffordLift_gen hG hDiag i)).trans
        (GradedCliffordAlgebra.liftAlgHom_cliffordX _ _ _ _ _ _ i)
  AlgEquiv.ofAlgHom φ ψ
    (AlgHom.ext fun z ↦ by
      obtain ⟨u, rfl⟩ := diagSkewCliffordLift_surjective hG hDiag hIndep z
      have hu := AlgHom.congr_fun hleft u
      simp only [AlgHom.comp_apply, AlgHom.id_apply] at hu ⊢; rw [hu])
    hleft

@[simp, grind =]
theorem diagGradedCliffordAlgEquiv_gen {k : Type*} [Field k]
    {n : ℕ} (M : Fin n → Matrix (Fin n) (Fin n) k) (hDiag : ∀ l : Fin n, (M l).IsDiag)
    (hIndep : LinearIndependent k M) (i : Fin n) :
    diagGradedCliffordAlgEquiv M hDiag hIndep (QuantumAffineSpace.gen i) = cliffordX k M i := by
  have hG : IsGradedSkewCliffordAlgebra k (Matrix.of fun _ _ : Fin n ↦ (1 : k)) M
      (gradedCliffordGrading k M) (cliffordX k M) (cliffordY k M) :=
    (isGradedCliffordAlgebra_universal k M fun l ↦ (hDiag l).isSymm).toIsGradedSkewCliffordAlgebra
  change diagSkewCliffordLift hG hDiag (QuantumAffineSpace.gen i) = cliffordX k M i
  exact diagSkewCliffordLift_gen hG hDiag i

@[simp, grind =]
theorem diagGradedCliffordAlgEquiv_symm_cliffordX {k : Type*} [Field k] {n : ℕ}
    (M : Fin n → Matrix (Fin n) (Fin n) k) (hDiag : ∀ l : Fin n, (M l).IsDiag)
    (hIndep : LinearIndependent k M) (i : Fin n) :
    (diagGradedCliffordAlgEquiv M hDiag hIndep).symm (cliffordX k M i) =
      QuantumAffineSpace.gen i := by
  apply (diagGradedCliffordAlgEquiv M hDiag hIndep).injective
  rw [AlgEquiv.apply_symm_apply, diagGradedCliffordAlgEquiv_gen]

/-- Over any field `k`, every universal graded Clifford algebra associated to `n` `k`-linearly
independent diagonal matrices has Gelfand–Kirillov dimension `n`. -/
theorem gkDim_diagGradedCliffordAlgebra {k : Type*} [Field k] {n : ℕ}
    (M : Fin n → Matrix (Fin n) (Fin n) k) (hDiag : ∀ l : Fin n, (M l).IsDiag)
    (hIndep : LinearIndependent k M) :
    Algebra.gkDim k (GradedCliffordAlgebra k M) = (n : EReal) := by
  rw [← Algebra.gkDim_congr (diagGradedCliffordAlgEquiv M hDiag hIndep), gkDim_quantumAffineSpace]

end DiagonalSkewClifford

end Papers.arxiv_2511_15113
