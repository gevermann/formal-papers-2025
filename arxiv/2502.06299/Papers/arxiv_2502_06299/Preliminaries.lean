module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yolanda Cabrera Casado, Manuel Ladra,
   Andrés Pérez-Rodríguez, "Gonosomal algebras and operators associated to genetic systems with
   a single male genotype", arXiv:2502.06299, https://arxiv.org/abs/2502.06299. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.BaricAlgebra
public import PaperLib.Algebra.NonAssociative.CommutativeDuplicate
public import PaperLib.Algebra.NonAssociative.GonosomalAlgebra
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries on Single-Male Gonosomal Algebras and Operators

Formalization of Section 2 of Cabrera Casado, Ladra, and Pérez-Rodríguez (`arXiv:2502.06299v1`),
specializing gonosomal algebras, Varro's constructions, and Rozikov's evolution operators to
genetic systems with `n` female genotypes and a single male genotype:

1. **Single-male stochastic gonosomal bases and algebras**:
   `IsSingleMaleStochasticGonosomalBasis`, `IsSingleMaleStochasticGonosomalAlgebra`,
   `singleMaleModel` (built on `NonAssocAlgebra.GonosomalAlgebra`),
   `isSingleMaleStochasticGonosomalAlgebra_iff_isStochasticGonosomalAlgebra`, and
   `isSingleMaleStochasticGonosomalAlgebra_singleMaleModel`.
2. **Construction 2.1**: `duplicateGamma`, `duplicateGammaT`,
   `duplicate_basis_prod_formula`, `construction1_gonosomal`, and
   `construction1_stochasticGonosomal` (Varro 2016, Proposition 12).
3. **Example 2.2**: `arcticLemming_not_realizable_construction1`,
   `arcticLemming_not_realizable_duplicate_formula`, and
   `arcticLemming_not_realizable_commutativeDuplicate` (Varro 2016, Example 16).
4. **Construction 2.3**: `reducedGamma`, `reducedGammaT`,
   `construction2_basisReduction`, and `construction2_stochasticBasisReduction`
   (Varro 2016, Proposition 10).
5. **Simplified trajectory operator**: `simplifiedSingleMaleOp` and
   `iterate_normSingleMaleGonosomalOp_eq_simplified`.
-/

public section

namespace Papers.arxiv_2502_06299

open Module NonAssocAlgebra TensorProduct

section SingleMaleGonosomal

/-- Lift single-male female-to-female structure constants `γ : Fin n → Fin n → K` to type
`(n, 1)`. -/
@[expose] def liftSingleMaleGamma {K : Type*} {n : ℕ} (γ : Fin n → Fin n → K) :
    Fin n → Fin 1 → Fin n → K :=
  fun i _ j ↦ γ i j

/-- Lift single-male female-to-male structure constants `γt : Fin n → K` to type `(n, 1)`. -/
@[expose] def liftSingleMaleGammaT {K : Type*} {n : ℕ} (γt : Fin n → K) :
    Fin n → Fin 1 → Fin 1 → K :=
  fun i _ _ ↦ γt i

/-- A basis `(f_i)_{i ∈ Fin n} ∪ {h}` of a non-associative `ℝ`-algebra `A` is a *single-male
stochastic gonosomal basis* with coefficients `γ` and `γt` if `f_i f_j = h h = 0`,
`f_i h = h f_i = ∑ k, γ i k • f_k + γt i • h`, `γ i j, γt i ≥ 0`, and
`∑ k, γ i k + γt i = 1`. -/
def IsSingleMaleStochasticGonosomalBasis {A : Type*} [NonUnitalNonAssocRing A] [Module ℝ A]
    {n : ℕ} (b : Basis (Fin n ⊕ Fin 1) ℝ A) (γ : Fin n → Fin n → ℝ) (γt : Fin n → ℝ) : Prop :=
  (∀ i j : Fin n, b (Sum.inl i) * b (Sum.inl j) = 0) ∧
  b (Sum.inr 0) * b (Sum.inr 0) = 0 ∧
  (∀ i : Fin n, b (Sum.inl i) * b (Sum.inr 0) =
    ∑ k : Fin n, γ i k • b (Sum.inl k) + γt i • b (Sum.inr 0)) ∧
  (∀ i : Fin n, b (Sum.inr 0) * b (Sum.inl i) = b (Sum.inl i) * b (Sum.inr 0)) ∧
  (∀ i : Fin n, ∑ k : Fin n, γ i k + γt i = 1) ∧
  (∀ i j : Fin n, 0 ≤ γ i j) ∧
  (∀ i : Fin n, 0 ≤ γt i)

@[simp]
theorem isSingleMaleStochasticGonosomalBasis_iff {A : Type*} [NonUnitalNonAssocRing A]
    [Module ℝ A] {n : ℕ} (b : Basis (Fin n ⊕ Fin 1) ℝ A)
    (γ : Fin n → Fin n → ℝ) (γt : Fin n → ℝ) :
    IsSingleMaleStochasticGonosomalBasis b γ γt ↔
      (∀ i j : Fin n, b (Sum.inl i) * b (Sum.inl j) = 0) ∧
      b (Sum.inr 0) * b (Sum.inr 0) = 0 ∧
      (∀ i : Fin n, b (Sum.inl i) * b (Sum.inr 0) =
        ∑ k : Fin n, γ i k • b (Sum.inl k) + γt i • b (Sum.inr 0)) ∧
      (∀ i : Fin n, b (Sum.inr 0) * b (Sum.inl i) = b (Sum.inl i) * b (Sum.inr 0)) ∧
      (∀ i : Fin n, ∑ k : Fin n, γ i k + γt i = 1) ∧
      (∀ i j : Fin n, 0 ≤ γ i j) ∧
      (∀ i : Fin n, 0 ≤ γt i) :=
  Iff.rfl

/-- A non-associative `ℝ`-algebra `A` is a *single-male stochastic gonosomal algebra* with `n`
female genotypes if it admits a single-male stochastic gonosomal basis. -/
def IsSingleMaleStochasticGonosomalAlgebra (A : Type*) [NonUnitalNonAssocRing A] [Module ℝ A]
    (n : ℕ) : Prop :=
  ∃ (b : Basis (Fin n ⊕ Fin 1) ℝ A) (γ : Fin n → Fin n → ℝ) (γt : Fin n → ℝ),
    IsSingleMaleStochasticGonosomalBasis b γ γt

theorem isSingleMaleStochasticGonosomalAlgebra_iff (A : Type*) [NonUnitalNonAssocRing A]
    [Module ℝ A] (n : ℕ) :
    IsSingleMaleStochasticGonosomalAlgebra A n ↔
      ∃ (b : Basis (Fin n ⊕ Fin 1) ℝ A) (γ : Fin n → Fin n → ℝ) (γt : Fin n → ℝ),
        IsSingleMaleStochasticGonosomalBasis b γ γt :=
  Iff.rfl

/-- Equivalence between `IsSingleMaleStochasticGonosomalBasis` and
`IsStochasticGonosomalBasis` of type `(n, 1)` for lifted structure constants. -/
theorem isSingleMaleStochasticGonosomalBasis_iff_isStochasticGonosomalBasis {A : Type*}
    [NonUnitalNonAssocRing A] [Module ℝ A] {n : ℕ} (b : Basis (Fin n ⊕ Fin 1) ℝ A)
    (γ : Fin n → Fin n → ℝ) (γt : Fin n → ℝ) :
    IsSingleMaleStochasticGonosomalBasis b γ γt ↔
      IsStochasticGonosomalBasis b (liftSingleMaleGamma γ) (liftSingleMaleGammaT γt) := by
  rw [isStochasticGonosomalBasis_iff, isGonosomalBasis_iff]
  constructor
  · rintro ⟨hff, hhh, hfh, hhf, hsum, hγ, hγt⟩
    refine ⟨⟨hff, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro p q; fin_cases p; fin_cases q; exact hhh
    · intro i p; fin_cases p
      simpa [liftSingleMaleGamma, liftSingleMaleGammaT] using hfh i
    · intro i p; fin_cases p; exact hhf i
    · intro i p; fin_cases p
      simpa [liftSingleMaleGamma, liftSingleMaleGammaT] using hsum i
    · intro i p k; fin_cases p; exact hγ i k
    · intro i p r; fin_cases p; fin_cases r; exact hγt i
  · rintro ⟨⟨hff, hhh, hfh, hhf, hsum⟩, hγ, hγt⟩
    refine ⟨hff, hhh 0 0, fun i ↦ ?_, fun i ↦ hhf i 0, fun i ↦ ?_, fun i j ↦ hγ i 0 j,
      fun i ↦ hγt i 0 0⟩
    · simpa [liftSingleMaleGamma, liftSingleMaleGammaT] using hfh i 0
    · simpa [liftSingleMaleGamma, liftSingleMaleGammaT] using hsum i 0

/-- An `ℝ`-algebra `A` is a single-male stochastic gonosomal algebra with `n` female genotypes
if and only if it is a stochastic gonosomal algebra of type `(n, 1)`. -/
theorem isSingleMaleStochasticGonosomalAlgebra_iff_isStochasticGonosomalAlgebra
    (A : Type*) [NonUnitalNonAssocRing A] [Module ℝ A] (n : ℕ) :
    IsSingleMaleStochasticGonosomalAlgebra A n ↔ IsStochasticGonosomalAlgebra A n 1 := by
  rw [isSingleMaleStochasticGonosomalAlgebra_iff, isStochasticGonosomalAlgebra_iff]
  constructor
  · rintro ⟨b, γ, γt, hb⟩
    exact ⟨b, liftSingleMaleGamma γ, liftSingleMaleGammaT γt,
      (isSingleMaleStochasticGonosomalBasis_iff_isStochasticGonosomalBasis b γ γt).mp hb⟩
  · rintro ⟨b, g, gt, hb⟩
    rw [isStochasticGonosomalBasis_iff, isGonosomalBasis_iff] at hb
    rcases hb with ⟨⟨hff, hhh, hfh, hhf, hsum⟩, hg, hgt⟩
    refine ⟨b, fun i j ↦ g i 0 j, fun i ↦ gt i 0 0, hff, hhh 0 0, fun i ↦ ?_,
      fun i ↦ hhf i 0, fun i ↦ ?_, fun i j ↦ hg i 0 j, fun i ↦ hgt i 0 0⟩
    · simpa using hfh i 0
    · simpa using hsum i 0

/-- Canonical coordinate carrier `(Fin n ⊕ Fin 1) →₀ ℝ` on `NonAssocAlgebra.GonosomalAlgebra`
for a single-male gonosomal algebra with structure constants `γ` and `γt`. -/
noncomputable abbrev singleMaleModel (n : ℕ) (γ : Fin n → Fin n → ℝ) (γt : Fin n → ℝ) : Type :=
  GonosomalAlgebra ℝ n 1 (liftSingleMaleGamma γ) (liftSingleMaleGammaT γt)

/-- Any non-negative unit-sum single-male structure constants realize a single-male stochastic
gonosomal algebra via `singleMaleModel`. -/
theorem isSingleMaleStochasticGonosomalAlgebra_singleMaleModel {n : ℕ}
    (γ : Fin n → Fin n → ℝ) (γt : Fin n → ℝ)
    (hγ : ∀ i j : Fin n, 0 ≤ γ i j) (hγt : ∀ i : Fin n, 0 ≤ γt i)
    (hsum : ∀ i : Fin n, ∑ j : Fin n, γ i j + γt i = 1) :
    IsSingleMaleStochasticGonosomalAlgebra (singleMaleModel n γ γt) n := by
  rw [isSingleMaleStochasticGonosomalAlgebra_iff_isStochasticGonosomalAlgebra]
  refine isStochasticGonosomalAlgebra_gonosomalAlgebra n 1
    (liftSingleMaleGamma γ) (liftSingleMaleGammaT γt)
    (fun i p k ↦ by fin_cases p; exact hγ i k)
    (fun i p r ↦ by fin_cases p; fin_cases r; exact hγt i)
    fun i p ↦ ?_
  fin_cases p
  simpa [liftSingleMaleGamma, liftSingleMaleGammaT] using hsum i

end SingleMaleGonosomal

section Construction1

/-- Female-to-female structure constants induced on a subset `ιF : Fin n → Fin d × Fin d` of
basis pairs in Etherington's commutative duplicate (Construction 2.1, Varro 2016
Proposition 12). -/
noncomputable def duplicateGamma {K : Type*} [Field K] {d n : ℕ}
    (c : Fin d → Fin d → Fin d → K) (ιF : Fin n → Fin d × Fin d) (m₀ : Fin d × Fin d)
    (a b : Fin n) : K :=
  let _ := Classical.decEq (Sym2 (Fin d))
  ∑ pq : Fin d × Fin d with s(pq.1, pq.2) = s((ιF b).1, (ιF b).2),
    c (ιF a).1 (ιF a).2 pq.1 * c m₀.1 m₀.2 pq.2

theorem duplicateGamma_apply {K : Type*} [Field K] {d n : ℕ}
    (c : Fin d → Fin d → Fin d → K) (ιF : Fin n → Fin d × Fin d) (m₀ : Fin d × Fin d)
    (a b : Fin n) :
    duplicateGamma c ιF m₀ a b =
      let _ := Classical.decEq (Sym2 (Fin d))
      ∑ pq : Fin d × Fin d with s(pq.1, pq.2) = s((ιF b).1, (ιF b).2),
        c (ιF a).1 (ιF a).2 pq.1 * c m₀.1 m₀.2 pq.2 := by
  unfold duplicateGamma; rfl

/-- Female-to-male structure constants induced on `m₀ : Fin d × Fin d` in Etherington's
commutative duplicate (Construction 2.1, Varro 2016 Proposition 12). -/
noncomputable def duplicateGammaT {K : Type*} [Field K] {d n : ℕ}
    (c : Fin d → Fin d → Fin d → K) (ιF : Fin n → Fin d × Fin d) (m₀ : Fin d × Fin d)
    (a : Fin n) : K :=
  let _ := Classical.decEq (Sym2 (Fin d))
  ∑ pq : Fin d × Fin d with s(pq.1, pq.2) = s(m₀.1, m₀.2),
    c (ιF a).1 (ιF a).2 pq.1 * c m₀.1 m₀.2 pq.2

theorem duplicateGammaT_apply {K : Type*} [Field K] {d n : ℕ}
    (c : Fin d → Fin d → Fin d → K) (ιF : Fin n → Fin d × Fin d) (m₀ : Fin d × Fin d)
    (a : Fin n) :
    duplicateGammaT c ιF m₀ a =
      let _ := Classical.decEq (Sym2 (Fin d))
      ∑ pq : Fin d × Fin d with s(pq.1, pq.2) = s(m₀.1, m₀.2),
        c (ιF a).1 (ιF a).2 pq.1 * c m₀.1 m₀.2 pq.2 := by
  unfold duplicateGammaT; rfl

/-- Explicit multiplication of basis tensors `(e_r ⊗ₛ e_s) * (e_k ⊗ₛ e_l)` in Etherington's
commutative duplicate `CommutativeDuplicate K A` (Construction 2.1). -/
theorem duplicate_basis_prod_formula {K : Type*} [Field K] {A : Type*}
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [Std.Commutative (· * · : A → A → A)] {d : ℕ} (e : Fin d → A)
    (c : Fin d → Fin d → Fin d → K)
    (hmul : ∀ i j : Fin d, e i * e j = ∑ k : Fin d, c i j k • e k)
    (r s k l : Fin d) :
    CommutativeDuplicate.mk K A (e r) (e s) * CommutativeDuplicate.mk K A (e k) (e l) =
      ∑ p : Fin d, ∑ q : Fin d, (c r s p * c k l q) • CommutativeDuplicate.mk K A (e p) (e q) := by
  rw [CommutativeDuplicate.mk_mul_mk, hmul r s, hmul k l]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [smul_smul, mul_comm]

private theorem duplicateGamma_sum_eq_one {K : Type*} [Field K] {d n : ℕ}
    (c : Fin d → Fin d → Fin d → K)
    (hcsum : ∀ i j : Fin d, ∑ k : Fin d, c i j k = 1)
    (ιF : Fin n → Fin d × Fin d) (m₀ : Fin d × Fin d)
    (hinj : Function.Injective (fun a ↦ s((ιF a).1, (ιF a).2)))
    (hdisj : ∀ a : Fin n, s((ιF a).1, (ιF a).2) ≠ s(m₀.1, m₀.2))
    (hclosed : ∀ (a : Fin n) (p q : Fin d), c (ιF a).1 (ιF a).2 p * c m₀.1 m₀.2 q ≠ 0 →
      (∃ b : Fin n, s(p, q) = s((ιF b).1, (ιF b).2)) ∨ s(p, q) = s(m₀.1, m₀.2))
    (a : Fin n) :
    ∑ b : Fin n, duplicateGamma c ιF m₀ a b + duplicateGammaT c ιF m₀ a = 1 := by
  classical
  let f : Fin d × Fin d → K := fun pq ↦ c (ιF a).1 (ιF a).2 pq.1 * c m₀.1 m₀.2 pq.2
  have hfib_b : ∀ b : Fin n,
      duplicateGamma c ιF m₀ a b =
        ∑ pq : Fin d × Fin d, if s(pq.1, pq.2) = s((ιF b).1, (ιF b).2) then f pq else 0 := by
    intro b
    rw [duplicateGamma_apply]
    dsimp only
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun _ _ ↦ by congr 1
  have hfib_m :
      duplicateGammaT c ιF m₀ a =
        ∑ pq : Fin d × Fin d, if s(pq.1, pq.2) = s(m₀.1, m₀.2) then f pq else 0 := by
    rw [duplicateGammaT_apply]
    dsimp only
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun _ _ ↦ by congr 1
  simp_rw [hfib_b, hfib_m]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  have hpoint : ∀ pq : Fin d × Fin d,
      ((∑ b : Fin n, if s(pq.1, pq.2) = s((ιF b).1, (ιF b).2) then f pq else 0) +
        if s(pq.1, pq.2) = s(m₀.1, m₀.2) then f pq else 0) = f pq := by
    intro pq
    by_cases h0 : f pq = 0
    · simp [h0]
    · rcases hclosed a pq.1 pq.2 h0 with ⟨b₀, hb₀⟩ | hm₀
      · have huniq : ∀ b : Fin n, s(pq.1, pq.2) = s((ιF b).1, (ιF b).2) ↔ b = b₀ := fun b ↦
          ⟨fun hb ↦ hinj (hb.symm.trans hb₀), fun hb ↦ hb ▸ hb₀⟩
        have hnotm : s(pq.1, pq.2) ≠ s(m₀.1, m₀.2) := hb₀ ▸ hdisj b₀
        simp [huniq, hnotm]
      · have hnotb : ∀ b : Fin n, s(m₀.1, m₀.2) ≠ s((ιF b).1, (ιF b).2) := fun b hb ↦
          hdisj b hb.symm
        simp [hnotb, hm₀]
  simp_rw [hpoint]
  have hprod : ∑ pq : Fin d × Fin d, f pq =
      (∑ p : Fin d, c (ιF a).1 (ιF a).2 p) * (∑ q : Fin d, c m₀.1 m₀.2 q) := by
    rw [Fintype.sum_prod_type]
    simp only [f, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hprod, hcsum, hcsum, mul_one]

/-- Construction 2.1 (`\label{const_1}`, Varro 2016 Proposition 12): restricting Etherington's
commutative duplicate of a `d`-dimensional baric `ℝ`-algebra to `n` distinct unordered female
basis pairs `ιF` and one disjoint male basis pair `m₀` yields a single-male gonosomal
`ℝ`-algebra, which is stochastic whenever the baric structure constants `c` are non-negative. -/
theorem construction1_gonosomal {d n : ℕ} (c : Fin d → Fin d → Fin d → ℝ)
    (hcsum : ∀ i j : Fin d, ∑ k : Fin d, c i j k = 1)
    (ιF : Fin n → Fin d × Fin d) (m₀ : Fin d × Fin d)
    (hinj : Function.Injective (fun a ↦ s((ιF a).1, (ιF a).2)))
    (hdisj : ∀ a : Fin n, s((ιF a).1, (ιF a).2) ≠ s(m₀.1, m₀.2))
    (hclosed : ∀ (a : Fin n) (p q : Fin d), c (ιF a).1 (ιF a).2 p * c m₀.1 m₀.2 q ≠ 0 →
      (∃ b : Fin n, s(p, q) = s((ιF b).1, (ιF b).2)) ∨ s(p, q) = s(m₀.1, m₀.2)) :
    IsGonosomalAlgebra ℝ (singleMaleModel n (duplicateGamma c ιF m₀) (duplicateGammaT c ιF m₀))
      n 1 := by
  have hchar : ringChar ℝ ≠ 2 := by norm_num
  refine isGonosomalAlgebra_gonosomalAlgebra hchar n 1
    (liftSingleMaleGamma (duplicateGamma c ιF m₀))
    (liftSingleMaleGammaT (duplicateGammaT c ιF m₀)) fun a _ ↦ ?_
  simpa [liftSingleMaleGamma, liftSingleMaleGammaT] using
    duplicateGamma_sum_eq_one c hcsum ιF m₀ hinj hdisj hclosed a

/-- When the underlying baric structure constants `c` are non-negative, Construction 2.1 produces
a single-male stochastic gonosomal algebra. -/
theorem construction1_stochasticGonosomal {d n : ℕ} (c : Fin d → Fin d → Fin d → ℝ)
    (hc : ∀ i j k : Fin d, 0 ≤ c i j k)
    (hcsum : ∀ i j : Fin d, ∑ k : Fin d, c i j k = 1)
    (ιF : Fin n → Fin d × Fin d) (m₀ : Fin d × Fin d)
    (hinj : Function.Injective (fun a ↦ s((ιF a).1, (ιF a).2)))
    (hdisj : ∀ a : Fin n, s((ιF a).1, (ιF a).2) ≠ s(m₀.1, m₀.2))
    (hclosed : ∀ (a : Fin n) (p q : Fin d), c (ιF a).1 (ιF a).2 p * c m₀.1 m₀.2 q ≠ 0 →
      (∃ b : Fin n, s(p, q) = s((ιF b).1, (ιF b).2)) ∨ s(p, q) = s(m₀.1, m₀.2)) :
    IsSingleMaleStochasticGonosomalAlgebra
      (singleMaleModel n (duplicateGamma c ιF m₀) (duplicateGammaT c ιF m₀)) n := by
  classical
  refine isSingleMaleStochasticGonosomalAlgebra_singleMaleModel _ _ ?_ ?_ ?_
  · intro a b
    rw [duplicateGamma_apply]
    dsimp only
    exact Finset.sum_nonneg fun pq _ ↦ mul_nonneg (hc _ _ _) (hc _ _ _)
  · intro a
    rw [duplicateGammaT_apply]
    dsimp only
    exact Finset.sum_nonneg fun pq _ ↦ mul_nonneg (hc _ _ _) (hc _ _ _)
  · intro a
    exact duplicateGamma_sum_eq_one c hcsum ιF m₀ hinj hdisj hclosed a

end Construction1

section Example2_2

/-- Example 2.2 (`\label{ej:art_lem}`, Varro 2016 Example 16): there exist no real numbers
`α₁, α₂, α₃, β₁, β₂, β₃` satisfying `α₁ + α₂ + α₃ = 1`, `β₁ + β₂ + β₃ = 1`,
`α₁ * β₁ = α₂ * β₂ = α₃ * β₃ = 0`, and
`α₁ * β₂ + α₂ * β₁ = α₁ * β₃ + α₃ * β₁ = α₂ * β₃ + α₃ * β₂ = 1 / 3`. -/
theorem arcticLemming_not_realizable_construction1 :
    ¬ ∃ (α₁ α₂ α₃ β₁ β₂ β₃ : ℝ),
      α₁ + α₂ + α₃ = 1 ∧
      β₁ + β₂ + β₃ = 1 ∧
      α₁ * β₁ = 0 ∧
      α₂ * β₂ = 0 ∧
      α₃ * β₃ = 0 ∧
      α₁ * β₂ + α₂ * β₁ = 1 / 3 ∧
      α₁ * β₃ + α₃ * β₁ = 1 / 3 ∧
      α₂ * β₃ + α₃ * β₂ = 1 / 3 := by
  rintro ⟨α₁, α₂, α₃, β₁, β₂, β₃, hα, hβ, h11, h22, h33, h12, h13, _⟩
  rcases mul_eq_zero.mp h11 with hα1 | hβ1
  · rw [hα1, zero_mul, zero_add] at h12 h13
    have h12' : α₂ * β₁ ≠ 0 := by rw [h12]; norm_num
    have h13' : α₃ * β₁ ≠ 0 := by rw [h13]; norm_num
    have hα2 : α₂ ≠ 0 := left_ne_zero_of_mul h12'
    have hβ1 : β₁ ≠ 0 := right_ne_zero_of_mul h12'
    have hα3 : α₃ ≠ 0 := left_ne_zero_of_mul h13'
    have hβ2 : β₂ = 0 := (mul_eq_zero.mp h22).resolve_left hα2
    have hβ3 : β₃ = 0 := (mul_eq_zero.mp h33).resolve_left hα3
    have hβ1_eq : β₁ = 1 := by linarith
    rw [hβ1_eq, mul_one] at h12 h13
    linarith
  · rw [hβ1, mul_zero, add_zero] at h12 h13
    have h12' : α₁ * β₂ ≠ 0 := by rw [h12]; norm_num
    have h13' : α₁ * β₃ ≠ 0 := by rw [h13]; norm_num
    have hα1 : α₁ ≠ 0 := left_ne_zero_of_mul h12'
    have hβ2 : β₂ ≠ 0 := right_ne_zero_of_mul h12'
    have hβ3 : β₃ ≠ 0 := right_ne_zero_of_mul h13'
    have hα2 : α₂ = 0 := (mul_eq_zero.mp h22).resolve_right hβ2
    have hα3 : α₃ = 0 := (mul_eq_zero.mp h33).resolve_right hβ3
    have hα1_eq : α₁ = 1 := by linarith
    rw [hα1_eq, one_mul] at h12 h13
    linarith

/-- Consequently, no 3-dimensional baric structure constants `c : Fin 3 → Fin 3 → Fin 3 → ℝ` can
produce the Arctic lemming cross `(e₂ ⊗ e₃)(e₁ ⊗ e₃) = (1/3)(e₁ ⊗ e₂ + e₂ ⊗ e₃ + e₁ ⊗ e₃)`
directly via Construction 2.1 on `F = span{e₁ ⊗ e₁, e₁ ⊗ e₂, e₂ ⊗ e₃}` and
`M = span{e₁ ⊗ e₃}`. -/
theorem arcticLemming_not_realizable_duplicate_formula :
    ¬ ∃ c : Fin 3 → Fin 3 → Fin 3 → ℝ,
      (∀ i j : Fin 3, ∑ k : Fin 3, c i j k = 1) ∧
      c 1 2 0 * c 0 2 0 = 0 ∧
      c 1 2 1 * c 0 2 1 = 0 ∧
      c 1 2 2 * c 0 2 2 = 0 ∧
      c 1 2 0 * c 0 2 1 + c 1 2 1 * c 0 2 0 = 1 / 3 ∧
      c 1 2 0 * c 0 2 2 + c 1 2 2 * c 0 2 0 = 1 / 3 ∧
      c 1 2 1 * c 0 2 2 + c 1 2 2 * c 0 2 1 = 1 / 3 := by
  rintro ⟨c, hsum, h11, h22, h33, h12, h13, h23⟩
  apply arcticLemming_not_realizable_construction1
  refine ⟨c 1 2 0, c 1 2 1, c 1 2 2, c 0 2 0, c 0 2 1, c 0 2 2, ?_, ?_,
    h11, h22, h33, h12, h13, h23⟩
  · simpa [Fin.sum_univ_three] using hsum 1 2
  · simpa [Fin.sum_univ_three] using hsum 0 2

private noncomputable def sym2CoordMap {A : Type*} [AddCommGroup A] [Module ℝ A]
    (e : Basis (Fin 3) ℝ A) : CommutativeDuplicate ℝ A →ₗ[ℝ] (Sym2 (Fin 3) →₀ ℝ) :=
  let b1 : A →ₗ[ℝ] A →ₗ[ℝ] (Sym2 (Fin 3) →₀ ℝ) :=
    LinearMap.mk₂ ℝ
      (fun x y ↦ ∑ p : Fin 3, ∑ q : Fin 3,
        (e.repr x p * e.repr y q) • Finsupp.single s(p, q) (1 : ℝ))
      (fun x₁ x₂ y ↦ by
        simp only [map_add, Finsupp.add_apply, add_mul, add_smul, Finset.sum_add_distrib])
      (fun r x y ↦ by
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_assoc, ← smul_smul,
          ← Finset.smul_sum])
      (fun x y₁ y₂ ↦ by
        simp only [map_add, Finsupp.add_apply, mul_add, add_smul, Finset.sum_add_distrib])
      (fun r x y ↦ by
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_left_comm, ← smul_smul,
          ← Finset.smul_sum])
  have hker : duplicateIdeal ℝ A ≤ (TensorProduct.lift b1).ker := by
    rw [duplicateIdeal_def]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, y, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, TensorProduct.lift.tmul,
      TensorProduct.lift.tmul]
    change (∑ p : Fin 3, ∑ q : Fin 3,
      (e.repr x p * e.repr y q) • Finsupp.single s(p, q) (1 : ℝ)) -
      (∑ p : Fin 3, ∑ q : Fin 3,
      (e.repr y p * e.repr x q) • Finsupp.single s(p, q) (1 : ℝ)) = 0
    rw [sub_eq_zero]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [mul_comm, Sym2.eq_swap]
  (Submodule.liftQ (duplicateIdeal ℝ A) (TensorProduct.lift b1) hker).comp
    (CommutativeDuplicate.equivQuotient ℝ A).toLinearMap

private theorem sym2CoordMap_mk {A : Type*} [AddCommGroup A] [Module ℝ A]
    (e : Basis (Fin 3) ℝ A) (i j : Fin 3) :
    sym2CoordMap e (CommutativeDuplicate.mk ℝ A (e i) (e j)) = Finsupp.single s(i, j) 1 := by
  classical
  simp only [sym2CoordMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    CommutativeDuplicate.equivQuotient_apply, CommutativeDuplicate.toQuotient_mk,
    Submodule.mkQ_apply]
  erw [Submodule.liftQ_apply]
  rw [TensorProduct.lift.tmul, LinearMap.mk₂_apply]
  simp only [Basis.repr_self, Finsupp.single_apply]
  rw [Finset.sum_eq_single i
    (fun p _ hp ↦ by simp [Ne.symm hp])
    (fun h ↦ (h (Finset.mem_univ i)).elim)]
  rw [Finset.sum_eq_single j
    (fun q _ hq ↦ by simp [Ne.symm hq])
    (fun h ↦ (h (Finset.mem_univ j)).elim)]
  simp

/-- Direct algebra-level Example 2.2 (`\label{ej:art_lem}`, Varro 2016 Example 16): there exists no
3-dimensional commutative non-associative `ℝ`-algebra `A` with semi-natural basis
`e : Basis (Fin 3) ℝ A` whose commutative duplicate `CommutativeDuplicate ℝ A` satisfies
`(e 1 ⊗ₛ e 2) * (e 0 ⊗ₛ e 2) = (1/3)(e 0 ⊗ₛ e 1 + e 1 ⊗ₛ e 2 + e 0 ⊗ₛ e 2)`. -/
theorem arcticLemming_not_realizable_commutativeDuplicate :
    ¬ ∃ (A : Type) (_ : NonUnitalNonAssocRing A) (_ : Module ℝ A)
      (_ : IsScalarTower ℝ A A) (_ : SMulCommClass ℝ A A)
      (_ : Std.Commutative (· * · : A → A → A)) (e : Basis (Fin 3) ℝ A),
      e.IsSemiNatural ∧
        CommutativeDuplicate.mk ℝ A (e 1) (e 2) * CommutativeDuplicate.mk ℝ A (e 0) (e 2) =
          (1 / 3 : ℝ) • CommutativeDuplicate.mk ℝ A (e 0) (e 1) +
            (1 / 3 : ℝ) • CommutativeDuplicate.mk ℝ A (e 1) (e 2) +
            (1 / 3 : ℝ) • CommutativeDuplicate.mk ℝ A (e 0) (e 2) := by
  classical
  rintro ⟨A, _, _, _, _, _, e, hsemi, heq⟩
  have hprod := duplicate_basis_prod_formula (K := ℝ) (e := e) (c := e.structureConstants)
    (fun i j ↦ e.mul_eq_sum_structureConstants i j) 1 2 0 2
  rw [heq] at hprod
  have hΦ := congrArg (sym2CoordMap e) hprod
  simp only [map_add, map_smul, map_sum, sym2CoordMap_mk] at hΦ
  have heval_pt : ∀ u v : Fin 3,
      ∑ x : Fin 3, ∑ y : Fin 3,
        (if s(x, y) = s(u, v) then e.structureConstants 1 2 x * e.structureConstants 0 2 y
          else 0) =
        (if s((0 : Fin 3), 1) = s(u, v) then (1 / 3 : ℝ) else 0) +
        (if s((1 : Fin 3), 2) = s(u, v) then 1 / 3 else 0) +
        (if s((0 : Fin 3), 2) = s(u, v) then 1 / 3 else 0) := by
    intro u v
    have h0 := congrArg (Finsupp.applyAddHom s(u, v)) hΦ
    simp only [map_add, map_sum, Finsupp.applyAddHom_apply, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero] at h0
    exact h0.symm
  have h11 : e.structureConstants 1 2 0 * e.structureConstants 0 2 0 = 0 := by
    have h0 := heval_pt 0 0
    simp only [Fin.sum_univ_three, Sym2.eq_iff] at h0
    norm_num [-mul_eq_zero] at h0
    exact h0
  have h22 : e.structureConstants 1 2 1 * e.structureConstants 0 2 1 = 0 := by
    have h0 := heval_pt 1 1
    simp only [Fin.sum_univ_three, Sym2.eq_iff] at h0
    norm_num [-mul_eq_zero] at h0
    exact h0
  have h33 : e.structureConstants 1 2 2 * e.structureConstants 0 2 2 = 0 := by
    have h0 := heval_pt 2 2
    simp only [Fin.sum_univ_three, Sym2.eq_iff] at h0
    norm_num [-mul_eq_zero] at h0
    exact h0
  have h12 : e.structureConstants 1 2 0 * e.structureConstants 0 2 1 +
      e.structureConstants 1 2 1 * e.structureConstants 0 2 0 = 1 / 3 := by
    have h0 := heval_pt 0 1
    simp only [Fin.sum_univ_three, Sym2.eq_iff] at h0
    norm_num [-mul_eq_zero] at h0
    exact h0
  have h13 : e.structureConstants 1 2 0 * e.structureConstants 0 2 2 +
      e.structureConstants 1 2 2 * e.structureConstants 0 2 0 = 1 / 3 := by
    have h0 := heval_pt 0 2
    simp only [Fin.sum_univ_three, Sym2.eq_iff] at h0
    norm_num [-mul_eq_zero] at h0
    exact h0
  have h23 : e.structureConstants 1 2 1 * e.structureConstants 0 2 2 +
      e.structureConstants 1 2 2 * e.structureConstants 0 2 1 = 1 / 3 := by
    have h0 := heval_pt 1 2
    simp only [Fin.sum_univ_three, Sym2.eq_iff] at h0
    norm_num [-mul_eq_zero] at h0
    exact h0
  exact arcticLemming_not_realizable_duplicate_formula
    ⟨e.structureConstants, e.isSemiNatural_iff.mp hsemi, h11, h22, h33, h12, h13, h23⟩

end Example2_2

section Construction2

/-- Reduced female-to-female structure constants obtained by eliminating a subset
`I : Finset (Fin n)` of female basis elements (Construction 2.3, Varro 2016 Proposition 10). -/
noncomputable def reducedGamma {K : Type*} [Field K] {n : ℕ}
    (γ : Fin n → Fin n → K) (I : Finset (Fin n))
    (a b : Fin (Fintype.card {x : Fin n // x ∉ I})) : K :=
  let e := Fintype.equivFin {x : Fin n // x ∉ I}
  (1 - ∑ s ∈ I, γ (e.symm a).1 s)⁻¹ * γ (e.symm a).1 (e.symm b).1

/-- Reduced female-to-male structure constants obtained by eliminating a subset
`I : Finset (Fin n)` of female basis elements (Construction 2.3, Varro 2016 Proposition 10). -/
noncomputable def reducedGammaT {K : Type*} [Field K] {n : ℕ}
    (γ : Fin n → Fin n → K) (γt : Fin n → K) (I : Finset (Fin n))
    (a : Fin (Fintype.card {x : Fin n // x ∉ I})) : K :=
  let e := Fintype.equivFin {x : Fin n // x ∉ I}
  (1 - ∑ s ∈ I, γ (e.symm a).1 s)⁻¹ * γt (e.symm a).1

/-- Construction 2.3 (`\label{const_2}`, Varro 2016 Proposition 10): removing a subset `I` of
female basis elements with non-zero survival factors `σ_i = 1 - ∑_{k ∈ I} γ_{ik} ≠ 0` yields a
single-male gonosomal `ℝ`-algebra on the remaining female genotypes. -/
theorem construction2_basisReduction {n : ℕ}
    (γ : Fin n → Fin n → ℝ) (γt : Fin n → ℝ)
    (hsum : ∀ i : Fin n, ∑ k : Fin n, γ i k + γt i = 1)
    (I : Finset (Fin n))
    (hσ : ∀ i : Fin n, i ∉ I → 1 - ∑ k ∈ I, γ i k ≠ 0) :
    let n' := Fintype.card {x : Fin n // x ∉ I}
    IsGonosomalAlgebra ℝ (singleMaleModel n' (reducedGamma γ I) (reducedGammaT γ γt I)) n' 1 := by
  intro n'
  have hchar : ringChar ℝ ≠ 2 := by norm_num
  have hsum' : ∀ (i : Fin n) (_ : Fin 1),
      ∑ k : Fin n, liftSingleMaleGamma γ i 0 k + ∑ r : Fin 1, liftSingleMaleGammaT γt i 0 r = 1 :=
    fun i _ ↦ by simpa [liftSingleMaleGamma, liftSingleMaleGammaT] using (hsum i)
  have h1 := isGonosomalAlgebra_basisReduction hchar (liftSingleMaleGamma γ)
    (liftSingleMaleGammaT γt) hsum' I (fun i hi _ ↦ hσ i hi)
  dsimp only at h1
  have hγ : (fun (a : Fin n') (p : Fin 1) (b : Fin n') ↦
      (1 - ∑ s ∈ I,
        liftSingleMaleGamma γ ((Fintype.equivFin {x : Fin n // x ∉ I}).symm a).1 p s)⁻¹ *
        liftSingleMaleGamma γ ((Fintype.equivFin {x : Fin n // x ∉ I}).symm a).1 p
          ((Fintype.equivFin {x : Fin n // x ∉ I}).symm b).1) =
      liftSingleMaleGamma (reducedGamma γ I) := by
    ext a p b
    simp [liftSingleMaleGamma, reducedGamma]
  have hγt : (fun (a : Fin n') (p : Fin 1) (r : Fin 1) ↦
      (1 - ∑ s ∈ I,
        liftSingleMaleGamma γ ((Fintype.equivFin {x : Fin n // x ∉ I}).symm a).1 p s)⁻¹ *
        liftSingleMaleGammaT γt ((Fintype.equivFin {x : Fin n // x ∉ I}).symm a).1 p r) =
      liftSingleMaleGammaT (reducedGammaT γ γt I) := by
    ext a p r
    simp [liftSingleMaleGamma, liftSingleMaleGammaT, reducedGammaT]
  rw [hγ, hγt] at h1
  exact h1

/-- When `γ` and `γt` are non-negative and the survival factors `1 - ∑_{k ∈ I} γ_{ik}` are
strictly positive for `i ∉ I`, Construction 2.3 produces a single-male stochastic gonosomal
algebra. -/
theorem construction2_stochasticBasisReduction {n : ℕ}
    (γ : Fin n → Fin n → ℝ) (γt : Fin n → ℝ)
    (hγ : ∀ i j : Fin n, 0 ≤ γ i j) (hγt : ∀ i : Fin n, 0 ≤ γt i)
    (hsum : ∀ i : Fin n, ∑ k : Fin n, γ i k + γt i = 1)
    (I : Finset (Fin n))
    (hσ : ∀ i : Fin n, i ∉ I → 0 < 1 - ∑ k ∈ I, γ i k) :
    let n' := Fintype.card {x : Fin n // x ∉ I}
    IsSingleMaleStochasticGonosomalAlgebra
      (singleMaleModel n' (reducedGamma γ I) (reducedGammaT γ γt I)) n' := by
  intro n'
  let e := Fintype.equivFin {x : Fin n // x ∉ I}
  refine isSingleMaleStochasticGonosomalAlgebra_singleMaleModel _ _ ?_ ?_ ?_
  · intro a b
    unfold reducedGamma
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt (hσ _ (e.symm a).2))) (hγ _ _)
  · intro a
    unfold reducedGammaT
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt (hσ _ (e.symm a).2))) (hγt _)
  · intro a
    have hsum' : ∀ (i : Fin n) (_ : Fin 1),
        ∑ k : Fin n, liftSingleMaleGamma γ i 0 k + ∑ r : Fin 1, liftSingleMaleGammaT γt i 0 r = 1 :=
      fun i _ ↦ by simpa [liftSingleMaleGamma, liftSingleMaleGammaT] using (hsum i)
    have h1 := basisReduction_sum_eq_one (liftSingleMaleGamma γ) (liftSingleMaleGammaT γt)
      hsum' I (fun i hi _ ↦ ne_of_gt (hσ i hi)) (e.symm a) 0
    simp only [liftSingleMaleGamma, liftSingleMaleGammaT, Fin.sum_univ_one] at h1
    unfold reducedGamma reducedGammaT
    dsimp only [e]
    rw [Equiv.sum_comp e.symm (fun k : {x : Fin n // x ∉ I} ↦
      (1 - ∑ s ∈ I, γ (e.symm a).1 s)⁻¹ * γ (e.symm a).1 k.1)]
    exact h1

end Construction2

section SimplifiedTrajectory

/-- Simplified single-male evolution operator `\eqref{op_simp}` obtained by cancelling the
positive male frequency `u` in `normSingleMaleGonosomalOp`. -/
@[expose] noncomputable def simplifiedSingleMaleOp {n : ℕ}
    (γ : Fin n → Fin n → ℝ) (γt : Fin n → ℝ) (z : (Fin n → ℝ) × ℝ) : (Fin n → ℝ) × ℝ :=
  (fun j ↦ (∑ i : Fin n, γ i j * z.1 i) / ∑ i : Fin n, z.1 i,
   (∑ i : Fin n, γt i * z.1 i) / ∑ i : Fin n, z.1 i)

@[simp]
theorem simplifiedSingleMaleOp_fst {n : ℕ} (γ : Fin n → Fin n → ℝ) (γt : Fin n → ℝ)
    (x : Fin n → ℝ) (u : ℝ) (j : Fin n) :
    (simplifiedSingleMaleOp γ γt (x, u)).1 j =
      (∑ i : Fin n, γ i j * x i) / ∑ i : Fin n, x i :=
  rfl

@[simp]
theorem simplifiedSingleMaleOp_snd {n : ℕ} (γ : Fin n → Fin n → ℝ) (γt : Fin n → ℝ)
    (x : Fin n → ℝ) (u : ℝ) :
    (simplifiedSingleMaleOp γ γt (x, u)).2 =
      (∑ i : Fin n, γt i * x i) / ∑ i : Fin n, x i :=
  rfl

/-- On `singleMaleGonosomalSimplex n`, `normSingleMaleGonosomalOp` agrees pointwise with
`simplifiedSingleMaleOp`. -/
theorem normSingleMaleGonosomalOp_eq_simplified_of_mem_simplex {n : ℕ}
    (γ : Fin n → Fin n → ℝ) (γt : Fin n → ℝ) {z : (Fin n → ℝ) × ℝ}
    (hz : z ∈ singleMaleGonosomalSimplex n) :
    normSingleMaleGonosomalOp γ γt z = simplifiedSingleMaleOp γ γt z :=
  normSingleMaleGonosomalOp_eq_of_mem_simplex γ γt hz

/-- Every iterate of an initial point `s ∈ T` under a self-map `f : T → T` remains in `T`. -/
theorem iterate_mem_of_mapsTo {α : Type*} {f : α → α} {T : Set α}
    (hmaps : Set.MapsTo f T T) {s : α} (hs : s ∈ T) (k : ℕ) :
    f^[k] s ∈ T := by
  induction k with
  | zero => exact hs
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hmaps ih

/-- Trajectory equivalence between `\eqref{gon_op_norm}` and `\eqref{op_simp}`: if
`normSingleMaleGonosomalOp γ γt` maps `T ⊆ singleMaleGonosomalSimplex n` into itself, then for
every `s ∈ T` and `k : ℕ`, the `k`-th iterate remains in `T`, has strictly positive male
frequency `u^{(k)} > 0`, and coincides with the `k`-th iterate of `simplifiedSingleMaleOp`. -/
theorem iterate_normSingleMaleGonosomalOp_eq_simplified {n : ℕ}
    (γ : Fin n → Fin n → ℝ) (γt : Fin n → ℝ) {T : Set ((Fin n → ℝ) × ℝ)}
    (hmaps : Set.MapsTo (normSingleMaleGonosomalOp γ γt) T T)
    (hT : T ⊆ singleMaleGonosomalSimplex n)
    {s : (Fin n → ℝ) × ℝ} (hs : s ∈ T) (k : ℕ) :
    (normSingleMaleGonosomalOp γ γt)^[k] s ∈ T ∧
      0 < ((normSingleMaleGonosomalOp γ γt)^[k] s).2 ∧
      (normSingleMaleGonosomalOp γ γt)^[k] s = (simplifiedSingleMaleOp γ γt)^[k] s := by
  have hmem : ∀ m : ℕ, (normSingleMaleGonosomalOp γ γt)^[m] s ∈ T :=
    fun m ↦ iterate_mem_of_mapsTo hmaps hs m
  refine ⟨hmem k, (mem_singleMaleGonosomalSimplex_iff.mp (hT (hmem k))).2.1, ?_⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      normSingleMaleGonosomalOp_eq_simplified_of_mem_simplex γ γt (hT (hmem k)), ih]

end SimplifiedTrajectory

end Papers.arxiv_2502_06299
