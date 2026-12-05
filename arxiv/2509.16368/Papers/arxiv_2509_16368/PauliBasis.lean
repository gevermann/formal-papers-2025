module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hajir Al Zadjali, Farrukh Mukhamedov,
   "Unital Kadison-Schwarz Maps", arXiv:2509.16368 (v1), https://arxiv.org/abs/2509.16368, DOI:
   https://doi.org/10.1142/S1230161225500076. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.Choi
public import PaperLib.Analysis.OperatorSpace.KadisonSchwarz
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix
public import TauCeti.Analysis.CStarAlgebra.MatrixOrder
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import TauCeti.RepresentationTheory.SU2.Adjoint

import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import TauCeti.Analysis.Matrix.PosSemidef.FinTwo

/-!
# Qubit Pauli Basis, Matrix Positivity, and Unital Map Representation

Foundational operator-algebraic predicates (positivity, unitality, $k$-positivity, complete
positivity, and the Kadison–Schwarz property with convexity and unitary invariance) together with
the Pauli basis $\{\mathbb{I}, \sigma_1, \sigma_2, \sigma_3\}$ of $M_2(\mathbb{C})$, Bloch-ball
positivity criteria, and the affine-linear representation of unital qubit maps.

## Main declarations

- `Papers.arxiv_2509_16368.IsPositiveMap`, `Papers.arxiv_2509_16368.IsUnitalMap`,
  `Papers.arxiv_2509_16368.IsKPositive`, `Papers.arxiv_2509_16368.IsCompletelyPositive`,
  `Papers.arxiv_2509_16368.IsKadisonSchwarz`: positivity hierarchy and Kadison–Schwarz maps on
  unital C⋆-algebras, with `convex_isKadisonSchwarz` and `isKadisonSchwarz_unitaryConj`.
- `Papers.arxiv_2509_16368.QubitMat`, `Papers.arxiv_2509_16368.mtrace`,
  `Papers.arxiv_2509_16368.IsTracePreserving`: complex matrix C⋆-algebra $M_2(\mathbb{C})$,
  canonical matrix trace, and trace-preserving maps.
- `Papers.arxiv_2509_16368.pauliX`, `Papers.arxiv_2509_16368.pauliY`,
  `Papers.arxiv_2509_16368.pauliZ`, `Papers.arxiv_2509_16368.pauliCombine`,
  `Papers.arxiv_2509_16368.pauliEquiv`, `Papers.arxiv_2509_16368.realPauli`: Pauli basis and
  Bloch coordinate isomorphism.
- `Papers.arxiv_2509_16368.isSelfAdjoint_pauliCombine_iff`,
  `Papers.arxiv_2509_16368.realPauli_nonneg_iff`,
  `Papers.arxiv_2509_16368.pauliCombine_nonneg_iff`,
  `Papers.arxiv_2509_16368.star_pauliCombine_mul_pauliCombine`: Bloch-ball characterization of
  self-adjoint and positive $2 \times 2$ matrices and the quadratic Pauli product formula.
- `Papers.arxiv_2509_16368.unitalPauliMap`, `Papers.arxiv_2509_16368.realUnitalPauliMap`,
  `Papers.arxiv_2509_16368.pauliLambda`, `Papers.arxiv_2509_16368.pauliMatrix`,
  `Papers.arxiv_2509_16368.eq_unitalPauliMap_of_unital`,
  `Papers.arxiv_2509_16368.isTracePreserving_unitalPauliMap_iff`: unital qubit map parametrization
  and trace-preservation criterion.

## Source correspondence

- `hzmf-KS-19.7.2025.tex` (`arXiv:2509.16368v1`):
  - Section 2 (lines 214–245): `IsPositiveMap`, `IsUnitalMap`, `IsKPositive`,
    `IsCompletelyPositive`, `IsKadisonSchwarz`, `convex_isKadisonSchwarz`,
    `isKadisonSchwarz_unitaryConj`, `IsTracePreserving`.
  - Section 3, Eqs. (3.1)–(3.4) (lines 246–285): `pauliX`, `pauliY`, `pauliZ`, `pauliEquiv`,
    `isSelfAdjoint_pauliCombine_iff`, `realPauli_nonneg_iff`, `pauliCombine_nonneg_iff`,
    `unitalPauliMap`, `eq_unitalPauliMap_of_unital`, `isTracePreserving_unitalPauliMap_iff`.
  - Section 4, Eq. (4.3) (line 357): `star_pauliCombine_mul_pauliCombine`.

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder MatrixOrder

namespace Papers.arxiv_2509_16368

/-! ### Positive, k-positive, completely positive, and Kadison–Schwarz maps -/

section MapPredicates

section UnitalPredicate

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- A linear map $\Phi : A \to B$ is unital if $\Phi(1) = 1$. -/
def IsUnitalMap (Φ : A →ₗ[ℂ] B) : Prop :=
  Φ 1 = 1

/-- Definitional unfolding of `IsUnitalMap`. -/
theorem isUnitalMap_def (Φ : A →ₗ[ℂ] B) : IsUnitalMap Φ ↔ Φ 1 = 1 := Iff.rfl

/-- Evaluation of a unital map at `1`. -/
theorem IsUnitalMap.map_one {Φ : A →ₗ[ℂ] B} (hΦ : IsUnitalMap Φ) : Φ 1 = 1 := hΦ

/-- Unitary two-sided conjugation $x \mapsto U \Phi(V x V^*) U^*$ of a linear map $\Phi$. -/
def unitaryConjMap (U : unitary B) (V : unitary A) (Φ : A →ₗ[ℂ] B) : A →ₗ[ℂ] B where
  toFun x := (U : B) * Φ ((V : A) * x * star (V : A)) * star (U : B)
  map_add' x y := by simp [mul_add, add_mul]
  map_smul' c x := by simp

/-- Evaluation of `unitaryConjMap`. -/
@[simp, grind =]
theorem unitaryConjMap_apply (U : unitary B) (V : unitary A) (Φ : A →ₗ[ℂ] B) (x : A) :
    unitaryConjMap U V Φ x = (U : B) * Φ ((V : A) * x * star (V : A)) * star (U : B) := rfl

end UnitalPredicate

section PositivePredicate

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [CStarAlgebra B] [PartialOrder B]

/-- A $\mathbb{C}$-linear map $\Phi : A \to B$ is positive if $0 \le x \implies 0 \le \Phi(x)$. -/
def IsPositiveMap (Φ : A →ₗ[ℂ] B) : Prop :=
  ∀ x : A, 0 ≤ x → 0 ≤ Φ x

/-- Definitional unfolding of `IsPositiveMap`. -/
theorem isPositiveMap_def (Φ : A →ₗ[ℂ] B) :
    IsPositiveMap Φ ↔ ∀ x : A, 0 ≤ x → 0 ≤ Φ x := Iff.rfl

/-- Applying a positive map preserves nonnegativity. -/
theorem IsPositiveMap.nonneg {Φ : A →ₗ[ℂ] B} (hΦ : IsPositiveMap Φ) {x : A} (hx : 0 ≤ x) :
    0 ≤ Φ x :=
  hΦ x hx

end PositivePredicate

section SchwarzPredicate

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] [PartialOrder B]

/-- A unital linear map $\Phi : A \to B$ is a Kadison–Schwarz map if
$\Phi(x)^* \Phi(x) \le \Phi(x^* x)$ for all $x \in A$. -/
def IsKadisonSchwarz (Φ : A →ₗ[ℂ] B) : Prop :=
  IsUnitalMap Φ ∧ ∀ x : A, star (Φ x) * Φ x ≤ Φ (star x * x)

/-- Definitional unfolding of `IsKadisonSchwarz`. -/
theorem isKadisonSchwarz_def (Φ : A →ₗ[ℂ] B) :
    IsKadisonSchwarz Φ ↔ IsUnitalMap Φ ∧ ∀ x : A, star (Φ x) * Φ x ≤ Φ (star x * x) := Iff.rfl

/-- Every Kadison–Schwarz map is unital. -/
theorem IsKadisonSchwarz.isUnitalMap {Φ : A →ₗ[ℂ] B} (hΦ : IsKadisonSchwarz Φ) :
    IsUnitalMap Φ := hΦ.1

/-- The Schwarz inequality $\Phi(x)^* \Phi(x) \le \Phi(x^* x)$ for a Kadison–Schwarz map. -/
theorem IsKadisonSchwarz.schwarz {Φ : A →ₗ[ℂ] B} (hΦ : IsKadisonSchwarz Φ) (x : A) :
    star (Φ x) * Φ x ≤ Φ (star x * x) := hΦ.2 x

end SchwarzPredicate

section OrderedPredicates

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- A linear map $\Phi : A \to B$ is $k$-positive if $\mathrm{id}_k \otimes \Phi$ preserves
positivity on $M_k(A)$. -/
def IsKPositive (k : ℕ) (Φ : A →ₗ[ℂ] B) : Prop :=
  ∀ M : CStarMatrix (Fin k) (Fin k) A, 0 ≤ M → 0 ≤ M.map Φ

/-- Definitional unfolding of `IsKPositive`. -/
theorem isKPositive_def (k : ℕ) (Φ : A →ₗ[ℂ] B) :
    IsKPositive k Φ ↔ ∀ M : CStarMatrix (Fin k) (Fin k) A, 0 ≤ M → 0 ≤ M.map Φ := Iff.rfl

/-- A linear map $\Phi : A \to B$ is completely positive if it is $k$-positive for all
$k \in \mathbb{N}$. -/
def IsCompletelyPositive (Φ : A →ₗ[ℂ] B) : Prop :=
  ∀ k : ℕ, IsKPositive k Φ

/-- Definitional unfolding of `IsCompletelyPositive`. -/
theorem isCompletelyPositive_def (Φ : A →ₗ[ℂ] B) :
    IsCompletelyPositive Φ ↔ ∀ k : ℕ, IsKPositive k Φ := Iff.rfl

/-- Complete positivity implies $k$-positivity for every $k$. -/
theorem IsCompletelyPositive.isKPositive {Φ : A →ₗ[ℂ] B} (hΦ : IsCompletelyPositive Φ)
    (k : ℕ) : IsKPositive k Φ := hΦ k

/-- Equivalence between `IsCompletelyPositive Φ` and lifting to `A →CP B`. -/
theorem isCompletelyPositive_iff_exists_completelyPositiveMap (Φ : A →ₗ[ℂ] B) :
    IsCompletelyPositive Φ ↔ ∃ φ : A →CP B, φ.toLinearMap = Φ :=
  ⟨fun h ↦ ⟨⟨Φ, h⟩, rfl⟩, fun ⟨φ, hφ⟩ k M hM ↦ hφ ▸ φ.map_cstarMatrix_nonneg' k M hM⟩

omit [StarOrderedRing B] in
/-- A linear map is positive iff $\Phi(x^* x) \ge 0$ for all $x \in A$. -/
theorem isPositiveMap_iff_star_mul_self (Φ : A →ₗ[ℂ] B) :
    IsPositiveMap Φ ↔ ∀ x : A, 0 ≤ Φ (star x * x) := by
  refine ⟨fun hΦ x ↦ hΦ _ (star_mul_self_nonneg x), fun h x hx ↦ ?_⟩
  obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
  exact h y

/-- Every positive $\mathbb{C}$-linear map preserves adjoints: $\Phi(x^*) = \Phi(x)^*$. -/
theorem IsPositiveMap.map_star {Φ : A →ₗ[ℂ] B} (hΦ : IsPositiveMap Φ) (x : A) :
    Φ (star x) = star (Φ x) :=
  StarHomClass.map_star (PositiveLinearMap.mk₀ Φ hΦ) x

/-- Every positive $\mathbb{C}$-linear map preserves self-adjointness. -/
theorem IsPositiveMap.isSelfAdjoint {Φ : A →ₗ[ℂ] B} (hΦ : IsPositiveMap Φ) {x : A}
    (hx : IsSelfAdjoint x) : IsSelfAdjoint (Φ x) := by
  rw [IsSelfAdjoint, ← hΦ.map_star, hx.star_eq]

/-- $1$-positivity coincides with positivity. -/
theorem isKPositive_one_iff (Φ : A →ₗ[ℂ] B) :
    IsKPositive 1 Φ ↔ IsPositiveMap Φ := by
  refine ⟨fun h1 x hx ↦ ?_, fun hpos M hM ↦ ?_⟩
  · let M : CStarMatrix (Fin 1) (Fin 1) A := CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ x)
    have hM : 0 ≤ M := by
      rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
      intro v
      simpa [M, Fin.sum_univ_one] using star_left_conjugate_nonneg hx (v 0)
    have hmap := h1 M hM
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg] at hmap
    simpa [M, Fin.sum_univ_one] using hmap (fun _ ↦ (1 : B))
  · have h0 : 0 ≤ M 0 0 := by
      have hq := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hM (fun _ ↦ (1 : A))
      simpa [Fin.sum_univ_one] using hq
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro v
    simpa [Fin.sum_univ_one] using star_left_conjugate_nonneg (hpos _ h0) (v 0)

private lemma sum_fin_castLE {M : Type*} [AddCommMonoid M] {m k : ℕ} (hmk : m ≤ k)
    (f : Fin k → M) (hf : ∀ i : Fin k, ¬ i.1 < m → f i = 0) :
    (∑ i : Fin m, f (Fin.castLE hmk i)) = ∑ i : Fin k, f i := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k))
    (fun i : Fin k ↦ i.1 < m),
    Finset.sum_eq_zero fun i hi ↦ hf i (Finset.mem_filter.mp hi).2, add_zero]
  refine Finset.sum_bij (s := Finset.univ) (t := Finset.univ.filter fun i : Fin k ↦ i.1 < m)
    (fun i _ ↦ Fin.castLE hmk i) (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using Fin.val_eq_of_eq h))
    (fun b hb ↦ ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
    fun _ _ ↦ rfl

/-- If $m \le k$ and $\Phi$ is $k$-positive, then $\Phi$ is $m$-positive. -/
theorem isKPositive_mono {m k : ℕ} (hmk : m ≤ k) {Φ : A →ₗ[ℂ] B}
    (hk : IsKPositive k Φ) : IsKPositive m Φ := by
  classical
  intro M hM
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
  let emb : Fin m → Fin k := Fin.castLE hmk
  let R' : CStarMatrix (Fin k) (Fin k) A :=
    CStarMatrix.ofMatrix fun i j ↦
      if hi : i.1 < m then (if hj : j.1 < m then R ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0) else 0
  have hmap := hk _ (star_mul_self_nonneg R')
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
  intro x
  let x' : Fin k → B := fun i ↦ if hi : i.1 < m then x ⟨i.1, hi⟩ else 0
  have hquad := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hmap x'
  have hx' (i : Fin m) : x' (emb i) = x i := by simp [x', emb, i.2]
  have hR' (a b : Fin k) :
      R' a b = if ha : a.1 < m then (if hb : b.1 < m then R ⟨a.1, ha⟩ ⟨b.1, hb⟩ else 0) else 0 :=
    rfl
  have hent (i j : Fin m) : ((star R' * R').map Φ) (emb i) (emb j) = ((star R * R).map Φ) i j := by
    simp only [CStarMatrix.map_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply]
    congr 1
    rw [← sum_fin_castLE hmk (fun r ↦ star (R' r (emb i)) * R' r (emb j))
      fun r hr ↦ by simp [hR', hr]]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [hR', emb, r.2, i.2, j.2]
  have hsum_eq : (∑ i : Fin m, ∑ j : Fin m, star (x i) * ((star R * R).map Φ) i j * x j) =
      ∑ i : Fin k, ∑ j : Fin k, star (x' i) * ((star R' * R').map Φ) i j * x' j := by
    rw [← sum_fin_castLE hmk
      (fun i ↦ ∑ j : Fin k, star (x' i) * ((star R' * R').map Φ) i j * x' j)
      fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [x', hi]]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sum_fin_castLE hmk
      (fun j ↦ star (x' (emb i)) * ((star R' * R').map Φ) (emb i) j * x' j)
      fun j hj ↦ by simp [x', hj]]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hx' i, hx' j, hent i j]
  rw [hsum_eq]
  exact hquad

/-- Complete positivity implies positivity. -/
theorem IsCompletelyPositive.isPositiveMap {Φ : A →ₗ[ℂ] B} (hΦ : IsCompletelyPositive Φ) :
    IsPositiveMap Φ :=
  (isKPositive_one_iff Φ).mp (hΦ 1)

/-- Every Kadison–Schwarz map is positive. -/
theorem IsKadisonSchwarz.isPositiveMap {Φ : A →ₗ[ℂ] B} (hΦ : IsKadisonSchwarz Φ) :
    IsPositiveMap Φ := by
  rw [isPositiveMap_iff_star_mul_self]
  intro x
  exact le_trans (star_mul_self_nonneg (Φ x)) (hΦ.schwarz x)

/-- Every Kadison–Schwarz map preserves adjoints. -/
theorem IsKadisonSchwarz.map_star {Φ : A →ₗ[ℂ] B} (hΦ : IsKadisonSchwarz Φ) (x : A) :
    Φ (star x) = star (Φ x) :=
  hΦ.isPositiveMap.map_star x

/-- Every Kadison–Schwarz map also satisfies $\Phi(x) \Phi(x)^* \le \Phi(x x^*)$ for all $x$. -/
theorem IsKadisonSchwarz.map_mul_star_le {Φ : A →ₗ[ℂ] B} (hΦ : IsKadisonSchwarz Φ) (x : A) :
    Φ x * star (Φ x) ≤ Φ (x * star x) := by
  have h := hΦ.schwarz (star x)
  rwa [star_star, hΦ.map_star x, star_star] at h

omit [PartialOrder A] [StarOrderedRing A] in
/-- The set of Kadison–Schwarz maps from $A$ to $B$ is convex. -/
theorem convex_isKadisonSchwarz :
    Convex ℝ {Φ : A →ₗ[ℂ] B | IsKadisonSchwarz Φ} := by
  intro Φ₁ h₁ Φ₂ h₂ a b ha hb hab
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [isUnitalMap_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      h₁.isUnitalMap.map_one, h₂.isUnitalMap.map_one, ← add_smul, hab, one_smul]
  · set y₁ := Φ₁ x
    set y₂ := Φ₂ x
    have hdiff : 0 ≤ (a * b) • (star (y₁ - y₂) * (y₁ - y₂)) :=
      smul_nonneg (mul_nonneg ha hb) (star_mul_self_nonneg (y₁ - y₂))
    have hid : star ((a : ℂ) • y₁ + (b : ℂ) • y₂) * ((a : ℂ) • y₁ + (b : ℂ) • y₂) +
        (a * b) • (star (y₁ - y₂) * (y₁ - y₂)) =
        a • (star y₁ * y₁) + b • (star y₂ * y₂) := by
      have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      have ha1 : (a : ℂ) * (a : ℂ) + (a : ℂ) * (b : ℂ) = (a : ℂ) := by
        calc (a : ℂ) * (a : ℂ) + (a : ℂ) * (b : ℂ) = (a : ℂ) * ((a : ℂ) + (b : ℂ)) := by ring
          _ = (a : ℂ) * 1 := by rw [habC]
          _ = (a : ℂ) := mul_one _
      have hb1 : (b : ℂ) * (b : ℂ) + (a : ℂ) * (b : ℂ) = (b : ℂ) := by
        calc (b : ℂ) * (b : ℂ) + (a : ℂ) * (b : ℂ) = (b : ℂ) * ((a : ℂ) + (b : ℂ)) := by ring
          _ = (b : ℂ) * 1 := by rw [habC]
          _ = (b : ℂ) := mul_one _
      simp only [star_add, star_smul, Complex.star_def, Complex.conj_ofReal, star_sub, add_mul,
        mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
      rw [← Complex.coe_smul, ← Complex.coe_smul, ← Complex.coe_smul]
      simp only [Complex.ofReal_mul, smul_add, smul_sub, smul_smul]
      rw [mul_comm (b : ℂ) (a : ℂ)]
      have hrearr :
          ((a : ℂ) * (a : ℂ)) • (star y₁ * y₁) + ((a : ℂ) * (b : ℂ)) • (star y₂ * y₁) +
            (((a : ℂ) * (b : ℂ)) • (star y₁ * y₂) + ((b : ℂ) * (b : ℂ)) • (star y₂ * y₂)) +
            (((a : ℂ) * (b : ℂ)) • (star y₁ * y₁) - ((a : ℂ) * (b : ℂ)) • (star y₂ * y₁) -
              (((a : ℂ) * (b : ℂ)) • (star y₁ * y₂) - ((a : ℂ) * (b : ℂ)) • (star y₂ * y₂))) =
          ((a : ℂ) * (a : ℂ) + (a : ℂ) * (b : ℂ)) • (star y₁ * y₁) +
            ((b : ℂ) * (b : ℂ) + (a : ℂ) * (b : ℂ)) • (star y₂ * y₂) := by
        simp only [add_smul]
        abel
      rw [hrearr, ha1, hb1]
    have hle1 : star ((a : ℂ) • y₁ + (b : ℂ) • y₂) * ((a : ℂ) • y₁ + (b : ℂ) • y₂) ≤
        a • (star y₁ * y₁) + b • (star y₂ * y₂) := by
      rw [← hid]
      exact le_add_of_nonneg_right hdiff
    have hle2 : a • (star y₁ * y₁) + b • (star y₂ * y₂) ≤
        a • Φ₁ (star x * x) + b • Φ₂ (star x * x) :=
      add_le_add (smul_le_smul_of_nonneg_left (h₁.schwarz x) ha)
        (smul_le_smul_of_nonneg_left (h₂.schwarz x) hb)
    simpa [LinearMap.add_apply, LinearMap.smul_apply, Complex.coe_smul, y₁, y₂] using
      le_trans hle1 hle2

private lemma star_left_conjugate_le_of_le {C : Type*} [CStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] (z : C) {a b : C} (hab : a ≤ b) :
    star z * a * z ≤ star z * b * z := by
  have hsub : 0 ≤ b - a := sub_nonneg.mpr hab
  have hconj : 0 ≤ star z * (b - a) * z := star_left_conjugate_nonneg hsub z
  have heq : star z * b * z - star z * a * z = star z * (b - a) * z := by
    simp [mul_sub, sub_mul]
  exact sub_nonneg.mp (heq ▸ hconj)

omit [PartialOrder A] [StarOrderedRing A] in
/-- Two-sided unitary conjugation preserves the Kadison–Schwarz property. -/
theorem isKadisonSchwarz_unitaryConj (U : unitary B) (V : unitary A) {Φ : A →ₗ[ℂ] B}
    (hΦ : IsKadisonSchwarz Φ) : IsKadisonSchwarz (unitaryConjMap U V Φ) := by
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [isUnitalMap_def, unitaryConjMap_apply, mul_one, Unitary.mul_star_self_of_mem V.2,
      hΦ.isUnitalMap.map_one, mul_one, Unitary.mul_star_self_of_mem U.2]
  · simp only [unitaryConjMap_apply]
    set z : A := (V : A) * x * star (V : A)
    have hV : (V : A) * (star x * x) * star (V : A) = star z * z := by
      simp only [z, star_mul, star_star, mul_assoc]
      rw [← mul_assoc (star (V : A)) (V : A), Unitary.star_mul_self_of_mem V.2, one_mul]
    have hU : star ((U : B) * Φ z * star (U : B)) * ((U : B) * Φ z * star (U : B)) =
        (U : B) * (star (Φ z) * Φ z) * star (U : B) := by
      simp only [star_mul, star_star, mul_assoc]
      rw [← mul_assoc (star (U : B)) (U : B), Unitary.star_mul_self_of_mem U.2, one_mul]
    rw [hV, hU]
    have hconj := star_left_conjugate_le_of_le (star (U : B)) (hΦ.schwarz z)
    rwa [star_star] at hconj

end OrderedPredicates

end MapPredicates

/-! ### Qubit matrix algebra $M_2(\mathbb{C})$ and canonical trace -/

/-- The qubit matrix C⋆-algebra $M_2(\mathbb{C})$ represented as `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
abbrev QubitMat : Type := CStarMatrix (Fin 2) (Fin 2) ℂ

section MatrixTrace

/-- Canonical complex matrix trace on `CStarMatrix n n ℂ`. -/
def mtrace {n : Type*} [Fintype n] (M : CStarMatrix n n ℂ) : ℂ :=
  Matrix.trace (CStarMatrix.ofMatrix.symm M)

/-- Definitional unfolding of `mtrace`. -/
theorem mtrace_def {n : Type*} [Fintype n] (M : CStarMatrix n n ℂ) :
    mtrace M = Matrix.trace (CStarMatrix.ofMatrix.symm M) := rfl

@[simp] theorem mtrace_zero {n : Type*} [Fintype n] : mtrace (0 : CStarMatrix n n ℂ) = 0 :=
  Matrix.trace_zero n ℂ

@[simp] theorem mtrace_add {n : Type*} [Fintype n] (M N : CStarMatrix n n ℂ) :
    mtrace (M + N) = mtrace M + mtrace N :=
  Matrix.trace_add _ _

@[simp] theorem mtrace_sub {n : Type*} [Fintype n] (M N : CStarMatrix n n ℂ) :
    mtrace (M - N) = mtrace M - mtrace N :=
  Matrix.trace_sub _ _

@[simp] theorem mtrace_neg {n : Type*} [Fintype n] (M : CStarMatrix n n ℂ) :
    mtrace (-M) = -mtrace M :=
  Matrix.trace_neg _

@[simp] theorem mtrace_smul {n : Type*} [Fintype n] (c : ℂ) (M : CStarMatrix n n ℂ) :
    mtrace (c • M) = c * mtrace M :=
  Matrix.trace_smul c _

@[simp] theorem mtrace_sum {n ι : Type*} [Fintype n] (s : Finset ι)
    (f : ι → CStarMatrix n n ℂ) :
    mtrace (∑ i ∈ s, f i) = ∑ i ∈ s, mtrace (f i) :=
  Matrix.trace_sum s f

@[simp] theorem mtrace_one {n : Type*} [Fintype n] [DecidableEq n] :
    mtrace (1 : CStarMatrix n n ℂ) = Fintype.card n :=
  Matrix.trace_one

@[simp] theorem mtrace_star {n : Type*} [Fintype n] (M : CStarMatrix n n ℂ) :
    mtrace (star M) = star (mtrace M) :=
  Matrix.trace_conjTranspose _

/-- Cyclic commutativity of `mtrace` on matrix products. -/
theorem mtrace_mul_comm {n : Type*} [Fintype n] (M N : CStarMatrix n n ℂ) :
    mtrace (M * N) = mtrace (N * M) :=
  Matrix.trace_mul_comm _ _

/-- Explicit sum formula for `mtrace (M * N)`. -/
theorem mtrace_mul_eq_sum {n : Type*} [Fintype n] (M N : CStarMatrix n n ℂ) :
    mtrace (M * N) = ∑ i : n, ∑ j : n, M i j * N j i := by
  rfl

/-- The trace of any positive `CStarMatrix` is nonnegative in `ℂ`. -/
theorem mtrace_nonneg_of_nonneg {n : Type*} [Fintype n] {M : CStarMatrix n n ℂ} (hM : 0 ≤ M) :
    0 ≤ mtrace M :=
  (CStarMatrix.nonneg_iff_posSemidef.mp hM).trace_nonneg

/-- For positive matrices $P, Q \ge 0$, $\mathrm{Tr}(P Q) \ge 0$ (in particular real and
nonnegative). -/
theorem mtrace_mul_nonneg_of_nonneg {n : Type*} [Fintype n] {P Q : CStarMatrix n n ℂ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) : 0 ≤ mtrace (P * Q) := by
  classical
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP
  let Rm : Matrix n n ℂ := CStarMatrix.ofMatrix.symm R
  let Qm : Matrix n n ℂ := CStarMatrix.ofMatrix.symm Q
  have hQP : (Rm * Qm * Rm.conjTranspose).PosSemidef :=
    (CStarMatrix.nonneg_iff_posSemidef.mp hQ).mul_mul_conjTranspose_same Rm
  have htr : mtrace (star R * R * Q) = Matrix.trace (Rm * Qm * Rm.conjTranspose) := by
    change Matrix.trace (Rm.conjTranspose * Rm * Qm) = Matrix.trace (Rm * Qm * Rm.conjTranspose)
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm Rm.conjTranspose _]
  rw [htr]
  exact hQP.trace_nonneg

/-- For self-adjoint matrices $A, B$, $\mathrm{Tr}(A B)$ has imaginary part $0$. -/
theorem mtrace_mul_im_eq_zero {n : Type*} [Fintype n] {A B : CStarMatrix n n ℂ}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) : (mtrace (A * B)).im = 0 := by
  have hconj : star (mtrace (A * B)) = mtrace (A * B) := by
    rw [← mtrace_star, star_mul, hA.star_eq, hB.star_eq, mtrace_mul_comm]
  exact Complex.conj_eq_iff_im.mp hconj

/-- A linear map $\Phi : M_2(\mathbb{C}) \to M_2(\mathbb{C})$ is trace-preserving if
$\mathrm{Tr}(\Phi(x)) = \mathrm{Tr}(x)$ for all $x$. -/
def IsTracePreserving (Φ : QubitMat →ₗ[ℂ] QubitMat) : Prop :=
  ∀ x : QubitMat, mtrace (Φ x) = mtrace x

/-- Definitional unfolding of `IsTracePreserving`. -/
theorem isTracePreserving_def (Φ : QubitMat →ₗ[ℂ] QubitMat) :
    IsTracePreserving Φ ↔ ∀ x : QubitMat, mtrace (Φ x) = mtrace x := Iff.rfl

end MatrixTrace

/-! ### Pauli matrices $\{\mathbb{I}, \sigma_1, \sigma_2, \sigma_3\}$ and Bloch coordinates -/

section PauliMatrices

/-- First Pauli matrix $\sigma_1 = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0
\end{smallmatrix}\bigr)$. -/
def pauliX : QubitMat := CStarMatrix.twoByTwo 0 1 1 0

/-- Second Pauli matrix $\sigma_2 = \bigl(\begin{smallmatrix} 0 & -i \\ i & 0
\end{smallmatrix}\bigr)$. -/
def pauliY : QubitMat := CStarMatrix.twoByTwo 0 (-Complex.I) Complex.I 0

/-- Third Pauli matrix $\sigma_3 = \bigl(\begin{smallmatrix} 1 & 0 \\ 0 & -1
\end{smallmatrix}\bigr)$. -/
def pauliZ : QubitMat := CStarMatrix.twoByTwo 1 0 0 (-1)

/-- Indexed family $(\sigma_1, \sigma_2, \sigma_3)$ of the three Pauli matrices. -/
def pauliVec : Fin 3 → QubitMat := ![pauliX, pauliY, pauliZ]

theorem pauliX_def : pauliX = CStarMatrix.twoByTwo 0 1 1 0 := rfl
theorem pauliY_def : pauliY = CStarMatrix.twoByTwo 0 (-Complex.I) Complex.I 0 := rfl
theorem pauliZ_def : pauliZ = CStarMatrix.twoByTwo 1 0 0 (-1) := rfl
theorem pauliVec_def : pauliVec = ![pauliX, pauliY, pauliZ] := rfl

@[simp] theorem pauliVec_zero : pauliVec 0 = pauliX := rfl
@[simp] theorem pauliVec_one : pauliVec 1 = pauliY := rfl
@[simp] theorem pauliVec_two : pauliVec 2 = pauliZ := rfl

@[simp] theorem star_pauliX : star pauliX = pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX_def]

@[simp] theorem star_pauliY : star pauliY = pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY_def]

@[simp] theorem star_pauliZ : star pauliZ = pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ_def]

@[simp] theorem star_pauliVec (i : Fin 3) : star (pauliVec i) = pauliVec i := by
  fin_cases i <;> simp

@[simp] theorem pauliX_mul_pauliX : pauliX * pauliX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX_def]

@[simp] theorem pauliY_mul_pauliY : pauliY * pauliY = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY_def]

@[simp] theorem pauliZ_mul_pauliZ : pauliZ * pauliZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ_def]

@[simp] theorem pauliX_mul_pauliY : pauliX * pauliY = Complex.I • pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX_def, pauliY_def, pauliZ_def]

@[simp] theorem pauliY_mul_pauliX : pauliY * pauliX = (-Complex.I) • pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX_def, pauliY_def, pauliZ_def]

@[simp] theorem pauliY_mul_pauliZ : pauliY * pauliZ = Complex.I • pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX_def, pauliY_def, pauliZ_def]

@[simp] theorem pauliZ_mul_pauliY : pauliZ * pauliY = (-Complex.I) • pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX_def, pauliY_def, pauliZ_def]

@[simp] theorem pauliZ_mul_pauliX : pauliZ * pauliX = Complex.I • pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX_def, pauliY_def, pauliZ_def]

@[simp] theorem pauliX_mul_pauliZ : pauliX * pauliZ = (-Complex.I) • pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX_def, pauliY_def, pauliZ_def]

@[simp] theorem mtrace_pauliX : mtrace pauliX = 0 := by
  simp [mtrace_def, Matrix.trace_fin_two, pauliX_def]

@[simp] theorem mtrace_pauliY : mtrace pauliY = 0 := by
  simp [mtrace_def, Matrix.trace_fin_two, pauliY_def]

@[simp] theorem mtrace_pauliZ : mtrace pauliZ = 0 := by
  simp [mtrace_def, Matrix.trace_fin_two, pauliZ_def]

@[simp] theorem mtrace_pauliVec (i : Fin 3) : mtrace (pauliVec i) = 0 := by
  fin_cases i <;> simp

/-- Linear combination $w_0 \mathbb{I} + w_1 \sigma_1 + w_2 \sigma_2 + w_3 \sigma_3$ in
$M_2(\mathbb{C})$. -/
def pauliCombine (w₀ : ℂ) (w : Fin 3 → ℂ) : QubitMat :=
  w₀ • (1 : QubitMat) + ∑ i : Fin 3, w i • pauliVec i

/-- Definitional unfolding of `pauliCombine`. -/
theorem pauliCombine_def (w₀ : ℂ) (w : Fin 3 → ℂ) :
    pauliCombine w₀ w = w₀ • (1 : QubitMat) + ∑ i : Fin 3, w i • pauliVec i := rfl

@[simp] theorem pauliCombine_zero : pauliCombine 0 0 = 0 := by
  simp [pauliCombine_def]

@[simp] theorem pauliCombine_one_zero : pauliCombine 1 0 = 1 := by
  simp [pauliCombine_def]

@[simp] theorem pauliCombine_add (w₀ z₀ : ℂ) (w z : Fin 3 → ℂ) :
    pauliCombine w₀ w + pauliCombine z₀ z = pauliCombine (w₀ + z₀) (w + z) := by
  simp only [pauliCombine_def, add_smul, Finset.sum_add_distrib, Pi.add_apply]
  abel

@[simp] theorem pauliCombine_smul (c w₀ : ℂ) (w : Fin 3 → ℂ) :
    c • pauliCombine w₀ w = pauliCombine (c * w₀) (c • w) := by
  simp only [pauliCombine_def, smul_add, Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul]

@[simp] theorem pauliCombine_apply_zero_zero (w₀ : ℂ) (w : Fin 3 → ℂ) :
    pauliCombine w₀ w 0 0 = w₀ + w 2 := by
  simp [pauliCombine_def, Fin.sum_univ_three, pauliX_def, pauliY_def, pauliZ_def]

@[simp] theorem pauliCombine_apply_zero_one (w₀ : ℂ) (w : Fin 3 → ℂ) :
    pauliCombine w₀ w 0 1 = w 0 - Complex.I * w 1 := by
  simp [pauliCombine_def, Fin.sum_univ_three, pauliX_def, pauliY_def, pauliZ_def]
  ring

@[simp] theorem pauliCombine_apply_one_zero (w₀ : ℂ) (w : Fin 3 → ℂ) :
    pauliCombine w₀ w 1 0 = w 0 + Complex.I * w 1 := by
  simp [pauliCombine_def, Fin.sum_univ_three, pauliX_def, pauliY_def, pauliZ_def]
  ring

@[simp] theorem pauliCombine_apply_one_one (w₀ : ℂ) (w : Fin 3 → ℂ) :
    pauliCombine w₀ w 1 1 = w₀ - w 2 := by
  simp [pauliCombine_def, Fin.sum_univ_three, pauliX_def, pauliY_def, pauliZ_def, sub_eq_add_neg]

/-- Trace of `pauliCombine w₀ w` equals $2 w_0$. -/
@[simp] theorem mtrace_pauliCombine (w₀ : ℂ) (w : Fin 3 → ℂ) :
    mtrace (pauliCombine w₀ w) = 2 * w₀ := by
  simp [pauliCombine_def, mtrace_add, mtrace_smul, mul_comm]

/-- Adjoint of `pauliCombine w₀ w` conjugates all four Pauli coordinates. -/
@[simp] theorem star_pauliCombine (w₀ : ℂ) (w : Fin 3 → ℂ) :
    star (pauliCombine w₀ w) = pauliCombine (star w₀) (fun i ↦ star (w i)) := by
  simp [pauliCombine_def, star_sum, star_smul]

/-- Complex Pauli coordinates $(w_0, (w_1, w_2, w_3))$ extracted from $A \in M_2(\mathbb{C})$. -/
def pauliCoordC (A : QubitMat) : ℂ × (Fin 3 → ℂ) :=
  ( (A 0 0 + A 1 1) / 2,
    ![(A 0 1 + A 1 0) / 2, Complex.I * (A 0 1 - A 1 0) / 2, (A 0 0 - A 1 1) / 2] )

/-- Definitional unfolding of `pauliCoordC`. -/
theorem pauliCoordC_def (A : QubitMat) :
    pauliCoordC A = ( (A 0 0 + A 1 1) / 2,
      ![(A 0 1 + A 1 0) / 2, Complex.I * (A 0 1 - A 1 0) / 2, (A 0 0 - A 1 1) / 2] ) := rfl

/-- Complex linear isomorphism $\mathbb{C} \times \mathbb{C}^3 \simeq_{\mathbb{C}} M_2(\mathbb{C})$
sending $(w_0, \mathbf{w}) \mapsto w_0 \mathbb{I} + \mathbf{w}\cdot\boldsymbol{\sigma}$. -/
def pauliEquiv : (ℂ × (Fin 3 → ℂ)) ≃ₗ[ℂ] QubitMat where
  toFun p := pauliCombine p.1 p.2
  invFun A := pauliCoordC A
  left_inv p := by
    have hI2 : Complex.I ^ 2 = -1 := by norm_num
    rcases p with ⟨w₀, w⟩
    dsimp only
    rw [pauliCoordC_def]
    simp only [pauliCombine_apply_zero_zero, pauliCombine_apply_zero_one,
      pauliCombine_apply_one_zero, pauliCombine_apply_one_one]
    ext i
    · dsimp
      ring
    · fin_cases i
      · dsimp; ring
      · dsimp; ring_nf; rw [hI2]; ring
      · dsimp; ring
  right_inv A := by
    have hI2 : Complex.I ^ 2 = -1 := by norm_num
    dsimp only
    rw [pauliCoordC_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> rw [hI2] <;> ring
  map_add' p q := by simp
  map_smul' c p := by simp

@[simp] theorem pauliEquiv_apply (p : ℂ × (Fin 3 → ℂ)) :
    pauliEquiv p = pauliCombine p.1 p.2 := rfl

@[simp] theorem pauliEquiv_symm_apply (A : QubitMat) :
    pauliEquiv.symm A = pauliCoordC A := rfl

@[simp] theorem pauliCoordC_pauliCombine (w₀ : ℂ) (w : Fin 3 → ℂ) :
    pauliCoordC (pauliCombine w₀ w) = (w₀, w) :=
  pauliEquiv.symm_apply_apply (w₀, w)

/-- Reconstruction of any $A \in M_2(\mathbb{C})$ in the Pauli basis. -/
theorem eq_pauliCombine_pauliCoordC (A : QubitMat) :
    A = pauliCombine (pauliCoordC A).1 (pauliCoordC A).2 :=
  (pauliEquiv.apply_symm_apply A).symm

/-- Real Bloch-vector parameterization $r_0 \mathbb{I} + \mathbf{r} \cdot \boldsymbol{\sigma}$ with
$r_0 \in \mathbb{R}$ and $\mathbf{r} \in \mathbb{R}^3$. -/
def realPauli (r₀ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : QubitMat :=
  pauliCombine (r₀ : ℂ) (fun i ↦ (r i : ℂ))

/-- Definitional unfolding of `realPauli`. -/
theorem realPauli_def (r₀ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    realPauli r₀ r = pauliCombine (r₀ : ℂ) (fun i ↦ (r i : ℂ)) := rfl

/-- Bridge connecting `realPauli 0 r` with `TauCeti.pauli`. -/
theorem realPauli_zero_eq_ofMatrix_pauli (r : EuclideanSpace ℝ (Fin 3)) :
    realPauli 0 r = CStarMatrix.ofMatrix (TauCeti.pauli r) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [realPauli_def, TauCeti.pauli_apply, Complex.ofReal_zero, zero_add, zero_sub,
      mul_comm Complex.I]

/-- Every `realPauli r₀ r` is self-adjoint. -/
theorem isSelfAdjoint_realPauli (r₀ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    IsSelfAdjoint (realPauli r₀ r) := by
  rw [IsSelfAdjoint, realPauli_def, star_pauliCombine]
  simp

/-- Trace of `realPauli r₀ r` is $2 r_0$. -/
@[simp] theorem mtrace_realPauli (r₀ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    mtrace (realPauli r₀ r) = (2 * r₀ : ℂ) := by
  simp [realPauli_def, mul_comm]

/-- Determinant of `realPauli r₀ r` is $r_0^2 - \|\mathbf{r}\|^2$. -/
theorem det_realPauli (r₀ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    (CStarMatrix.ofMatrix.symm (realPauli r₀ r)).det = ((r₀ ^ 2 - ‖r‖ ^ 2 : ℝ) : ℂ) := by
  have hnorm : ‖r‖ ^ 2 = r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs]
  simp only [realPauli_def, Matrix.det_fin_two, CStarMatrix.ofMatrix_symm_apply,
    pauliCombine_apply_zero_zero, pauliCombine_apply_one_one, pauliCombine_apply_zero_one,
    pauliCombine_apply_one_zero, hnorm]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- A matrix $w_0 \mathbb{I} + \mathbf{w}\cdot\boldsymbol{\sigma}$ is self-adjoint iff $w_0$ and
$\mathbf{w}$ are real. -/
theorem isSelfAdjoint_pauliCombine_iff (w₀ : ℂ) (w : Fin 3 → ℂ) :
    IsSelfAdjoint (pauliCombine w₀ w) ↔ w₀.im = 0 ∧ ∀ i : Fin 3, (w i).im = 0 := by
  rw [IsSelfAdjoint, star_pauliCombine]
  constructor
  · intro h
    have hp : (star w₀, fun i ↦ star (w i)) = (w₀, w) :=
      pauliEquiv.injective (by simpa [pauliEquiv_apply] using h)
    have h0 : star w₀ = w₀ := congrArg Prod.fst hp
    have hv : ∀ i, star (w i) = w i := fun i ↦ congrFun (congrArg Prod.snd hp) i
    exact ⟨Complex.conj_eq_iff_im.mp h0, fun i ↦ Complex.conj_eq_iff_im.mp (hv i)⟩
  · rintro ⟨h0, hv⟩
    congr 1
    · exact Complex.conj_eq_iff_im.mpr h0
    · ext i
      exact Complex.conj_eq_iff_im.mpr (hv i)

/-- Every self-adjoint matrix in $M_2(\mathbb{C})$ has the form `realPauli r₀ r`. -/
theorem isSelfAdjoint_iff_exists_realPauli (A : QubitMat) :
    IsSelfAdjoint A ↔ ∃ (r₀ : ℝ) (r : EuclideanSpace ℝ (Fin 3)), A = realPauli r₀ r := by
  refine ⟨fun hA ↦ ?_, ?_⟩
  · obtain ⟨⟨w₀, w⟩, rfl⟩ := pauliEquiv.surjective A
    rw [pauliEquiv_apply, isSelfAdjoint_pauliCombine_iff] at hA
    refine ⟨w₀.re, (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i ↦ (w i).re), ?_⟩
    rw [pauliEquiv_apply, realPauli_def]
    congr 1
    · exact (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hA.1)).symm
    · ext i
      exact (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (hA.2 i))).symm
  · rintro ⟨r₀, r, rfl⟩
    exact isSelfAdjoint_realPauli r₀ r

/-- Bloch-ball positivity criterion: $r_0 \mathbb{I} + \mathbf{r}\cdot\boldsymbol{\sigma} \ge 0$ iff
$\|\mathbf{r}\| \le r_0$. -/
theorem realPauli_nonneg_iff (r₀ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ realPauli r₀ r ↔ ‖r‖ ≤ r₀ := by
  rw [CStarMatrix.nonneg_iff_posSemidef]
  have hH : (CStarMatrix.ofMatrix.symm (realPauli r₀ r)).IsHermitian :=
    isSelfAdjoint_realPauli r₀ r
  rw [hH.posSemidef_iff_trace_nonneg_and_det_nonneg]
  have htr_eq : (CStarMatrix.ofMatrix.symm (realPauli r₀ r)).trace = ((2 * r₀ : ℝ) : ℂ) := by
    simpa [mtrace_def] using mtrace_realPauli r₀ r
  rw [htr_eq, det_realPauli]
  simp only [Complex.le_def, Complex.zero_re, Complex.zero_im, Complex.ofReal_re,
    Complex.ofReal_im, and_true]
  constructor
  · rintro ⟨htr, hdet⟩
    have hr0 : 0 ≤ r₀ := by linarith
    have hsq : ‖r‖ ^ 2 ≤ r₀ ^ 2 := by linarith
    exact (abs_le_of_sq_le_sq' hsq hr0).2
  · intro hr
    have hr0 : 0 ≤ r₀ := le_trans (norm_nonneg r) hr
    have hsq : ‖r‖ ^ 2 ≤ r₀ ^ 2 := sq_le_sq' (by linarith [norm_nonneg r]) hr
    exact ⟨by linarith, sub_nonneg.mpr hsq⟩

/-- Complex Pauli positivity criterion: $w_0 \mathbb{I} + \mathbf{w}\cdot\boldsymbol{\sigma} \ge 0$
iff $w_0$ and $\mathbf{w}$ are real and $\|\mathbf{w}\| \le w_0$. -/
theorem pauliCombine_nonneg_iff (w₀ : ℂ) (w : Fin 3 → ℂ) :
    0 ≤ pauliCombine w₀ w ↔
      w₀.im = 0 ∧ (∀ i : Fin 3, (w i).im = 0) ∧
        √((w 0).re ^ 2 + (w 1).re ^ 2 + (w 2).re ^ 2) ≤ w₀.re := by
  refine ⟨fun h ↦ ?_, fun ⟨h0, hv, hle⟩ ↦ ?_⟩
  · have hH : IsSelfAdjoint (pauliCombine w₀ w) := IsSelfAdjoint.of_nonneg h
    obtain ⟨h0, hv⟩ := (isSelfAdjoint_pauliCombine_iff w₀ w).mp hH
    let r : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i ↦ (w i).re)
    have heq : pauliCombine w₀ w = realPauli w₀.re r := by
      rw [realPauli_def]
      congr 1
      · exact (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr h0)).symm
      · ext i
        exact (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (hv i))).symm
    rw [heq, realPauli_nonneg_iff] at h
    have hnorm : ‖r‖ = √((w 0).re ^ 2 + (w 1).re ^ 2 + (w 2).re ^ 2) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp [r, Real.norm_eq_abs]
    exact ⟨h0, hv, hnorm ▸ h⟩
  · let r : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i ↦ (w i).re)
    have heq : pauliCombine w₀ w = realPauli w₀.re r := by
      rw [realPauli_def]
      congr 1
      · exact (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr h0)).symm
      · ext i
        exact (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (hv i))).symm
    have hnorm : ‖r‖ = √((w 0).re ^ 2 + (w 1).re ^ 2 + (w 2).re ^ 2) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp [r, Real.norm_eq_abs]
    rw [heq, realPauli_nonneg_iff, hnorm]
    exact hle

/-! ### Quadratic Pauli product identities -/

/-- Product of two Pauli combinations in $M_2(\mathbb{C})$. -/
theorem pauliCombine_mul_pauliCombine (w₀ z₀ : ℂ) (w z : Fin 3 → ℂ) :
    pauliCombine w₀ w * pauliCombine z₀ z =
      pauliCombine (w₀ * z₀ + dotProduct w z)
        (fun i ↦ w₀ * z i + z₀ * w i + Complex.I * crossProduct w z i) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [CStarMatrix.mul_apply, dotProduct, cross_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- Quadratic product $x^* x$ for $x = w_0 \mathbb{I} + \mathbf{w}\cdot\boldsymbol{\sigma}$ in
$M_2(\mathbb{C})$. -/
theorem star_pauliCombine_mul_pauliCombine (w₀ : ℂ) (w : Fin 3 → ℂ) :
    star (pauliCombine w₀ w) * pauliCombine w₀ w =
      pauliCombine (star w₀ * w₀ + dotProduct (fun i ↦ star (w i)) w)
        (fun i ↦ star w₀ * w i + w₀ * star (w i) -
          Complex.I * crossProduct w (fun j ↦ star (w j)) i) := by
  rw [star_pauliCombine, pauliCombine_mul_pauliCombine]
  refine congrArg₂ pauliCombine rfl ?_
  ext i
  have hanti : crossProduct (fun j ↦ star (w j)) w i = -crossProduct w (fun j ↦ star (w j)) i := by
    fin_cases i <;> simp [cross_apply] <;> ring
  rw [hanti]
  ring

/-! ### Unital qubit maps $\Phi$ in Pauli coordinates -/

/-- The unital linear map on $M_2(\mathbb{C})$ parameterized by
$\boldsymbol{\lambda} \in \mathbb{C}^3$ and $T \in M_3(\mathbb{C})$:
$\Phi(w_0 \mathbb{I} + \mathbf{w}\cdot\boldsymbol{\sigma}) =
(w_0 + \boldsymbol{\lambda}\cdot\mathbf{w})\mathbb{I} + (T\mathbf{w})\cdot\boldsymbol{\sigma}$. -/
def unitalPauliMap (lam : Fin 3 → ℂ) (T : Matrix (Fin 3) (Fin 3) ℂ) :
    QubitMat →ₗ[ℂ] QubitMat where
  toFun A := pauliCombine ((pauliCoordC A).1 + ∑ i : Fin 3, lam i * (pauliCoordC A).2 i)
    (fun i ↦ ∑ j : Fin 3, T i j * (pauliCoordC A).2 j)
  map_add' A B := by
    have hadd : pauliCoordC (A + B) = pauliCoordC A + pauliCoordC B :=
      map_add pauliEquiv.symm A B
    rw [hadd, pauliCombine_add]
    refine congrArg₂ pauliCombine ?_ ?_
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring
    · ext i
      simp only [Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c A := by
    have hsmul : pauliCoordC (c • A) = c • pauliCoordC A :=
      map_smul pauliEquiv.symm c A
    have h1 : (c • pauliCoordC A).1 = c * (pauliCoordC A).1 := rfl
    have h2 (i : Fin 3) : (c • pauliCoordC A).2 i = c * (pauliCoordC A).2 i := rfl
    rw [hsmul, h1]
    simp_rw [h2]
    rw [pauliCombine_smul]
    refine congrArg₂ pauliCombine ?_ ?_
    · simp only [mul_add, Finset.mul_sum]
      exact congrArg (c * (pauliCoordC A).1 + ·)
        (Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _)
    · ext i
      have h3 (f : Fin 3 → ℂ) : ((RingHom.id ℂ) c • f) i = c * f i := rfl
      rw [h3]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _

/-- Definitional unfolding of `unitalPauliMap`. -/
theorem unitalPauliMap_def (lam : Fin 3 → ℂ) (T : Matrix (Fin 3) (Fin 3) ℂ) (A : QubitMat) :
    unitalPauliMap lam T A =
      pauliCombine ((pauliCoordC A).1 + ∑ i : Fin 3, lam i * (pauliCoordC A).2 i)
        (fun i ↦ ∑ j : Fin 3, T i j * (pauliCoordC A).2 j) := rfl

/-- Evaluation of `unitalPauliMap lam T` on `pauliCombine w₀ w`. -/
@[simp] theorem unitalPauliMap_pauliCombine (lam : Fin 3 → ℂ) (T : Matrix (Fin 3) (Fin 3) ℂ)
    (w₀ : ℂ) (w : Fin 3 → ℂ) :
    unitalPauliMap lam T (pauliCombine w₀ w) =
      pauliCombine (w₀ + ∑ i : Fin 3, lam i * w i) (fun i ↦ ∑ j : Fin 3, T i j * w j) := by
  rw [unitalPauliMap_def, pauliCoordC_pauliCombine]

/-- Every `unitalPauliMap lam T` is unital. -/
theorem isUnitalMap_unitalPauliMap (lam : Fin 3 → ℂ) (T : Matrix (Fin 3) (Fin 3) ℂ) :
    IsUnitalMap (unitalPauliMap lam T) := by
  rw [isUnitalMap_def, ← pauliCombine_one_zero, unitalPauliMap_pauliCombine]
  simp [pauliCombine_def]

/-- Real-parameterized unital linear map on $M_2(\mathbb{C})$. -/
def realUnitalPauliMap (lam : EuclideanSpace ℝ (Fin 3)) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    QubitMat →ₗ[ℂ] QubitMat :=
  unitalPauliMap (fun i ↦ (lam i : ℂ)) (T.map Complex.ofReal)

/-- Definitional unfolding of `realUnitalPauliMap`. -/
theorem realUnitalPauliMap_def (lam : EuclideanSpace ℝ (Fin 3)) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    realUnitalPauliMap lam T =
      unitalPauliMap (fun i ↦ (lam i : ℂ)) (T.map Complex.ofReal) := rfl

@[simp] theorem realUnitalPauliMap_pauliCombine (lam : EuclideanSpace ℝ (Fin 3))
    (T : Matrix (Fin 3) (Fin 3) ℝ) (w₀ : ℂ) (w : Fin 3 → ℂ) :
    realUnitalPauliMap lam T (pauliCombine w₀ w) =
      pauliCombine (w₀ + ∑ i : Fin 3, (lam i : ℂ) * w i)
        (fun i ↦ ∑ j : Fin 3, (T i j : ℂ) * w j) := by
  simp [realUnitalPauliMap_def]

/-- Every `realUnitalPauliMap lam T` is unital. -/
theorem isUnitalMap_realUnitalPauliMap (lam : EuclideanSpace ℝ (Fin 3))
    (T : Matrix (Fin 3) (Fin 3) ℝ) :
    IsUnitalMap (realUnitalPauliMap lam T) :=
  isUnitalMap_unitalPauliMap _ _

/-- The $\boldsymbol{\lambda}$ vector of a linear map $\Phi : M_2(\mathbb{C}) \to M_2(\mathbb{C})$,
defined by $\lambda_i = \frac{1}{2}\mathrm{Tr}(\Phi(\sigma_i))$. -/
def pauliLambda (Φ : QubitMat →ₗ[ℂ] QubitMat) : Fin 3 → ℂ :=
  fun i ↦ (pauliCoordC (Φ (pauliVec i))).1

/-- Definitional unfolding of `pauliLambda`. -/
theorem pauliLambda_def (Φ : QubitMat →ₗ[ℂ] QubitMat) (i : Fin 3) :
    pauliLambda Φ i = (pauliCoordC (Φ (pauliVec i))).1 := rfl

/-- The $3 \times 3$ Bloch matrix $T$ of a linear map
$\Phi : M_2(\mathbb{C}) \to M_2(\mathbb{C})$. -/
def pauliMatrix (Φ : QubitMat →ₗ[ℂ] QubitMat) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ (pauliCoordC (Φ (pauliVec j))).2 i

/-- Definitional unfolding of `pauliMatrix`. -/
theorem pauliMatrix_def (Φ : QubitMat →ₗ[ℂ] QubitMat) (i j : Fin 3) :
    pauliMatrix Φ i j = (pauliCoordC (Φ (pauliVec j))).2 i := rfl

@[simp] theorem pauliLambda_unitalPauliMap (lam : Fin 3 → ℂ) (T : Matrix (Fin 3) (Fin 3) ℂ) :
    pauliLambda (unitalPauliMap lam T) = lam := by
  ext i
  have hvec : pauliVec i = pauliCombine 0 (Pi.single i 1) := by
    simp [pauliCombine_def]
  rw [pauliLambda_def, hvec, unitalPauliMap_pauliCombine, pauliCoordC_pauliCombine]
  simp [Pi.single_apply]

@[simp] theorem pauliMatrix_unitalPauliMap (lam : Fin 3 → ℂ) (T : Matrix (Fin 3) (Fin 3) ℂ) :
    pauliMatrix (unitalPauliMap lam T) = T := by
  ext i j
  have hvec : pauliVec j = pauliCombine 0 (Pi.single j 1) := by
    simp [pauliCombine_def]
  rw [pauliMatrix_def, hvec, unitalPauliMap_pauliCombine, pauliCoordC_pauliCombine]
  simp [Pi.single_apply]

/-- Canonical representation of any unital linear map $\Phi : M_2(\mathbb{C}) \to M_2(\mathbb{C})$
as `unitalPauliMap (pauliLambda Φ) (pauliMatrix Φ)`. -/
theorem eq_unitalPauliMap_of_unital {Φ : QubitMat →ₗ[ℂ] QubitMat} (hΦ : IsUnitalMap Φ) :
    Φ = unitalPauliMap (pauliLambda Φ) (pauliMatrix Φ) := by
  refine LinearMap.ext fun A ↦ ?_
  conv_lhs => rw [eq_pauliCombine_pauliCoordC A]
  rw [pauliCombine_def, map_add, map_smul, hΦ.map_one, map_sum]
  simp_rw [map_smul]
  have hterm (j : Fin 3) : Φ (pauliVec j) = pauliLambda Φ j • (1 : QubitMat) +
      ∑ i : Fin 3, pauliMatrix Φ i j • pauliVec i := by
    have heq := eq_pauliCombine_pauliCoordC (Φ (pauliVec j))
    simpa [pauliCombine_def, pauliLambda_def, pauliMatrix_def] using heq
  simp_rw [hterm]
  rw [unitalPauliMap_def, pauliCombine_def]
  simp only [smul_add, smul_smul, Finset.smul_sum, Finset.sum_add_distrib, add_smul]
  rw [Finset.sum_comm]
  simp_rw [mul_comm _ ((pauliCoordC A).2 _), ← Finset.sum_smul, ← add_assoc]

/-- A unital map `unitalPauliMap lam T` is trace-preserving iff $\boldsymbol{\lambda} = 0$. -/
theorem isTracePreserving_unitalPauliMap_iff (lam : Fin 3 → ℂ) (T : Matrix (Fin 3) (Fin 3) ℂ) :
    IsTracePreserving (unitalPauliMap lam T) ↔ lam = 0 := by
  constructor
  · intro htp
    ext i
    have hvec : pauliVec i = pauliCombine 0 (Pi.single i 1) := by
      simp [pauliCombine_def]
    have h := htp (pauliVec i)
    rw [hvec, unitalPauliMap_pauliCombine, mtrace_pauliCombine, mtrace_pauliCombine] at h
    simp only [zero_add, mul_zero, Pi.single_apply, mul_ite, mul_one, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at h ⊢
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (h.trans (mul_zero 2).symm)
  · rintro rfl A
    conv_lhs => rw [eq_pauliCombine_pauliCoordC A]
    rw [unitalPauliMap_pauliCombine, mtrace_pauliCombine]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    rw [← mtrace_pauliCombine (pauliCoordC A).1 (pauliCoordC A).2, ← eq_pauliCombine_pauliCoordC A]

/-- A unital linear map $\Phi : M_2(\mathbb{C}) \to M_2(\mathbb{C})$ is trace-preserving iff
`pauliLambda Φ = 0`. -/
theorem isTracePreserving_iff_pauliLambda_eq_zero {Φ : QubitMat →ₗ[ℂ] QubitMat}
    (hΦ : IsUnitalMap Φ) :
    IsTracePreserving Φ ↔ pauliLambda Φ = 0 := by
  conv_lhs => rw [eq_unitalPauliMap_of_unital hΦ]
  exact isTracePreserving_unitalPauliMap_iff _ _

end PauliMatrices

end Papers.arxiv_2509_16368
