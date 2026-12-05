module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leo Margolis, Taro Sakurai, "Where
   isomorphisms of group algebras fail to lift", arXiv:2508.14169,
   https://arxiv.org/abs/2508.14169v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Order.SupIndep
public import Papers.arxiv_2508_14169.Defs
public import Papers.arxiv_2508_14169.RelAugmentation

import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Powers of Relative Augmentation Ideals for the Dihedral Group of Order 16

This module constructs an explicit $16$-element $S$-basis of the group algebra $S[D_{16}]$ over any
commutative ring $S$ and determines the direct-sum decomposition of all powers
$\Delta(S D_{16} : \mathfrak{n})^k$ when $2 \in \mathfrak{n}$ and $4S = 0$, proved under standard
Lean axioms.

## Main declarations

* `d16UAlg`, `d16VAlg`, `d16WAlg`: augmentation generators $U = u - 1$, $V = v - 1$, $W = w - 1$ in
  `MonoidAlgebra S PresentedD16`.
* `D16Triple`, `d16Monomial`, `d16SetB`, `d16Weight`: exponent triples $(s, t, i) \in \{0, 1\}^3$,
  monomials $U^s V^t W^i$, the $8$-element set $\mathscr{B}$, and weight $\omega(s, t, i) = s + t +
  2i$.
* `d16ProdEquiv`, `d16PowerBasis`, `d16Basis`, `d16Monomial_injective`: explicit $16$-element
  bijection `(Fin 2 × Fin 2 × Fin 4) ≃ PresentedD16` and $S$-module bases of
  `MonoidAlgebra S PresentedD16` consisting of $Q$ and $Q W^2$ for $Q \in \mathscr{B}$.
* `d16CoeffIdeal`, `d16Summand`, `relAugIdeal_pow_presentedD16_eq_sup`,
  `relAugIdeal_pow_presentedD16_eq_iSup`, `iSupIndep_d16Summand`,
  `disjoint_d16Summand_false_true`, `mem_relAugIdeal_pow_presentedD16_iff`: direct-sum and
  coordinate characterizations of $\Delta(S D_{16} : \mathfrak{n})^k$.
* `two_mul_d16WAlg_mem_relAugIdeal_pow_four_iff`: membership criterion
  $2 W \in \Delta(S D_{16} : \mathfrak{n})^4 \iff 2 \in \mathfrak{n}^2$.

## Source correspondence

* `mod4.tex` (`arXiv:2508.14169v1`):
  * `\label{lem:dihedral}` (lines 605–727): `d16UAlg`, `d16VAlg`, `d16WAlg`, `d16Monomial`,
    `d16SetB`, `d16Weight`, `d16Basis`, `relAugIdeal_pow_presentedD16_eq_sup`,
    `mem_relAugIdeal_pow_presentedD16_iff`.
  * Dihedral step of `\label{lem:2C}` (lines 972–975):
    `two_mul_d16WAlg_mem_relAugIdeal_pow_four_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_14169

/-! ### 1. Augmentation Generators, Monomials, and Weights -/

section GeneratorsAndWeights

/-- Augmentation generator $U = u - 1 \in S[D_{16}]$. -/
noncomputable def d16UAlg (S : Type*) [CommRing S] : MonoidAlgebra S PresentedD16 :=
  MonoidAlgebra.single d16U 1 - 1

/-- Definitional unfolding of `d16UAlg`. -/
theorem d16UAlg_def (S : Type*) [CommRing S] : d16UAlg S = MonoidAlgebra.single d16U 1 - 1 := by
  rfl

/-- Augmentation generator $V = v - 1 \in S[D_{16}]$. -/
noncomputable def d16VAlg (S : Type*) [CommRing S] : MonoidAlgebra S PresentedD16 :=
  MonoidAlgebra.single d16V 1 - 1

/-- Definitional unfolding of `d16VAlg`. -/
theorem d16VAlg_def (S : Type*) [CommRing S] : d16VAlg S = MonoidAlgebra.single d16V 1 - 1 := by
  rfl

/-- Augmentation generator $W = w - 1 \in S[D_{16}]$. -/
noncomputable def d16WAlg (S : Type*) [CommRing S] : MonoidAlgebra S PresentedD16 :=
  MonoidAlgebra.single d16W 1 - 1

/-- Definitional unfolding of `d16WAlg`. -/
theorem d16WAlg_def (S : Type*) [CommRing S] : d16WAlg S = MonoidAlgebra.single d16W 1 - 1 := by
  rfl

/-- Binary exponent triple $(s, t, i)$ with $0 \le s, t, i < 2$ indexing $\mathscr{B}$. -/
abbrev D16Triple : Type := Fin 2 × Fin 2 × Fin 2

/-- Monomial $U^s V^t W^i \in S[D_{16}]$ associated to $q = (s, t, i) \in \{0, 1\}^3$. -/
noncomputable def d16Monomial (S : Type*) [CommRing S] (q : D16Triple) :
    MonoidAlgebra S PresentedD16 :=
  d16UAlg S ^ (q.1 : ℕ) * d16VAlg S ^ (q.2.1 : ℕ) * d16WAlg S ^ (q.2.2 : ℕ)

/-- Definitional unfolding of `d16Monomial`. -/
theorem d16Monomial_def (S : Type*) [CommRing S] (q : D16Triple) :
    d16Monomial S q = d16UAlg S ^ (q.1 : ℕ) * d16VAlg S ^ (q.2.1 : ℕ) * d16WAlg S ^ (q.2.2 : ℕ) :=
  by rfl

@[simp, grind =]
theorem d16Monomial_zero (S : Type*) [CommRing S] : d16Monomial S (0, 0, 0) = 1 := by
  simp [d16Monomial_def]

/-- The set $\mathscr{B} = \{ U^s V^t W^i \mid 0 \le s, t, i < 2 \} \subseteq S[D_{16}]$. -/
noncomputable def d16SetB (S : Type*) [CommRing S] : Set (MonoidAlgebra S PresentedD16) :=
  Set.range (d16Monomial S)

/-- Definitional unfolding of `d16SetB`. -/
theorem d16SetB_def (S : Type*) [CommRing S] : d16SetB S = Set.range (d16Monomial S) := by rfl

@[simp, grind =]
theorem mem_d16SetB_iff {S : Type*} [CommRing S] {x : MonoidAlgebra S PresentedD16} :
    x ∈ d16SetB S ↔ ∃ q : D16Triple, d16Monomial S q = x := Iff.rfl

/-- Weight $\omega(s, t, i) = s + t + 2i \in \mathbb{Z}$ of $U^s V^t W^i$. -/
def d16Weight (q : D16Triple) : ℤ := (q.1 : ℤ) + (q.2.1 : ℤ) + 2 * (q.2.2 : ℤ)

/-- Definitional unfolding of `d16Weight`. -/
theorem d16Weight_def (q : D16Triple) : d16Weight q = (q.1 : ℤ) + (q.2.1 : ℤ) + 2 * (q.2.2 : ℤ) :=
  by rfl

/-- Every monomial in $\mathscr{B}$ has nonnegative weight. -/
theorem d16Weight_nonneg (q : D16Triple) : 0 ≤ d16Weight q := by rw [d16Weight_def]; omega

/-- Every monomial in $\mathscr{B}$ has weight at most $4$. -/
theorem d16Weight_le_four (q : D16Triple) : d16Weight q ≤ 4 := by
  have _ := q.1.isLt; have _ := q.2.1.isLt; have _ := q.2.2.isLt; rw [d16Weight_def]; omega

end GeneratorsAndWeights

/-! ### 2. Explicit 16-Element Group Parametrization and Module Basis -/

section BasisConstruction

private abbrev D16Idx : Type := Fin 2 × Fin 2 × Fin 4

private def d16ProdFun (p : D16Idx) : PresentedD16 :=
  d16U ^ (p.1 : ℕ) * d16V ^ (p.2.1 : ℕ) * d16W ^ (p.2.2 : ℕ)

private def d16DihedralFun (p : D16Idx) : DihedralGroup 8 :=
  (DihedralGroup.sr 0) ^ (p.1 : ℕ) * (DihedralGroup.sr 1) ^ (p.2.1 : ℕ) *
    (DihedralGroup.r 6) ^ (p.2.2 : ℕ)

private lemma d16ProdFun_bijective : Function.Bijective d16ProdFun := by
  have hf : Function.Bijective d16DihedralFun :=
    (Fintype.bijective_iff_injective_and_card d16DihedralFun).mpr ⟨by decide, by decide⟩
  have hcomp : d16ProdFun = presentedD16Equiv.symm ∘ d16DihedralFun := by
    funext p; apply presentedD16Equiv.injective
    simp [Function.comp, d16ProdFun, d16DihedralFun]
  rw [hcomp]
  exact presentedD16Equiv.symm.bijective.comp hf

/-- Explicit $16$-element bijection `(Fin 2 × Fin 2 × Fin 4) ≃ PresentedD16` sending
$(s, t, r) \mapsto u^s v^t w^r$. -/
noncomputable def d16ProdEquiv : (Fin 2 × Fin 2 × Fin 4) ≃ PresentedD16 :=
  Equiv.ofBijective d16ProdFun d16ProdFun_bijective

@[simp, grind =]
theorem d16ProdEquiv_apply (p : Fin 2 × Fin 2 × Fin 4) :
    d16ProdEquiv p = d16U ^ (p.1 : ℕ) * d16V ^ (p.2.1 : ℕ) * d16W ^ (p.2.2 : ℕ) := by rfl

private def c₂ (a b : Fin 2) : ℤ :=
  match a.val, b.val with | 0, 0 => 1 | 1, 0 => 1 | 1, 1 => 1 | _, _ => 0

private def d₂ (a b : Fin 2) : ℤ :=
  match a.val, b.val with | 0, 0 => 1 | 1, 0 => -1 | 1, 1 => 1 | _, _ => 0

private def c₄ (a b : Fin 4) : ℤ :=
  match a.val, b.val with
  | 0, 0 => 1 | 1, 0 => 1 | 1, 1 => 1 | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 1
  | 3, 0 => 1 | 3, 1 => 3 | 3, 2 => 3 | 3, 3 => 1 | _, _ => 0

private def d₄ (a b : Fin 4) : ℤ :=
  match a.val, b.val with
  | 0, 0 => 1 | 1, 0 => -1 | 1, 1 => 1 | 2, 0 => 1 | 2, 1 => -2 | 2, 2 => 1
  | 3, 0 => -1 | 3, 1 => 3 | 3, 2 => -3 | 3, 3 => 1 | _, _ => 0

private def cMat (p q : D16Idx) : ℤ := c₂ p.1 q.1 * c₂ p.2.1 q.2.1 * c₄ p.2.2 q.2.2

private def dMat (p q : D16Idx) : ℤ := d₂ p.1 q.1 * d₂ p.2.1 q.2.1 * d₄ p.2.2 q.2.2

private lemma sum_d16Idx {M : Type*} [AddCommMonoid M] (f : D16Idx → M) :
    ∑ p : D16Idx, f p = ∑ s : Fin 2, ∑ t : Fin 2, ∑ r : Fin 4, f (s, t, r) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _

private lemma prodMat_mul {f₂ g₂ : Fin 2 → Fin 2 → ℤ} {f₄ g₄ : Fin 4 → Fin 4 → ℤ}
    (h₂ : ∀ a b : Fin 2, (∑ k : Fin 2, f₂ a k * g₂ k b) = if a = b then 1 else 0)
    (h₄ : ∀ a b : Fin 4, (∑ k : Fin 4, f₄ a k * g₄ k b) = if a = b then 1 else 0)
    (p q : D16Idx) :
    (∑ k : D16Idx, (f₂ p.1 k.1 * f₂ p.2.1 k.2.1 * f₄ p.2.2 k.2.2) *
      (g₂ k.1 q.1 * g₂ k.2.1 q.2.1 * g₄ k.2.2 q.2.2)) = if p = q then 1 else 0 := by
  rcases p with ⟨s₁, t₁, r₁⟩; rcases q with ⟨s₂, t₂, r₂⟩
  rw [sum_d16Idx]
  have hfact :
      (∑ s : Fin 2, ∑ t : Fin 2, ∑ r : Fin 4,
          (f₂ s₁ s * f₂ t₁ t * f₄ r₁ r) * (g₂ s s₂ * g₂ t t₂ * g₄ r r₂)) =
        (∑ s : Fin 2, f₂ s₁ s * g₂ s s₂) * (∑ t : Fin 2, f₂ t₁ t * g₂ t t₂) *
          (∑ r : Fin 4, f₄ r₁ r * g₄ r r₂) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  dsimp only; rw [hfact, h₂, h₂, h₄]
  rcases eq_or_ne s₁ s₂ with rfl | hs <;> rcases eq_or_ne t₁ t₂ with rfl | ht <;>
    rcases eq_or_ne r₁ r₂ with rfl | hr <;> simp_all [Prod.mk.injEq]

private def linMat (S : Type*) [CommRing S] (K : D16Idx → D16Idx → ℤ) :
    (D16Idx → S) →ₗ[S] (D16Idx → S) where
  toFun f q := ∑ p : D16Idx, f p * (K p q : S)
  map_add' f₁ f₂ := funext fun _ ↦ by simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c f := funext fun _ ↦ by
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply]

private def matLinearEquiv (S : Type*) [CommRing S] : (D16Idx → S) ≃ₗ[S] (D16Idx → S) :=
  LinearEquiv.ofLinearMap (linMat S cMat) (linMat S dMat)
    (LinearMap.ext fun f ↦ funext fun q ↦ by
      change ∑ k : D16Idx, (∑ p : D16Idx, f p * (dMat p k : S)) * (cMat k q : S) = f q
      simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← Int.cast_mul, ← Int.cast_sum, dMat, cMat,
        prodMat_mul (f₂ := d₂) (g₂ := c₂) (f₄ := d₄) (g₄ := c₄) (by decide) (by decide)]; simp)
    (LinearMap.ext fun f ↦ funext fun q ↦ by
      change ∑ k : D16Idx, (∑ p : D16Idx, f p * (cMat p k : S)) * (dMat k q : S) = f q
      simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← Int.cast_mul, ← Int.cast_sum, cMat, dMat,
        prodMat_mul (f₂ := c₂) (g₂ := d₂) (f₄ := c₄) (g₄ := d₄) (by decide) (by decide)]; simp)

private lemma coeff_sum_single_d16ProdEquiv {S : Type*} [CommRing S] (f : D16Idx → S) (p : D16Idx) :
    (∑ q : D16Idx, (f q) • MonoidAlgebra.single (d16ProdEquiv q) (1 : S)).coeff
      (d16ProdEquiv p) = f p := by
  rw [MonoidAlgebra.coeff_sum, Finset.sum_apply', Finset.sum_eq_single p]
  · rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · intro q _ hqp; rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_eq_of_ne (d16ProdEquiv.injective.ne hqp).symm, smul_zero]
  · intro hp; exact absurd (Finset.mem_univ p) hp

private noncomputable def stdGroupEquiv (S : Type*) [CommRing S] :
    MonoidAlgebra S PresentedD16 ≃ₗ[S] (D16Idx → S) where
  toFun x p := x.coeff (d16ProdEquiv p)
  invFun f := ∑ q : D16Idx, (f q) • MonoidAlgebra.single (d16ProdEquiv q) (1 : S)
  map_add' x y := funext fun p ↦ DFunLike.congr_fun (MonoidAlgebra.coeff_add x y) (d16ProdEquiv p)
  map_smul' c x := funext fun p ↦ DFunLike.congr_fun (MonoidAlgebra.coeff_smul c x) (d16ProdEquiv p)
  left_inv x := by
    ext g; obtain ⟨p, rfl⟩ := d16ProdEquiv.surjective g; exact coeff_sum_single_d16ProdEquiv _ p
  right_inv f := funext fun p ↦ coeff_sum_single_d16ProdEquiv f p

private lemma sub_one_pow_fin2_ring {S A : Type*} [CommRing S] [Ring A] [Module S A]
    (x : A) (s : Fin 2) :
    (x - 1) ^ (s : ℕ) = ∑ s' : Fin 2, ((d₂ s s' : ℤ) : S) • x ^ (s' : ℕ) := by
  fin_cases s
  · simp [Fin.sum_univ_two, d₂]
  · simp [Fin.sum_univ_two, d₂, sub_eq_neg_add]

private lemma sub_one_pow_fin4_ring {S A : Type*} [CommRing S] [Ring A] [Module S A]
    (x : A) (r : Fin 4) :
    (x - 1) ^ (r : ℕ) = ∑ r' : Fin 4, ((d₄ r r' : ℤ) : S) • x ^ (r' : ℕ) := by
  fin_cases r <;> simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl, d₄]
  · simp
  · simp; abel
  · have hm2 : ((-2 : ℤ) : S) • x = -(x + x) := by
      rw [show ((-2 : ℤ) : S) = -(1 + 1) by ring, neg_smul, add_smul, one_smul]
    simp only [pow_zero, pow_one, sq, Int.cast_one, Int.cast_zero, one_smul, zero_smul, hm2,
      sub_mul, mul_sub, one_mul, mul_one]; abel
  · have h3 : ∀ y : A, ((3 : ℤ) : S) • y = y + y + y := fun y ↦ by
      rw [show ((3 : ℤ) : S) = 1 + 1 + 1 by ring, add_smul, add_smul, one_smul]
    have hp3 : ∀ y : A, y ^ 3 = y * y * y := fun y ↦ by rw [pow_succ, sq]
    simp only [pow_zero, pow_one, sq, hp3, Int.cast_one, Int.cast_neg, one_smul, neg_smul, h3,
      sub_mul, mul_sub, one_mul, mul_one]; abel

private lemma triple_sum_mul_ring {S A : Type*} [CommRing S] [Ring A] [Algebra S A]
    (u v w : A) (p : D16Idx) :
    (u - 1) ^ (p.1 : ℕ) * (v - 1) ^ (p.2.1 : ℕ) * (w - 1) ^ (p.2.2 : ℕ) =
      ∑ q : D16Idx, ((dMat p q : ℤ) : S) • (u ^ (q.1 : ℕ) * v ^ (q.2.1 : ℕ) * w ^ (q.2.2 : ℕ)) := by
  rw [sub_one_pow_fin2_ring (S := S) u p.1, sub_one_pow_fin2_ring (S := S) v p.2.1,
    sub_one_pow_fin4_ring (S := S) w p.2.2, sum_d16Idx, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, dMat, Int.cast_mul]
  congr 1; ring

private lemma d16AlgPow_eq_sum_single {S : Type*} [CommRing S] (p : D16Idx) :
    d16UAlg S ^ (p.1 : ℕ) * d16VAlg S ^ (p.2.1 : ℕ) * d16WAlg S ^ (p.2.2 : ℕ) =
      ∑ q : D16Idx, ((dMat p q : ℤ) : S) • MonoidAlgebra.single (d16ProdEquiv q) (1 : S) := by
  rw [d16UAlg_def, d16VAlg_def, d16WAlg_def, triple_sum_mul_ring (S := S)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  congr 1; simp [d16ProdEquiv_apply]

/-- Explicit $16$-element $S$-basis of $S[D_{16}]$ indexed by `Fin 2 × Fin 2 × Fin 4`, sending
$(s, t, r) \mapsto U^s V^t W^r$. -/
noncomputable def d16PowerBasis (S : Type*) [CommRing S] :
    Module.Basis (Fin 2 × Fin 2 × Fin 4) S (MonoidAlgebra S PresentedD16) :=
  Module.Basis.ofEquivFun ((stdGroupEquiv S).trans (matLinearEquiv S))

@[simp, grind =]
theorem d16PowerBasis_apply (S : Type*) [CommRing S] (p : Fin 2 × Fin 2 × Fin 4) :
    d16PowerBasis S p =
      d16UAlg S ^ (p.1 : ℕ) * d16VAlg S ^ (p.2.1 : ℕ) * d16WAlg S ^ (p.2.2 : ℕ) := by
  classical
  rw [d16PowerBasis, Module.Basis.coe_ofEquivFun]
  let e1 : D16Idx → S := Pi.single p (1 : S)
  change (∑ q : D16Idx, (((matLinearEquiv S).symm e1) q) •
    MonoidAlgebra.single (d16ProdEquiv q) (1 : S)) = _
  rw [d16AlgPow_eq_sum_single]; refine Finset.sum_congr rfl fun q _ ↦ ?_; congr 1
  change ∑ k : D16Idx, e1 k * (dMat k q : S) = (dMat p q : S)
  rw [Finset.sum_eq_single p]
  · simp [e1]
  · intro k _ hkp; simp [e1, Pi.single_eq_of_ne hkp]
  · intro hp; exact absurd (Finset.mem_univ p) hp

private def boolTripleEquiv : (Bool × D16Triple) ≃ (Fin 2 × Fin 2 × Fin 4) where
  toFun
    | (false, (s, t, i)) => (s, t, ⟨i.val, by omega⟩)
    | (true, (s, t, i)) => (s, t, ⟨i.val + 2, by omega⟩)
  invFun | (s, t, r) => (decide (2 ≤ r.val), (s, t, ⟨r.val % 2, Nat.mod_lt _ (by decide)⟩))
  left_inv
    | (false, (s, t, i)) => by
      have hi : i.val < 2 := i.isLt
      simp only [decide_eq_false (by omega : ¬(2 ≤ i.val))]; ext <;> simp; omega
    | (true, (s, t, i)) => by
      have hi : i.val < 2 := i.isLt
      simp only [decide_eq_true (by omega : 2 ≤ i.val + 2)]; ext <;> simp; omega
  right_inv
    | (s, t, r) => by
      have hr : r.val < 4 := r.isLt
      by_cases h2 : 2 ≤ r.val
      · simp only [decide_eq_true h2]; ext <;> simp; omega
      · simp only [decide_eq_false h2]; ext <;> simp; omega

/-- Explicit $16$-element $S$-basis of $S[D_{16}]$ indexed by `Bool × D16Triple`, consisting of
$Q$ at `(false, q)` and $Q W^2$ at `(true, q)` for $Q = U^s V^t W^i \in \mathscr{B}$. -/
noncomputable def d16Basis (S : Type*) [CommRing S] :
    Module.Basis (Bool × D16Triple) S (MonoidAlgebra S PresentedD16) :=
  (d16PowerBasis S).reindex boolTripleEquiv.symm

@[simp, grind =]
theorem d16Basis_false (S : Type*) [CommRing S] (q : D16Triple) :
    d16Basis S (false, q) = d16Monomial S q := by
  rcases q with ⟨s, t, i⟩
  rw [d16Basis, Module.Basis.reindex_apply, Equiv.symm_symm, boolTripleEquiv,
    d16PowerBasis_apply, d16Monomial_def]; rfl

@[simp, grind =]
theorem d16Basis_true (S : Type*) [CommRing S] (q : D16Triple) :
    d16Basis S (true, q) = d16Monomial S q * d16WAlg S ^ 2 := by
  rcases q with ⟨s, t, i⟩
  rw [d16Basis, Module.Basis.reindex_apply, Equiv.symm_symm]
  change d16PowerBasis S (s, t, ⟨i.val + 2, _⟩) = _
  rw [d16PowerBasis_apply, d16Monomial_def]
  change d16UAlg S ^ (s : ℕ) * d16VAlg S ^ (t : ℕ) * d16WAlg S ^ ((i : ℕ) + 2) = _
  rw [pow_add, ← mul_assoc]

/-- Evaluation formula for `d16Basis` on an arbitrary `(b, q) : Bool × D16Triple`. -/
theorem d16Basis_apply (S : Type*) [CommRing S] (b : Bool) (q : D16Triple) :
    d16Basis S (b, q) = if b then d16Monomial S q * d16WAlg S ^ 2 else d16Monomial S q := by
  cases b <;> simp

/-- Over any nontrivial commutative ring $S$, the map $(s, t, i) \mapsto U^s V^t W^i$ is
injective. -/
theorem d16Monomial_injective (S : Type*) [CommRing S] [Nontrivial S] :
    Function.Injective (d16Monomial S) := fun q₁ q₂ h ↦ by
  have hb : d16Basis S (false, q₁) = d16Basis S (false, q₂) := by simpa using h
  exact (Prod.mk.inj ((d16Basis S).injective hb)).2

/-- Over any nontrivial commutative ring $S$, the set $\mathscr{B}$ has cardinality $8$. -/
theorem ncard_d16SetB (S : Type*) [CommRing S] [Nontrivial S] : (d16SetB S).ncard = 8 := by
  rw [d16SetB_def, Set.ncard_range_of_injective (d16Monomial_injective S), Nat.card_eq_fintype_card]
  decide

end BasisConstruction

/-! ### 3. Coefficient Ideals, Direct-Sum Independence, and Coordinate Submodule -/

section CoeffIdealsAndDirectSum

variable {S : Type*} [CommRing S]

/-- Coefficient ideal attached to the basis index `(b, q) : Bool × D16Triple` at power $k$:
$\mathfrak{n}^{k - \omega(q)}$ for `(false, q)` and
$\mathfrak{n}^{k - 4 - \omega(q)} + 2 \mathfrak{n}^{k - 8 - \omega(q)}$ for `(true, q)`. -/
def d16CoeffIdeal (𝔫 : Ideal S) (k : ℕ) : Bool × D16Triple → Ideal S
  | (false, q) => idealZPow 𝔫 ((k : ℤ) - d16Weight q)
  | (true, q) => idealZPow 𝔫 ((k : ℤ) - 4 - d16Weight q) ⊔
      Ideal.span {(2 : S)} * idealZPow 𝔫 ((k : ℤ) - 8 - d16Weight q)

/-- Definitional unfolding of `d16CoeffIdeal`. -/
theorem d16CoeffIdeal_def (𝔫 : Ideal S) (k : ℕ) (idx : Bool × D16Triple) :
    d16CoeffIdeal 𝔫 k idx = match idx with
      | (false, q) => idealZPow 𝔫 ((k : ℤ) - d16Weight q)
      | (true, q) => idealZPow 𝔫 ((k : ℤ) - 4 - d16Weight q) ⊔
          Ideal.span {(2 : S)} * idealZPow 𝔫 ((k : ℤ) - 8 - d16Weight q) := by rfl

@[simp, grind =]
theorem d16CoeffIdeal_false (𝔫 : Ideal S) (k : ℕ) (q : D16Triple) :
    d16CoeffIdeal 𝔫 k (false, q) = idealZPow 𝔫 ((k : ℤ) - d16Weight q) := by rfl

@[simp, grind =]
theorem d16CoeffIdeal_true (𝔫 : Ideal S) (k : ℕ) (q : D16Triple) :
    d16CoeffIdeal 𝔫 k (true, q) = idealZPow 𝔫 ((k : ℤ) - 4 - d16Weight q) ⊔
      Ideal.span {(2 : S)} * idealZPow 𝔫 ((k : ℤ) - 8 - d16Weight q) := by rfl

/-- Single-basis-vector $S$-submodule `d16CoeffIdeal 𝔫 k idx • d16Basis S idx` in $S[D_{16}]$. -/
noncomputable def d16Summand (𝔫 : Ideal S) (k : ℕ) (idx : Bool × D16Triple) :
    Submodule S (MonoidAlgebra S PresentedD16) :=
  Submodule.map (LinearMap.toSpanSingleton S (MonoidAlgebra S PresentedD16) (d16Basis S idx))
    (d16CoeffIdeal 𝔫 k idx)

/-- Definitional unfolding of `d16Summand`. -/
theorem d16Summand_def (𝔫 : Ideal S) (k : ℕ) (idx : Bool × D16Triple) :
    d16Summand 𝔫 k idx =
      Submodule.map (LinearMap.toSpanSingleton S (MonoidAlgebra S PresentedD16) (d16Basis S idx))
        (d16CoeffIdeal 𝔫 k idx) := by rfl

@[simp, grind =]
theorem d16Summand_false (𝔫 : Ideal S) (k : ℕ) (q : D16Triple) :
    d16Summand 𝔫 k (false, q) =
      Submodule.map (LinearMap.toSpanSingleton S (MonoidAlgebra S PresentedD16) (d16Monomial S q))
        (idealZPow 𝔫 ((k : ℤ) - d16Weight q)) := by
  rw [d16Summand_def, d16Basis_false, d16CoeffIdeal_false]

@[simp, grind =]
theorem d16Summand_true (𝔫 : Ideal S) (k : ℕ) (q : D16Triple) :
    d16Summand 𝔫 k (true, q) = Submodule.map
      (LinearMap.toSpanSingleton S (MonoidAlgebra S PresentedD16) (d16Monomial S q * d16WAlg S ^ 2))
      (idealZPow 𝔫 ((k : ℤ) - 4 - d16Weight q) ⊔
        Ideal.span {(2 : S)} * idealZPow 𝔫 ((k : ℤ) - 8 - d16Weight q)) := by
  rw [d16Summand_def, d16Basis_true, d16CoeffIdeal_true]

private noncomputable def d16Xi (𝔫 : Ideal S) (k : ℕ) :
    Submodule S (MonoidAlgebra S PresentedD16) where
  carrier := {x | ∀ idx : Bool × D16Triple, (d16Basis S).repr x idx ∈ d16CoeffIdeal 𝔫 k idx}
  zero_mem' _ := by simp
  add_mem' {x y} hx hy idx := by rw [map_add, Finsupp.add_apply]; exact add_mem (hx idx) (hy idx)
  smul_mem' c {x} hx idx := by
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]; exact Ideal.mul_mem_left _ c (hx idx)

private lemma mem_d16Xi_iff {𝔫 : Ideal S} {k : ℕ} {x : MonoidAlgebra S PresentedD16} :
    x ∈ d16Xi 𝔫 k ↔
      ∀ idx : Bool × D16Triple, (d16Basis S).repr x idx ∈ d16CoeffIdeal 𝔫 k idx := Iff.rfl

private lemma d16Summand_le_ker_coord {𝔫 : Ideal S} {k : ℕ} {idx j : Bool × D16Triple}
    (hne : j ≠ idx) :
    d16Summand 𝔫 k idx ≤ LinearMap.ker ((d16Basis S).coord j) := by
  rintro _ ⟨c, _, rfl⟩
  classical
  rw [LinearMap.mem_ker, Module.Basis.coord_apply, LinearMap.toSpanSingleton_apply,
    map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_of_ne hne]

/-- Supremum independence of all $16$ summands `d16Summand 𝔫 k idx` inside $S[D_{16}]$. -/
theorem iSupIndep_d16Summand (𝔫 : Ideal S) (k : ℕ) : iSupIndep (d16Summand 𝔫 k) := by
  intro idx; rw [Submodule.disjoint_def]
  rintro x ⟨c, _, rfl⟩ hx_other
  have hle : (⨆ (j : Bool × D16Triple) (_ : j ≠ idx), d16Summand 𝔫 k j) ≤
      LinearMap.ker ((d16Basis S).coord idx) :=
    iSup₂_le fun _ hji ↦ d16Summand_le_ker_coord hji.symm
  have hcoord_idx : (d16Basis S).repr (c • d16Basis S idx) idx = 0 := hle hx_other
  apply (d16Basis S).repr.injective; rw [map_zero]; ext j
  by_cases hji : j = idx
  · subst hji; simpa [LinearMap.toSpanSingleton_apply] using hcoord_idx
  · classical
    rw [LinearMap.toSpanSingleton_apply, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one, Finsupp.single_eq_of_ne hji, Finsupp.zero_apply]

/-- Supremum independence of the $8$ monomial summands $\mathfrak{n}^{k - \omega(Q)} Q$. -/
theorem iSupIndep_d16Summand_false (𝔫 : Ideal S) (k : ℕ) :
    iSupIndep fun q : D16Triple ↦
      Submodule.map (LinearMap.toSpanSingleton S (MonoidAlgebra S PresentedD16) (d16Monomial S q))
        (idealZPow 𝔫 ((k : ℤ) - d16Weight q)) := by
  intro q; rw [Submodule.disjoint_def]; intro x hx₁ hx₂
  simp_rw [← d16Summand_false] at hx₁ hx₂
  have hle : (⨆ (q' : D16Triple) (_ : q' ≠ q), d16Summand 𝔫 k (false, q')) ≤
      ⨆ (j : Bool × D16Triple) (_ : j ≠ (false, q)), d16Summand 𝔫 k j :=
    iSup₂_le fun q' hq' ↦ le_iSup₂_of_le (false, q') (fun h ↦ hq' (Prod.mk.inj h).2) le_rfl
  exact Submodule.disjoint_def.mp (iSupIndep_d16Summand 𝔫 k (false, q)) x hx₁ (hle hx₂)

/-- Supremum independence of the $8$ shifted summands
$(\mathfrak{n}^{k - 4 - \omega(Q)} + 2 \mathfrak{n}^{k - 8 - \omega(Q)}) Q W^2$. -/
theorem iSupIndep_d16Summand_true (𝔫 : Ideal S) (k : ℕ) :
    iSupIndep fun q : D16Triple ↦
      Submodule.map
        (LinearMap.toSpanSingleton S (MonoidAlgebra S PresentedD16)
          (d16Monomial S q * d16WAlg S ^ 2))
        (idealZPow 𝔫 ((k : ℤ) - 4 - d16Weight q) ⊔
          Ideal.span {(2 : S)} * idealZPow 𝔫 ((k : ℤ) - 8 - d16Weight q)) := by
  intro q; rw [Submodule.disjoint_def]; intro x hx₁ hx₂
  simp_rw [← d16Summand_true] at hx₁ hx₂
  have hle : (⨆ (q' : D16Triple) (_ : q' ≠ q), d16Summand 𝔫 k (true, q')) ≤
      ⨆ (j : Bool × D16Triple) (_ : j ≠ (true, q)), d16Summand 𝔫 k j :=
    iSup₂_le fun q' hq' ↦ le_iSup₂_of_le (true, q') (fun h ↦ hq' (Prod.mk.inj h).2) le_rfl
  exact Submodule.disjoint_def.mp (iSupIndep_d16Summand 𝔫 k (true, q)) x hx₁ (hle hx₂)

/-- Disjointness between the $Q$-block and the $Q W^2$-block in $S[D_{16}]$. -/
theorem disjoint_d16Summand_false_true (𝔫 : Ideal S) (k : ℕ) :
    Disjoint
      (⨆ q : D16Triple, Submodule.map
        (LinearMap.toSpanSingleton S (MonoidAlgebra S PresentedD16) (d16Monomial S q))
        (idealZPow 𝔫 ((k : ℤ) - d16Weight q)))
      (⨆ q : D16Triple, Submodule.map
        (LinearMap.toSpanSingleton S (MonoidAlgebra S PresentedD16)
          (d16Monomial S q * d16WAlg S ^ 2))
        (idealZPow 𝔫 ((k : ℤ) - 4 - d16Weight q) ⊔
          Ideal.span {(2 : S)} * idealZPow 𝔫 ((k : ℤ) - 8 - d16Weight q))) := by
  rw [Submodule.disjoint_def]; intro x hx_false hx_true
  apply (d16Basis S).repr.injective; rw [map_zero]; ext ⟨b, q⟩; cases b
  · simp_rw [← d16Summand_true] at hx_true
    have hle : (⨆ q' : D16Triple, d16Summand 𝔫 k (true, q')) ≤
        LinearMap.ker ((d16Basis S).coord (false, q)) :=
      iSup_le fun _ ↦ d16Summand_le_ker_coord (by simp)
    simpa using hle hx_true
  · simp_rw [← d16Summand_false] at hx_false
    have hle : (⨆ q' : D16Triple, d16Summand 𝔫 k (false, q')) ≤
        LinearMap.ker ((d16Basis S).coord (true, q)) :=
      iSup_le fun _ ↦ d16Summand_le_ker_coord (by simp)
    simpa using hle hx_false

private lemma d16Xi_eq_iSup (𝔫 : Ideal S) (k : ℕ) :
    d16Xi 𝔫 k = ⨆ idx : Bool × D16Triple, d16Summand 𝔫 k idx := by
  apply le_antisymm
  · intro x hx; rw [← (d16Basis S).sum_repr x]
    refine sum_mem fun idx _ ↦ le_iSup (d16Summand 𝔫 k) idx ?_
    rw [d16Summand_def]; exact ⟨(d16Basis S).repr x idx, hx idx, rfl⟩
  · refine iSup_le fun idx ↦ ?_
    rw [d16Summand_def]; rintro _ ⟨c, hc, rfl⟩ j; classical
    rw [LinearMap.toSpanSingleton_apply, map_smul, Module.Basis.repr_self,
      Finsupp.smul_single, smul_eq_mul, mul_one]
    by_cases h : j = idx
    · subst h; simpa using hc
    · rw [Finsupp.single_eq_of_ne h]; exact zero_mem _

private lemma iSup_d16Summand_eq_sup (𝔫 : Ideal S) (k : ℕ) :
    (⨆ idx : Bool × D16Triple, d16Summand 𝔫 k idx) =
      (⨆ q : D16Triple, Submodule.map
        (LinearMap.toSpanSingleton S (MonoidAlgebra S PresentedD16) (d16Monomial S q))
        (idealZPow 𝔫 ((k : ℤ) - d16Weight q))) ⊔
      (⨆ q : D16Triple, Submodule.map
        (LinearMap.toSpanSingleton S (MonoidAlgebra S PresentedD16)
          (d16Monomial S q * d16WAlg S ^ 2))
        (idealZPow 𝔫 ((k : ℤ) - 4 - d16Weight q) ⊔
          Ideal.span {(2 : S)} * idealZPow 𝔫 ((k : ℤ) - 8 - d16Weight q))) := by
  rw [iSup_prod]
  have hbool : ∀ f : Bool → Submodule S (MonoidAlgebra S PresentedD16),
      (⨆ b : Bool, f b) = f false ⊔ f true := fun f ↦
    le_antisymm (iSup_le fun b ↦ by cases b; exacts [le_sup_left, le_sup_right])
      (sup_le (le_iSup f false) (le_iSup f true))
  rw [hbool]; simp_rw [d16Summand_false, d16Summand_true]

private lemma d16Xi_zero (𝔫 : Ideal S) : d16Xi 𝔫 0 = ⊤ := by
  rw [eq_top_iff]; intro _ _ ⟨b, q⟩; have _ := d16Weight_nonneg q; cases b
  · rw [d16CoeffIdeal_false, idealZPow_of_nonpos 𝔫 (by omega)]; exact Submodule.mem_top
  · rw [d16CoeffIdeal_true, idealZPow_of_nonpos 𝔫 (by omega), top_sup_eq]; exact Submodule.mem_top

private lemma d16Xi_succ_le (𝔫 : Ideal S) (k : ℕ) : d16Xi 𝔫 (k + 1) ≤ d16Xi 𝔫 k := by
  intro x hx ⟨b, q⟩; cases b
  · exact idealZPow_antitone 𝔫 (by omega) (hx (false, q))
  · have hle : d16CoeffIdeal 𝔫 (k + 1) (true, q) ≤ d16CoeffIdeal 𝔫 k (true, q) :=
      sup_le ((idealZPow_antitone 𝔫 (by omega)).trans le_sup_left)
        ((Submodule.mul_le.mpr fun _ ha _ hb ↦
          Submodule.mul_mem_mul ha (idealZPow_antitone 𝔫 (by omega) hb)).trans le_sup_right)
    exact hle (hx (true, q))

private lemma mem_idealZPow_add_one_of_mem {𝔫 : Ideal S} {s c : S} {m : ℤ}
    (hs : s ∈ 𝔫) (hc : c ∈ idealZPow 𝔫 m) : s * c ∈ idealZPow 𝔫 (m + 1) := by
  have hs1 : s ∈ idealZPow 𝔫 1 := by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, idealZPow_natCast, pow_one]; exact hs
  have hmul := mul_le_idealZPow 𝔫 1 m (Submodule.mul_mem_mul hs1 hc)
  rwa [add_comm] at hmul

private lemma two_mul_mem_idealZPow_add_one {𝔫 : Ideal S} (h2 : (2 : S) ∈ 𝔫) {c : S} {m : ℤ}
    (hc : c ∈ idealZPow 𝔫 m) : (2 : S) * c ∈ idealZPow 𝔫 (m + 1) :=
  mem_idealZPow_add_one_of_mem h2 hc

private lemma smul_mem_d16Xi_succ {𝔫 : Ideal S} {k : ℕ} {s : S} (hs : s ∈ 𝔫)
    {A : MonoidAlgebra S PresentedD16} (hA : A ∈ d16Xi 𝔫 k) : s • A ∈ d16Xi 𝔫 (k + 1) := by
  intro ⟨b, q⟩; rw [map_smul, Finsupp.smul_apply, smul_eq_mul]; cases b
  · rw [d16CoeffIdeal_false,
      show ((k + 1 : ℕ) : ℤ) - d16Weight q = ((k : ℤ) - d16Weight q) + 1 by push_cast; omega]
    exact mem_idealZPow_add_one_of_mem hs (hA (false, q))
  · rw [d16CoeffIdeal_true]
    have hq := hA (true, q); rw [d16CoeffIdeal_true, Submodule.mem_sup] at hq
    obtain ⟨u, hu, v, hv, huv⟩ := hq
    rw [← huv, mul_add]; refine Submodule.add_mem_sup ?_ ?_
    · rw [show ((k + 1 : ℕ) : ℤ) - 4 - d16Weight q =
        ((k : ℤ) - 4 - d16Weight q) + 1 by push_cast; omega]
      exact mem_idealZPow_add_one_of_mem hs hu
    · rw [show ((k + 1 : ℕ) : ℤ) - 8 - d16Weight q =
        ((k : ℤ) - 8 - d16Weight q) + 1 by push_cast; omega]
      refine Submodule.mul_induction_on hv (fun a ha z hz ↦ ?_) (fun _ _ hx hy ↦ ?_)
      · rw [mul_left_comm]; exact Submodule.mul_mem_mul ha (mem_idealZPow_add_one_of_mem hs hz)
      · rw [mul_add]; exact add_mem hx hy

private lemma xi_f {𝔫 : Ideal S} {k : ℕ} {w : ℤ} {c : S} {q : D16Triple}
    (hc : c ∈ idealZPow 𝔫 ((k : ℤ) - w)) (hw : w ≤ d16Weight q - 1) :
    c • d16Monomial S q ∈ d16Xi 𝔫 (k + 1) := by
  have hle : ((k + 1 : ℕ) : ℤ) - d16Weight q ≤ (k : ℤ) - w := by push_cast; omega
  rw [d16Xi_eq_iSup]; refine le_iSup (d16Summand 𝔫 (k + 1)) (false, q) ?_
  rw [d16Summand_false]; exact ⟨c, idealZPow_antitone 𝔫 hle hc, rfl⟩

private lemma xi_tl {𝔫 : Ideal S} {k : ℕ} {w : ℤ} {c : S} {q : D16Triple}
    (hc : c ∈ idealZPow 𝔫 ((k : ℤ) - w)) (hw : w ≤ d16Weight q + 3) :
    c • (d16Monomial S q * d16WAlg S ^ 2) ∈ d16Xi 𝔫 (k + 1) := by
  have hle : ((k + 1 : ℕ) : ℤ) - 4 - d16Weight q ≤ (k : ℤ) - w := by push_cast; omega
  rw [d16Xi_eq_iSup]; refine le_iSup (d16Summand 𝔫 (k + 1)) (true, q) ?_
  rw [d16Summand_true]; exact ⟨c, Ideal.mem_sup_left (idealZPow_antitone 𝔫 hle hc), rfl⟩

private lemma xi_tr {𝔫 : Ideal S} {k : ℕ} {w : ℤ} {c : S} {q : D16Triple}
    (hc : c ∈ idealZPow 𝔫 ((k : ℤ) - w)) (hw : w ≤ d16Weight q + 7) :
    ((2 : S) * c) • (d16Monomial S q * d16WAlg S ^ 2) ∈ d16Xi 𝔫 (k + 1) := by
  have hle : ((k + 1 : ℕ) : ℤ) - 8 - d16Weight q ≤ (k : ℤ) - w := by push_cast; omega
  rw [d16Xi_eq_iSup]; refine le_iSup (d16Summand 𝔫 (k + 1)) (true, q) ?_
  rw [d16Summand_true]
  exact ⟨(2 : S) * c, Ideal.mem_sup_right
    (Submodule.mul_mem_mul (Ideal.mem_span_singleton_self (2 : S))
      (idealZPow_antitone 𝔫 hle hc)), rfl⟩

end CoeffIdealsAndDirectSum

/-! ### 4. Group-Algebra Relations in Characteristic Dividing 4 -/

private noncomputable abbrev d16MonW2 (S : Type*) [CommRing S] (q : D16Triple) :
    MonoidAlgebra S PresentedD16 := d16Monomial S q * d16WAlg S ^ 2

section AlgebraIdentities

variable {S : Type*} [CommRing S]

private lemma d16U_inv : d16U⁻¹ = d16U := inv_eq_of_mul_eq_one_right (by simpa [sq] using d16U_sq)

private lemma d16V_inv : d16V⁻¹ = d16V := inv_eq_of_mul_eq_one_right (by simpa [sq] using d16V_sq)

private lemma d16_uv_mul_w : d16U * d16V * d16W = d16V * d16U := by
  have hcomm : d16V * d16U * d16V * d16U = d16W := by
    simpa [paperComm_def, d16U_inv, d16V_inv, mul_assoc] using d16_comm_vu
  calc d16U * d16V * d16W
      = d16U * d16V * (d16V * d16U * d16V * d16U) := by rw [← hcomm]
    _ = d16U * (d16V ^ 2) * d16U * d16V * d16U := by simp only [sq, mul_assoc]
    _ = (d16U ^ 2) * d16V * d16U := by rw [d16V_sq, mul_one, sq, mul_assoc]
    _ = d16V * d16U := by rw [d16U_sq, one_mul]

private lemma d16_vwv_eq_w_cube : d16V * d16W * d16V = d16W ^ 3 := by
  have hcomm : d16W⁻¹ * d16V * d16W * d16V = d16W ^ 2 := by
    simpa [paperComm_def, d16V_inv, mul_assoc] using d16_comm_wv
  calc d16V * d16W * d16V = d16W * (d16W⁻¹ * d16V * d16W * d16V) := by group
    _ = d16W * d16W ^ 2 := by rw [hcomm]
    _ = d16W ^ 3 := by group

private lemma two_add_two_eq_zero (h4 : (4 : S) = 0) : (2 : S) + 2 = 0 := by
  rw [show (2 : S) + 2 = 4 by ring, h4]

private lemma neg_two_eq_two (h4 : (4 : S) = 0) : (-2 : S) = 2 :=
  neg_eq_iff_add_eq_zero.mpr (two_add_two_eq_zero h4)

private lemma two_mul_two_eq_zero (h4 : (4 : S) = 0) : (2 : S) * 2 = 0 := by
  rw [show (2 : S) * 2 = 4 by ring, h4]

private lemma three_eq_neg_one (h4 : (4 : S) = 0) : (3 : S) = -1 :=
  eq_of_sub_eq_zero (by rw [show (3 : S) - (-1) = 4 by ring, h4])

private lemma two_smul_eq_two_mul (x : MonoidAlgebra S PresentedD16) : (2 : S) • x = 2 * x := by
  rw [Algebra.smul_def, map_ofNat]

private lemma two_smul_add_two_smul (h4 : (4 : S) = 0) (x : MonoidAlgebra S PresentedD16) :
    (2 : S) • x + (2 : S) • x = 0 := by rw [← add_smul, two_add_two_eq_zero h4, zero_smul]

private lemma neg_two_smul_eq (h4 : (4 : S) = 0) (x : MonoidAlgebra S PresentedD16) :
    -((2 : S) • x) = (2 : S) • x := by rw [← neg_smul, neg_two_eq_two h4]

private lemma neg_add_self_eq_two_smul (h4 : (4 : S) = 0) (x : MonoidAlgebra S PresentedD16) :
    -(x + x) = (2 : S) • x := by
  rw [show x + x = (2 : S) • x by rw [← one_add_one_eq_two, add_smul, one_smul],
    neg_two_smul_eq h4]

private lemma two_smul_two_smul (h4 : (4 : S) = 0) (x : MonoidAlgebra S PresentedD16) :
    (2 : S) • ((2 : S) • x) = 0 := by rw [smul_smul, two_mul_two_eq_zero h4, zero_smul]

private lemma single_sub_one_mul_self_of_sq_eq_one {g : PresentedD16} (hg : g ^ 2 = 1)
    (h4 : (4 : S) = 0) :
    (MonoidAlgebra.single g (1 : S) - 1) * (MonoidAlgebra.single g (1 : S) - 1) =
      (2 : S) • (MonoidAlgebra.single g (1 : S) - 1) := by
  let x : MonoidAlgebra S PresentedD16 := MonoidAlgebra.single g (1 : S)
  have hx2 : x * x = 1 := by simp [x, ← sq, hg, MonoidAlgebra.one_def]
  change (x - 1) * (x - 1) = (2 : S) • (x - 1)
  rw [sub_mul, one_mul, mul_sub, mul_one, hx2, ← neg_add_self_eq_two_smul h4]; abel

private lemma d16UAlg_mul_self (h4 : (4 : S) = 0) : d16UAlg S * d16UAlg S = (2 : S) • d16UAlg S :=
  single_sub_one_mul_self_of_sq_eq_one d16U_sq h4

private lemma d16VAlg_mul_self (h4 : (4 : S) = 0) : d16VAlg S * d16VAlg S = (2 : S) • d16VAlg S :=
  single_sub_one_mul_self_of_sq_eq_one d16V_sq h4

private lemma d16WAlg_sq_mul_self (h4 : (4 : S) = 0) :
    d16WAlg S ^ 2 * d16WAlg S ^ 2 = (2 : S) • d16WAlg S ^ 2 := by
  let Z : MonoidAlgebra S PresentedD16 := MonoidAlgebra.single (d16W ^ 2) (1 : S) - 1
  let W : MonoidAlgebra S PresentedD16 := d16WAlg S
  have hw2_sq : (d16W ^ 2) ^ 2 = 1 := by rw [show (d16W ^ 2) ^ 2 = d16W ^ 4 by group, d16W_pow_four]
  have hZ_sq : Z * Z = (2 : S) • Z := single_sub_one_mul_self_of_sq_eq_one hw2_sq h4
  have hW_sq : W ^ 2 = Z + (2 : S) • W := by
    let x := MonoidAlgebra.single d16W (1 : S)
    have hx2 : x * x = MonoidAlgebra.single (d16W ^ 2) (1 : S) := by simp [x, sq]
    change (x - 1) ^ 2 = (MonoidAlgebra.single (d16W ^ 2) (1 : S) - 1) + (2 : S) • (x - 1)
    rw [sq, sub_mul, one_mul, mul_sub, mul_one, hx2, ← neg_add_self_eq_two_smul h4]; abel
  have hZW : Z * W = W * Z := by
    dsimp only [Z, W]
    rw [d16WAlg_def, sub_mul, one_mul, mul_sub, mul_one, sub_mul, one_mul, mul_sub, mul_one,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul,
      show d16W ^ 2 * d16W = d16W * d16W ^ 2 by group]; abel
  have hZ_eq : Z = W ^ 2 + (2 : S) • W := by
    rw [hW_sq, add_assoc, two_smul_add_two_smul h4, add_zero]
  calc W ^ 2 * W ^ 2 = (Z + (2 : S) • W) * (Z + (2 : S) • W) := by rw [hW_sq]
    _ = Z * Z + ((2 : S) • (Z * W) + (2 : S) • (Z * W)) + (2 : S) • ((2 : S) • (W * W)) := by
        rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
          mul_smul_comm, hZW]; abel
    _ = (2 : S) • Z := by
        rw [hZ_sq, two_smul_add_two_smul h4, two_smul_two_smul h4, add_zero, add_zero]
    _ = (2 : S) • W ^ 2 := by rw [hZ_eq, smul_add, two_smul_two_smul h4, add_zero]

private lemma d16WAlg_pow_four (h4 : (4 : S) = 0) : d16WAlg S ^ 4 = (2 : S) • d16WAlg S ^ 2 := by
  rw [pow_add _ 2 2, d16WAlg_sq_mul_self h4]

private lemma d16_single_uv_mul_w :
    MonoidAlgebra.single (d16U * d16V) (1 : S) * d16WAlg S =
      d16VAlg S * d16UAlg S - d16UAlg S * d16VAlg S := by
  rw [d16UAlg_def, d16VAlg_def, d16WAlg_def, mul_sub, mul_one, sub_mul, one_mul, mul_sub, mul_one,
    sub_mul, one_mul, mul_sub, mul_one, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, d16_uv_mul_w]; abel

private lemma d16VAlg_mul_d16UAlg_factor :
    d16VAlg S * d16UAlg S =
      d16UAlg S * d16VAlg S + (1 + d16UAlg S) * (1 + d16VAlg S) * d16WAlg S := by
  have h1u : 1 + d16UAlg S = MonoidAlgebra.single d16U (1 : S) := by rw [d16UAlg_def]; abel
  have h1v : 1 + d16VAlg S = MonoidAlgebra.single d16V (1 : S) := by rw [d16VAlg_def]; abel
  rw [h1u, h1v, MonoidAlgebra.single_mul_single, one_mul, d16_single_uv_mul_w]; abel

private lemma d16VAlg_mul_d16UAlg :
    d16VAlg S * d16UAlg S =
      d16UAlg S * d16VAlg S + d16WAlg S + d16UAlg S * d16WAlg S +
        d16VAlg S * d16WAlg S + d16UAlg S * d16VAlg S * d16WAlg S := by
  rw [d16VAlg_mul_d16UAlg_factor]; simp only [add_mul, mul_add, one_mul, mul_one]; abel

private lemma one_add_v_mul_w_mul_v (h4 : (4 : S) = 0) :
    (1 + d16VAlg S) * d16WAlg S * d16VAlg S =
      (2 : S) • d16WAlg S - d16VAlg S * d16WAlg S - d16WAlg S ^ 2 +
        d16WAlg S * d16WAlg S ^ 2 := by
  have h1v : 1 + d16VAlg S = MonoidAlgebra.single d16V (1 : S) := by rw [d16VAlg_def]; abel
  have h1w : 1 + d16WAlg S = MonoidAlgebra.single d16W (1 : S) := by rw [d16WAlg_def]; abel
  have hv_sq : d16V * d16V = 1 := by simpa [sq] using d16V_sq
  have hlhs :
      (1 + d16VAlg S) * d16WAlg S * d16VAlg S =
        MonoidAlgebra.single (d16W ^ 3) (1 : S) -
          (1 + d16VAlg S) * (1 + d16WAlg S) - 1 + (1 + d16VAlg S) := by
    rw [h1v, h1w]; nth_rw 1 [d16WAlg_def]; rw [d16VAlg_def]
    simp only [mul_sub, sub_mul, mul_one, MonoidAlgebra.single_mul_single,
      d16_vwv_eq_w_cube, hv_sq, MonoidAlgebra.one_def]
    abel
  have hw3 :
      MonoidAlgebra.single (d16W ^ 3) (1 : S) =
        1 - d16WAlg S - d16WAlg S ^ 2 + d16WAlg S * d16WAlg S ^ 2 := by
    have hpow : MonoidAlgebra.single (d16W ^ 3) (1 : S) =
        (1 + d16WAlg S) * (1 + d16WAlg S) * (1 + d16WAlg S) := by
      rw [h1w, show d16W ^ 3 = d16W * d16W * d16W by rw [pow_succ, sq],
        MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, one_mul]
    have h3 : ∀ y : MonoidAlgebra S PresentedD16, y + y + y = -y := fun y ↦ by
      calc y + y + y = (3 : S) • y := by
            rw [show (3 : S) = 1 + 1 + 1 by ring, add_smul, add_smul, one_smul]
        _ = -y := by rw [three_eq_neg_one h4]; simp
    rw [hpow]; simp only [add_mul, mul_add, one_mul, mul_one, ← sq (d16WAlg S)]
    calc 1 + d16WAlg S + (d16WAlg S + d16WAlg S ^ 2) +
          (d16WAlg S + d16WAlg S ^ 2 + (d16WAlg S ^ 2 + d16WAlg S ^ 2 * d16WAlg S))
        = 1 + (d16WAlg S + d16WAlg S + d16WAlg S) +
            (d16WAlg S ^ 2 + d16WAlg S ^ 2 + d16WAlg S ^ 2) + d16WAlg S * d16WAlg S ^ 2 := by
          rw [sq (d16WAlg S), mul_assoc]; abel
      _ = 1 - d16WAlg S - d16WAlg S ^ 2 + d16WAlg S * d16WAlg S ^ 2 := by
          rw [h3 (d16WAlg S), h3 (d16WAlg S ^ 2)]; abel
  rw [hlhs, hw3, ← neg_add_self_eq_two_smul h4]
  simp only [add_mul, mul_add, one_mul, mul_one]; abel

private lemma v_mul_uv (h4 : (4 : S) = 0) :
    d16VAlg S * (d16UAlg S * d16VAlg S) =
      (2 : S) • (d16UAlg S * d16VAlg S) + (2 : S) • d16WAlg S +
        (2 : S) • (d16UAlg S * d16WAlg S) - d16VAlg S * d16WAlg S -
        d16UAlg S * d16VAlg S * d16WAlg S - d16WAlg S ^ 2 -
        d16UAlg S * d16WAlg S ^ 2 + d16WAlg S * d16WAlg S ^ 2 +
        d16UAlg S * d16WAlg S * d16WAlg S ^ 2 := by
  rw [← mul_assoc, d16VAlg_mul_d16UAlg_factor, add_mul, mul_assoc (d16UAlg S),
    d16VAlg_mul_self h4, mul_smul_comm, mul_assoc (1 + d16UAlg S), mul_assoc (1 + d16UAlg S),
    one_add_v_mul_w_mul_v h4, add_mul, one_mul, mul_add, mul_sub, mul_sub, mul_smul_comm]
  simp only [mul_assoc]; abel

private lemma v_mul_uv_wSq (h4 : (4 : S) = 0) :
    d16VAlg S * (d16UAlg S * d16VAlg S * d16WAlg S ^ 2) =
      (2 : S) • d16WAlg S ^ 2 + (2 : S) • (d16UAlg S * d16WAlg S ^ 2) +
        (2 : S) • (d16UAlg S * d16VAlg S * d16WAlg S ^ 2) -
        d16VAlg S * d16WAlg S * d16WAlg S ^ 2 -
        d16UAlg S * d16VAlg S * d16WAlg S * d16WAlg S ^ 2 := by
  let U := d16UAlg S; let V := d16VAlg S; let W := d16WAlg S
  have hw4 := d16WAlg_sq_mul_self (S := S) h4
  have h1 : V * (U * V * W ^ 2) = (V * (U * V)) * W ^ 2 := by simp only [mul_assoc]
  rw [h1, v_mul_uv h4]; simp only [add_mul, sub_mul, smul_mul_assoc]
  have hc1 : W * W ^ 2 * W ^ 2 = (2 : S) • (W * W ^ 2) := by rw [mul_assoc W, hw4, mul_smul_comm]
  have hc2 : U * W * W ^ 2 * W ^ 2 = (2 : S) • (U * W * W ^ 2) := by
    rw [mul_assoc (U * W), hw4, mul_smul_comm]
  have hc3 : U * W ^ 2 * W ^ 2 = (2 : S) • (U * W ^ 2) := by rw [mul_assoc U, hw4, mul_smul_comm]
  change (2 : S) • (U * V * W ^ 2) + (2 : S) • (W * W ^ 2) + (2 : S) • (U * W * W ^ 2) -
      V * W * W ^ 2 - U * V * W * W ^ 2 - W ^ 2 * W ^ 2 - U * W ^ 2 * W ^ 2 +
      W * W ^ 2 * W ^ 2 + U * W * W ^ 2 * W ^ 2 =
    (2 : S) • W ^ 2 + (2 : S) • (U * W ^ 2) + (2 : S) • (U * V * W ^ 2) -
      V * W * W ^ 2 - U * V * W * W ^ 2
  rw [hw4, hc1, hc2, hc3]
  calc (2 : S) • (U * V * W ^ 2) + (2 : S) • (W * W ^ 2) + (2 : S) • (U * W * W ^ 2) -
        V * W * W ^ 2 - U * V * W * W ^ 2 - (2 : S) • W ^ 2 - (2 : S) • (U * W ^ 2) +
        (2 : S) • (W * W ^ 2) + (2 : S) • (U * W * W ^ 2)
      = -((2 : S) • W ^ 2) + -((2 : S) • (U * W ^ 2)) + (2 : S) • (U * V * W ^ 2) -
          V * W * W ^ 2 - U * V * W * W ^ 2 +
          ((2 : S) • (W * W ^ 2) + (2 : S) • (W * W ^ 2)) +
          ((2 : S) • (U * W * W ^ 2) + (2 : S) • (U * W * W ^ 2)) := by abel
    _ = (2 : S) • W ^ 2 + (2 : S) • (U * W ^ 2) + (2 : S) • (U * V * W ^ 2) -
          V * W * W ^ 2 - U * V * W * W ^ 2 := by
        rw [two_smul_add_two_smul h4, two_smul_add_two_smul h4, neg_two_smul_eq h4,
          neg_two_smul_eq h4, add_zero, add_zero]

private lemma v_mul_uw :
    d16VAlg S * (d16UAlg S * d16WAlg S) =
      d16UAlg S * d16VAlg S * d16WAlg S + d16WAlg S ^ 2 + d16UAlg S * d16WAlg S ^ 2 +
        d16VAlg S * d16WAlg S ^ 2 + d16UAlg S * d16VAlg S * d16WAlg S ^ 2 := by
  rw [← mul_assoc, d16VAlg_mul_d16UAlg]; simp only [add_mul, mul_assoc, ← sq (d16WAlg S)]

private lemma v_mul_uw_wSq (h4 : (4 : S) = 0) :
    d16VAlg S * (d16UAlg S * d16WAlg S * d16WAlg S ^ 2) =
      d16UAlg S * d16VAlg S * d16WAlg S * d16WAlg S ^ 2 +
        (2 : S) • d16WAlg S ^ 2 + (2 : S) • (d16UAlg S * d16WAlg S ^ 2) +
        (2 : S) • (d16VAlg S * d16WAlg S ^ 2) +
        (2 : S) • (d16UAlg S * d16VAlg S * d16WAlg S ^ 2) := by
  have hw4 := d16WAlg_sq_mul_self (S := S) h4
  have h1 : d16VAlg S * (d16UAlg S * d16WAlg S * d16WAlg S ^ 2) =
      (d16VAlg S * (d16UAlg S * d16WAlg S)) * d16WAlg S ^ 2 := by simp only [mul_assoc]
  rw [h1, v_mul_uw]; simp only [add_mul]
  rw [mul_assoc (d16UAlg S) (d16WAlg S ^ 2), mul_assoc (d16VAlg S) (d16WAlg S ^ 2),
    mul_assoc (d16UAlg S * d16VAlg S) (d16WAlg S ^ 2), hw4,
    mul_smul_comm, mul_smul_comm, mul_smul_comm]

private lemma v_mul_uvw (h4 : (4 : S) = 0) :
    d16VAlg S * (d16UAlg S * d16VAlg S * d16WAlg S) =
      (2 : S) • (d16UAlg S * d16VAlg S * d16WAlg S) -
        d16VAlg S * d16WAlg S ^ 2 - d16UAlg S * d16VAlg S * d16WAlg S ^ 2 -
        d16WAlg S * d16WAlg S ^ 2 - d16UAlg S * d16WAlg S * d16WAlg S ^ 2 := by
  let U := d16UAlg S; let V := d16VAlg S; let W := d16WAlg S
  have hw4 := d16WAlg_sq_mul_self (S := S) h4
  have h1 : V * (U * V * W) = (V * (U * V)) * W := by simp only [mul_assoc]
  rw [h1, v_mul_uv h4]
  change ((2 : S) • (U * V) + (2 : S) • W + (2 : S) • (U * W) - V * W - U * V * W - W ^ 2 -
      U * W ^ 2 + W * W ^ 2 + U * W * W ^ 2) * W =
    (2 : S) • (U * V * W) - V * W ^ 2 - U * V * W ^ 2 - W * W ^ 2 - U * W * W ^ 2
  simp only [add_mul, sub_mul, smul_mul_assoc]
  have hw_sq : W * W = W ^ 2 := (sq W).symm
  have hw2_w : W ^ 2 * W = W * W ^ 2 := by rw [sq, mul_assoc]
  have hw3_w : W * W ^ 2 * W = (2 : S) • W ^ 2 := by
    rw [mul_assoc W, hw2_w, ← mul_assoc W W, hw_sq, hw4]
  have huw3_w : U * W * W ^ 2 * W = (2 : S) • (U * W ^ 2) := by
    calc U * W * W ^ 2 * W = U * (W * W ^ 2 * W) := by simp only [mul_assoc]
      _ = (2 : S) • (U * W ^ 2) := by rw [hw3_w, mul_smul_comm]
  rw [hw_sq, show U * W * W = U * W ^ 2 by rw [mul_assoc, hw_sq],
    show V * W * W = V * W ^ 2 by rw [mul_assoc, hw_sq],
    show U * V * W * W = U * V * W ^ 2 by rw [mul_assoc (U * V), hw_sq],
    hw2_w, show U * W ^ 2 * W = U * W * W ^ 2 by rw [mul_assoc U, hw2_w, mul_assoc],
    hw3_w, huw3_w]
  have hz : ((2 : S) • W ^ 2 + (2 : S) • W ^ 2) + ((2 : S) • (U * W ^ 2) + (2 : S) • (U * W ^ 2)) =
      0 := by rw [two_smul_add_two_smul h4, two_smul_add_two_smul h4, add_zero]
  rw [← add_zero ((2 : S) • (U * V * W) - V * W ^ 2 - U * V * W ^ 2 - W * W ^ 2 - U * W * W ^ 2),
    ← hz]
  abel

private lemma v_mul_uvw_wSq (h4 : (4 : S) = 0) :
    d16VAlg S * (d16UAlg S * d16VAlg S * d16WAlg S * d16WAlg S ^ 2) =
      (2 : S) • (d16UAlg S * d16VAlg S * d16WAlg S * d16WAlg S ^ 2) +
        (2 : S) • (d16VAlg S * d16WAlg S ^ 2) +
        (2 : S) • (d16UAlg S * d16VAlg S * d16WAlg S ^ 2) +
        (2 : S) • (d16WAlg S * d16WAlg S ^ 2) +
        (2 : S) • (d16UAlg S * d16WAlg S * d16WAlg S ^ 2) := by
  let U := d16UAlg S; let V := d16VAlg S; let W := d16WAlg S
  have hw4 := d16WAlg_sq_mul_self (S := S) h4
  have h1 : V * (U * V * W * W ^ 2) = (V * (U * V * W)) * W ^ 2 := by simp only [mul_assoc]
  rw [h1, v_mul_uvw h4]
  change ((2 : S) • (U * V * W) - V * W ^ 2 - U * V * W ^ 2 - W * W ^ 2 - U * W * W ^ 2) * W ^ 2 =
    (2 : S) • (U * V * W * W ^ 2) + (2 : S) • (V * W ^ 2) + (2 : S) • (U * V * W ^ 2) +
      (2 : S) • (W * W ^ 2) + (2 : S) • (U * W * W ^ 2)
  simp only [sub_mul, smul_mul_assoc]
  rw [mul_assoc V (W ^ 2), mul_assoc (U * V) (W ^ 2), mul_assoc W (W ^ 2),
    mul_assoc (U * W) (W ^ 2), hw4,
    mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm,
    sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
    neg_two_smul_eq h4, neg_two_smul_eq h4, neg_two_smul_eq h4, neg_two_smul_eq h4]

private lemma v_mul_true_010 (h4 : (4 : S) = 0) :
    d16VAlg S * d16MonW2 S (0, 1, 0) = (2 : S) • d16MonW2 S (0, 1, 0) := by
  simp only [d16MonW2, d16Monomial_def, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul,
    mul_one]; rw [← mul_assoc, d16VAlg_mul_self h4, smul_mul_assoc]

private lemma v_mul_true_011 (h4 : (4 : S) = 0) :
    d16VAlg S * d16MonW2 S (0, 1, 1) = (2 : S) • d16MonW2 S (0, 1, 1) := by
  simp only [d16MonW2, d16Monomial_def, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul]
  rw [← mul_assoc, ← mul_assoc, d16VAlg_mul_self h4, smul_mul_assoc, smul_mul_assoc, mul_assoc]

private lemma v_mul_true_100 :
    d16VAlg S * d16MonW2 S (1, 0, 0) = d16MonW2 S (1, 1, 0) + d16MonW2 S (0, 0, 1) +
      d16MonW2 S (1, 0, 1) + d16MonW2 S (0, 1, 1) + d16MonW2 S (1, 1, 1) := by
  simp only [d16MonW2, d16Monomial_def, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul,
    mul_one]; rw [← mul_assoc (d16VAlg S), d16VAlg_mul_d16UAlg]; simp only [add_mul]

private lemma v_mul_true_101 (h4 : (4 : S) = 0) :
    d16VAlg S * d16MonW2 S (1, 0, 1) = d16MonW2 S (1, 1, 1) + (2 : S) • d16MonW2 S (0, 0, 0) +
      (2 : S) • d16MonW2 S (1, 0, 0) + (2 : S) • d16MonW2 S (0, 1, 0) +
      (2 : S) • d16MonW2 S (1, 1, 0) := by simp [d16MonW2, d16Monomial_def, v_mul_uw_wSq h4]

private lemma v_mul_true_110 (h4 : (4 : S) = 0) :
    d16VAlg S * d16MonW2 S (1, 1, 0) = (2 : S) • d16MonW2 S (0, 0, 0) +
      (2 : S) • d16MonW2 S (1, 0, 0) + (2 : S) • d16MonW2 S (1, 1, 0) -
      d16MonW2 S (0, 1, 1) - d16MonW2 S (1, 1, 1) := by
  simp [d16MonW2, d16Monomial_def, v_mul_uv_wSq h4]

private lemma v_mul_true_111 (h4 : (4 : S) = 0) :
    d16VAlg S * d16MonW2 S (1, 1, 1) = (2 : S) • d16MonW2 S (1, 1, 1) +
      (2 : S) • d16MonW2 S (0, 1, 0) + (2 : S) • d16MonW2 S (1, 1, 0) +
      (2 : S) • d16MonW2 S (0, 0, 1) + (2 : S) • d16MonW2 S (1, 0, 1) := by
  simp [d16MonW2, d16Monomial_def, v_mul_uvw_wSq h4]

end AlgebraIdentities

/-! ### 5. Direct-Sum Decomposition of Relative Augmentation Ideal Powers -/

section MainTheorem

variable {S : Type*} [CommRing S]

private lemma map_mem_pow_of_map_mem {A B : Type*} [Semiring A] [Semiring B] (φ : A →+* B)
    {I : Ideal A} {J : Ideal B} (hIJ : ∀ x ∈ I, φ x ∈ J) :
    ∀ (k : ℕ) {x : A}, x ∈ I ^ k → φ x ∈ J ^ k
  | 0, _, _ => by rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | k + 1, _, hx =>
    Submodule.mul_induction_on hx
      (fun a ha b hb ↦ by
        rw [map_mul, Submodule.pow_succ]
        exact Submodule.mul_mem_mul (map_mem_pow_of_map_mem φ hIJ k ha) (hIJ b hb))
      (fun _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)

private lemma ideal_pow_antitone {A : Type*} [Semiring A] (I : Ideal A) :
    Antitone fun k : ℕ ↦ I ^ k :=
  antitone_nat_of_succ_le fun k ↦ by
    cases k with
    | zero => rw [Submodule.pow_zero, Ideal.one_eq_top]; exact le_top
    | succ m => rw [I.pow_succ' m.succ_ne_zero]; exact Submodule.smul_le_right

private lemma relAugIdeal_pow_mul_mem_right (𝔫 : Ideal S) :
    ∀ (a : ℕ) {x : MonoidAlgebra S PresentedD16} (r : MonoidAlgebra S PresentedD16),
      x ∈ relAugIdeal PresentedD16 𝔫 ^ a → x * r ∈ relAugIdeal PresentedD16 𝔫 ^ a := by
  intro a
  induction a with
  | zero => intro _ _ _; rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ a ih =>
    intro x r hx; rw [Submodule.pow_succ] at hx ⊢
    refine Submodule.mul_induction_on hx (fun u hu v hv ↦ ?_) (fun _ _ h₁ h₂ ↦ ?_)
    · rw [mul_assoc]; refine Submodule.mul_mem_mul hu ?_
      rw [mem_relAugIdeal_iff] at hv ⊢
      rw [map_mul]; exact Ideal.mul_mem_right _ 𝔫 hv
    · rw [ add_mul]; exact add_mem h₁ h₂

private lemma mul_mem_relAugIdeal_pow_add {𝔫 : Ideal S} {a : ℕ} :
    ∀ {b : ℕ} {x y : MonoidAlgebra S PresentedD16},
      x ∈ relAugIdeal PresentedD16 𝔫 ^ a → y ∈ relAugIdeal PresentedD16 𝔫 ^ b →
        x * y ∈ relAugIdeal PresentedD16 𝔫 ^ (a + b) := by
  intro b
  induction b with
  | zero => intro _ y hx _; exact relAugIdeal_pow_mul_mem_right 𝔫 a y hx
  | succ b ih =>
    intro _ _ hx hy; rw [Submodule.pow_succ] at hy
    exact Submodule.mul_induction_on hy
      (fun u hu v hv ↦ by
        rw [← mul_assoc, Nat.add_succ, Submodule.pow_succ]
        exact Submodule.mul_mem_mul (ih hx hu) hv)
      (fun _ _ hu hv ↦ by rw [mul_add]; exact add_mem hu hv)

private lemma d16UAlg_mem_relAugIdeal (𝔫 : Ideal S) : d16UAlg S ∈ relAugIdeal PresentedD16 𝔫 :=
  augIdeal_le_relAugIdeal PresentedD16 𝔫 (single_sub_one_mem_augIdeal d16U)

private lemma d16VAlg_mem_relAugIdeal (𝔫 : Ideal S) : d16VAlg S ∈ relAugIdeal PresentedD16 𝔫 :=
  augIdeal_le_relAugIdeal PresentedD16 𝔫 (single_sub_one_mem_augIdeal d16V)

private lemma d16WAlg_mem_relAugIdeal_sq (𝔫 : Ideal S) :
    d16WAlg S ∈ relAugIdeal PresentedD16 𝔫 ^ 2 := by
  have hU := d16UAlg_mem_relAugIdeal 𝔫; have hV := d16VAlg_mem_relAugIdeal 𝔫
  have hVU : d16VAlg S * d16UAlg S ∈ relAugIdeal PresentedD16 𝔫 ^ 2 := by
    rw [Submodule.pow_succ, Submodule.pow_one]; exact Submodule.mul_mem_mul hV hU
  have hUV : d16UAlg S * d16VAlg S ∈ relAugIdeal PresentedD16 𝔫 ^ 2 := by
    rw [Submodule.pow_succ, Submodule.pow_one]; exact Submodule.mul_mem_mul hU hV
  have hW : d16WAlg S = MonoidAlgebra.single (d16U * d16V)⁻¹ (1 : S) *
      (d16VAlg S * d16UAlg S - d16UAlg S * d16VAlg S) := by
    rw [← d16_single_uv_mul_w, ← mul_assoc, MonoidAlgebra.single_mul_single, one_mul,
      inv_mul_cancel, ← MonoidAlgebra.one_def, one_mul]
  rw [hW]; exact Ideal.mul_mem_left _ _ (sub_mem hVU hUV)

private def d16WeightNat (q : D16Triple) : ℕ := (q.1 : ℕ) + (q.2.1 : ℕ) + 2 * (q.2.2 : ℕ)

private lemma d16WeightNat_cast (q : D16Triple) : (d16WeightNat q : ℤ) = d16Weight q := by
  simp [d16WeightNat, d16Weight_def]

private lemma d16Monomial_mem_relAugIdeal_pow (𝔫 : Ideal S) (q : D16Triple) :
    d16Monomial S q ∈ relAugIdeal PresentedD16 𝔫 ^ d16WeightNat q := by
  rcases q with ⟨s, t, i⟩
  have hUs : d16UAlg S ^ (s : ℕ) ∈ relAugIdeal PresentedD16 𝔫 ^ (s : ℕ) := by
    fin_cases s
    · rw [pow_zero, Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    · rw [pow_one, Submodule.pow_one]; exact d16UAlg_mem_relAugIdeal 𝔫
  have hVt : d16VAlg S ^ (t : ℕ) ∈ relAugIdeal PresentedD16 𝔫 ^ (t : ℕ) := by
    fin_cases t
    · rw [pow_zero, Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    · rw [pow_one, Submodule.pow_one]; exact d16VAlg_mem_relAugIdeal 𝔫
  have hWi : d16WAlg S ^ (i : ℕ) ∈ relAugIdeal PresentedD16 𝔫 ^ (2 * (i : ℕ)) := by
    fin_cases i <;> dsimp only
    · rw [pow_zero, mul_zero, Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    · rw [pow_one, mul_one]; exact d16WAlg_mem_relAugIdeal_sq 𝔫
  rw [d16Monomial_def, d16WeightNat]
  exact mul_mem_relAugIdeal_pow_add (mul_mem_relAugIdeal_pow_add hUs hVt) hWi

private lemma smul_mem_relAugIdeal_pow_of_mem_idealZPow {𝔫 : Ideal S} {c : S}
    {Y : MonoidAlgebra S PresentedD16} {k m : ℕ}
    (hc : c ∈ idealZPow 𝔫 ((k : ℤ) - (m : ℤ))) (hY : Y ∈ relAugIdeal PresentedD16 𝔫 ^ m) :
    c • Y ∈ relAugIdeal PresentedD16 𝔫 ^ k := by
  rw [Algebra.smul_def]
  by_cases hkm : (k : ℤ) - (m : ℤ) ≤ 0
  · exact Ideal.mul_mem_left _ _ (ideal_pow_antitone (relAugIdeal PresentedD16 𝔫) (by omega) hY)
  · have hcz : c ∈ 𝔫 ^ (k - m) := by
      have heq : (k : ℤ) - (m : ℤ) = ((k - m : ℕ) : ℤ) := (Nat.cast_sub (by omega : m ≤ k)).symm
      rwa [heq, idealZPow_natCast] at hc
    have hcalg := map_mem_pow_of_map_mem (algebraMap S (MonoidAlgebra S PresentedD16))
      (fun _ hs ↦ algebraMap_mem_relAugIdeal hs) (k - m) hcz
    rw [show k = (k - m) + m by omega]; exact mul_mem_relAugIdeal_pow_add hcalg hY

private lemma d16Xi_le_relAugIdeal_pow (𝔫 : Ideal S) (h4 : (4 : S) = 0) (k : ℕ) :
    d16Xi 𝔫 k ≤ (relAugIdeal PresentedD16 𝔫 ^ k).restrictScalars S := by
  rw [d16Xi_eq_iSup]; refine iSup_le fun ⟨b, q⟩ ↦ ?_
  have hQ := d16Monomial_mem_relAugIdeal_pow 𝔫 q
  have hW2 : d16WAlg S ^ 2 ∈ relAugIdeal PresentedD16 𝔫 ^ 4 := by
    rw [sq]; exact mul_mem_relAugIdeal_pow_add (d16WAlg_mem_relAugIdeal_sq 𝔫)
      (d16WAlg_mem_relAugIdeal_sq 𝔫)
  cases b
  · rw [d16Summand_false]; rintro _ ⟨α, hα, rfl⟩
    rw [Submodule.restrictScalars_mem, LinearMap.toSpanSingleton_apply]
    rw [SetLike.mem_coe, ← d16WeightNat_cast q] at hα
    exact smul_mem_relAugIdeal_pow_of_mem_idealZPow hα hQ
  · rw [d16Summand_true]; rintro _ ⟨c, hc, rfl⟩
    rw [Submodule.restrictScalars_mem, LinearMap.toSpanSingleton_apply]
    rw [SetLike.mem_coe, Submodule.mem_sup] at hc
    obtain ⟨β, hβ, v, hv, rfl⟩ := hc
    rw [add_smul]; refine add_mem ?_ ?_
    · have hβ' : β ∈ idealZPow 𝔫 ((k : ℤ) - ((d16WeightNat q + 4 : ℕ) : ℤ)) := by
        simpa [d16WeightNat_cast, show (k : ℤ) - (d16Weight q + 4) =
          (k : ℤ) - 4 - d16Weight q by omega] using hβ
      exact smul_mem_relAugIdeal_pow_of_mem_idealZPow hβ' (mul_mem_relAugIdeal_pow_add hQ hW2)
    · have htwoW2 : (2 : S) • d16WAlg S ^ 2 ∈ relAugIdeal PresentedD16 𝔫 ^ 8 := by
        rw [← d16WAlg_pow_four h4, pow_add _ 2 2]
        exact mul_mem_relAugIdeal_pow_add hW2 hW2
      have hQtwoW2 := mul_mem_relAugIdeal_pow_add hQ htwoW2
      refine Submodule.mul_induction_on hv (fun a ha γ hγ ↦ ?_) (fun _ _ hx hy ↦ ?_)
      · obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
        have hγ' : r * γ ∈ idealZPow 𝔫 ((k : ℤ) - ((d16WeightNat q + 8 : ℕ) : ℤ)) := by
          simpa [d16WeightNat_cast, show (k : ℤ) - (d16Weight q + 8) =
            (k : ℤ) - 8 - d16Weight q by omega] using Ideal.mul_mem_left _ r hγ
        have hsmul : ((2 : S) * r * γ) • (d16Monomial S q * d16WAlg S ^ 2) =
            (r * γ) • (d16Monomial S q * ((2 : S) • d16WAlg S ^ 2)) := by
          rw [mul_smul_comm, smul_smul, show (r * γ) * 2 = 2 * r * γ by ring]
        rw [hsmul]
        exact smul_mem_relAugIdeal_pow_of_mem_idealZPow hγ' hQtwoW2
      · rw [add_smul]; exact add_mem hx hy

private lemma d16UAlg_mul_mem_d16Xi_succ {𝔫 : Ideal S} (h2 : (2 : S) ∈ 𝔫) (h4 : (4 : S) = 0)
    (k : ℕ) {A : MonoidAlgebra S PresentedD16} (hA : A ∈ d16Xi 𝔫 k) :
    d16UAlg S * A ∈ d16Xi 𝔫 (k + 1) := by
  suffices hle : d16Xi 𝔫 k ≤ (d16Xi 𝔫 (k + 1)).comap (LinearMap.mulLeft S (d16UAlg S)) from hle hA
  rw [d16Xi_eq_iSup]; refine iSup_le fun ⟨b, s, t, i⟩ ↦ ?_
  have hu_1 : d16UAlg S * d16Monomial S (1, t, i) = (2 : S) • d16Monomial S (1, t, i) := by
    calc d16UAlg S * d16Monomial S (1, t, i)
        = (d16UAlg S * d16UAlg S) * (d16VAlg S ^ (t : ℕ) * d16WAlg S ^ (i : ℕ)) := by
            simp [d16Monomial_def, mul_assoc]
      _ = (2 : S) • d16Monomial S (1, t, i) := by
            rw [d16UAlg_mul_self h4, smul_mul_assoc]; simp [d16Monomial_def, mul_assoc]
  cases b
  · rw [d16Summand_false]; rintro _ ⟨α, hα, rfl⟩
    rw [SetLike.mem_coe] at hα
    rw [Submodule.mem_comap, LinearMap.mulLeft_apply, LinearMap.toSpanSingleton_apply,
      mul_smul_comm]
    fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one] at hα hu_1 ⊢
    · rw [show d16UAlg S * d16Monomial S (0, t, i) = d16Monomial S (1, t, i) by
        simp [d16Monomial_def, mul_assoc]]
      exact xi_f hα (by simp [d16Weight_def]; omega)
    · have h2α : (2 : S) * α ∈ idealZPow 𝔫 ((k : ℤ) - (d16Weight (1, t, i) - 1)) := by
        simpa [show ((k : ℤ) - d16Weight (1, t, i)) + 1 =
          (k : ℤ) - (d16Weight (1, t, i) - 1) by omega] using two_mul_mem_idealZPow_add_one h2 hα
      rw [hu_1, smul_smul, mul_comm α 2]; exact xi_f h2α (by omega)
  · rw [d16Summand_true]; rintro _ ⟨c, hc, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_sup] at hc
    obtain ⟨β, hβ, v, hv, rfl⟩ := hc
    rw [Submodule.mem_comap, LinearMap.mulLeft_apply, LinearMap.toSpanSingleton_apply,
      mul_smul_comm, add_smul]
    refine add_mem ?_ ?_
    · fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one] at hβ hu_1 ⊢
      · rw [show d16UAlg S * (d16Monomial S (0, t, i) * d16WAlg S ^ 2) =
          d16Monomial S (1, t, i) * d16WAlg S ^ 2 by simp [d16Monomial_def, mul_assoc]]
        have hβ' : β ∈ idealZPow 𝔫 ((k : ℤ) - (4 + d16Weight (0, t, i))) := by
          simpa [show (k : ℤ) - 4 - d16Weight (0, t, i) =
            (k : ℤ) - (4 + d16Weight (0, t, i)) by omega] using hβ
        exact xi_tl hβ' (by simp [d16Weight_def]; omega)
      · rw [← mul_assoc (d16UAlg S), hu_1, smul_mul_assoc, smul_smul, mul_comm β 2]
        have h2β : (2 : S) * β ∈ idealZPow 𝔫 ((k : ℤ) - (3 + d16Weight (1, t, i))) := by
          simpa [show ((k : ℤ) - 4 - d16Weight (1, t, i)) + 1 =
            (k : ℤ) - (3 + d16Weight (1, t, i)) by omega] using two_mul_mem_idealZPow_add_one h2 hβ
        exact xi_tl h2β (by omega)
    · refine Submodule.mul_induction_on hv (fun a ha γ hγ ↦ ?_) (fun _ _ hx hy ↦ ?_)
      · obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
        fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one] at hγ hu_1 ⊢
        · rw [show d16UAlg S * (d16Monomial S (0, t, i) * d16WAlg S ^ 2) =
            d16Monomial S (1, t, i) * d16WAlg S ^ 2 by simp [d16Monomial_def, mul_assoc],
            show (2 : S) * r * γ = (2 : S) * (r * γ) by ring]
          have hrγ : r * γ ∈ idealZPow 𝔫 ((k : ℤ) - (8 + d16Weight (0, t, i))) := by
            simpa [show (k : ℤ) - 8 - d16Weight (0, t, i) =
              (k : ℤ) - (8 + d16Weight (0, t, i)) by omega] using Ideal.mul_mem_left _ r hγ
          exact xi_tr hrγ (by simp [d16Weight_def]; omega)
        · rw [← mul_assoc (d16UAlg S), hu_1, smul_mul_assoc, smul_smul,
            show ((2 : S) * r * γ) * 2 = ((2 : S) * 2) * (r * γ) by ring,
            two_mul_two_eq_zero h4, zero_mul, zero_smul]
          exact zero_mem _
      · rw [add_smul]; exact add_mem hx hy

private lemma d16VAlg_mul_false_mem_d16Xi_succ {𝔫 : Ideal S} (h2 : (2 : S) ∈ 𝔫) (h4 : (4 : S) = 0)
    (k : ℕ) (q : D16Triple) {α : S} (hα : α ∈ idealZPow 𝔫 ((k : ℤ) - d16Weight q)) :
    α • (d16VAlg S * d16Monomial S q) ∈ d16Xi 𝔫 (k + 1) := by
  rcases q with ⟨s, t, i⟩
  fin_cases s <;> fin_cases t <;> fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] at hα ⊢
  · rw [show d16VAlg S * d16Monomial S (0, 0, 0) = d16Monomial S (0, 1, 0) by
      simp [d16Monomial_def]]; exact xi_f hα (by decide)
  · rw [show d16VAlg S * d16Monomial S (0, 0, 1) = d16Monomial S (0, 1, 1) by
      simp [d16Monomial_def]]; exact xi_f hα (by decide)
  · have h2α : (2 : S) * α ∈ idealZPow 𝔫 ((k : ℤ) - 0) := by
      simpa [d16Weight_def] using two_mul_mem_idealZPow_add_one h2 hα
    rw [show d16VAlg S * d16Monomial S (0, 1, 0) = (2 : S) • d16Monomial S (0, 1, 0) by
      simp [d16Monomial_def, d16VAlg_mul_self h4], smul_smul, mul_comm α 2]
    exact xi_f h2α (by decide)
  · have h2α : (2 : S) * α ∈ idealZPow 𝔫 ((k : ℤ) - 2) := by
      simpa [d16Weight_def, show ((k : ℤ) - 3) + 1 = (k : ℤ) - 2 by omega] using
        two_mul_mem_idealZPow_add_one h2 hα
    rw [show d16VAlg S * d16Monomial S (0, 1, 1) = (2 : S) • d16Monomial S (0, 1, 1) by
      simp only [d16Monomial_def, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul]
      rw [← mul_assoc, d16VAlg_mul_self h4, smul_mul_assoc], smul_smul, mul_comm α 2]
    exact xi_f h2α (by decide)
  · rw [show d16VAlg S * d16Monomial S (1, 0, 0) = d16Monomial S (1, 1, 0) +
        d16Monomial S (0, 0, 1) + d16Monomial S (1, 0, 1) + d16Monomial S (0, 1, 1) +
        d16Monomial S (1, 1, 1) by simp [d16Monomial_def, d16VAlg_mul_d16UAlg],
      smul_add, smul_add, smul_add, smul_add]
    exact add_mem (add_mem (add_mem (add_mem (xi_f hα (by decide)) (xi_f hα (by decide)))
      (xi_f hα (by decide))) (xi_f hα (by decide))) (xi_f hα (by decide))
  · rw [show d16VAlg S * d16Monomial S (1, 0, 1) = d16Monomial S (1, 1, 1) + d16MonW2 S (0, 0, 0) +
        d16MonW2 S (1, 0, 0) + d16MonW2 S (0, 1, 0) + d16MonW2 S (1, 1, 0) by
      simp [d16MonW2, d16Monomial_def, v_mul_uw], smul_add, smul_add, smul_add, smul_add]
    exact add_mem (add_mem (add_mem (add_mem (xi_f hα (by decide)) (xi_tl hα (by decide)))
      (xi_tl hα (by decide))) (xi_tl hα (by decide))) (xi_tl hα (by decide))
  · have h2α : (2 : S) * α ∈ idealZPow 𝔫 ((k : ℤ) - 1) := by
      simpa [d16Weight_def, show ((k : ℤ) - 2) + 1 = (k : ℤ) - 1 by omega] using
        two_mul_mem_idealZPow_add_one h2 hα
    rw [show d16VAlg S * d16Monomial S (1, 1, 0) = (2 : S) • d16Monomial S (1, 1, 0) +
        (2 : S) • d16Monomial S (0, 0, 1) + (2 : S) • d16Monomial S (1, 0, 1) -
        d16Monomial S (0, 1, 1) - d16Monomial S (1, 1, 1) - d16MonW2 S (0, 0, 0) -
        d16MonW2 S (1, 0, 0) + d16MonW2 S (0, 0, 1) + d16MonW2 S (1, 0, 1) by
      simp [d16MonW2, d16Monomial_def, v_mul_uv h4]]
    simp only [smul_add, smul_sub, smul_smul, mul_comm α 2]
    exact add_mem (add_mem (sub_mem (sub_mem (sub_mem (sub_mem (add_mem (add_mem
      (xi_f h2α (by decide)) (xi_f h2α (by decide))) (xi_f h2α (by decide)))
      (xi_f hα (by decide))) (xi_f hα (by decide))) (xi_tl hα (by decide)))
      (xi_tl hα (by decide))) (xi_tl hα (by decide))) (xi_tl hα (by decide))
  · have h2α : (2 : S) * α ∈ idealZPow 𝔫 ((k : ℤ) - 3) := by
      simpa [d16Weight_def, show ((k : ℤ) - 4) + 1 = (k : ℤ) - 3 by omega] using
        two_mul_mem_idealZPow_add_one h2 hα
    rw [show d16VAlg S * d16Monomial S (1, 1, 1) = (2 : S) • d16Monomial S (1, 1, 1) -
        d16MonW2 S (0, 1, 0) - d16MonW2 S (1, 1, 0) - d16MonW2 S (0, 0, 1) -
        d16MonW2 S (1, 0, 1) by simp [d16MonW2, d16Monomial_def, v_mul_uvw h4]]
    simp only [smul_sub, smul_smul, mul_comm α 2]
    exact sub_mem (sub_mem (sub_mem (sub_mem (xi_f h2α (by decide)) (xi_tl hα (by decide)))
      (xi_tl hα (by decide))) (xi_tl hα (by decide))) (xi_tl hα (by decide))

private lemma d16VAlg_mul_true_left_mem_d16Xi_succ {𝔫 : Ideal S} (h2 : (2 : S) ∈ 𝔫)
    (h4 : (4 : S) = 0) (k : ℕ) (q : D16Triple) {β : S}
    (hβ : β ∈ idealZPow 𝔫 ((k : ℤ) - (4 + d16Weight q))) :
    β • (d16VAlg S * d16MonW2 S q) ∈ d16Xi 𝔫 (k + 1) := by
  rcases q with ⟨s, t, i⟩
  fin_cases s <;> fin_cases t <;> fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] at hβ ⊢
  · rw [show d16VAlg S * d16MonW2 S (0, 0, 0) = d16MonW2 S (0, 1, 0) by
      simp [d16MonW2, d16Monomial_def]]; exact xi_tl hβ (by decide)
  · rw [show d16VAlg S * d16MonW2 S (0, 0, 1) = d16MonW2 S (0, 1, 1) by
      simp [d16MonW2, d16Monomial_def, mul_assoc]]; exact xi_tl hβ (by decide)
  · have h2β : (2 : S) * β ∈ idealZPow 𝔫 ((k : ℤ) - 4) := by
      simpa [d16Weight_def, show ((k : ℤ) - 5) + 1 = (k : ℤ) - 4 by omega] using
        two_mul_mem_idealZPow_add_one h2 hβ
    rw [v_mul_true_010 h4, smul_smul, mul_comm β 2]; exact xi_tl h2β (by decide)
  · have h2β : (2 : S) * β ∈ idealZPow 𝔫 ((k : ℤ) - 6) := by
      simpa [d16Weight_def, show ((k : ℤ) - 7) + 1 = (k : ℤ) - 6 by omega] using
        two_mul_mem_idealZPow_add_one h2 hβ
    rw [v_mul_true_011 h4, smul_smul, mul_comm β 2]; exact xi_tl h2β (by decide)
  · rw [v_mul_true_100, smul_add, smul_add, smul_add, smul_add]
    exact add_mem (add_mem (add_mem (add_mem (xi_tl hβ (by decide)) (xi_tl hβ (by decide)))
      (xi_tl hβ (by decide))) (xi_tl hβ (by decide))) (xi_tl hβ (by decide))
  · rw [v_mul_true_101 h4, smul_add, smul_add, smul_add, smul_add]
    simp only [smul_smul, mul_comm β 2]
    exact add_mem (add_mem (add_mem (add_mem (xi_tl hβ (by decide)) (xi_tr hβ (by decide)))
      (xi_tr hβ (by decide))) (xi_tr hβ (by decide))) (xi_tr hβ (by decide))
  · rw [v_mul_true_110 h4]; simp only [smul_add, smul_sub, smul_smul, mul_comm β 2]
    exact sub_mem (sub_mem (add_mem (add_mem (xi_tr hβ (by decide)) (xi_tr hβ (by decide)))
      (xi_tr hβ (by decide))) (xi_tl hβ (by decide))) (xi_tl hβ (by decide))
  · rw [v_mul_true_111 h4, smul_add, smul_add, smul_add, smul_add]
    simp only [smul_smul, mul_comm β 2]
    exact add_mem (add_mem (add_mem (add_mem (xi_tr hβ (by decide)) (xi_tr hβ (by decide)))
      (xi_tr hβ (by decide))) (xi_tr hβ (by decide))) (xi_tr hβ (by decide))

private lemma d16VAlg_mul_true_right_mem_d16Xi_succ {𝔫 : Ideal S} (h4 : (4 : S) = 0)
    (k : ℕ) (q : D16Triple) {γ : S}
    (hγ : γ ∈ idealZPow 𝔫 ((k : ℤ) - (8 + d16Weight q))) :
    ((2 : S) * γ) • (d16VAlg S * d16MonW2 S q) ∈ d16Xi 𝔫 (k + 1) := by
  have kill2 : ∀ X : MonoidAlgebra S PresentedD16, ((2 : S) * γ) • ((2 : S) • X) = 0 := fun X ↦ by
    rw [smul_smul, show ((2 : S) * γ) * 2 = ((2 : S) * 2) * γ by ring,
      two_mul_two_eq_zero h4, zero_mul, zero_smul]
  rcases q with ⟨s, t, i⟩
  fin_cases s <;> fin_cases t <;> fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] at hγ ⊢
  · rw [show d16VAlg S * d16MonW2 S (0, 0, 0) = d16MonW2 S (0, 1, 0) by
      simp [d16MonW2, d16Monomial_def]]; exact xi_tr hγ (by decide)
  · rw [show d16VAlg S * d16MonW2 S (0, 0, 1) = d16MonW2 S (0, 1, 1) by
      simp [d16MonW2, d16Monomial_def, mul_assoc]]; exact xi_tr hγ (by decide)
  · rw [v_mul_true_010 h4, kill2]; exact zero_mem _
  · rw [v_mul_true_011 h4, kill2]; exact zero_mem _
  · rw [v_mul_true_100, smul_add, smul_add, smul_add, smul_add]
    exact add_mem (add_mem (add_mem (add_mem (xi_tr hγ (by decide)) (xi_tr hγ (by decide)))
      (xi_tr hγ (by decide))) (xi_tr hγ (by decide))) (xi_tr hγ (by decide))
  · rw [v_mul_true_101 h4, smul_add, smul_add, smul_add, smul_add, kill2, kill2, kill2, kill2,
      add_zero, add_zero, add_zero, add_zero]; exact xi_tr hγ (by decide)
  · rw [v_mul_true_110 h4, smul_sub, smul_sub, smul_add, smul_add, kill2, kill2, kill2,
      add_zero, add_zero, zero_sub]; exact sub_mem (neg_mem (xi_tr hγ (by decide)))
      (xi_tr hγ (by decide))
  · rw [v_mul_true_111 h4, smul_add, smul_add, smul_add, smul_add, kill2, kill2, kill2, kill2,
      kill2]; simp

private lemma d16VAlg_mul_mem_d16Xi_succ {𝔫 : Ideal S} (h2 : (2 : S) ∈ 𝔫) (h4 : (4 : S) = 0)
    (k : ℕ) {A : MonoidAlgebra S PresentedD16} (hA : A ∈ d16Xi 𝔫 k) :
    d16VAlg S * A ∈ d16Xi 𝔫 (k + 1) := by
  suffices hle : d16Xi 𝔫 k ≤ (d16Xi 𝔫 (k + 1)).comap (LinearMap.mulLeft S (d16VAlg S)) from hle hA
  rw [d16Xi_eq_iSup]; refine iSup_le fun ⟨b, q⟩ ↦ ?_
  cases b
  · rw [d16Summand_false]; rintro _ ⟨α, hα, rfl⟩
    rw [SetLike.mem_coe] at hα
    rw [Submodule.mem_comap, LinearMap.mulLeft_apply, LinearMap.toSpanSingleton_apply,
      mul_smul_comm]
    exact d16VAlg_mul_false_mem_d16Xi_succ h2 h4 k q hα
  · rw [d16Summand_true]; rintro _ ⟨c, hc, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_sup] at hc
    obtain ⟨β, hβ, v, hv, rfl⟩ := hc
    have hβ' : β ∈ idealZPow 𝔫 ((k : ℤ) - (4 + d16Weight q)) := by
      simpa [show (k : ℤ) - 4 - d16Weight q = (k : ℤ) - (4 + d16Weight q) by omega] using hβ
    rw [Submodule.mem_comap, LinearMap.mulLeft_apply, LinearMap.toSpanSingleton_apply,
      mul_smul_comm, add_smul]
    refine add_mem (d16VAlg_mul_true_left_mem_d16Xi_succ h2 h4 k q hβ') ?_
    refine Submodule.mul_induction_on hv (fun a ha γ hγ ↦ ?_) (fun _ _ hx hy ↦ ?_)
    · obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
      have hrγ : r * γ ∈ idealZPow 𝔫 ((k : ℤ) - (8 + d16Weight q)) := by
        simpa [show (k : ℤ) - 8 - d16Weight q = (k : ℤ) - (8 + d16Weight q) by omega] using
          Ideal.mul_mem_left _ r hγ
      rw [show (2 : S) * r * γ = (2 : S) * (r * γ) by ring]
      exact d16VAlg_mul_true_right_mem_d16Xi_succ h4 k q hrγ
    · rw [add_smul]; exact add_mem hx hy

private lemma relAugIdeal_mul_mem_d16Xi_succ {𝔫 : Ideal S} (h2 : (2 : S) ∈ 𝔫) (h4 : (4 : S) = 0) :
    ∀ {x : MonoidAlgebra S PresentedD16}, x ∈ relAugIdeal PresentedD16 𝔫 →
      ∀ (k : ℕ) {A : MonoidAlgebra S PresentedD16}, A ∈ d16Xi 𝔫 k → x * A ∈ d16Xi 𝔫 (k + 1) := by
  let P : Submodule S (MonoidAlgebra S PresentedD16) :=
    { carrier := {x | ∀ (k : ℕ) {A : MonoidAlgebra S PresentedD16},
        A ∈ d16Xi 𝔫 k → x * A ∈ d16Xi 𝔫 (k + 1)}
      zero_mem' := fun _ _ _ ↦ by rw [zero_mul]; exact zero_mem _
      add_mem' := fun {x y} hx hy k {A} hA ↦ by rw [add_mul]; exact add_mem (hx k hA) (hy k hA)
      smul_mem' := fun c {x} hx k {A} hA ↦ by
        rw [smul_mul_assoc]; exact Submodule.smul_mem _ c (hx k hA) }
  have hmul_gen : ∀ {g₁ g₂ : PresentedD16},
      MonoidAlgebra.single g₁ (1 : S) - 1 ∈ P → MonoidAlgebra.single g₂ (1 : S) - 1 ∈ P →
        MonoidAlgebra.single (g₁ * g₂) (1 : S) - 1 ∈ P := by
    intro g₁ g₂ hg₁ hg₂ k A hA
    have hid : MonoidAlgebra.single (g₁ * g₂) (1 : S) - 1 =
        (MonoidAlgebra.single g₁ 1 - 1) * (MonoidAlgebra.single g₂ 1 - 1) +
          (MonoidAlgebra.single g₁ 1 - 1) + (MonoidAlgebra.single g₂ 1 - 1) := by
      rw [sub_mul, one_mul, mul_sub, mul_one, MonoidAlgebra.single_mul_single, one_mul]; abel
    rw [hid, add_mul, add_mul, mul_assoc]; have h₂A := hg₂ k hA
    exact add_mem (add_mem (d16Xi_succ_le 𝔫 (k + 1) (hg₁ (k + 1) h₂A)) (hg₁ k hA)) h₂A
  have hpow_gen : ∀ {g : PresentedD16}, MonoidAlgebra.single g (1 : S) - 1 ∈ P →
      ∀ m : ℕ, MonoidAlgebra.single (g ^ m) (1 : S) - 1 ∈ P := by
    intro g hg m; induction m with
    | zero => rw [pow_zero, ← MonoidAlgebra.one_def, sub_self]; exact zero_mem P
    | succ m ih => rw [pow_succ]; exact hmul_gen ih hg
  have hU_P : MonoidAlgebra.single d16U (1 : S) - 1 ∈ P :=
    fun k _ hA ↦ d16UAlg_mul_mem_d16Xi_succ h2 h4 k hA
  have hV_P : MonoidAlgebra.single d16V (1 : S) - 1 ∈ P :=
    fun k _ hA ↦ d16VAlg_mul_mem_d16Xi_succ h2 h4 k hA
  have hW_P : MonoidAlgebra.single d16W (1 : S) - 1 ∈ P := by
    rw [show d16W = d16V * d16U * d16V * d16U by
      simpa [paperComm_def, d16U_inv, d16V_inv, mul_assoc] using d16_comm_vu.symm]
    exact hmul_gen (hmul_gen (hmul_gen hV_P hU_P) hV_P) hU_P
  have hall_g : ∀ g : PresentedD16, MonoidAlgebra.single g (1 : S) - 1 ∈ P := fun g ↦ by
    obtain ⟨⟨s, t, r⟩, rfl⟩ := d16ProdEquiv.surjective g; rw [d16ProdEquiv_apply]
    exact hmul_gen (hmul_gen (hpow_gen hU_P s) (hpow_gen hV_P t)) (hpow_gen hW_P r)
  have hle : (relAugIdeal PresentedD16 𝔫).restrictScalars S ≤ P := by
    rw [relAugIdeal_eq_sup PresentedD16 𝔫]; refine sup_le ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩ _ _ hA
      rw [Algebra.linearMap_apply, ← Algebra.smul_def]; exact smul_mem_d16Xi_succ hs hA
    · intro x hx; rw [Submodule.restrictScalars_mem] at hx
      have hdecomp := sub_algebraMap_augmentation_eq_sum x
      rw [mem_augIdeal_iff.mp hx, map_zero, sub_zero, Finsupp.sum] at hdecomp
      rw [hdecomp]; refine sum_mem fun g _ ↦ ?_
      rw [← Algebra.smul_def]; exact Submodule.smul_mem P (x.coeff g) (hall_g g)
  intro x hx k _ hA; exact hle ((Submodule.restrictScalars_mem S _ x).mpr hx) k hA

private lemma relAugIdeal_pow_le_d16Xi {𝔫 : Ideal S} (h2 : (2 : S) ∈ 𝔫) (h4 : (4 : S) = 0)
    (k : ℕ) : (relAugIdeal PresentedD16 𝔫 ^ k).restrictScalars S ≤ d16Xi 𝔫 k := by
  induction k with
  | zero => rw [d16Xi_zero]; exact le_top
  | succ k ih =>
    cases k with
    | zero =>
      intro z hz; rw [Submodule.restrictScalars_mem, Submodule.pow_one] at hz
      have h1 : (1 : MonoidAlgebra S PresentedD16) ∈ d16Xi 𝔫 0 := by
        rw [d16Xi_zero]; exact Submodule.mem_top
      have hz1 := relAugIdeal_mul_mem_d16Xi_succ h2 h4 hz 0 h1
      rwa [mul_one] at hz1
    | succ m =>
      intro z hz
      rw [Submodule.restrictScalars_mem,
        (relAugIdeal PresentedD16 𝔫).pow_succ' m.succ_ne_zero] at hz
      refine Submodule.mul_induction_on hz (fun _ hx A hA ↦ ?_) (fun _ _ hu hv ↦ add_mem hu hv)
      exact relAugIdeal_mul_mem_d16Xi_succ h2 h4 hx (m + 1)
        (ih ((Submodule.restrictScalars_mem S _ A).mpr hA))

/-- Indexed direct-sum decomposition of $\Delta(S D_{16} : \mathfrak{n})^k$ into the $16$
summands `d16Summand 𝔫 k idx` when $2 \in \mathfrak{n}$ and $4S = 0$. -/
theorem relAugIdeal_pow_presentedD16_eq_iSup (𝔫 : Ideal S) (h2 : (2 : S) ∈ 𝔫) (h4 : (4 : S) = 0)
    (k : ℕ) : (relAugIdeal PresentedD16 𝔫 ^ k).restrictScalars S =
      ⨆ idx : Bool × D16Triple, d16Summand 𝔫 k idx := by
  rw [← d16Xi_eq_iSup]
  exact le_antisymm (relAugIdeal_pow_le_d16Xi h2 h4 k) (d16Xi_le_relAugIdeal_pow 𝔫 h4 k)

/-- Direct-sum decomposition of $\Delta(S D_{16} : \mathfrak{n})^k$ over a commutative ring $S$
with $2 \in \mathfrak{n}$ and $4S = 0$:
$$
\Delta(S D_{16} : \mathfrak{n})^k =
  \bigoplus_{Q \in \mathscr{B}} \mathfrak{n}^{k - \omega(Q)} Q \oplus
  \bigoplus_{Q \in \mathscr{B}}
    (\mathfrak{n}^{k - 4 - \omega(Q)} + 2 \mathfrak{n}^{k - 8 - \omega(Q)}) Q W^2.
$$ -/
theorem relAugIdeal_pow_presentedD16_eq_sup (𝔫 : Ideal S) (h2 : (2 : S) ∈ 𝔫) (h4 : (4 : S) = 0)
    (k : ℕ) :
    (relAugIdeal PresentedD16 𝔫 ^ k).restrictScalars S =
      (⨆ q : D16Triple, Submodule.map
        (LinearMap.toSpanSingleton S (MonoidAlgebra S PresentedD16) (d16Monomial S q))
        (idealZPow 𝔫 ((k : ℤ) - d16Weight q))) ⊔
      (⨆ q : D16Triple, Submodule.map
        (LinearMap.toSpanSingleton S (MonoidAlgebra S PresentedD16)
          (d16Monomial S q * d16WAlg S ^ 2))
        (idealZPow 𝔫 ((k : ℤ) - 4 - d16Weight q) ⊔
          Ideal.span {(2 : S)} * idealZPow 𝔫 ((k : ℤ) - 8 - d16Weight q))) := by
  rw [relAugIdeal_pow_presentedD16_eq_iSup 𝔫 h2 h4 k, iSup_d16Summand_eq_sup]

/-- Concise coordinate criterion for membership in $\Delta(S D_{16} : \mathfrak{n})^k$ via
`d16CoeffIdeal` when $2 \in \mathfrak{n}$ and $4S = 0$. -/
theorem mem_relAugIdeal_pow_presentedD16_iff_d16CoeffIdeal (𝔫 : Ideal S) (h2 : (2 : S) ∈ 𝔫)
    (h4 : (4 : S) = 0) (k : ℕ) (x : MonoidAlgebra S PresentedD16) :
    x ∈ relAugIdeal PresentedD16 𝔫 ^ k ↔
      ∀ idx : Bool × D16Triple, (d16Basis S).repr x idx ∈ d16CoeffIdeal 𝔫 k idx := by
  have heq : (relAugIdeal PresentedD16 𝔫 ^ k).restrictScalars S = d16Xi 𝔫 k :=
    le_antisymm (relAugIdeal_pow_le_d16Xi h2 h4 k) (d16Xi_le_relAugIdeal_pow 𝔫 h4 k)
  rw [← Submodule.restrictScalars_mem S, heq, mem_d16Xi_iff]

/-- Coordinate characterization of membership in $\Delta(S D_{16} : \mathfrak{n})^k$ with respect
to `d16Basis` when $2 \in \mathfrak{n}$ and $4S = 0$. -/
theorem mem_relAugIdeal_pow_presentedD16_iff (𝔫 : Ideal S) (h2 : (2 : S) ∈ 𝔫)
    (h4 : (4 : S) = 0) (k : ℕ) (x : MonoidAlgebra S PresentedD16) :
    x ∈ relAugIdeal PresentedD16 𝔫 ^ k ↔
      (∀ q : D16Triple,
        (d16Basis S).repr x (false, q) ∈ idealZPow 𝔫 ((k : ℤ) - d16Weight q)) ∧
      (∀ q : D16Triple,
        (d16Basis S).repr x (true, q) ∈
          idealZPow 𝔫 ((k : ℤ) - 4 - d16Weight q) ⊔
            Ideal.span {(2 : S)} * idealZPow 𝔫 ((k : ℤ) - 8 - d16Weight q)) := by
  rw [mem_relAugIdeal_pow_presentedD16_iff_d16CoeffIdeal 𝔫 h2 h4 k x]
  refine ⟨fun h ↦ ⟨fun q ↦ h (false, q), fun q ↦ h (true, q)⟩, fun ⟨hf, ht⟩ ⟨b, q⟩ ↦ ?_⟩
  cases b; exacts [hf q, ht q]

/-- Over a commutative ring $S$ with $2 \in \mathfrak{n}$ and $4S = 0$, the element $2 W$ lies in
$\Delta(S D_{16} : \mathfrak{n})^4$ if and only if $2 \in \mathfrak{n}^2$. -/
theorem two_mul_d16WAlg_mem_relAugIdeal_pow_four_iff (𝔫 : Ideal S) (h2 : (2 : S) ∈ 𝔫)
    (h4 : (4 : S) = 0) :
    2 * d16WAlg S ∈ relAugIdeal PresentedD16 𝔫 ^ 4 ↔ (2 : S) ∈ 𝔫 ^ 2 := by
  have hw_eq : 2 * d16WAlg S = (2 : S) • d16Basis S (false, (0, 0, 1)) := by
    rw [← two_smul_eq_two_mul, d16Basis_false, d16Monomial_def]; simp
  rw [hw_eq, mem_relAugIdeal_pow_presentedD16_iff 𝔫 h2 h4 4]
  have hexp : ((4 : ℕ) : ℤ) - d16Weight (0, 0, 1) = ((2 : ℕ) : ℤ) := by simp [d16Weight_def]
  constructor
  · rintro ⟨hf, _⟩; have h001 := hf (0, 0, 1)
    rw [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_eq_same, hexp, idealZPow_natCast] at h001
    exact h001
  · intro h2sq; refine ⟨fun q ↦ ?_, fun q ↦ ?_⟩
    · classical
      rw [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
      by_cases hq : q = (0, 0, 1)
      · subst hq; rwa [Finsupp.single_eq_same, hexp, idealZPow_natCast]
      · rw [Finsupp.single_eq_of_ne (fun h ↦ hq (Prod.mk.inj h).2)]; exact zero_mem _
    · classical
      rw [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.single_eq_of_ne (by simp)]; exact zero_mem _

/-- Scalar-action form of `two_mul_d16WAlg_mem_relAugIdeal_pow_four_iff`. -/
theorem two_smul_d16WAlg_mem_relAugIdeal_pow_four_iff (𝔫 : Ideal S) (h2 : (2 : S) ∈ 𝔫)
    (h4 : (4 : S) = 0) :
    (2 : S) • d16WAlg S ∈ relAugIdeal PresentedD16 𝔫 ^ 4 ↔ (2 : S) ∈ 𝔫 ^ 2 := by
  rw [two_smul_eq_two_mul]; exact two_mul_d16WAlg_mem_relAugIdeal_pow_four_iff 𝔫 h2 h4

/-- Concrete non-vacuity check on $S = \mathbb{Z}/4\mathbb{Z}$ with maximal ideal
$\mathfrak{n} = (2)$: $2 W \notin \Delta((\mathbb{Z}/4\mathbb{Z})[D_{16}] : (2))^4$. -/
theorem two_mul_d16WAlg_zmod4_notMem_pow_four :
    2 * d16WAlg (ZMod 4) ∉ relAugIdeal PresentedD16 (Ideal.span {(2 : ZMod 4)}) ^ 4 := by
  rw [two_mul_d16WAlg_mem_relAugIdeal_pow_four_iff (Ideal.span {(2 : ZMod 4)})
    (Ideal.mem_span_singleton_self _) rfl]
  intro hmem
  rw [sq, Ideal.span_singleton_mul_span_singleton,
    show (2 : ZMod 4) * 2 = 0 by decide, Ideal.span_singleton_eq_bot.mpr rfl,
    Submodule.mem_bot] at hmem
  exact absurd hmem (by decide)

end MainTheorem

end Papers.arxiv_2508_14169
