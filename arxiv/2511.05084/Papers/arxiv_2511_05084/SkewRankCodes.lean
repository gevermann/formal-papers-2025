module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Gómez-Torrecillas, F. J. Lobillo,
   Gabriel Navarro, Paolo Santonastaso, "Adjoint and duality for rank-metric codes in a skew
   polynomial framework", arXiv:2511.05084 (v1), https://arxiv.org/abs/2511.05084. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05084.SkewQuotient
public import Papers.arxiv_2511_05084.RankMetricBasics
public import Papers.arxiv_2511_05084.IdealisersAndCentres
public import PaperLib.Algebra.OreExtension.Factorization
public import Mathlib.RingTheory.Trace.Defs

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Trace.Basic

/-!
# Skew-Polynomial Rank-Metric Code Constructions and the `rgcd`-Rank Bridge

This module formalizes the definitions and basic structural properties of the two general
families of rank-metric codes inside `SkewQuotRing σ F_poly` studied in Subsection 5.2 of
`arXiv:2511.05084v1`:

1. **Sheekey's skew-polynomial codes** $S_{n,s,k}(\eta, \rho, F)$ (`sheekeyCode`) over
   $\mathbb{K} = \mathrm{Fix}(\rho) \cap \mathbb{F}_q$ (`fixSubfield`).
2. **Lobillo--Santonastaso--Sheekey (LSS) codes** $D_{n,s,k}(\gamma, F)$ (`lssCode`) over
   $\mathbb{F}_q$ using the index-2 intermediate field $\mathbb{F}_{q^{n/2}}$ (`midSubfield`).
3. **Rank-`rgcd` bridge**: relating the matrix rank of `M_RF (quotMk f g)` to the degree of
   `rgcd g (centralSkewPoly σ F_poly)` via the left ideal `R_F * a` and
   `TauCeti.OreExtension.finrank_quotient_span_singleton`.

## Main declarations

* `Papers.«arxiv-2511.05084».fixSubfield`, `Papers.«arxiv-2511.05084».sheekeyCode`,
  `Papers.«arxiv-2511.05084».mem_sheekeyCode_iff`, `Papers.«arxiv-2511.05084».card_sheekeyCode`.
* `Papers.«arxiv-2511.05084».midSubfield`, `Papers.«arxiv-2511.05084».finrank_midSubfield_right`,
  `Papers.«arxiv-2511.05084».norm_mem_midSubfield_eq_sq`, `Papers.«arxiv-2511.05084».lssCode`,
  `Papers.«arxiv-2511.05084».mem_lssCode_iff`, `Papers.«arxiv-2511.05084».card_lssCode`.
* `Papers.«arxiv-2511.05084».natDegree_rgcd_eq_mul_sub_rank`.

## Source correspondence

Formalizes the definitions in equations `(eq:johncodes)` and `(eq:finiteextensiontrombzhou)`
(Subsection 5.2) of `newmain.tex` (`arXiv:2511.05084v1`),
together with the `rgcd` rank bridge used to prove Theorems 5.5 and 5.6.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_05084

open TauCeti.OreExtension
open scoped Matrix

/-! ### 1. Fixed subfield `K = Fix(ρ) ∩ F` and Sheekey's codes `S_{n,s,k}(η, ρ, F)` -/

section SheekeyCodeDefs

/-- The subfield $\mathbb{K} = \mathrm{Fix}(\rho) \cap F$ of elements in $F$ fixed by
$\rho \in \mathrm{Aut}(L)$. -/
def fixSubfield (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]
    (ρ : L ≃+* L) : Subfield F where
  carrier := { c : F | ρ (algebraMap F L c) = algebraMap F L c }
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' ha hb := by simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢; rw [ha, hb]
  neg_mem' ha := by simp only [Set.mem_ofPred_eq, map_neg] at ha ⊢; rw [ha]
  mul_mem' ha hb := by simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢; rw [ha, hb]
  inv_mem' _ ha := by simp only [Set.mem_ofPred_eq, map_inv₀] at ha ⊢; rw [ha]

@[simp]
lemma mem_fixSubfield_iff {F L : Type*} [Field F] [Field L] [Algebra F L]
    (ρ : L ≃+* L) (c : F) :
    c ∈ fixSubfield F ρ ↔ ρ (algebraMap F L c) = algebraMap F L c :=
  Iff.rfl

/-- Algebra structure of `fixSubfield F ρ` on `L`. -/
@[instance_reducible]
def fixSubfieldAlgebraL (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]
    (ρ : L ≃+* L) : Algebra (fixSubfield F ρ) L :=
  RingHom.toAlgebra ((algebraMap F L).comp (fixSubfield F ρ).subtype)

/-- Algebra structure of `fixSubfield F ρ` on `SkewQuotRing σ F_poly`. -/
@[instance_reducible]
def fixSubfieldAlgebraQuot {F L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) (F_poly : Polynomial F) (ρ : L ≃+* L) :
    Algebra (fixSubfield F ρ) (SkewQuotRing σ F_poly) :=
  Algebra.compHom (SkewQuotRing σ F_poly) (fixSubfield F ρ).subtype

/-- `fixSubfield F ρ`-algebra automorphism of `L` given by `ρ`. -/
def fixSubfieldAlgEquiv (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]
    (ρ : L ≃+* L) :
    let _ := fixSubfieldAlgebraL F ρ
    L ≃ₐ[fixSubfield F ρ] L :=
  let _ := fixSubfieldAlgebraL F ρ
  { __ := ρ
    commutes' := fun c ↦ c.2 }

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- **Sheekey's skew-polynomial rank-metric code** $S_{n,s,k}(\eta, \rho, F) \subseteq R_F$:
$$S_{n,s,k}(\eta,\rho,F) = \left\{ a_0 + \sum_{i=1}^{sk-1} a_i x^i + \eta \rho(a_0) x^{ks}
  + R F(x^n) \colon a_i \in L \right\}.$$ -/
def sheekeyCode (σ : L ≃ₐ[F] L) (F_poly : Polynomial F) (k : ℕ) (η : L) (ρ : L ≃+* L) :
    AddSubgroup (SkewQuotRing σ F_poly) where
  carrier := { z : SkewQuotRing σ F_poly |
    ∃ a : ℕ → L, z = quotMk (centralSkewPoly σ F_poly)
      (C (a 0) +
        (∑ i ∈ Finset.Ico 1 (F_poly.natDegree * k), C (a i) * (X : SkewRing σ) ^ i) +
        C (η * ρ (a 0)) * (X : SkewRing σ) ^ (F_poly.natDegree * k)) }
  zero_mem' := ⟨fun _ ↦ 0, by
    have hC0 : (C (0 : L) : SkewRing σ) = 0 := map_zero _
    simp only [map_zero, mul_zero, hC0, zero_mul, Finset.sum_const_zero, add_zero]⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨fun i ↦ a i + b i, ?_⟩
    rw [← map_add]
    congr 1
    simp only [map_add, add_mul, Finset.sum_add_distrib, mul_add]
    abel
  neg_mem' := by
    rintro _ ⟨a, rfl⟩
    refine ⟨fun i ↦ -a i, ?_⟩
    rw [← map_neg]
    congr 1
    simp only [map_neg, mul_neg, neg_mul, Finset.sum_neg_distrib]
    abel

theorem mem_sheekeyCode_def (σ : L ≃ₐ[F] L) (F_poly : Polynomial F) (k : ℕ) (η : L)
    (ρ : L ≃+* L) (z : SkewQuotRing σ F_poly) :
    z ∈ sheekeyCode σ F_poly k η ρ ↔
      ∃ a : ℕ → L, z = quotMk (centralSkewPoly σ F_poly)
        (C (a 0) +
          (∑ i ∈ Finset.Ico 1 (F_poly.natDegree * k), C (a i) * (X : SkewRing σ) ^ i) +
          C (η * ρ (a 0)) * (X : SkewRing σ) ^ (F_poly.natDegree * k)) :=
  Iff.rfl

/-- Canonical vector representation of elements of `sheekeyCode` from `Fin (s * k) → L`. -/
def sheekeyVecToQuot {σ : L ≃ₐ[F] L} (F_poly : Polynomial F) (k : ℕ) (η : L) (ρ : L ≃+* L)
    (v : Fin (F_poly.natDegree * k) → L) : SkewQuotRing σ F_poly :=
  let a : ℕ → L := fun i ↦ if h : i < F_poly.natDegree * k then v ⟨i, h⟩ else 0
  quotMk (centralSkewPoly σ F_poly)
    (C (a 0) +
      (∑ i ∈ Finset.Ico 1 (F_poly.natDegree * k), C (a i) * (X : SkewRing σ) ^ i) +
      C (η * ρ (a 0)) * (X : SkewRing σ) ^ (F_poly.natDegree * k))

private lemma sheekeyVecToQuot_eq_sum_baseHom {σ : L ≃ₐ[F] L} (F_poly : Polynomial F)
    {k : ℕ} (η : L) (ρ : L ≃+* L) (hk : 0 < F_poly.natDegree * k)
    (v : Fin (F_poly.natDegree * k) → L) :
    sheekeyVecToQuot (σ := σ) F_poly k η ρ v =
      (∑ i : Fin (F_poly.natDegree * k),
        baseHom (centralSkewPoly σ F_poly) (v i) *
          gen (centralSkewPoly σ F_poly) ^ (i : ℕ)) +
      baseHom (centralSkewPoly σ F_poly) (η * ρ (v ⟨0, hk⟩)) *
        gen (centralSkewPoly σ F_poly) ^ (F_poly.natDegree * k) := by
  let f := centralSkewPoly σ F_poly
  let m := F_poly.natDegree * k
  let a : ℕ → L := fun i ↦ if h : i < m then v ⟨i, h⟩ else 0
  change quotMk f (C (a 0) + (∑ i ∈ Finset.Ico 1 m, C (a i) * (X : SkewRing σ) ^ i) +
    C (η * ρ (a 0)) * (X : SkewRing σ) ^ m) = _
  rw [map_add, map_add, map_sum, quotMk_C, map_mul, map_pow, quotMk_C, quotMk_X]
  have ha0 : a 0 = v ⟨0, hk⟩ := by simp only [a, m, hk, ↓reduceDIte]
  rw [ha0]
  congr 1
  have hfin : ∑ i : Fin m, baseHom f (v i) * gen f ^ (i : ℕ) =
      ∑ i ∈ Finset.range m, baseHom f (a i) * gen f ^ i := by
    calc ∑ i : Fin m, baseHom f (v i) * gen f ^ (i : ℕ)
        = ∑ i : Fin m, baseHom f (a i.1) * gen f ^ (i : ℕ) :=
          Finset.sum_congr rfl fun i _ ↦ by simp [a, i.isLt]
      _ = ∑ i ∈ Finset.range m, baseHom f (a i) * gen f ^ i :=
          Fin.sum_univ_eq_sum_range (fun i ↦ baseHom f (a i) * gen f ^ i) m
  have hsplit0 : Finset.range m = insert 0 (Finset.Ico 1 m) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; dsimp [m] at *; omega
  rw [hfin, hsplit0, Finset.sum_insert (by simp), pow_zero, mul_one, ha0]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, quotMk_C, quotMk_X]

theorem sheekeyVecToQuot_mem {σ : L ≃ₐ[F] L} (F_poly : Polynomial F) (k : ℕ) (η : L)
    (ρ : L ≃+* L) (v : Fin (F_poly.natDegree * k) → L) :
    sheekeyVecToQuot (σ := σ) F_poly k η ρ v ∈ sheekeyCode σ F_poly k η ρ :=
  ⟨fun i ↦ if h : i < F_poly.natDegree * k then v ⟨i, h⟩ else 0, rfl⟩

theorem mem_sheekeyCode_iff [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    {k : ℕ} (hk0 : 0 < k) (hk : k < Module.finrank F L) (η : L) (ρ : L ≃+* L)
    (z : SkewQuotRing σ F_poly) :
    z ∈ sheekeyCode σ F_poly k η ρ ↔
      quotCoeff hσ hF_monic z (F_poly.natDegree * k) =
        η * ρ (quotCoeff hσ hF_monic z 0) ∧
      ∀ i, F_poly.natDegree * k < i → quotCoeff hσ hF_monic z i = 0 := by
  let f := centralSkewPoly σ F_poly
  let n := Module.finrank F L
  let s := F_poly.natDegree
  have hs0 : 0 < s := by
    have hpos := centralSkewPoly_natDegree_pos σ hF_monic hF_irred
    rw [centralSkewPoly_natDegree σ hF_monic] at hpos
    exact Nat.pos_of_mul_pos_left hpos
  have hsk_pos : 0 < s * k := Nat.mul_pos hs0 hk0
  have hsk_lt : s * k < n * s := by rw [mul_comm s k]; exact Nat.mul_lt_mul_of_pos_right hk hs0
  have hsplit0 : Finset.range (s * k) = insert 0 (Finset.Ico 1 (s * k)) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hcoeff_of_vec : ∀ (a : ℕ → L) (i : ℕ), i < n * s →
      quotCoeff hσ hF_monic (quotMk f (C (a 0) +
        (∑ j ∈ Finset.Ico 1 (s * k), C (a j) * (X : SkewRing σ) ^ j) +
        C (η * ρ (a 0)) * (X : SkewRing σ) ^ (s * k))) i =
        if i < s * k then a i else if i = s * k then η * ρ (a 0) else 0 := by
    intro a i hi
    let c : ℕ → L := fun j ↦ if j < s * k then a j else if j = s * k then η * ρ (a 0) else 0
    have heq : quotMk f (C (a 0) + (∑ j ∈ Finset.Ico 1 (s * k), C (a j) * (X : SkewRing σ) ^ j) +
        C (η * ρ (a 0)) * (X : SkewRing σ) ^ (s * k)) =
        ∑ j ∈ Finset.range (n * s), baseHom f (c j) * gen f ^ j := by
      rw [map_add, map_add, map_sum, quotMk_C, map_mul, map_pow, quotMk_C, quotMk_X]
      have hsplit : Finset.range (n * s) = insert (s * k) (Finset.range (s * k)) ∪
          Finset.Ico (s * k + 1) (n * s) := by
        ext j; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_range, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (insert (s * k) (Finset.range (s * k)))
          (Finset.Ico (s * k + 1) (n * s)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_insert, Finset.mem_range] at hj1
        have := (Finset.mem_Ico.mp hj2).1
        omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert (by simp)]
      have hzero : ∑ j ∈ Finset.Ico (s * k + 1) (n * s), baseHom f (c j) * gen f ^ j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hjgt : s * k < j := (Finset.mem_Ico.mp hj).1
          simp only [c, show ¬ j < s * k by omega, ↓reduceIte, show j ≠ s * k by omega, map_zero,
            zero_mul]
      rw [hzero, add_zero, show c (s * k) = η * ρ (a 0) by simp [c]]
      rw [hsplit0, Finset.sum_insert (by simp)]
      have hc0 : c 0 = a 0 := by simp [c, hsk_pos]
      have hsum_ico : ∑ j ∈ Finset.Ico 1 (s * k), baseHom f (c j) * gen f ^ j =
          ∑ j ∈ Finset.Ico 1 (s * k), quotMk f (C (a j) * (X : SkewRing σ) ^ j) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjlt := (Finset.mem_Ico.mp hj).2
        simp only [c, hjlt, ↓reduceIte, map_mul, map_pow, quotMk_C, quotMk_X]
      rw [hc0, pow_zero, mul_one, hsum_ico]
      abel
    rw [heq]
    exact quotCoeff_sum_baseHom_mul_gen_pow hσ hF_monic c hi
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨?_, fun i hi ↦ ?_⟩
    · rw [hcoeff_of_vec a (s * k) hsk_lt, hcoeff_of_vec a 0 (Nat.zero_lt_of_lt hsk_lt)]
      simp [hsk_pos]
    · change s * k < i at hi
      by_cases hins : i < n * s
      · have h1 : ¬ i < s * k := by omega
        have h2 : i ≠ s * k := by omega
        rw [hcoeff_of_vec a i hins, ite_eq_right (fun h ↦ (h1 h).elim),
          ite_eq_right (fun h ↦ (h2 h).elim)]
      · exact quotCoeff_eq_zero_of_le hσ hF_monic hF_irred _ (not_lt.mp hins)
  · rintro ⟨hsk_eq, htail⟩
    refine ⟨fun i ↦ quotCoeff hσ hF_monic z i, ?_⟩
    have hz_eq := eq_sum_baseHom_mul_gen_pow hσ hF_monic hF_irred z
    conv_lhs => rw [hz_eq]
    rw [map_add, map_add, map_sum, quotMk_C, map_mul, map_pow, quotMk_C, quotMk_X, ← hsk_eq]
    have hsplit : Finset.range (n * s) = insert (s * k) (Finset.range (s * k)) ∪
        Finset.Ico (s * k + 1) (n * s) := by
      ext j; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_range, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (insert (s * k) (Finset.range (s * k)))
        (Finset.Ico (s * k + 1) (n * s)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_insert, Finset.mem_range] at hj1
      have := (Finset.mem_Ico.mp hj2).1
      omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert (by simp)]
    have hzero : ∑ j ∈ Finset.Ico (s * k + 1) (n * s),
        baseHom f (quotCoeff hσ hF_monic z j) * gen f ^ j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [htail j (Finset.mem_Ico.mp hj).1, map_zero, zero_mul]
    rw [hzero, add_zero, hsplit0, Finset.sum_insert (by simp), pow_zero, mul_one]
    have hsum_ico : ∑ j ∈ Finset.Ico 1 (s * k),
        quotMk f (C (quotCoeff hσ hF_monic z j) * (X : SkewRing σ) ^ j) =
        ∑ j ∈ Finset.Ico 1 (s * k), baseHom f (quotCoeff hσ hF_monic z j) * gen f ^ j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, map_pow, quotMk_C, quotMk_X]
    rw [hsum_ico]
    abel

/-- `fixSubfield F ρ`-module structure on `sheekeyCode σ F_poly k η ρ`. -/
@[instance_reducible]
def sheekeyCodeModule (σ : L ≃ₐ[F] L) (F_poly : Polynomial F) (k : ℕ) (η : L)
    (ρ : L ≃+* L) : Module (fixSubfield F ρ) (sheekeyCode σ F_poly k η ρ) :=
  let _ := fixSubfieldAlgebraQuot σ F_poly ρ
  { smul := fun c z ↦ ⟨c • z.1, by
      rcases z with ⟨z, a, rfl⟩
      refine ⟨fun i ↦ c • a i, ?_⟩
      change baseHom _ (algebraMap F L c.1) * quotMk _ _ = _
      rw [← quotMk_C, ← map_mul]
      congr 1
      simp only [mul_add, ← mul_assoc, ← C_mul, Finset.mul_sum]
      have hfix : ρ (algebraMap F L c.1) = algebraMap F L c.1 := c.2
      have hc_smul : ∀ x : L, c • x = algebraMap F L c.1 * x := fun x ↦
        Algebra.smul_def c.1 x
      simp only [hc_smul, ρ.map_mul, hfix]
      rw [mul_assoc, mul_left_comm (algebraMap F L c.1) η (ρ (a 0))]⟩
    one_smul := fun z ↦ Subtype.ext (one_smul _ z.1)
    mul_smul := fun a b z ↦ Subtype.ext (mul_smul a b z.1)
    smul_zero := fun a ↦ Subtype.ext (smul_zero a)
    smul_add := fun a z₁ z₂ ↦ Subtype.ext (smul_add a z₁.1 z₂.1)
    add_smul := fun a b z ↦ Subtype.ext (add_smul a b z.1)
    zero_smul := fun z ↦ Subtype.ext (zero_smul _ z.1) }

/-- `fixSubfield F ρ`-linear equivalence between `(Fin (s * k) → L)` and
`sheekeyCode σ F_poly k η ρ`. -/
def sheekeyLinearEquiv [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    {k : ℕ} (hk0 : 0 < k) (hk : k < Module.finrank F L) (η : L) (ρ : L ≃+* L) :
    let _ := sheekeyCodeModule σ F_poly k η ρ
    (Fin (F_poly.natDegree * k) → L) ≃ₗ[fixSubfield F ρ] sheekeyCode σ F_poly k η ρ :=
  let _ := fixSubfieldAlgebraQuot σ F_poly ρ
  let _ := sheekeyCodeModule σ F_poly k η ρ
  let K := fixSubfield F ρ
  let s := F_poly.natDegree
  have hs0 : 0 < s := by
    have hpos := centralSkewPoly_natDegree_pos σ hF_monic hF_irred
    rw [centralSkewPoly_natDegree σ hF_monic] at hpos
    exact Nat.pos_of_mul_pos_left hpos
  have hsk_pos : 0 < s * k := Nat.mul_pos hs0 hk0
  have hsk_lt : s * k < Module.finrank F L * s := by
    rw [mul_comm s k]; exact Nat.mul_lt_mul_of_pos_right hk hs0
  have hsplit0 : Finset.range (s * k) = insert 0 (Finset.Ico 1 (s * k)) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; dsimp [s] at *; omega
  let φ : (Fin (s * k) → L) →ₗ[K] sheekeyCode σ F_poly k η ρ :=
    { toFun := fun v ↦ ⟨sheekeyVecToQuot F_poly k η ρ v, sheekeyVecToQuot_mem F_poly k η ρ v⟩
      map_add' := fun u v ↦ Subtype.ext (by
        change sheekeyVecToQuot F_poly k η ρ (u + v) =
          sheekeyVecToQuot F_poly k η ρ u + sheekeyVecToQuot F_poly k η ρ v
        rw [sheekeyVecToQuot_eq_sum_baseHom F_poly η ρ hsk_pos,
          sheekeyVecToQuot_eq_sum_baseHom F_poly η ρ hsk_pos,
          sheekeyVecToQuot_eq_sum_baseHom F_poly η ρ hsk_pos]
        simp only [Pi.add_apply, ρ.map_add, mul_add, map_add, add_mul, Finset.sum_add_distrib]
        abel)
      map_smul' := fun c v ↦ Subtype.ext (by
        change sheekeyVecToQuot F_poly k η ρ (c • v) =
          baseHom (centralSkewPoly σ F_poly) (algebraMap F L c.1) *
            sheekeyVecToQuot F_poly k η ρ v
        rw [sheekeyVecToQuot_eq_sum_baseHom F_poly η ρ hsk_pos,
          sheekeyVecToQuot_eq_sum_baseHom F_poly η ρ hsk_pos,
          mul_add, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Pi.smul_apply, show c • v i = algebraMap F L c.1 * v i from
            Algebra.smul_def c.1 (v i), map_mul, mul_assoc]
        · have hfix : ρ (algebraMap F L c.1) = algebraMap F L c.1 := c.2
          rw [Pi.smul_apply, show c • v ⟨0, hsk_pos⟩ = algebraMap F L c.1 * v ⟨0, hsk_pos⟩ from
            Algebra.smul_def c.1 (v ⟨0, hsk_pos⟩), ρ.map_mul, hfix,
            ← mul_assoc, mul_comm η (algebraMap F L c.1), mul_assoc, map_mul, mul_assoc]) }
  have hcoeff_vec : ∀ (w : Fin (s * k) → L) (i : Fin (s * k)),
      quotCoeff hσ hF_monic (sheekeyVecToQuot (σ := σ) F_poly k η ρ w) i.1 = w i := by
    intro w i
    rw [sheekeyVecToQuot_eq_sum_baseHom F_poly η ρ hsk_pos]
    let cw : ℕ → L := fun j ↦ if hj : j < s * k then w ⟨j, hj⟩
      else if j = s * k then η * ρ (w ⟨0, hsk_pos⟩) else 0
    have heq_w : (∑ j : Fin (s * k), baseHom (centralSkewPoly σ F_poly) (w j) *
          gen (centralSkewPoly σ F_poly) ^ (j : ℕ)) +
        baseHom (centralSkewPoly σ F_poly) (η * ρ (w ⟨0, hsk_pos⟩)) *
          gen (centralSkewPoly σ F_poly) ^ (s * k) =
        ∑ j ∈ Finset.range (Module.finrank F L * s),
          baseHom (centralSkewPoly σ F_poly) (cw j) *
            gen (centralSkewPoly σ F_poly) ^ j := by
      have hsplit : Finset.range (Module.finrank F L * s) =
          insert (s * k) (Finset.range (s * k)) ∪
            Finset.Ico (s * k + 1) (Module.finrank F L * s) := by
        ext j; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_range, Finset.mem_Ico]
        dsimp [s] at *; omega
      have hdisj : Disjoint (insert (s * k) (Finset.range (s * k)))
          (Finset.Ico (s * k + 1) (Module.finrank F L * s)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_insert, Finset.mem_range] at hj1
        have := (Finset.mem_Ico.mp hj2).1
        dsimp [s] at *; omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert (by simp)]
      have hzero : ∑ j ∈ Finset.Ico (s * k + 1) (Module.finrank F L * s),
          baseHom (centralSkewPoly σ F_poly) (cw j) *
            gen (centralSkewPoly σ F_poly) ^ j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have := (Finset.mem_Ico.mp hj).1
          have hnlt : ¬ j < s * k := by dsimp [s] at *; omega
          have hne : j ≠ s * k := by dsimp [s] at *; omega
          dsimp only [cw]
          rw [dite_eq_right (fun h ↦ (hnlt h).elim), ite_eq_right (fun h ↦ (hne h).elim),
            map_zero, zero_mul]
      have hcw_sk : cw (s * k) = η * ρ (w ⟨0, hsk_pos⟩) := by simp [cw]
      have hsum_w : ∑ j ∈ Finset.range (s * k),
          baseHom (centralSkewPoly σ F_poly) (cw j) *
            gen (centralSkewPoly σ F_poly) ^ j =
          ∑ j : Fin (s * k), baseHom (centralSkewPoly σ F_poly) (w j) *
            gen (centralSkewPoly σ F_poly) ^ (j : ℕ) := by
        symm
        calc ∑ j : Fin (s * k), baseHom (centralSkewPoly σ F_poly) (w j) *
              gen (centralSkewPoly σ F_poly) ^ (j : ℕ)
            = ∑ j : Fin (s * k), baseHom (centralSkewPoly σ F_poly) (cw j.1) *
                gen (centralSkewPoly σ F_poly) ^ (j : ℕ) :=
              Finset.sum_congr rfl fun j _ ↦ by simp [cw, j.isLt]
          _ = ∑ j ∈ Finset.range (s * k), baseHom (centralSkewPoly σ F_poly) (cw j) *
                gen (centralSkewPoly σ F_poly) ^ j :=
              Fin.sum_univ_eq_sum_range
                (fun j ↦ baseHom (centralSkewPoly σ F_poly) (cw j) *
                  gen (centralSkewPoly σ F_poly) ^ j) (s * k)
      rw [hzero, add_zero, hcw_sk, hsum_w, add_comm]
    rw [heq_w, quotCoeff_sum_baseHom_mul_gen_pow hσ hF_monic cw (lt_trans i.isLt hsk_lt)]
    simp [cw, i.isLt]
  LinearEquiv.ofBijective φ
    ⟨fun u v huv ↦ by
      have huv1 : sheekeyVecToQuot (σ := σ) F_poly k η ρ u =
          sheekeyVecToQuot (σ := σ) F_poly k η ρ v := Subtype.ext_iff.mp huv
      ext i
      rw [← hcoeff_vec u i, ← hcoeff_vec v i, huv1],
    fun ⟨z, hz⟩ ↦ by
      obtain ⟨hsk_eq, htail⟩ := (mem_sheekeyCode_iff hσ hF_monic hF_irred hk0 hk η ρ z).mp hz
      refine ⟨fun i ↦ quotCoeff hσ hF_monic z i.1, Subtype.ext ?_⟩
      change sheekeyVecToQuot (σ := σ) F_poly k η ρ (fun i ↦ quotCoeff hσ hF_monic z i.1) = z
      rw [sheekeyVecToQuot_eq_sum_baseHom F_poly η ρ hsk_pos]
      have hz_eq := eq_sum_baseHom_mul_gen_pow hσ hF_monic hF_irred z
      conv_rhs => rw [hz_eq]
      rw [← hsk_eq]
      have hsplit : Finset.range (Module.finrank F L * s) =
          insert (s * k) (Finset.range (s * k)) ∪
            Finset.Ico (s * k + 1) (Module.finrank F L * s) := by
        ext j; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_range, Finset.mem_Ico]
        dsimp [s] at *; omega
      have hdisj : Disjoint (insert (s * k) (Finset.range (s * k)))
          (Finset.Ico (s * k + 1) (Module.finrank F L * s)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_insert, Finset.mem_range] at hj1
        have := (Finset.mem_Ico.mp hj2).1
        dsimp [s] at *; omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert (by simp)]
      have hzero : ∑ j ∈ Finset.Ico (s * k + 1) (Module.finrank F L * s),
          baseHom (centralSkewPoly σ F_poly) (quotCoeff hσ hF_monic z j) *
            gen (centralSkewPoly σ F_poly) ^ j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [htail j (Finset.mem_Ico.mp hj).1, map_zero, zero_mul]
      rw [hzero, add_zero, add_comm]
      congr 1
      calc ∑ j : Fin (s * k),
            baseHom (centralSkewPoly σ F_poly) (quotCoeff hσ hF_monic z j.1) *
              gen (centralSkewPoly σ F_poly) ^ (j : ℕ)
          = ∑ j ∈ Finset.range (s * k),
              baseHom (centralSkewPoly σ F_poly) (quotCoeff hσ hF_monic z j) *
                gen (centralSkewPoly σ F_poly) ^ j :=
            Fin.sum_univ_eq_sum_range (fun j ↦
              baseHom (centralSkewPoly σ F_poly) (quotCoeff hσ hF_monic z j) *
                gen (centralSkewPoly σ F_poly) ^ j) (s * k)
        _ = _ := by
            rw [hsplit0, Finset.sum_insert (by simp), pow_zero, mul_one]⟩

theorem card_sheekeyCode [Fintype F] [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly) {k : ℕ} (hk0 : 0 < k) (hk : k < Module.finrank F L)
    (η : L) (ρ : L ≃+* L) :
    Nat.card (sheekeyCode σ F_poly k η ρ) =
      Fintype.card F ^ (Module.finrank F L * F_poly.natDegree * k) := by
  have _ := Fintype.ofFinite L
  let e := sheekeyLinearEquiv hσ hF_monic hF_irred hk0 hk η ρ
  rw [Nat.card_congr e.toEquiv.symm, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin, Module.card_eq_pow_finrank (K := F), ← pow_mul]
  ring_nf

end SheekeyCodeDefs

/-! ### 2. Index-2 intermediate field `F_{q^{n/2}}` and LSS codes `D_{n,s,k}(γ, F)` -/

section LSSCodeDefs

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- The intermediate field $\mathbb{F}_{q^{n/2}} \subseteq L$ fixed by $\sigma^{n/2}$ when
$n = [L : F]$ is even. -/
def midSubfield (σ : L ≃ₐ[F] L) : IntermediateField F L :=
  IntermediateField.fixedField (Subgroup.zpowers (σ ^ (Module.finrank F L / 2)))

theorem mem_midSubfield_iff (σ : L ≃ₐ[F] L) (x : L) :
    x ∈ midSubfield σ ↔ (σ ^ (Module.finrank F L / 2)) x = x := by
  constructor
  · intro hx
    exact hx ⟨σ ^ (Module.finrank F L / 2), Subgroup.mem_zpowers _⟩
  · intro hx
    suffices h : ∀ m : ℤ, ((σ ^ (Module.finrank F L / 2)) ^ m) x = x by
      rintro ⟨g, hg⟩
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
      exact h m
    intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ i ih => rw [zpow_add, zpow_one, AlgEquiv.mul_apply, hx, ih]
    | pred i ih =>
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, AlgEquiv.mul_apply]
      have hinv : ((σ ^ (Module.finrank F L / 2))⁻¹) x = x :=
        (AlgEquiv.symm_apply_eq (σ ^ (Module.finrank F L / 2))).mpr hx.symm
      rw [hinv, ih]

theorem finrank_midSubfield_right [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    (hn_even : Even (Module.finrank F L)) :
    Module.finrank (midSubfield σ) L = 2 := by
  rcases hn_even with ⟨t, ht⟩
  have hn : Module.finrank F L = 2 * t := by omega
  have ht_pos : 0 < t := by have := Module.finrank_pos (R := F) (M := L); omega
  have hdiv : Module.finrank F L / 2 = t := by omega
  have hord_σ : orderOf σ = 2 * t := by
    have h1 : Nat.card (Subgroup.zpowers σ) = orderOf σ := Nat.card_zpowers σ
    rw [hσ] at h1
    have h2 : Nat.card ((⊤ : Subgroup (L ≃ₐ[F] L)) : Set (L ≃ₐ[F] L)) = orderOf σ := by
      simpa using h1
    rw [Subgroup.coe_top, Nat.card_univ, IsGalois.card_aut_eq_finrank F L] at h2
    omega
  have hord_pow : orderOf (σ ^ t) = 2 := by
    rw [orderOf_pow' σ (by omega), hord_σ, Nat.gcd_eq_right (dvd_mul_left t 2)]
    exact Nat.mul_div_left 2 ht_pos
  have hcard : Nat.card (Subgroup.zpowers (σ ^ (Module.finrank F L / 2))) = 2 := by
    rw [hdiv, Nat.card_zpowers, hord_pow]
  rw [midSubfield, IntermediateField.finrank_fixedField_eq_card]
  exact hcard

theorem finrank_midSubfield_left [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    (hn_even : Even (Module.finrank F L)) :
    Module.finrank F (midSubfield σ) = Module.finrank F L / 2 := by
  have hmul := Module.finrank_mul_finrank F (midSubfield σ) L
  rw [finrank_midSubfield_right hσ hn_even] at hmul
  omega

theorem sigma_pow_mem_midSubfield (σ : L ≃ₐ[F] L) (m : ℕ) {a : L} (ha : a ∈ midSubfield σ) :
    (σ ^ m) a ∈ midSubfield σ := by
  rw [mem_midSubfield_iff] at ha ⊢
  rw [← AlgEquiv.mul_apply, ← pow_add, add_comm, pow_add, AlgEquiv.mul_apply, ha]

theorem norm_mem_midSubfield_eq_sq [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    (hn_even : Even (Module.finrank F L)) (a : midSubfield σ) :
    Algebra.norm F (a : L) = (Algebra.norm F a) ^ 2 := by
  have h1 := Algebra.norm_norm (R := F) (S := midSubfield σ) (a := (a : L))
  change Algebra.norm F (Algebra.norm (midSubfield σ) (algebraMap (midSubfield σ) L a)) =
    Algebra.norm F (a : L) at h1
  rw [Algebra.norm_algebraMap, finrank_midSubfield_right hσ hn_even, map_pow] at h1
  exact h1.symm

theorem exists_ne_zero_trace_midSubfield_eq_zero [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) (hn_even : Even (Module.finrank F L)) :
    ∃ ζ : L, ζ ≠ 0 ∧ Algebra.trace (midSubfield σ) L ζ = 0 := by
  let K := midSubfield σ
  let f : L →ₗ[K] K := Algebra.trace K L
  have hker_dim : 0 < Module.finrank K (LinearMap.ker f) := by
    have hrk := f.finrank_range_add_finrank_ker
    rw [finrank_midSubfield_right hσ hn_even] at hrk
    have hrng : Module.finrank K (LinearMap.range f) ≤ 1 := by
      simpa using (Submodule.finrank_le (LinearMap.range f))
    omega
  obtain ⟨⟨ζ, hζ_mem⟩, hζ0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_dim
  exact ⟨ζ, fun h ↦ hζ0 (Subtype.ext h), LinearMap.mem_ker.mp hζ_mem⟩

/-- **Lobillo--Santonastaso--Sheekey (LSS) rank-metric code** $D_{n,s,k}(\gamma, F) \subseteq R_F$:
$$D_{n,s,k}(\gamma,F) = \left\{ a_0' + \sum_{i=1}^{sk-1} a_i x^i + \gamma a_0'' x^{sk}
  + R F(x^n) \colon a_i \in L,\; a_0', a_0'' \in \mathbb{F}_{q^{n/2}} \right\}.$$ -/
def lssCode (σ : L ≃ₐ[F] L) (F_poly : Polynomial F) (k : ℕ) (γ : L) :
    AddSubgroup (SkewQuotRing σ F_poly) where
  carrier := { z : SkewQuotRing σ F_poly |
    ∃ (a₀' a₀'' : midSubfield σ) (a : ℕ → L),
      z = quotMk (centralSkewPoly σ F_poly)
        (C (a₀' : L) +
          (∑ i ∈ Finset.Ico 1 (F_poly.natDegree * k), C (a i) * (X : SkewRing σ) ^ i) +
          C (γ * (a₀'' : L)) * (X : SkewRing σ) ^ (F_poly.natDegree * k)) }
  zero_mem' := ⟨0, 0, fun _ ↦ 0, by
    have hC0 : (C (0 : L) : SkewRing σ) = 0 := map_zero _
    simp only [ZeroMemClass.coe_zero, mul_zero, hC0, zero_mul, Finset.sum_const_zero,
      add_zero, map_zero]⟩
  add_mem' := by
    rintro _ _ ⟨a₀', a₀'', a, rfl⟩ ⟨b₀', b₀'', b, rfl⟩
    refine ⟨a₀' + b₀', a₀'' + b₀'', fun i ↦ a i + b i, ?_⟩
    rw [← map_add]
    congr 1
    simp only [IntermediateField.coe_add, map_add, add_mul, Finset.sum_add_distrib, mul_add]
    abel
  neg_mem' := by
    rintro _ ⟨a₀', a₀'', a, rfl⟩
    refine ⟨-a₀', -a₀'', fun i ↦ -a i, ?_⟩
    rw [← map_neg]
    congr 1
    simp only [IntermediateField.coe_neg, map_neg, mul_neg, neg_mul, Finset.sum_neg_distrib]
    abel

theorem mem_lssCode_def (σ : L ≃ₐ[F] L) (F_poly : Polynomial F) (k : ℕ) (γ : L)
    (z : SkewQuotRing σ F_poly) :
    z ∈ lssCode σ F_poly k γ ↔
      ∃ (a₀' a₀'' : midSubfield σ) (a : ℕ → L),
        z = quotMk (centralSkewPoly σ F_poly)
          (C (a₀' : L) +
            (∑ i ∈ Finset.Ico 1 (F_poly.natDegree * k), C (a i) * (X : SkewRing σ) ^ i) +
            C (γ * (a₀'' : L)) * (X : SkewRing σ) ^ (F_poly.natDegree * k)) :=
  Iff.rfl

theorem mem_lssCode_iff [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    {k : ℕ} (hk0 : 0 < k) (hk : k < Module.finrank F L) {γ : L}
    (z : SkewQuotRing σ F_poly) :
    z ∈ lssCode σ F_poly k γ ↔
      quotCoeff hσ hF_monic z 0 ∈ midSubfield σ ∧
      (∃ a₀'' : midSubfield σ,
        quotCoeff hσ hF_monic z (F_poly.natDegree * k) = γ * (a₀'' : L)) ∧
      ∀ i, F_poly.natDegree * k < i → quotCoeff hσ hF_monic z i = 0 := by
  let f := centralSkewPoly σ F_poly
  let n := Module.finrank F L
  let s := F_poly.natDegree
  have hs0 : 0 < s := by
    have hpos := centralSkewPoly_natDegree_pos σ hF_monic hF_irred
    rw [centralSkewPoly_natDegree σ hF_monic] at hpos
    exact Nat.pos_of_mul_pos_left hpos
  have hsk_pos : 0 < s * k := Nat.mul_pos hs0 hk0
  have hsk_lt : s * k < n * s := by rw [mul_comm s k]; exact Nat.mul_lt_mul_of_pos_right hk hs0
  have hsplit0 : Finset.range (s * k) = insert 0 (Finset.Ico 1 (s * k)) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hcoeff_of_vec : ∀ (a₀' a₀'' : midSubfield σ) (a : ℕ → L) (i : ℕ), i < n * s →
      quotCoeff hσ hF_monic (quotMk f (C (a₀' : L) +
        (∑ j ∈ Finset.Ico 1 (s * k), C (a j) * (X : SkewRing σ) ^ j) +
        C (γ * (a₀'' : L)) * (X : SkewRing σ) ^ (s * k))) i =
        if i = 0 then (a₀' : L) else if i < s * k then a i
          else if i = s * k then γ * (a₀'' : L) else 0 := by
    intro a₀' a₀'' a i hi
    let c : ℕ → L := fun j ↦
      if j = 0 then (a₀' : L) else if j < s * k then a j
        else if j = s * k then γ * (a₀'' : L) else 0
    have heq : quotMk f (C (a₀' : L) +
        (∑ j ∈ Finset.Ico 1 (s * k), C (a j) * (X : SkewRing σ) ^ j) +
        C (γ * (a₀'' : L)) * (X : SkewRing σ) ^ (s * k)) =
        ∑ j ∈ Finset.range (n * s), baseHom f (c j) * gen f ^ j := by
      rw [map_add, map_add, map_sum, quotMk_C, map_mul, map_pow, quotMk_C, quotMk_X]
      have hsplit : Finset.range (n * s) = insert (s * k) (Finset.range (s * k)) ∪
          Finset.Ico (s * k + 1) (n * s) := by
        ext j; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_range, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (insert (s * k) (Finset.range (s * k)))
          (Finset.Ico (s * k + 1) (n * s)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_insert, Finset.mem_range] at hj1
        have := (Finset.mem_Ico.mp hj2).1
        omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert (by simp)]
      have hzero : ∑ j ∈ Finset.Ico (s * k + 1) (n * s), baseHom f (c j) * gen f ^ j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hjgt := (Finset.mem_Ico.mp hj).1
          simp only [c, show j ≠ 0 by omega, ↓reduceIte, show ¬ j < s * k by omega,
            show j ≠ s * k by omega, map_zero, zero_mul]
      have hc_sk : c (s * k) = γ * (a₀'' : L) := by simp [c, hsk_pos.ne']
      rw [hzero, add_zero, hc_sk, hsplit0, Finset.sum_insert (by simp)]
      have hc0 : c 0 = (a₀' : L) := by simp [c]
      have hsum_ico : ∑ j ∈ Finset.Ico 1 (s * k), baseHom f (c j) * gen f ^ j =
          ∑ j ∈ Finset.Ico 1 (s * k), quotMk f (C (a j) * (X : SkewRing σ) ^ j) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj1 := (Finset.mem_Ico.mp hj).1
        have hjlt := (Finset.mem_Ico.mp hj).2
        simp only [c, show j ≠ 0 by omega, ↓reduceIte, hjlt]
        rw [map_mul, map_pow, quotMk_C, quotMk_X]
      rw [hc0, pow_zero, mul_one, hsum_ico]
      abel
    rw [heq]
    exact quotCoeff_sum_baseHom_mul_gen_pow hσ hF_monic c hi
  constructor
  · rintro ⟨a₀', a₀'', a, rfl⟩
    refine ⟨?_, ⟨a₀'', ?_⟩, fun i hi ↦ ?_⟩
    · rw [hcoeff_of_vec a₀' a₀'' a 0 (Nat.zero_lt_of_lt hsk_lt)]; simp
    · rw [hcoeff_of_vec a₀' a₀'' a (s * k) hsk_lt]; simp [hsk_pos.ne']
    · change s * k < i at hi
      by_cases hins : i < n * s
      · rw [hcoeff_of_vec a₀' a₀'' a i hins]
        split_ifs <;> first | rfl | omega
      · exact quotCoeff_eq_zero_of_le hσ hF_monic hF_irred _ (not_lt.mp hins)
  · rintro ⟨ha0', ⟨a₀'', ha_sk⟩, htail⟩
    refine ⟨⟨quotCoeff hσ hF_monic z 0, ha0'⟩, a₀'', fun i ↦ quotCoeff hσ hF_monic z i, ?_⟩
    have hz_eq := eq_sum_baseHom_mul_gen_pow hσ hF_monic hF_irred z
    conv_lhs => rw [hz_eq]
    rw [map_add, map_add, map_sum, quotMk_C, map_mul, map_pow, quotMk_C, quotMk_X, ← ha_sk]
    have hsplit : Finset.range (n * s) = insert (s * k) (Finset.range (s * k)) ∪
        Finset.Ico (s * k + 1) (n * s) := by
      ext j; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_range, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (insert (s * k) (Finset.range (s * k)))
        (Finset.Ico (s * k + 1) (n * s)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_insert, Finset.mem_range] at hj1
      have := (Finset.mem_Ico.mp hj2).1
      omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert (by simp)]
    have hzero : ∑ j ∈ Finset.Ico (s * k + 1) (n * s),
        baseHom f (quotCoeff hσ hF_monic z j) * gen f ^ j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [htail j (Finset.mem_Ico.mp hj).1, map_zero, zero_mul]
    rw [hzero, add_zero, hsplit0, Finset.sum_insert (by simp), pow_zero, mul_one]
    have hsum_ico : ∑ j ∈ Finset.Ico 1 (s * k),
        quotMk f (C (quotCoeff hσ hF_monic z j) * (X : SkewRing σ) ^ j) =
        ∑ j ∈ Finset.Ico 1 (s * k), baseHom f (quotCoeff hσ hF_monic z j) * gen f ^ j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, map_pow, quotMk_C, quotMk_X]
    rw [hsum_ico]
    abel

/-- `F`-module structure on `lssCode σ F_poly k γ`. -/
@[instance_reducible]
def lssCodeModule (σ : L ≃ₐ[F] L) (F_poly : Polynomial F) (k : ℕ) (γ : L) :
    Module F (lssCode σ F_poly k γ) where
  smul c z := ⟨c • z.1, by
    rcases z with ⟨z, a₀', a₀'', a, rfl⟩
    refine ⟨c • a₀', c • a₀'', fun i ↦ c • a i, ?_⟩
    change baseHom _ (algebraMap F L c) * quotMk _ _ = _
    rw [← quotMk_C, ← map_mul]
    congr 1
    simp only [Algebra.smul_def, IntermediateField.coe_mul, mul_add, ← mul_assoc, ← C_mul,
      Finset.mul_sum]
    rw [mul_comm (algebraMap F L c) γ]
    rfl⟩
  one_smul z := Subtype.ext (one_smul F z.1)
  mul_smul a b z := Subtype.ext (mul_smul a b z.1)
  smul_zero a := Subtype.ext (smul_zero a)
  smul_add a z₁ z₂ := Subtype.ext (smul_add a z₁.1 z₂.1)
  add_smul a b z := Subtype.ext (add_smul a b z.1)
  zero_smul z := Subtype.ext (zero_smul F z.1)

/-- `F`-linear equivalence between `(midSubfield σ × midSubfield σ × (Fin (s * k - 1) → L))` and
`lssCode σ F_poly k γ` when `γ ≠ 0`, `0 < k < [L : F]`. -/
def lssLinearEquiv [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    {k : ℕ} (hk0 : 0 < k) (hk : k < Module.finrank F L) {γ : L} (hγ : γ ≠ 0) :
    let _ := lssCodeModule σ F_poly k γ
    (midSubfield σ × midSubfield σ × (Fin (F_poly.natDegree * k - 1) → L)) ≃ₗ[F]
      lssCode σ F_poly k γ :=
  let _ := lssCodeModule σ F_poly k γ
  let s := F_poly.natDegree
  have hs0 : 0 < s := by
    have hpos := centralSkewPoly_natDegree_pos σ hF_monic hF_irred
    rw [centralSkewPoly_natDegree σ hF_monic] at hpos
    exact Nat.pos_of_mul_pos_left hpos
  have hsk_pos : 0 < s * k := Nat.mul_pos hs0 hk0
  have hsk_lt : s * k < Module.finrank F L * s := by
    rw [mul_comm s k]; exact Nat.mul_lt_mul_of_pos_right hk hs0
  have hsplit0 : Finset.range (s * k) = insert 0 (Finset.Ico 1 (s * k)) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; dsimp [s] at *; omega
  let toQ : (midSubfield σ × midSubfield σ × (Fin (s * k - 1) → L)) →
      SkewQuotRing σ F_poly := fun ⟨a₀', a₀'', v⟩ ↦
    quotMk (centralSkewPoly σ F_poly)
      (C (a₀' : L) +
        (∑ i ∈ Finset.Ico 1 (s * k),
          C (if h : i - 1 < s * k - 1 then v ⟨i - 1, h⟩ else 0) * (X : SkewRing σ) ^ i) +
        C (γ * (a₀'' : L)) * (X : SkewRing σ) ^ (s * k))
  let φ : (midSubfield σ × midSubfield σ × (Fin (s * k - 1) → L)) →ₗ[F]
      lssCode σ F_poly k γ :=
    { toFun := fun x ↦ ⟨toQ x, ⟨x.1, x.2.1, _, rfl⟩⟩
      map_add' := fun ⟨a₀', a₀'', u⟩ ⟨b₀', b₀'', v⟩ ↦ Subtype.ext (by
        change toQ (a₀' + b₀', a₀'' + b₀'', u + v) = toQ (a₀', a₀'', u) + toQ (b₀', b₀'', v)
        simp only [toQ, ← map_add]
        congr 1
        simp only [IntermediateField.coe_add, map_add, add_mul, Pi.add_apply, mul_add]
        have hsum : ∑ i ∈ Finset.Ico 1 (s * k),
            C (if h : i - 1 < s * k - 1 then u ⟨i - 1, h⟩ + v ⟨i - 1, h⟩ else 0) *
              (X : SkewRing σ) ^ i =
            (∑ i ∈ Finset.Ico 1 (s * k),
              C (if h : i - 1 < s * k - 1 then u ⟨i - 1, h⟩ else 0) * (X : SkewRing σ) ^ i) +
            (∑ i ∈ Finset.Ico 1 (s * k),
              C (if h : i - 1 < s * k - 1 then v ⟨i - 1, h⟩ else 0) * (X : SkewRing σ) ^ i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs
          · rw [map_add, add_mul]
          · have hC0 : (C (0 : L) : SkewRing σ) = 0 := map_zero _
            rw [hC0, zero_mul, add_zero]
        rw [hsum]
        abel)
      map_smul' := fun c ⟨a₀', a₀'', u⟩ ↦ Subtype.ext (by
        change toQ (c • a₀', c • a₀'', c • u) =
          baseHom (centralSkewPoly σ F_poly) (algebraMap F L c) * toQ (a₀', a₀'', u)
        simp only [toQ, ← quotMk_C, ← map_mul]
        congr 1
        simp only [Algebra.smul_def, IntermediateField.coe_mul, mul_add, ← mul_assoc, ← C_mul,
          Finset.mul_sum, Pi.smul_apply]
        have hsum : ∑ i ∈ Finset.Ico 1 (s * k),
            C (if h : i - 1 < s * k - 1 then algebraMap F L c * u ⟨i - 1, h⟩ else 0) *
              (X : SkewRing σ) ^ i =
            ∑ i ∈ Finset.Ico 1 (s * k),
              C (algebraMap F L c *
                if h : i - 1 < s * k - 1 then u ⟨i - 1, h⟩ else 0) * (X : SkewRing σ) ^ i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> simp [mul_zero]
        rw [hsum, mul_comm (algebraMap F L c) γ]
        rfl) }
  LinearEquiv.ofBijective φ
    ⟨fun ⟨a₀', a₀'', u⟩ ⟨b₀', b₀'', v⟩ h ↦ by
      have hz : toQ (a₀', a₀'', u) = toQ (b₀', b₀'', v) := Subtype.ext_iff.mp h
      have hcoeff : ∀ (x₀' x₀'' : midSubfield σ) (w : Fin (s * k - 1) → L) (i : ℕ),
          i < Module.finrank F L * s →
          quotCoeff hσ hF_monic (toQ (x₀', x₀'', w)) i =
            if i = 0 then (x₀' : L) else if h : 1 ≤ i ∧ i < s * k then
              w ⟨i - 1, by dsimp [s] at *; omega⟩ else if i = s * k then γ * (x₀'' : L) else 0 := by
        intro x₀' x₀'' w i hi
        let d : ℕ → L := fun j ↦ if j = 0 then (x₀' : L)
          else if h : 1 ≤ j ∧ j < s * k then w ⟨j - 1, by dsimp [s] at *; omega⟩
          else if j = s * k then γ * (x₀'' : L) else 0
        have heq : toQ (x₀', x₀'', w) =
            ∑ j ∈ Finset.range (Module.finrank F L * s),
              baseHom (centralSkewPoly σ F_poly) (d j) *
                gen (centralSkewPoly σ F_poly) ^ j := by
          simp only [toQ, map_add, map_sum, quotMk_C, map_mul, map_pow, quotMk_X]
          rw [← map_mul (baseHom (centralSkewPoly σ F_poly)) γ ↑x₀'']
          have hsplit : Finset.range (Module.finrank F L * s) =
              insert (s * k) (Finset.range (s * k)) ∪
                Finset.Ico (s * k + 1) (Module.finrank F L * s) := by
            ext j; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_range, Finset.mem_Ico]
            dsimp [s] at *; omega
          have hdisj : Disjoint (insert (s * k) (Finset.range (s * k)))
              (Finset.Ico (s * k + 1) (Module.finrank F L * s)) := by
            rw [Finset.disjoint_left]
            intro j hj1 hj2
            simp only [Finset.mem_insert, Finset.mem_range] at hj1
            have := (Finset.mem_Ico.mp hj2).1
            dsimp [s] at *; omega
          rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert (by simp)]
          have hzero : ∑ j ∈ Finset.Ico (s * k + 1) (Module.finrank F L * s),
              baseHom (centralSkewPoly σ F_poly) (d j) *
                gen (centralSkewPoly σ F_poly) ^ j = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              have hjgt : s * k < j := (Finset.mem_Ico.mp hj).1
              have h1 : j ≠ 0 := by omega
              have h2 : ¬ (1 ≤ j ∧ j < s * k) := by omega
              have h3 : j ≠ s * k := by omega
              have hd0 : d j = 0 := by
                simp only [d, h1, ↓reduceIte, h2, ↓reduceDIte, h3]
              rw [hd0, map_zero, zero_mul]
          rw [hzero, add_zero, show d (s * k) = γ * (x₀'' : L) by simp [d, hsk_pos.ne'],
            hsplit0, Finset.sum_insert (by simp),
            show d 0 = (x₀' : L) by simp [d], pow_zero, mul_one]
          have hsum_ico : ∑ j ∈ Finset.Ico 1 (s * k),
              baseHom (centralSkewPoly σ F_poly) (d j) * gen (centralSkewPoly σ F_poly) ^ j =
              ∑ j ∈ Finset.Ico 1 (s * k),
                baseHom (centralSkewPoly σ F_poly)
                  (if h : j - 1 < s * k - 1 then w ⟨j - 1, h⟩ else 0) *
                  gen (centralSkewPoly σ F_poly) ^ j := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hj1 := (Finset.mem_Ico.mp hj).1
            have hj2 : j < F_poly.natDegree * k := (Finset.mem_Ico.mp hj).2
            have hd_j : d j = w ⟨j - 1, by dsimp [s]; omega⟩ := by
              dsimp only [d]
              split_ifs
              · omega
              · rfl
              · exact absurd hj2 (by dsimp [s] at *; omega)
              · exact absurd hj2 (by dsimp [s] at *; omega)
            have hif_j : (if h : j - 1 < s * k - 1 then w ⟨j - 1, h⟩ else 0) =
                w ⟨j - 1, by dsimp [s]; omega⟩ := by
              split_ifs
              · rfl
              · dsimp [s] at *; omega
            rw [hd_j, hif_j]
          rw [hsum_ico]
          abel
        rw [heq, quotCoeff_sum_baseHom_mul_gen_pow hσ hF_monic d hi]
      have h0 := congrArg (fun q ↦ quotCoeff hσ hF_monic q 0) hz
      rw [hcoeff a₀' a₀'' u 0 (Nat.zero_lt_of_lt hsk_lt),
        hcoeff b₀' b₀'' v 0 (Nat.zero_lt_of_lt hsk_lt)] at h0
      simp only [↓reduceIte] at h0
      have hsk := congrArg (fun q ↦ quotCoeff hσ hF_monic q (s * k)) hz
      rw [hcoeff a₀' a₀'' u (s * k) hsk_lt, hcoeff b₀' b₀'' v (s * k) hsk_lt] at hsk
      simp only [hsk_pos.ne', ↓reduceIte, lt_self_iff_false, and_false] at hsk
      have ha0_eq : a₀' = b₀' := Subtype.ext h0
      have ha0''_eq : a₀'' = b₀'' := Subtype.ext (mul_left_cancel₀ hγ hsk)
      have huv_eq : u = v := by
        ext ⟨j, hj⟩
        have hj1 := congrArg (fun q ↦ quotCoeff hσ hF_monic q (j + 1)) hz
        rw [hcoeff a₀' a₀'' u (j + 1) (by dsimp [s] at *; omega),
          hcoeff b₀' b₀'' v (j + 1) (by dsimp [s] at *; omega)] at hj1
        simpa [show 1 ≤ j + 1 ∧ j + 1 < s * k by dsimp [s] at *; omega] using hj1
      rw [ha0_eq, ha0''_eq, huv_eq],
    fun ⟨z, hz⟩ ↦ by
      obtain ⟨ha0', ⟨a₀'', ha_sk⟩, htail⟩ :=
        (mem_lssCode_iff hσ hF_monic hF_irred hk0 hk z).mp hz
      let v : Fin (s * k - 1) → L := fun i ↦ quotCoeff hσ hF_monic z (i.1 + 1)
      refine ⟨(⟨quotCoeff hσ hF_monic z 0, ha0'⟩, a₀'', v), Subtype.ext ?_⟩
      change quotMk (centralSkewPoly σ F_poly)
        (C (quotCoeff hσ hF_monic z 0) +
          (∑ i ∈ Finset.Ico 1 (s * k),
            C (if h : i - 1 < s * k - 1 then v ⟨i - 1, h⟩ else 0) * (X : SkewRing σ) ^ i) +
          C (γ * (a₀'' : L)) * (X : SkewRing σ) ^ (s * k)) = z
      have hz_eq := eq_sum_baseHom_mul_gen_pow hσ hF_monic hF_irred z
      conv_rhs => rw [hz_eq]
      rw [map_add, map_add, map_sum, quotMk_C, map_mul, map_pow, quotMk_C, quotMk_X, ← ha_sk]
      have hsplit : Finset.range (Module.finrank F L * s) =
          insert (s * k) (Finset.range (s * k)) ∪
            Finset.Ico (s * k + 1) (Module.finrank F L * s) := by
        ext j; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_range, Finset.mem_Ico]
        dsimp [s] at *; omega
      have hdisj : Disjoint (insert (s * k) (Finset.range (s * k)))
          (Finset.Ico (s * k + 1) (Module.finrank F L * s)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_insert, Finset.mem_range] at hj1
        have := (Finset.mem_Ico.mp hj2).1
        dsimp [s] at *; omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert (by simp)]
      have hzero : ∑ j ∈ Finset.Ico (s * k + 1) (Module.finrank F L * s),
          baseHom (centralSkewPoly σ F_poly) (quotCoeff hσ hF_monic z j) *
            gen (centralSkewPoly σ F_poly) ^ j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [htail j (Finset.mem_Ico.mp hj).1, map_zero, zero_mul]
      rw [hzero, add_zero, hsplit0, Finset.sum_insert (by simp), pow_zero, mul_one]
      have hsum_ico : ∑ i ∈ Finset.Ico 1 (s * k),
          quotMk (centralSkewPoly σ F_poly)
            (C (if h : i - 1 < s * k - 1 then v ⟨i - 1, h⟩ else 0) * (X : SkewRing σ) ^ i) =
          ∑ i ∈ Finset.Ico 1 (s * k),
            baseHom (centralSkewPoly σ F_poly) (quotCoeff hσ hF_monic z i) *
              gen (centralSkewPoly σ F_poly) ^ i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi1 := (Finset.mem_Ico.mp hi).1
        have hi2 := (Finset.mem_Ico.mp hi).2
        rw [map_mul, map_pow, quotMk_C, quotMk_X]
        split_ifs
        · simp only [v, Nat.sub_add_cancel hi1]
        · dsimp [s] at *; omega
      rw [hsum_ico]
      abel⟩

theorem card_lssCode [Fintype F] [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (hn_even : Even (Module.finrank F L)) {k : ℕ} (hk0 : 0 < k)
    (hk : k < Module.finrank F L) {γ : L} (hγ : γ ≠ 0) :
    Nat.card (lssCode σ F_poly k γ) =
      Fintype.card F ^ (Module.finrank F L * F_poly.natDegree * k) := by
  classical
  have _ := Fintype.ofFinite L
  let e := lssLinearEquiv hσ hF_monic hF_irred hk0 hk hγ
  let _ := Fintype.ofFinite (midSubfield σ)
  rw [Nat.card_congr e.toEquiv.symm, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Module.card_eq_pow_finrank (K := F) (V := midSubfield σ),
    Module.card_eq_pow_finrank (K := F) (V := L),
    finrank_midSubfield_left hσ hn_even, ← pow_mul, ← pow_add, ← pow_add]
  have hs0 : 0 < F_poly.natDegree := by
    have hpos := centralSkewPoly_natDegree_pos σ hF_monic hF_irred
    rw [centralSkewPoly_natDegree σ hF_monic] at hpos
    exact Nat.pos_of_mul_pos_left hpos
  have h1 : 1 ≤ F_poly.natDegree * k := Nat.mul_pos hs0 hk0
  rcases hn_even with ⟨t, ht⟩
  have hdiv : Module.finrank F L / 2 = t := by omega
  have hmul : Module.finrank F L = 2 * t := by omega
  rw [hdiv, hmul]
  congr 1
  zify [h1]
  ring

end LSSCodeDefs

/-! ### 3. Rank-`rgcd` bridge in `SkewQuotRing` -/

section RankRgcdBridge

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- Left ideal generated by a matrix `M` has `K`-dimension `n * M.rank`. -/
private lemma finrank_range_mulRight_matrix {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) :
    Module.finrank K (LinearMap.range (LinearMap.mulRight K M)) = n * M.rank := by
  let R := Submodule.span K (Set.range M.row)
  let Φ : LinearMap.range (LinearMap.mulRight K M) →ₗ[K] (Fin n → R) :=
    { toFun := fun Y i ↦ ⟨Y.1 i, by
        obtain ⟨X, hXM⟩ := Y.2
        have hi : Y.1 i = ∑ k : Fin n, X i k • M.row k := by
          ext j
          have h0 : Y.1 i j = (X * M) i j := congrFun (congrFun hXM.symm i) j
          simpa [Matrix.mul_apply, Matrix.row_apply] using h0
        rw [hi]
        exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hbij : Function.Bijective Φ := by
    constructor
    · rintro ⟨Y₁, _⟩ ⟨Y₂, _⟩ h12
      ext i j
      exact congrFun (Subtype.ext_iff.mp (congrFun h12 i)) j
    · intro f
      have hchoice : ∀ i : Fin n, ∃ x : Fin n → K, (f i).1 = ∑ k : Fin n, x k • M.row k := by
        intro i
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (f i).2
        exact ⟨c, hc.symm⟩
      choose X hX using hchoice
      refine ⟨⟨Matrix.of X * M, Matrix.of X, rfl⟩, funext fun i ↦ Subtype.ext ?_⟩
      rw [hX i]
      ext j
      change (Matrix.of X * M) i j = (∑ k : Fin n, X i k • M.row k) j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply]
      exact Matrix.mul_apply
  have he : LinearMap.range (LinearMap.mulRight K M) ≃ₗ[K] (Fin n → R) :=
    LinearEquiv.ofBijective Φ hbij
  rw [he.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin,
    smul_eq_mul, ← Matrix.rank_eq_finrank_span_row]

/-- The degree of `rgcd g F(x^n)` satisfies `deg(rgcd g F(x^n)) = s * (n - rk(M_RF(ḡ)))`. -/
theorem natDegree_rgcd_eq_mul_sub_rank [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly)
    (M_RF :
      have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred;
      SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly]
        Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
          (CenterSubalgebra σ F_poly))
    (g : SkewRing σ) :
    (rgcd g (centralSkewPoly σ F_poly)).natDegree =
      F_poly.natDegree *
        (Module.finrank F L - (M_RF (quotMk (centralSkewPoly σ F_poly) g)).rank) := by
  classical
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let E := CenterSubalgebra σ F_poly
  let f := centralSkewPoly σ F_poly
  let a := quotMk f g
  let M := M_RF a
  let mulA : SkewQuotRing σ F_poly →ₗ[E] SkewQuotRing σ F_poly := LinearMap.mulRight E a
  let S : Submodule F (SkewQuotRing σ F_poly) := LinearMap.range (LinearMap.mulRight F a)
  have hS_dimF : Module.finrank F S =
      F_poly.natDegree * (Module.finrank F L * M.rank) := by
    let _ : Field E := fieldCenterSubalgebra hσ hF_monic hF_irred
    have _ := finiteDimensional_center_skewQuotRing hσ hF_monic hF_irred
    let eSE : S ≃ₗ[F] LinearMap.range mulA :=
      { toFun := fun y ↦ ⟨y.1, y.2⟩
        invFun := fun y ↦ ⟨y.1, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let eRange : LinearMap.range mulA ≃ₗ[E] LinearMap.range (LinearMap.mulRight E M) :=
      { toFun := fun y ↦ ⟨M_RF y.1, by
          obtain ⟨x, hx⟩ := y.2
          refine ⟨M_RF x, ?_⟩
          change x * a = y.1 at hx
          change M_RF x * M = M_RF y.1
          rw [← map_mul, hx]⟩
        invFun := fun Y ↦ ⟨M_RF.symm Y.1, by
          obtain ⟨X, hX⟩ := Y.2
          refine ⟨M_RF.symm X, ?_⟩
          change X * M = Y.1 at hX
          change M_RF.symm X * a = M_RF.symm Y.1
          apply M_RF.injective
          rw [map_mul, M_RF.apply_symm_apply, M_RF.apply_symm_apply, hX]⟩
        left_inv := fun y ↦ Subtype.ext (M_RF.symm_apply_apply y.1)
        right_inv := fun Y ↦ Subtype.ext (M_RF.apply_symm_apply Y.1)
        map_add' := fun y₁ y₂ ↦ Subtype.ext (map_add M_RF y₁.1 y₂.1)
        map_smul' := fun c y ↦ Subtype.ext (map_smul M_RF c y.1) }
    have hrange_dimE : Module.finrank E (LinearMap.range mulA) = Module.finrank F L * M.rank := by
      rw [eRange.finrank_eq, finrank_range_mulRight_matrix]
    have hmul := Module.finrank_mul_finrank F E (LinearMap.range mulA)
    rw [← eSE.finrank_eq, finrank_centerSubalgebra hσ hF_monic hF_irred, hrange_dimE] at hmul
    exact hmul.symm
  have hquot_dimF : Module.finrank F (SkewQuotRing σ F_poly ⧸ S) =
      Module.finrank F L * (F_poly.natDegree * (Module.finrank F L - M.rank)) := by
    have _ := finiteDimensional_skewQuotRing hσ hF_monic
    have hadd := Submodule.finrank_quotient_add_finrank S
    rw [finrank_skewQuotRing hσ hF_monic, hS_dimF] at hadd
    have hrk_le : M.rank ≤ Module.finrank F L := Matrix.rank_le_width M
    zify [hrk_le] at hadd ⊢
    linear_combination hadd
  let d := rgcd g f
  have hd_isGcd : IsRightGcd g f d := isRightGcd_rgcd g f
  have hf_ne : f ≠ 0 := (centralSkewPoly_monic σ hF_monic).ne_zero
  have hd_ne : d ≠ 0 := fun hd0 ↦ by
    have h0 := rgcd_eq_zero_iff.mp hd0
    exact hf_ne h0.2
  have hspan_eq : Ideal.span ({g} : Set (SkewRing σ)) ⊔ Ideal.span {f} = Ideal.span {d} :=
    isRightGcd_def.mp hd_isGcd
  let qToQ : SkewRing σ →+ (SkewQuotRing σ F_poly ⧸ S) :=
    (Submodule.mkQ S).toAddMonoidHom.comp (quotMk f).toAddMonoidHom
  have hqToQ_zero : ∀ p : SkewRing σ, qToQ p = 0 ↔ p ∈ Ideal.span ({d} : Set (SkewRing σ)) := by
    intro p
    change Submodule.Quotient.mk (quotMk f p) = 0 ↔ p ∈ Ideal.span ({d} : Set (SkewRing σ))
    rw [Submodule.Quotient.mk_eq_zero, ← hspan_eq, Submodule.mem_sup]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨q, hq⟩ := quotMk_surjective f x
      have hsub : quotMk f (p - q * g) = 0 := by
        rw [map_sub, map_mul, hq, sub_eq_zero]
        exact hx.symm
      rw [quotMk_eq_zero_iff, mem_twoSidedIdeal_span_iff_exists_mul_left
        (centralSkewPoly_isTwoSidedMonic hσ hF_monic)] at hsub
      obtain ⟨r, hr⟩ := hsub
      refine ⟨q * g, Ideal.mem_span_singleton'.mpr ⟨q, rfl⟩, r * f,
        Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩, ?_⟩
      rw [← hr, add_sub_cancel]
    · rintro ⟨u, hu, v, hv, rfl⟩
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hu
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hv
      refine ⟨quotMk f q, ?_⟩
      change quotMk f q * a = quotMk f (q * g + r * f)
      rw [map_add, map_mul, map_mul, quotMk_self, mul_zero, add_zero]
  let Φ : (Fin d.natDegree → L) →ₗ[F] (SkewQuotRing σ F_poly ⧸ S) :=
    { toFun := fun v ↦ qToQ (∑ i : Fin d.natDegree, (monomial (i : ℕ) (v i) : SkewRing σ))
      map_add' := fun u v ↦ by
        have hadd : (∑ i : Fin d.natDegree, (monomial (i : ℕ) ((u + v) i) : SkewRing σ)) =
            (∑ i : Fin d.natDegree, (monomial (i : ℕ) (u i) : SkewRing σ)) +
              (∑ i : Fin d.natDegree, (monomial (i : ℕ) (v i) : SkewRing σ)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.add_apply, map_add (monomial _) _ _]
        rw [hadd, map_add]
      map_smul' := fun c v ↦ by
        have hsmul : (∑ i : Fin d.natDegree, (monomial (i : ℕ) ((c • v) i) : SkewRing σ)) =
            C (algebraMap F L c) *
              ∑ i : Fin d.natDegree, (monomial (i : ℕ) (v i) : SkewRing σ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Pi.smul_apply, Algebra.smul_def, ← C_mul_monomial]
        rw [RingHom.id_apply, hsmul]
        change Submodule.Quotient.mk (quotMk f (C (algebraMap F L c) * _)) =
          c • Submodule.Quotient.mk (quotMk f _)
        rw [map_mul, quotMk_C, ← algebraMap_skewQuotRing_eq, ← Algebra.smul_def,
          Submodule.Quotient.mk_smul] }
  have hbij : Function.Bijective Φ := by
    constructor
    · refine (injective_iff_map_eq_zero Φ).mpr fun v hv ↦ ?_
      change qToQ (∑ i : Fin d.natDegree, (monomial (i : ℕ) (v i) : SkewRing σ)) = 0 at hv
      have hv_mem : (∑ i : Fin d.natDegree, (monomial (i : ℕ) (v i) : SkewRing σ)) ∈
          Ideal.span ({d} : Set (SkewRing σ)) :=
        (hqToQ_zero _).mp hv
      have hψ0 : (quotSpanEquivFin hd_ne).symm v = 0 := by
        rw [quotSpanEquivFin_symm_apply hd_ne]
        exact (Submodule.Quotient.mk_eq_zero _).mpr hv_mem
      exact (quotSpanEquivFin hd_ne).symm.injective (hψ0.trans (map_zero _).symm)
    · intro y
      obtain ⟨qy, rfl⟩ := Submodule.mkQ_surjective _ y
      obtain ⟨p, rfl⟩ := quotMk_surjective f qy
      let v : Fin d.natDegree → L := quotSpanEquivFin hd_ne (Submodule.Quotient.mk p)
      refine ⟨v, ?_⟩
      have hsub : (∑ i : Fin d.natDegree, (monomial (i : ℕ) (v i) : SkewRing σ)) - p ∈
          Ideal.span ({d} : Set (SkewRing σ)) := by
        rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub,
          ← quotSpanEquivFin_symm_apply hd_ne, sub_eq_zero]
        exact LinearEquiv.symm_apply_apply (quotSpanEquivFin hd_ne) (Submodule.Quotient.mk p)
      have h0 := (hqToQ_zero _).mpr hsub
      rw [map_sub, sub_eq_zero] at h0
      exact h0
  let eQ : (Fin d.natDegree → L) ≃ₗ[F] (SkewQuotRing σ F_poly ⧸ S) :=
    LinearEquiv.ofBijective Φ hbij
  have hdim_eq : d.natDegree * Module.finrank F L =
      Module.finrank F L * (F_poly.natDegree * (Module.finrank F L - M.rank)) := by
    rw [← hquot_dimF, ← eQ.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_fin, smul_eq_mul]
  rw [mul_comm d.natDegree (Module.finrank F L)] at hdim_eq
  exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos hdim_eq

end RankRgcdBridge

end Papers.arxiv_2511_05084
