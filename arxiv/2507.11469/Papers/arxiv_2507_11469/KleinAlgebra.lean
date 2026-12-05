module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry Harman, "The permutation dimension of
   the Klein 4-group", arXiv:2507.11469, https://arxiv.org/abs/2507.11469, DOI:
   https://doi.org/10.1007/s10468-026-10424-2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11469.PermDimension
public import Mathlib.Algebra.Module.Injective
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.GroupTheory.SpecificGroups.KleinFour
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable
import PaperLib.LinearAlgebra.Projective.Kaplansky
import PaperLib.RepresentationTheory.FDRep.Frobenius
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Jacobson.Artinian
import Mathlib.RingTheory.Jacobson.Ideal
import TauCeti.Algebra.Module.Injective.Frobenius
import TauCeti.RepresentationTheory.Maschke
import TauCeti.RingTheory.LocalRing.Residue

/-!
# The Group Algebra of the Klein 4-Group in Characteristic Two

This module formalizes Section 2.A (`\label{sec:klein}`, Remark 2.1) of Henry Harman, *"The
permutation dimension of the Klein 4-group"* (`arXiv:2507.11469`). For an arbitrary Klein 4-group
`G` (`IsKleinFour G`) and field `k` of characteristic 2 (`CharP k 2`), it constructs the nilpotent
generators `a = σ + 1` and `b = τ + 1`, the `k`-basis `{1, a, b, ab}`, the truncated polynomial
algebra isomorphism `k[G] ≃ₐ[k] k[a,b] / ⟨a², b²⟩`, proves Remark 2.1(i)–(iv) (commutativity,
Artinian local ring with Jacobson radical `⟨a, b⟩` and unique minimal ideal `⟨ab⟩`, equivalence of
projective/injective/free modules, direct-summand characterization of `p`-permutation modules,
and uniqueness of `k` as the simple module and `k[G]` as the projective indecomposable module),
and provides the `mkKleinRep` / `klein_linearMap_iff` constructors used throughout the rest of the
paper.

## Main declarations

- `Papers.arxiv_2507_11469.klein_sq`,
  `Papers.arxiv_2507_11469.charTwo_add_self_smul`,
  `Papers.arxiv_2507_11469.aGen`, `Papers.arxiv_2507_11469.bGen`,
  `Papers.arxiv_2507_11469.kleinBasis`,
  `Papers.arxiv_2507_11469.kleinTruncatedAlgEquiv`.
- `Papers.arxiv_2507_11469.klein_isLocalRing`,
  `Papers.arxiv_2507_11469.klein_isArtinianRing`,
  `Papers.arxiv_2507_11469.klein_jacobson_eq`,
  `Papers.arxiv_2507_11469.klein_socle_le_of_ne_zero`.
- `Papers.arxiv_2507_11469.klein_moduleInjective_self`,
  `Papers.arxiv_2507_11469.klein_moduleProjective_iff_moduleFree`,
  `Papers.arxiv_2507_11469.klein_moduleProjective_iff_moduleInjective`,
  `Papers.arxiv_2507_11469.klein_isPermModule_iff_retract`,
  `Papers.arxiv_2507_11469.klein_isSimpleModule_iff_trivial`,
  `Papers.arxiv_2507_11469.klein_projective_indecomposable_iff_regular`.
- `Papers.arxiv_2507_11469.mkKleinRep`,
  `Papers.arxiv_2507_11469.linearMapKG_of_aGen_bGen`,
  `Papers.arxiv_2507_11469.klein_linearMap_iff`.

## Source correspondence

- `Klein_ppdim.tex`, Section 2.A (`\label{sec:klein}`, Remark 2.1): all declarations above.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_11469

open scoped MonoidAlgebra

universe u v w

section KleinGroupAlgebra

variable (k : Type*) {G : Type*} [Field k] [CharP k 2] [Group G] [IsKleinFour G]

omit [Field k] [CharP k 2] in
/-- Commutativity of multiplication in any Klein 4-group. -/
lemma klein_mul_comm (x y : G) : x * y = y * x :=
  (IsKleinFour.isMulCommutative (G := G)).is_comm.comm x y

omit [Field k] [CharP k 2] in
/-- Every element in a Klein 4-group squares to `1`. -/
lemma klein_sq (x : G) : x * x = 1 :=
  IsKleinFour.mul_self x

omit [Field k] [CharP k 2] in
/-- Every Klein 4-group admits distinct non-identity generators `σ, τ`. -/
theorem klein_exists_gens : ∃ σ τ : G, σ ≠ 1 ∧ τ ≠ 1 ∧ σ ≠ τ := by
  classical
  let _ : Finite G := IsKleinFour.instFinite
  let _ := Fintype.ofFinite G
  let s : Finset G := Finset.univ.erase 1
  have hs : 1 < s.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, IsKleinFour.card_four']
    decide
  obtain ⟨σ, hσ, τ, hτ, hne⟩ := Finset.one_lt_card.mp hs
  exact ⟨σ, τ, (Finset.mem_erase.mp hσ).1, (Finset.mem_erase.mp hτ).1, hne⟩

omit [CharP k 2] in
/-- Commutativity of the group algebra `k[G]` when `G` is a Klein 4-group. -/
theorem monoidAlgebra_mul_comm (x y : k[G]) : x * y = y * x := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    induction y using MonoidAlgebra.induction_on with
    | of h =>
      simp only [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul]
      rw [klein_mul_comm g h]
    | add y₁ y₂ h₁ h₂ => rw [mul_add, add_mul, h₁, h₂]
    | smul c y hy => rw [mul_smul_comm, smul_mul_assoc, hy]
  | add x₁ x₂ h₁ h₂ => rw [add_mul, mul_add, h₁, h₂]
  | smul c x hx => rw [smul_mul_assoc, mul_smul_comm, hx]

omit [Group G] [IsKleinFour G] in
/-- Characteristic-2 negation identity in `k[G]`. -/
@[scoped simp]
lemma monoidAlgebra_neg_eq_self (x : k[G]) : -x = x := by
  apply MonoidAlgebra.ext
  refine Finsupp.ext fun g ↦ ?_
  simp [CharTwo.neg_eq]

omit [IsKleinFour G] in
/-- Characteristic-2 doubling identity in `k[G]`. -/
@[scoped simp]
lemma monoidAlgebra_add_self (x : k[G]) : x + x = 0 := by
  apply MonoidAlgebra.ext
  refine Finsupp.ext fun g ↦ ?_
  simp [CharTwo.add_self_eq_zero]

omit [Group G] [IsKleinFour G] in
/-- Characteristic-2 cancellation identity in `k`-vector spaces. -/
lemma charTwo_add_self_smul {M : Type*} [AddCommGroup M] [Module k M] (m : M) : m + m = 0 := by
  rw [← one_smul k m, ← add_smul, CharTwo.add_self_eq_zero, zero_smul]

omit [Group G] [IsKleinFour G] in
/-- In characteristic 2, `-m = m` in any `k`-vector space. -/
lemma charTwo_neg_eq_self {M : Type*} [AddCommGroup M] [Module k M] (m : M) : -m = m :=
  neg_eq_iff_add_eq_zero.mpr (charTwo_add_self_smul k m)

omit [Field k] [CharP k 2] in
/-- Characterization of all elements of `G` from distinct non-identity generators `σ, τ`. -/
lemma klein_elems (σ τ : G) (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ) (x : G) :
    x = 1 ∨ x = σ ∨ x = τ ∨ x = σ * τ := by
  by_cases h1 : x = 1
  · exact Or.inl h1
  by_cases h2 : x = σ
  · exact Or.inr (Or.inl h2)
  by_cases h3 : x = τ
  · exact Or.inr (Or.inr (Or.inl h3))
  exact Or.inr (Or.inr (Or.inr (IsKleinFour.eq_mul_of_ne_all hσ hτ hστ h1 h2 h3)))

omit [Field k] [CharP k 2] in
lemma klein_mul_ne_one {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ) :
    σ * τ ≠ 1 ∧ σ * τ ≠ σ ∧ σ * τ ≠ τ := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have : σ = τ := by
      calc σ = σ * (τ * τ) := by rw [klein_sq, mul_one]
        _ = (σ * τ) * τ := (mul_assoc _ _ _).symm
        _ = τ := by rw [h, one_mul]
    exact hστ this
  · intro h; exact hτ (mul_eq_left.mp h)
  · intro h; exact hσ (mul_eq_right.mp h)

/-- The nilpotent generator `a = σ + 1` in `k[G]`. -/
noncomputable def aGen (σ : G) : k[G] := MonoidAlgebra.single σ (1 : k) + 1

/-- The nilpotent generator `b = τ + 1` in `k[G]`. -/
noncomputable def bGen (τ : G) : k[G] := MonoidAlgebra.single τ (1 : k) + 1

omit [CharP k 2] [IsKleinFour G] in
lemma aGen_def (σ : G) : aGen k σ = MonoidAlgebra.single σ (1 : k) + 1 := rfl

omit [CharP k 2] [IsKleinFour G] in
lemma bGen_def (τ : G) : bGen k τ = MonoidAlgebra.single τ (1 : k) + 1 := rfl

@[simp]
lemma aGen_sq (σ : G) : aGen k σ * aGen k σ = 0 := by
  simp only [aGen_def, add_mul, mul_add, one_mul, mul_one, MonoidAlgebra.single_mul_single,
    klein_sq, ← MonoidAlgebra.one_def]
  calc (1 + MonoidAlgebra.single σ (1 : k)) + (MonoidAlgebra.single σ (1 : k) + 1)
      = (MonoidAlgebra.single σ (1 : k) + MonoidAlgebra.single σ (1 : k)) + (1 + 1) := by abel
    _ = 0 := by rw [monoidAlgebra_add_self, monoidAlgebra_add_self, add_zero]

@[simp]
lemma bGen_sq (τ : G) : bGen k τ * bGen k τ = 0 := by
  simp only [bGen_def, add_mul, mul_add, one_mul, mul_one, MonoidAlgebra.single_mul_single,
    klein_sq, ← MonoidAlgebra.one_def]
  calc (1 + MonoidAlgebra.single τ (1 : k)) + (MonoidAlgebra.single τ (1 : k) + 1)
      = (MonoidAlgebra.single τ (1 : k) + MonoidAlgebra.single τ (1 : k)) + (1 + 1) := by abel
    _ = 0 := by rw [monoidAlgebra_add_self, monoidAlgebra_add_self, add_zero]

omit [CharP k 2] in
lemma aGen_mul_bGen_comm (σ τ : G) : aGen k σ * bGen k τ = bGen k τ * aGen k σ :=
  monoidAlgebra_mul_comm k _ _

@[simp]
lemma aGen_add_bGen_sq (σ τ : G) :
    (aGen k σ + bGen k τ) * (aGen k σ + bGen k τ) = 0 := by
  rw [add_mul, mul_add, mul_add, aGen_sq, bGen_sq, zero_add, add_zero,
    aGen_mul_bGen_comm k σ τ, monoidAlgebra_add_self]

omit [CharP k 2] [IsKleinFour G] in
lemma aGen_mul_bGen_eq (σ τ : G) :
    aGen k σ * bGen k τ =
      MonoidAlgebra.single (σ * τ) (1 : k) + MonoidAlgebra.single σ 1 +
        MonoidAlgebra.single τ 1 + 1 := by
  simp only [aGen_def, bGen_def, add_mul, mul_add, one_mul, mul_one,
    MonoidAlgebra.single_mul_single]
  abel

omit [CharP k 2] in
lemma aGen_mul_bGen_ne_zero {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ) :
    aGen k σ * bGen k τ ≠ 0 := by
  intro h
  have hne := klein_mul_ne_one hσ hτ hστ
  have hc := congrArg (fun x : k[G] ↦ x.coeff (σ * τ)) h
  rw [aGen_mul_bGen_eq] at hc
  classical
  simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, hne.1, hne.2.1, hne.2.2] at hc

/-- Standard `k`-basis `{1, a, b, ab}` of `k[G]` (Remark 2.1(i)). -/
noncomputable def kleinBasis {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ) :
    Module.Basis (Fin 4) k k[G] := by
  classical
  let v : Fin 4 → k[G] := fun i ↦ match i with
    | 0 => 1
    | 1 => aGen k σ
    | 2 => bGen k τ
    | 3 => aGen k σ * bGen k τ
  have hv_lin : LinearIndependent k v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_four] at hc
    dsimp only [v] at hc
    rw [aGen_mul_bGen_eq, aGen_def, bGen_def, MonoidAlgebra.one_def] at hc
    have h1 := congrArg (fun x : k[G] ↦ x.coeff (1 : G)) hc
    have h2 := congrArg (fun x : k[G] ↦ x.coeff σ) hc
    have h3 := congrArg (fun x : k[G] ↦ x.coeff τ) hc
    have h4 := congrArg (fun x : k[G] ↦ x.coeff (σ * τ)) hc
    have hne := klein_mul_ne_one hσ hτ hστ
    simp only [MonoidAlgebra.coeff_zero, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul,
      MonoidAlgebra.coeff_single, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at h1 h2 h3 h4
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hσ.symm,
      Finsupp.single_eq_of_ne hτ.symm, Finsupp.single_eq_of_ne hne.1.symm] at h1
    rw [Finsupp.single_eq_of_ne hσ, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hστ, Finsupp.single_eq_of_ne hne.2.1.symm] at h2
    rw [Finsupp.single_eq_of_ne hτ, Finsupp.single_eq_of_ne hστ.symm,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.2.2.symm] at h3
    rw [Finsupp.single_eq_of_ne hne.1, Finsupp.single_eq_of_ne hne.2.1,
      Finsupp.single_eq_of_ne hne.2.2, Finsupp.single_eq_same] at h4
    simp only [mul_one, mul_zero, add_zero, zero_add] at h1 h2 h3 h4
    have hc3 : c 3 = 0 := by simpa using h4
    have hc2 : c 2 = 0 := by simpa [hc3] using h3
    have hc1 : c 1 = 0 := by simpa [hc3] using h2
    have hc0 : c 0 = 0 := by simpa [hc1, hc2, hc3] using h1
    intro i; fin_cases i <;> assumption
  have hv_span : Submodule.span k (Set.range v) = ⊤ := by
    have hmem : ∀ g : G, MonoidAlgebra.single g (1 : k) ∈ Submodule.span k (Set.range v) := by
      intro g
      have h0 : (1 : k[G]) ∈ Submodule.span k (Set.range v) := Submodule.subset_span ⟨0, rfl⟩
      have ha : aGen k σ ∈ Submodule.span k (Set.range v) := Submodule.subset_span ⟨1, rfl⟩
      have hb : bGen k τ ∈ Submodule.span k (Set.range v) := Submodule.subset_span ⟨2, rfl⟩
      have hab : aGen k σ * bGen k τ ∈ Submodule.span k (Set.range v) :=
        Submodule.subset_span ⟨3, rfl⟩
      rcases klein_elems σ τ hσ hτ hστ g with h | h | h | h
      · rw [h]; simpa [MonoidAlgebra.one_def] using h0
      · rw [h, show MonoidAlgebra.single σ (1 : k) = aGen k σ + 1 by
          rw [aGen_def, add_assoc, monoidAlgebra_add_self, add_zero]]
        exact add_mem ha h0
      · rw [h, show MonoidAlgebra.single τ (1 : k) = bGen k τ + 1 by
          rw [bGen_def, add_assoc, monoidAlgebra_add_self, add_zero]]
        exact add_mem hb h0
      · rw [h, show MonoidAlgebra.single (σ * τ) (1 : k) =
            aGen k σ * bGen k τ + aGen k σ + bGen k τ + 1 by
          rw [aGen_mul_bGen_eq, aGen_def, bGen_def]
          calc MonoidAlgebra.single (σ * τ) (1 : k)
              = MonoidAlgebra.single (σ * τ) (1 : k) + 0 + 0 + 0 := by simp
            _ = (MonoidAlgebra.single (σ * τ) (1 : k) + MonoidAlgebra.single σ 1 +
                  MonoidAlgebra.single τ 1 + 1) + (MonoidAlgebra.single σ 1 + 1) +
                  (MonoidAlgebra.single τ 1 + 1) + 1 := by
                have h2s : MonoidAlgebra.single σ (1 : k) + MonoidAlgebra.single σ 1 = 0 :=
                  monoidAlgebra_add_self k _
                have h2t : MonoidAlgebra.single τ (1 : k) + MonoidAlgebra.single τ 1 = 0 :=
                  monoidAlgebra_add_self k _
                have h2o : (1 : k[G]) + 1 = 0 := monoidAlgebra_add_self k _
                calc MonoidAlgebra.single (σ * τ) (1 : k) + 0 + 0 + 0
                    = MonoidAlgebra.single (σ * τ) (1 : k) + (MonoidAlgebra.single σ 1 +
                        MonoidAlgebra.single σ 1) + (MonoidAlgebra.single τ 1 +
                        MonoidAlgebra.single τ 1) + ((1 + 1) + (1 + 1)) := by
                      simp only [h2s, h2t, h2o, add_zero]
                  _ = _ := by abel]
        exact add_mem (add_mem (add_mem hab ha) hb) h0
    have hall : ∀ x : k[G], x ∈ Submodule.span k (Set.range v) := by
      intro x
      induction x using MonoidAlgebra.induction_on with
      | of g => rw [MonoidAlgebra.of_apply]; exact hmem g
      | add x₁ x₂ h₁ h₂ => exact add_mem h₁ h₂
      | smul c x hx => exact Submodule.smul_mem _ c hx
    rw [eq_top_iff]
    intro x _
    exact hall x
  exact Module.Basis.mk hv_lin (le_of_eq hv_span.symm)

@[simp]
lemma kleinBasis_apply {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ) (i : Fin 4) :
    kleinBasis k hσ hτ hστ i = ![1, aGen k σ, bGen k τ, aGen k σ * bGen k τ] i := by
  fin_cases i <;> simp [kleinBasis]

/-- `k[G]` is finite-dimensional of dimension 4 over `k`. -/
lemma klein_finrank_eq_four : Module.finrank k k[G] = 4 := by
  obtain ⟨σ, τ, hσ, hτ, hστ⟩ := klein_exists_gens (G := G)
  exact (Module.finrank_eq_card_basis (kleinBasis k hσ hτ hστ)).trans (by simp)

/-- Every element of `k[G]` expands uniquely in `{1, a, b, ab}`. -/
lemma klein_basis_decomp {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ) (x : k[G]) :
    ∃! (c : Fin 4 → k),
      x = c 0 • 1 + c 1 • aGen k σ + c 2 • bGen k τ + c 3 • (aGen k σ * bGen k τ) := by
  let B := kleinBasis k hσ hτ hστ
  refine ⟨fun i ↦ B.repr x i, ?_, fun c hc ↦ funext fun i ↦ ?_⟩
  · have hsum := (B.sum_repr x).symm
    rw [Fin.sum_univ_four] at hsum
    simpa [B] using hsum
  · have h0 : (1 : k[G]) = B 0 := by simp [B]
    have h1 : aGen k σ = B 1 := by simp [B]
    have h2 : bGen k τ = B 2 := by simp [B]
    have h3 : aGen k σ * bGen k τ = B 3 := by simp [B]
    rw [h3, h0, h1, h2] at hc
    have hi := congrArg (fun f : Fin 4 →₀ k ↦ f i) (congrArg B.repr hc)
    simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.coe_add, Finsupp.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply] at hi
    fin_cases i <;> simpa using hi.symm

/-- Algebra isomorphism `k[G] ≃ₐ[k] k[a,b] / ⟨a², b²⟩` (Section 2.A). -/
noncomputable def kleinTruncatedAlgEquiv {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ) :
    k[G] ≃ₐ[k]
      (MvPolynomial (Fin 2) k ⧸
        Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 2,
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2}) := by
  classical
  let I : Ideal (MvPolynomial (Fin 2) k) :=
    Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 2,
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2}
  let qA : MvPolynomial (Fin 2) k ⧸ I := Ideal.Quotient.mk I (MvPolynomial.X 0)
  let qB : MvPolynomial (Fin 2) k ⧸ I := Ideal.Quotient.mk I (MvPolynomial.X 1)
  have hqA2 : qA * qA = 0 := by
    rw [← sq, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  have hqB2 : qB * qB = 0 := by
    rw [← sq, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  have htwo : ∀ z : MvPolynomial (Fin 2) k ⧸ I, z + z = 0 := fun z ↦ by
    induction z using Quotient.inductionOn with
    | _ p =>
      change Ideal.Quotient.mk I p + Ideal.Quotient.mk I p = 0
      rw [← map_add, show p + p = 0 from CharTwo.add_self_eq_zero p, map_zero]
  have huA : (1 + qA) * (1 + qA) = 1 := by
    calc (1 + qA) * (1 + qA) = 1 + (qA + qA) + qA * qA := by ring
      _ = 1 := by rw [htwo qA, hqA2, add_zero, add_zero]
  have huB : (1 + qB) * (1 + qB) = 1 := by
    calc (1 + qB) * (1 + qB) = 1 + (qB + qB) + qB * qB := by ring
      _ = 1 := by rw [htwo qB, hqB2, add_zero, add_zero]
  have huAB : ((1 + qA) * (1 + qB)) * ((1 + qA) * (1 + qB)) = 1 := by
    calc ((1 + qA) * (1 + qB)) * ((1 + qA) * (1 + qB))
        = ((1 + qA) * (1 + qA)) * ((1 + qB) * (1 + qB)) := by ring
      _ = 1 := by rw [huA, huB, mul_one]
  let eG : G →* MvPolynomial (Fin 2) k ⧸ I :=
    { toFun := fun g ↦
        if g = 1 then 1
        else if g = σ then 1 + qA
        else if g = τ then 1 + qB
        else (1 + qA) * (1 + qB)
      map_one' := by simp
      map_mul' := fun x y ↦ by
        have hne := klein_mul_ne_one hσ hτ hστ
        rcases klein_elems σ τ hσ hτ hστ x with hx | hx | hx | hx <;>
        rcases klein_elems σ τ hσ hτ hστ y with hy | hy | hy | hy <;>
        rw [hx, hy]
        · simp
        · simp [hσ]
        · simp [hτ, hστ.symm]
        · simp [hne.1, hne.2.1, hne.2.2]
        · simp [hσ]
        · simp [hσ, klein_sq, huA]
        · simp [hσ, hτ, hστ.symm, hne.1, hne.2.1, hne.2.2]
        · simp only [hσ, hne.1, hne.2.1, hne.2.2, ↓reduceIte]
          rw [show σ * (σ * τ) = τ by rw [← mul_assoc, klein_sq, one_mul]]
          simp only [hτ, hστ.symm, ↓reduceIte]
          calc (1 + qB) = ((1 + qA) * (1 + qA)) * (1 + qB) := by rw [huA, one_mul]
            _ = (1 + qA) * ((1 + qA) * (1 + qB)) := by ring
        · simp [hτ, hστ.symm]
        · simp only [hτ, hστ.symm, hσ, ↓reduceIte]
          simp only [klein_mul_comm τ σ, hne.1, hne.2.1, hne.2.2, ↓reduceIte]
          ring
        · simp [hτ, hστ.symm, klein_sq, huB]
        · simp only [hτ, hστ.symm, hne.1, hne.2.1, hne.2.2, ↓reduceIte]
          rw [show τ * (σ * τ) = σ by rw [klein_mul_comm σ τ, ← mul_assoc, klein_sq, one_mul]]
          simp only [hσ, ↓reduceIte]
          calc (1 + qA) = (1 + qA) * ((1 + qB) * (1 + qB)) := by rw [huB, mul_one]
            _ = (1 + qB) * ((1 + qA) * (1 + qB)) := by ring
        · simp [hne.1, hne.2.1, hne.2.2]
        · simp only [hne.1, hne.2.1, hne.2.2, hσ, ↓reduceIte]
          rw [show σ * τ * σ = τ by rw [klein_mul_comm σ τ, mul_assoc, klein_sq, mul_one]]
          simp only [hτ, hστ.symm, ↓reduceIte]
          calc (1 + qB) = ((1 + qA) * (1 + qA)) * (1 + qB) := by rw [huA, one_mul]
            _ = (1 + qA) * (1 + qB) * (1 + qA) := by ring
        · simp only [hne.1, hne.2.1, hne.2.2, hτ, hστ.symm, ↓reduceIte]
          rw [mul_assoc, klein_sq, mul_one]
          simp only [hσ, ↓reduceIte]
          calc (1 + qA) = (1 + qA) * ((1 + qB) * (1 + qB)) := by rw [huB, mul_one]
            _ = (1 + qA) * (1 + qB) * (1 + qB) := by ring
        · simp only [hne.1, hne.2.1, hne.2.2, ↓reduceIte, klein_sq, huAB] }
  let fwd : k[G] →ₐ[k] (MvPolynomial (Fin 2) k ⧸ I) :=
    MonoidAlgebra.lift k (MvPolynomial (Fin 2) k ⧸ I) G eG
  let _ : CommSemiring k[G] :=
    { (inferInstance : Semiring k[G]) with mul_comm := monoidAlgebra_mul_comm k }
  let bwdPoly : MvPolynomial (Fin 2) k →ₐ[k] k[G] :=
    MvPolynomial.aeval fun i : Fin 2 ↦ if i = 0 then aGen k σ else bGen k τ
  have hbwdI : ∀ a ∈ I, (bwdPoly : MvPolynomial (Fin 2) k →+* k[G]) a = 0 := by
    have hle : I ≤ RingHom.ker bwdPoly.toRingHom := by
      rw [Ideal.span_le]
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · simp [bwdPoly, sq]
      · simp [bwdPoly, sq]
    exact fun a ha ↦ hle ha
  let bwd : (MvPolynomial (Fin 2) k ⧸ I) →ₐ[k] k[G] :=
    Ideal.Quotient.liftₐ I bwdPoly hbwdI
  have hbwd_mk : ∀ p, bwd (Ideal.Quotient.mk I p) = bwdPoly p := fun _ ↦ rfl
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · have h1 : eG σ = 1 + qA := by dsimp [eG]; simp [hσ]
      change fwd (bwd qA) = qA
      dsimp only [qA]
      rw [hbwd_mk]
      simp only [bwdPoly, MvPolynomial.aeval_X, Fin.isValue, ↓reduceIte, aGen_def]
      rw [map_add, map_one]
      simp only [fwd, MonoidAlgebra.lift_single, one_smul, h1]
      calc (1 + qA) + 1 = qA + (1 + 1) := by ring
        _ = qA := by rw [htwo 1, add_zero]
    · have h1 : eG τ = 1 + qB := by dsimp [eG]; simp [hτ, hστ.symm]
      change fwd (bwd qB) = qB
      dsimp only [qB]
      rw [hbwd_mk]
      simp only [bwdPoly, MvPolynomial.aeval_X, Fin.isValue, one_ne_zero, ↓reduceIte, bGen_def]
      rw [map_add, map_one]
      simp only [fwd, MonoidAlgebra.lift_single, one_smul, h1]
      calc (1 + qB) + 1 = qB + (1 + 1) := by ring
        _ = qB := by rw [htwo 1, add_zero]
  · refine AlgHom.ext fun x ↦ ?_
    induction x using MonoidAlgebra.induction_on with
    | of g =>
      change bwd (fwd (MonoidAlgebra.single g (1 : k))) = MonoidAlgebra.single g (1 : k)
      have hne := klein_mul_ne_one hσ hτ hστ
      rcases klein_elems σ τ hσ hτ hστ g with hg | hg | hg | hg <;> rw [hg]
      · simp only [fwd, MonoidAlgebra.lift_single, one_smul, map_one, MonoidAlgebra.one_def]
      · have h1 : eG σ = 1 + qA := by dsimp [eG]; simp [hσ]
        simp only [fwd, MonoidAlgebra.lift_single, one_smul, h1, map_add, map_one]
        dsimp only [qA]
        rw [hbwd_mk]
        simp only [bwdPoly, MvPolynomial.aeval_X, Fin.isValue, ↓reduceIte, aGen_def]
        calc 1 + (MonoidAlgebra.single σ (1 : k) + 1)
            = MonoidAlgebra.single σ (1 : k) + (1 + 1) := by abel
          _ = MonoidAlgebra.single σ (1 : k) := by rw [monoidAlgebra_add_self, add_zero]
      · have h1 : eG τ = 1 + qB := by dsimp [eG]; simp [hτ, hστ.symm]
        simp only [fwd, MonoidAlgebra.lift_single, one_smul, h1, map_add, map_one]
        dsimp only [qB]
        rw [hbwd_mk]
        simp only [bwdPoly, MvPolynomial.aeval_X, Fin.isValue, one_ne_zero, ↓reduceIte, bGen_def]
        calc 1 + (MonoidAlgebra.single τ (1 : k) + 1)
            = MonoidAlgebra.single τ (1 : k) + (1 + 1) := by abel
          _ = MonoidAlgebra.single τ (1 : k) := by rw [monoidAlgebra_add_self, add_zero]
      · have he : eG (σ * τ) = (1 + qA) * (1 + qB) := by
          dsimp [eG]; simp [hne.1, hne.2.1, hne.2.2]
        simp only [fwd, MonoidAlgebra.lift_single, one_smul, he, map_mul, map_add, map_one]
        dsimp only [qA, qB]
        rw [hbwd_mk, hbwd_mk]
        simp only [bwdPoly, MvPolynomial.aeval_X, Fin.isValue, ↓reduceIte, one_ne_zero,
          aGen_def, bGen_def]
        have hs : 1 + (MonoidAlgebra.single σ (1 : k) + 1) = MonoidAlgebra.single σ (1 : k) := by
          calc 1 + (MonoidAlgebra.single σ (1 : k) + 1)
              = MonoidAlgebra.single σ (1 : k) + (1 + 1) := by abel
            _ = MonoidAlgebra.single σ (1 : k) := by rw [monoidAlgebra_add_self, add_zero]
        have ht : 1 + (MonoidAlgebra.single τ (1 : k) + 1) = MonoidAlgebra.single τ (1 : k) := by
          calc 1 + (MonoidAlgebra.single τ (1 : k) + 1)
              = MonoidAlgebra.single τ (1 : k) + (1 + 1) := by abel
            _ = MonoidAlgebra.single τ (1 : k) := by rw [monoidAlgebra_add_self, add_zero]
        rw [hs, ht, MonoidAlgebra.single_mul_single, one_mul]
    | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | smul c x hx => simp only [map_smul, hx]

/-- Membership characterization of the Jacobson ideal `⟨a, b⟩` of `k[G]`. -/
lemma klein_jacobson_ideal_mem_iff {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)
    (x : k[G]) :
    x ∈ Ideal.span ({aGen k σ, bGen k τ} : Set k[G]) ↔
      ∃ c₁ c₂ c₃ : k,
        x = c₁ • aGen k σ + c₂ • bGen k τ + c₃ • (aGen k σ * bGen k τ) := by
  constructor
  · intro hx
    refine Submodule.span_induction (p := fun y _ ↦ ∃ c₁ c₂ c₃ : k,
        y = c₁ • aGen k σ + c₂ • bGen k τ + c₃ • (aGen k σ * bGen k τ)) ?_ ?_ ?_ ?_ hx
    · intro y hy
      rcases hy with rfl | rfl
      · exact ⟨1, 0, 0, by simp⟩
      · exact ⟨0, 1, 0, by simp⟩
    · exact ⟨0, 0, 0, by simp⟩
    · rintro y z _ _ ⟨c₁, c₂, c₃, rfl⟩ ⟨d₁, d₂, d₃, rfl⟩
      exact ⟨c₁ + d₁, c₂ + d₂, c₃ + d₃, by simp [add_smul]; abel⟩
    · rintro r y _ ⟨c₁, c₂, c₃, rfl⟩
      obtain ⟨d, hd, -⟩ := klein_basis_decomp k hσ hτ hστ r
      rw [smul_eq_mul, hd]
      refine ⟨d 0 * c₁, d 0 * c₂, d 0 * c₃ + d 1 * c₂ + d 2 * c₁, ?_⟩
      let _ : CommRing k[G] :=
        { (inferInstance : Ring k[G]) with mul_comm := monoidAlgebra_mul_comm k }
      have ha2 : aGen k σ * aGen k σ = 0 := aGen_sq k σ
      have hb2 : bGen k τ * bGen k τ = 0 := bGen_sq k τ
      simp only [Algebra.smul_def, map_add, map_mul, mul_add, add_mul, mul_one]
      linear_combination
        (algebraMap k k[G] (d 1) * algebraMap k k[G] c₁) * ha2 +
        (algebraMap k k[G] (d 2) * algebraMap k k[G] c₂) * hb2 +
        (algebraMap k k[G] (d 1) * algebraMap k k[G] c₃ * bGen k τ) * ha2 +
        (algebraMap k k[G] (d 2) * algebraMap k k[G] c₃ * aGen k σ) * hb2 +
        (algebraMap k k[G] (d 3) * algebraMap k k[G] c₁ * bGen k τ) * ha2 +
        (algebraMap k k[G] (d 3) * algebraMap k k[G] c₂ * aGen k σ) * hb2 +
        (algebraMap k k[G] (d 3) * algebraMap k k[G] c₃ * bGen k τ * bGen k τ) * ha2
  · rintro ⟨c₁, c₂, c₃, rfl⟩
    have ha : aGen k σ ∈ Ideal.span ({aGen k σ, bGen k τ} : Set k[G]) :=
      Ideal.subset_span (Set.mem_insert _ _)
    have hb : bGen k τ ∈ Ideal.span ({aGen k σ, bGen k τ} : Set k[G]) :=
      Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    refine add_mem (add_mem ?_ ?_) ?_
    · rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ ha
    · rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hb
    · rw [Algebra.smul_def, ← mul_assoc]; exact Ideal.mul_mem_left _ _ hb

/-- Every element in `⟨a, b⟩` squares to zero over a field of characteristic 2. -/
lemma klein_jacobson_sq_zero {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)
    {x : k[G]} (hx : x ∈ Ideal.span ({aGen k σ, bGen k τ} : Set k[G])) : x * x = 0 := by
  rw [klein_jacobson_ideal_mem_iff k hσ hτ hστ] at hx
  rcases hx with ⟨c₁, c₂, c₃, rfl⟩
  let _ : CommRing k[G] :=
    { (inferInstance : Ring k[G]) with mul_comm := monoidAlgebra_mul_comm k }
  have ha2 : aGen k σ * aGen k σ = 0 := aGen_sq k σ
  have hb2 : bGen k τ * bGen k τ = 0 := bGen_sq k τ
  have h0 : ∀ z : k[G], z + z = 0 := fun z ↦ monoidAlgebra_add_self k z
  simp only [Algebra.smul_def]
  have hsub : (algebraMap k k[G] c₁ * aGen k σ + algebraMap k k[G] c₂ * bGen k τ +
      algebraMap k k[G] c₃ * (aGen k σ * bGen k τ)) *
      (algebraMap k k[G] c₁ * aGen k σ + algebraMap k k[G] c₂ * bGen k τ +
        algebraMap k k[G] c₃ * (aGen k σ * bGen k τ)) =
      (algebraMap k k[G] (c₁ * c₂) * (aGen k σ * bGen k τ) +
        algebraMap k k[G] (c₁ * c₂) * (aGen k σ * bGen k τ)) := by
    simp only [map_mul]
    linear_combination
      (algebraMap k k[G] c₁ * algebraMap k k[G] c₁) * ha2 +
      (algebraMap k k[G] c₂ * algebraMap k k[G] c₂) * hb2 +
      (2 * algebraMap k k[G] c₁ * algebraMap k k[G] c₃ * bGen k τ) * ha2 +
      (2 * algebraMap k k[G] c₂ * algebraMap k k[G] c₃ * aGen k σ) * hb2 +
      (algebraMap k k[G] c₃ * algebraMap k k[G] c₃ * bGen k τ * bGen k τ) * ha2
  rw [hsub, h0]

omit [IsKleinFour G] in
/-- Helper: `r • 1 + n` is a unit in `k[G]` whenever `r ≠ 0` and `n² = 0`. -/
private lemma klein_isUnit_smul_one_add_sq_zero {r : k} {n : k[G]}
    (hr : r ≠ 0) (hn2 : n * n = 0) : IsUnit (r • (1 : k[G]) + n) := by
  refine ⟨⟨r • 1 + n, r⁻¹ • 1 + (r⁻¹ * r⁻¹) • n, ?_, ?_⟩, rfl⟩
  · calc (r • (1 : k[G]) + n) * (r⁻¹ • 1 + (r⁻¹ * r⁻¹) • n)
        = (r • (1 : k[G])) * (r⁻¹ • 1) + (r • (1 : k[G])) * ((r⁻¹ * r⁻¹) • n) +
            (n * (r⁻¹ • (1 : k[G])) + n * ((r⁻¹ * r⁻¹) • n)) := by
          rw [add_mul, mul_add, mul_add]
      _ = (r * r⁻¹) • (1 : k[G]) + (r * (r⁻¹ * r⁻¹)) • n +
            (r⁻¹ • n + (r⁻¹ * r⁻¹) • (n * n)) := by
          rw [smul_mul_smul_comm, mul_one, smul_mul_smul_comm, one_mul, mul_smul_comm, mul_one,
            mul_smul_comm]
      _ = 1 + (r⁻¹ • n + r⁻¹ • n) := by
          rw [mul_inv_cancel₀ hr, one_smul, ← mul_assoc, mul_inv_cancel₀ hr, one_mul, hn2,
            smul_zero, add_zero, add_assoc]
      _ = 1 := by rw [monoidAlgebra_add_self, add_zero]
  · calc (r⁻¹ • (1 : k[G]) + (r⁻¹ * r⁻¹) • n) * (r • 1 + n)
        = (r⁻¹ • (1 : k[G])) * (r • 1) + (r⁻¹ • (1 : k[G])) * n +
            (((r⁻¹ * r⁻¹) • n) * (r • (1 : k[G])) + ((r⁻¹ * r⁻¹) • n) * n) := by
          rw [add_mul, mul_add, mul_add]
      _ = (r⁻¹ * r) • (1 : k[G]) + r⁻¹ • n +
            (((r⁻¹ * r⁻¹) * r) • n + (r⁻¹ * r⁻¹) • (n * n)) := by
          rw [smul_mul_smul_comm, mul_one, smul_mul_assoc, one_mul, smul_mul_smul_comm, mul_one,
            smul_mul_assoc]
      _ = 1 + (r⁻¹ • n + r⁻¹ • n) := by
          rw [inv_mul_cancel₀ hr, one_smul, mul_assoc, inv_mul_cancel₀ hr, mul_one, hn2,
            smul_zero, add_zero, add_assoc]
      _ = 1 := by rw [monoidAlgebra_add_self, add_zero]

/-- An element of `k[G]` is a unit iff its `1`-coefficient is nonzero; `k[G]` is local
(Remark 2.1(i)). -/
theorem klein_isLocalRing : IsLocalRing k[G] := by
  obtain ⟨σ, τ, hσ, hτ, hστ⟩ := klein_exists_gens (G := G)
  let _ : Nontrivial k[G] := inferInstance
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x ↦ ?_
  obtain ⟨c, hx, -⟩ := klein_basis_decomp k hσ hτ hστ x
  let n : k[G] := c 1 • aGen k σ + c 2 • bGen k τ + c 3 • (aGen k σ * bGen k τ)
  have hn_mem : n ∈ Ideal.span ({aGen k σ, bGen k τ} : Set k[G]) :=
    (klein_jacobson_ideal_mem_iff k hσ hτ hστ n).mpr ⟨c 1, c 2, c 3, rfl⟩
  have hn2 : n * n = 0 := klein_jacobson_sq_zero k hσ hτ hστ hn_mem
  by_cases hc0 : c 0 = 0
  · right
    have h1x : 1 - x = (1 : k) • 1 + n := by
      rw [sub_eq_add_neg, monoidAlgebra_neg_eq_self, hx, hc0, zero_smul, zero_add, one_smul]
    exact h1x ▸ klein_isUnit_smul_one_add_sq_zero k one_ne_zero hn2
  · left
    have hx' : x = c 0 • 1 + n := by rw [hx]; simp [n, add_assoc]
    exact hx' ▸ klein_isUnit_smul_one_add_sq_zero k hc0 hn2

omit [CharP k 2] in
/-- `k[G]` is a finite-dimensional, hence Artinian, local ring (Remark 2.1(i)). -/
theorem klein_isArtinianRing : IsArtinianRing k[G] :=
  let _ : Finite G := IsKleinFour.instFinite
  IsArtinianRing.of_finite k k[G]

/-- Characterization of the Jacobson radical `Ring.jacobson k[G] = ⟨a, b⟩` (Remark 2.1(i)). -/
theorem klein_jacobson_eq {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ) :
    Ring.jacobson k[G] = Ideal.span {aGen k σ, bGen k τ} := by
  let _ := klein_isLocalRing k (G := G)
  apply le_antisymm
  · intro x hx
    obtain ⟨c, rfl, -⟩ := klein_basis_decomp k hσ hτ hστ x
    by_cases hc0 : c 0 = 0
    · rw [hc0, zero_smul, zero_add]
      exact (klein_jacobson_ideal_mem_iff k hσ hτ hστ _).mpr ⟨c 1, c 2, c 3, by simp [add_assoc]⟩
    · exfalso
      let n : k[G] := c 1 • aGen k σ + c 2 • bGen k τ + c 3 • (aGen k σ * bGen k τ)
      have hn : n ∈ Ideal.span ({aGen k σ, bGen k τ} : Set k[G]) :=
        (klein_jacobson_ideal_mem_iff k hσ hτ hστ n).mpr ⟨c 1, c 2, c 3, rfl⟩
      have hunit : IsUnit (c 0 • (1 : k[G]) + c 1 • aGen k σ + c 2 • bGen k τ +
          c 3 • (aGen k σ * bGen k τ)) := by
        rw [show c 0 • (1 : k[G]) + c 1 • aGen k σ + c 2 • bGen k τ +
            c 3 • (aGen k σ * bGen k τ) = c 0 • 1 + n by simp only [n]; abel]
        exact klein_isUnit_smul_one_add_sq_zero k hc0 (klein_jacobson_sq_zero k hσ hτ hστ hn)
      exact (TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mp hx) hunit
  · rw [Ideal.span_le]
    intro x hx
    refine TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦ ⟨2, ?_⟩
    have hyxI : y * x ∈ Ideal.span ({aGen k σ, bGen k τ} : Set k[G]) :=
      Ideal.mul_mem_left _ y (Ideal.subset_span hx)
    rw [sq]
    exact klein_jacobson_sq_zero k hσ hτ hστ hyxI

/-- `⟨ab⟩` is the unique minimal nonzero ideal (socle) of `k[G]` (Remark 2.1(i)). -/
theorem klein_socle_le_of_ne_zero {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)
    {I : Ideal k[G]} (hI : I ≠ ⊥) : Ideal.span {aGen k σ * bGen k τ} ≤ I := by
  rw [Ideal.span_singleton_le_iff_mem]
  obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨c, rfl, -⟩ := klein_basis_decomp k hσ hτ hστ x
  have ha2 := aGen_sq k σ
  have hb2 := bGen_sq k τ
  have haba : (aGen k σ * bGen k τ) * aGen k σ = 0 := by
    rw [aGen_mul_bGen_comm k σ τ, mul_assoc, ha2, mul_zero]
  have habb : (aGen k σ * bGen k τ) * bGen k τ = 0 := by
    rw [mul_assoc, hb2, mul_zero]
  have habab : (aGen k σ * bGen k τ) * (aGen k σ * bGen k τ) = 0 := by
    rw [← mul_assoc, haba, zero_mul]
  by_cases hc0 : c 0 = 0
  · by_cases hc1 : c 1 = 0
    · by_cases hc2 : c 2 = 0
      · have hc3 : c 3 ≠ 0 := fun h ↦ hx0 (by simp [hc0, hc1, hc2, h])
        have hm := I.mul_mem_left ((c 3)⁻¹ • (1 : k[G])) hxI
        have eq1 : ((c 3)⁻¹ • (1 : k[G])) *
            (c 0 • 1 + c 1 • aGen k σ + c 2 • bGen k τ + c 3 • (aGen k σ * bGen k τ)) =
            aGen k σ * bGen k τ := by
          simp only [hc0, hc1, hc2, zero_smul, zero_add]
          rw [smul_mul_smul_comm, one_mul, inv_mul_cancel₀ hc3, one_smul]
        rwa [← eq1]
      · have hm := I.mul_mem_left ((c 2)⁻¹ • aGen k σ) hxI
        have eq1 : ((c 2)⁻¹ • aGen k σ) * (c 0 • 1 + c 1 • aGen k σ + c 2 • bGen k τ +
            c 3 • (aGen k σ * bGen k τ)) = aGen k σ * bGen k τ := by
          simp only [hc0, hc1, zero_smul, zero_add]
          rw [mul_add, smul_mul_smul_comm, smul_mul_smul_comm, ← mul_assoc, ha2, zero_mul,
            smul_zero, add_zero, inv_mul_cancel₀ hc2, one_smul]
        rwa [← eq1]
    · have hm := I.mul_mem_left ((c 1)⁻¹ • bGen k τ) hxI
      have eq1 : ((c 1)⁻¹ • bGen k τ) * (c 0 • 1 + c 1 • aGen k σ + c 2 • bGen k τ +
          c 3 • (aGen k σ * bGen k τ)) = aGen k σ * bGen k τ := by
        simp only [hc0, zero_smul, zero_add]
        rw [mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
          hb2, smul_zero, add_zero, (aGen_mul_bGen_comm k σ τ).symm, ← mul_assoc,
          (aGen_mul_bGen_comm k σ τ).symm, mul_assoc, hb2, mul_zero, smul_zero, add_zero,
          inv_mul_cancel₀ hc1, one_smul]
      rwa [← eq1]
  · have hm := I.mul_mem_left ((c 0)⁻¹ • (aGen k σ * bGen k τ)) hxI
    have eq1 : ((c 0)⁻¹ • (aGen k σ * bGen k τ)) * (c 0 • 1 + c 1 • aGen k σ + c 2 • bGen k τ +
        c 3 • (aGen k σ * bGen k τ)) = aGen k σ * bGen k τ := by
      rw [mul_add, mul_add, mul_add, smul_mul_smul_comm, mul_one, inv_mul_cancel₀ hc0, one_smul,
        smul_mul_smul_comm, haba, smul_zero, add_zero, smul_mul_smul_comm, habb, smul_zero,
        add_zero, smul_mul_smul_comm, habab, smul_zero, add_zero]
    rwa [← eq1]

omit [CharP k 2] in
/-- `k[G]` is self-injective (Remark 2.1(ii)). -/
theorem klein_moduleInjective_self : Module.Injective k[G] k[G] :=
  let _ : Finite G := IsKleinFour.instFinite
  MonoidAlgebra.moduleInjective_self

/-- Projective and free `k[G]`-modules coincide because `k[G]` is local (Remark 2.1(ii)). -/
theorem klein_moduleProjective_iff_moduleFree (M : Type*) [AddCommGroup M] [Module k[G] M] :
    Module.Projective k[G] M ↔ Module.Free k[G] M := by
  let _ := klein_isLocalRing k (G := G)
  exact Module.projective_iff_free_of_isLocalRing

end KleinGroupAlgebra

section KleinUniversePoly

/-- Projective and injective `k[G]`-modules coincide across all universes (Remark 2.1(ii)). -/
theorem klein_moduleProjective_iff_moduleInjective {k : Type u} {G : Type v}
    [Field k] [CharP k 2] [Group G] [IsKleinFour G]
    (M : Type w) [AddCommGroup M] [Module k[G] M] :
    Module.Projective k[G] M ↔ Module.Injective k[G] M := by
  let _ : Finite G := IsKleinFour.instFinite
  let _ : FiniteDimensional k k[G] := Module.Finite.of_basis (MonoidAlgebra.basis G k)
  let φ := PaperLib.MonoidAlgebra.isFrobeniusFunctional_identityTrace (R := k) (G := G)
  refine ⟨fun _ ↦ φ.moduleInjective_of_projective M, fun _ ↦ ?_⟩
  by_cases hsub : Subsingleton M
  · exact Module.Projective.of_equiv (LinearEquiv.ofSubsingleton (Fin 0 → k[G]) M)
  · have hnt : Nontrivial M := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨m, hm⟩ := exists_ne (0 : M)
    have hf : Function.Injective (fun c : k ↦ (c • (1 : k[G])) • m) := by
      intro c₁ c₂ hc
      dsimp only at hc
      by_contra hne
      have h0 : ((c₁ - c₂) • (1 : k[G])) • m = 0 := by
        rw [sub_smul, sub_smul, hc, sub_self]
      have hm0 : m = 0 := by
        calc m = (1 : k[G]) • m := (one_smul _ _).symm
          _ = (((c₁ - c₂)⁻¹ • (1 : k[G])) * ((c₁ - c₂) • (1 : k[G]))) • m := by
            rw [smul_mul_smul_comm, mul_one, inv_mul_cancel₀ (sub_ne_zero.mpr hne)]
            simp
          _ = ((c₁ - c₂)⁻¹ • (1 : k[G])) • (((c₁ - c₂) • (1 : k[G])) • m) := mul_smul _ _ _
          _ = 0 := by rw [h0, smul_zero]
      exact hm hm0
    have hSmallK : Small.{w} k := small_of_injective hf
    let _ := hSmallK
    have hSmallFin : Small.{w} (Fin 4) := small_map (Equiv.ulift.{w, 0} (α := Fin 4)).symm
    let _ := hSmallFin
    obtain ⟨σ, τ, hσ, hτ, hστ⟩ := klein_exists_gens (G := G)
    let eKG : k[G] ≃ (Fin 4 → k) :=
      (kleinBasis k hσ hτ hστ).repr.toEquiv.trans Finsupp.equivFunOnFinite
    have hSmallKG : Small.{w} k[G] := small_map eKG
    let _ := hSmallKG
    exact φ.moduleProjective_of_injective M

/-- Lift a `G`-equivariant `k`-linear map between `k[G]`-modules to a `k[G]`-linear map. -/
def linearMapKG_of_groupEquiv {k G M N : Type*} [Field k] [Group G] [AddCommGroup M]
    [Module k M] [Module k[G] M] [IsScalarTower k k[G] M] [AddCommGroup N] [Module k N]
    [Module k[G] N] [IsScalarTower k k[G] N] (f : M →ₗ[k] N)
    (hf : ∀ (g : G) (m : M),
      f (MonoidAlgebra.single g (1 : k) • m) = MonoidAlgebra.single g (1 : k) • f m) :
    M →ₗ[k[G]] N where
  toFun := f
  map_add' := f.map_add
  map_smul' r m := by
    simp only [RingHom.id_apply]
    induction r using MonoidAlgebra.induction_on with
    | of g => rw [MonoidAlgebra.of_apply]; exact hf g m
    | add r₁ r₂ h₁ h₂ => rw [add_smul, map_add, h₁, h₂, add_smul]
    | smul c r hr => rw [smul_assoc, f.map_smul, hr, smul_assoc]

/-- `p`-permutation `k[G]`-modules are precisely `k[G]`-linear retracts of finite permutation
modules (Remark 2.1(iii)). -/
theorem klein_isPermModule_iff_retract {k : Type u} {G : Type v} [Field k] [Group G]
    {M : Type w} [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M] :
    IsPermModule k G M ↔
      ∃ (n : ℕ) (_ : MulAction G (Fin n))
        (i : M →ₗ[k[G]] (Representation.ofMulAction k G (Fin n)).asModule)
        (r : (Representation.ofMulAction k G (Fin n)).asModule →ₗ[k[G]] M),
        r.comp i = LinearMap.id := by
  constructor
  · rintro ⟨n, act, i, r, hi, hr, hcomp⟩
    let _ : DistribMulAction G M := groupDistribMulAction k G M
    let ρ := Representation.ofMulAction k G (Fin n)
    let _ := MulAction.instDistribMulActionPermFinsupp k G (Fin n)
    let _ := MulAction.instSMulCommClassPermFinsupp k G (Fin n)
    let e : (Fin n →₀ k) ≃ₗ[k] ρ.asModule :=
      (MonoidAlgebra.coeffLinearEquiv k).symm.trans ρ.asModuleEquiv.symm
    have he : ∀ (g : G) (v : Fin n →₀ k),
        e (MulAction.permutationAction k G (Fin n) g v) =
          MonoidAlgebra.single g (1 : k) • e v := by
      intro g v
      rw [← MonoidAlgebra.of_apply]
      apply ρ.asModuleEquiv.injective
      apply MonoidAlgebra.ext
      refine Finsupp.ext fun x ↦ ?_
      rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]
      dsimp [e]
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
        Representation.coeff_ofMulAction]
      change (Finsupp.lmapDomain k k (g • ·) v) x = v (g⁻¹ • x)
      rw [Finsupp.lmapDomain_apply]
      conv_lhs => rw [← smul_inv_smul g x]
      rw [Finsupp.mapDomain_apply_of_injective (MulAction.injective g)]
    refine ⟨n, act,
      linearMapKG_of_groupEquiv (e.toLinearMap ∘ₗ i) fun g m ↦ ?_,
      linearMapKG_of_groupEquiv (r ∘ₗ e.symm.toLinearMap) fun g y ↦ ?_,
      LinearMap.ext fun m ↦ ?_⟩
    · rw [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
      change e (i (g • m)) = MonoidAlgebra.single g (1 : k) • e (i m)
      rw [hi g m, he g (i m)]
    · have hy : e (MulAction.permutationAction k G (Fin n) g (e.symm y)) =
          MonoidAlgebra.single g (1 : k) • y := by
        simpa using he g (e.symm y)
      calc r (e.symm (MonoidAlgebra.single g (1 : k) • y))
          = r (MulAction.permutationAction k G (Fin n) g (e.symm y)) := by
            rw [← hy, e.symm_apply_apply]
        _ = MonoidAlgebra.single g (1 : k) • r (e.symm y) := by
          change r (MulAction.permutationAction k G (Fin n) g (e.symm y)) = g • r (e.symm y)
          exact hr g (e.symm y)
    · exact congrArg r (e.symm_apply_apply (i m)) |>.trans (LinearMap.congr_fun hcomp m)
  · rintro ⟨n, act, i, r, hcomp⟩
    exact (isPermModule_ofMulAction_of_finite (k := k) (G := G) (Fin n)).of_retract i r hcomp

end KleinUniversePoly

section KleinModules

variable (k : Type*) {G : Type*} [Field k] [CharP k 2] [Group G] [IsKleinFour G]

omit [CharP k 2] [IsKleinFour G] in
/-- Augmentation algebra homomorphism `k[G] →ₐ[k] k`. -/
noncomputable def kleinAugAlgHom : k[G] →ₐ[k] k :=
  MonoidAlgebra.lift k k G (1 : G →* k)

omit [CharP k 2] [IsKleinFour G] in
/-- Augmentation map `k[G] →ₗ[k[G]] k` onto the trivial module. -/
noncomputable def kleinAugMap : k[G] →ₗ[k[G]] (Representation.trivial k G k).asModule :=
  linearMapKG_of_groupEquiv
    ((Representation.trivial k G k).asModuleEquiv.symm.toLinearMap ∘ₗ
      (kleinAugAlgHom k).toLinearMap)
    fun g x ↦ by
      apply (Representation.trivial k G k).asModuleEquiv.injective
      rw [← MonoidAlgebra.of_apply, Representation.asModuleEquiv_map_smul,
        Representation.asAlgebraHom_of]
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        AlgHom.toLinearMap_apply, LinearEquiv.apply_symm_apply, smul_eq_mul, map_mul,
        MonoidAlgebra.of_apply, kleinAugAlgHom, MonoidAlgebra.lift_single, MonoidHom.one_apply,
        one_mul, Representation.trivial_apply]

omit [CharP k 2] [IsKleinFour G] in
lemma kleinAugMap_apply (x : k[G]) :
    (Representation.trivial k G k).asModuleEquiv (kleinAugMap k x) =
      x.coeff.sum fun _ c ↦ c := by
  change (Representation.trivial k G k).asModuleEquiv
    ((Representation.trivial k G k).asModuleEquiv.symm (kleinAugAlgHom k x)) = _
  rw [LinearEquiv.apply_symm_apply, kleinAugAlgHom, MonoidAlgebra.lift_apply]
  simp

omit [CharP k 2] [IsKleinFour G] in
lemma kleinAugMap_one :
    (Representation.trivial k G k).asModuleEquiv (kleinAugMap k (1 : k[G])) = 1 := by
  change (Representation.trivial k G k).asModuleEquiv
    ((Representation.trivial k G k).asModuleEquiv.symm (kleinAugAlgHom k (1 : k[G]))) = 1
  rw [LinearEquiv.apply_symm_apply, map_one]

omit [IsKleinFour G] in
@[simp]
lemma kleinAugMap_aGen (σ : G) : kleinAugMap k (aGen k σ) = 0 := by
  apply (Representation.trivial k G k).asModuleEquiv.injective
  rw [map_zero]
  change (Representation.trivial k G k).asModuleEquiv
    ((Representation.trivial k G k).asModuleEquiv.symm
      (kleinAugAlgHom k (MonoidAlgebra.single σ (1 : k) + 1))) = 0
  rw [LinearEquiv.apply_symm_apply, map_add, map_one, kleinAugAlgHom, MonoidAlgebra.lift_single,
    MonoidHom.one_apply, one_smul, CharTwo.add_self_eq_zero]

omit [IsKleinFour G] in
@[simp]
lemma kleinAugMap_bGen (τ : G) : kleinAugMap k (bGen k τ) = 0 := by
  apply (Representation.trivial k G k).asModuleEquiv.injective
  rw [map_zero]
  change (Representation.trivial k G k).asModuleEquiv
    ((Representation.trivial k G k).asModuleEquiv.symm
      (kleinAugAlgHom k (MonoidAlgebra.single τ (1 : k) + 1))) = 0
  rw [LinearEquiv.apply_symm_apply, map_add, map_one, kleinAugAlgHom, MonoidAlgebra.lift_single,
    MonoidHom.one_apply, one_smul, CharTwo.add_self_eq_zero]

omit [CharP k 2] [IsKleinFour G] in
/-- The trivial module `k` is a simple `k[G]`-module. -/
theorem klein_isSimpleModule_trivial :
    IsSimpleModule k[G] (Representation.trivial k G k).asModule := by
  rw [isSimpleModule_iff_toSpanSingleton_surjective]
  refine ⟨⟨⟨0, (Representation.trivial k G k).asModuleEquiv.symm 1, fun h ↦ by
    have h' := congrArg (Representation.trivial k G k).asModuleEquiv h
    rw [map_zero, LinearEquiv.apply_symm_apply] at h'
    exact zero_ne_one h'⟩⟩, fun x hx z ↦ ?_⟩
  let xk : k := (Representation.trivial k G k).asModuleEquiv x
  let zk : k := (Representation.trivial k G k).asModuleEquiv z
  have hxk : xk ≠ 0 := fun h ↦ hx ((Representation.trivial k G k).asModuleEquiv.injective
    (h.trans (map_zero _).symm))
  refine ⟨algebraMap k k[G] (zk * xk⁻¹), ?_⟩
  simp only [LinearMap.toSpanSingleton_apply, algebraMap_smul]
  apply (Representation.trivial k G k).asModuleEquiv.injective
  rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hxk, mul_one]

/-- The trivial module `k` is the unique simple `k[G]`-module up to isomorphism
(Remark 2.1(iv)). -/
theorem klein_isSimpleModule_iff_trivial {M : Type*} [AddCommGroup M] [Module k M]
    [Module k[G] M] [IsScalarTower k k[G] M] :
    IsSimpleModule k[G] M ↔
      Nonempty (M ≃ₗ[k[G]] (Representation.trivial k G k).asModule) := by
  constructor
  · intro hS
    obtain ⟨σ, τ, hσ, hτ, hστ⟩ := klein_exists_gens (G := G)
    let _ : Nontrivial M := hS.nontrivial
    obtain ⟨x, hx0⟩ := exists_ne (0 : M)
    have annihilate_of_mem_span : ∀ {j : k[G]},
        j ∈ Ideal.span ({aGen k σ, bGen k τ} : Set k[G]) → j • x = 0 := by
      intro j hj
      by_contra hjx
      let ψ : k[G] →ₗ[k[G]] M := LinearMap.toSpanSingleton k[G] M (j • x)
      have hsurj : Function.Surjective ψ :=
        (isSimpleModule_iff_toSpanSingleton_surjective.mp hS).2 (j • x) hjx
      obtain ⟨r, hr⟩ := hsurj x
      have hrj_mem : r * j ∈ Ideal.span ({aGen k σ, bGen k τ} : Set k[G]) :=
        Ideal.mul_mem_left _ r hj
      have hn2 : (r * j) * (r * j) = 0 := klein_jacobson_sq_zero k hσ hτ hστ hrj_mem
      have hu : IsUnit ((1 : k) • (1 : k[G]) + (r * j)) :=
        klein_isUnit_smul_one_add_sq_zero k one_ne_zero hn2
      obtain ⟨u, hu_eq⟩ := hu
      have h1sub : (1 : k) • (1 : k[G]) + (r * j) = 1 - r * j := by
        rw [one_smul, sub_eq_add_neg, monoidAlgebra_neg_eq_self]
      have hkill : ((1 : k) • (1 : k[G]) + (r * j)) • x = 0 := by
        rw [h1sub, sub_smul, one_smul, mul_smul]
        change x - ψ r = 0
        rw [hr, sub_self]
      have hxu : x = u⁻¹ • (((1 : k) • (1 : k[G]) + (r * j)) • x) := by
        rw [← hu_eq, Units.smul_def, ← mul_smul, u.inv_mul, one_smul]
      rw [hkill, smul_zero] at hxu
      exact hx0 hxu
    have hax : aGen k σ • x = 0 :=
      annihilate_of_mem_span (Ideal.subset_span (Set.mem_insert _ _))
    have hbx : bGen k τ • x = 0 :=
      annihilate_of_mem_span (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    let φ : k[G] →ₗ[k[G]] M := LinearMap.toSpanSingleton k[G] M x
    have hφ_surj : Function.Surjective φ :=
      (isSimpleModule_iff_toSpanSingleton_surjective.mp hS).2 x hx0
    have haug_surj : Function.Surjective (kleinAugMap k (G := G)) := by
      intro c
      let ck : k := (Representation.trivial k G k).asModuleEquiv c
      refine ⟨algebraMap k k[G] ck, ?_⟩
      apply (Representation.trivial k G k).asModuleEquiv.injective
      rw [Algebra.algebraMap_eq_smul_one, LinearMap.map_smul_of_tower, map_smul,
        kleinAugMap_one, smul_eq_mul, mul_one]
    have hker : LinearMap.ker φ = LinearMap.ker (kleinAugMap k (G := G)) := by
      ext r
      obtain ⟨c, rfl, -⟩ := klein_basis_decomp k hσ hτ hστ r
      have hφr : φ (c 0 • 1 + c 1 • aGen k σ + c 2 • bGen k τ +
          c 3 • (aGen k σ * bGen k τ)) = c 0 • x := by
        simp only [φ, LinearMap.toSpanSingleton_apply, add_smul, smul_assoc, one_smul]
        rw [hax, smul_zero, hbx, smul_zero, mul_smul, hbx, smul_zero, smul_zero,
          add_zero, add_zero, add_zero]
      have haugr : kleinAugMap k (c 0 • 1 + c 1 • aGen k σ + c 2 • bGen k τ +
          c 3 • (aGen k σ * bGen k τ)) = c 0 • kleinAugMap k (1 : k[G]) := by
        have hab0 : kleinAugMap k (aGen k σ * bGen k τ) = 0 := by
          rw [← smul_eq_mul, map_smul, kleinAugMap_bGen, smul_zero]
        simp only [← algebraMap_smul k[G] _ _, map_add, LinearMap.map_smul_of_tower,
          kleinAugMap_aGen, kleinAugMap_bGen, hab0, smul_zero, add_zero]
      rw [LinearMap.mem_ker, LinearMap.mem_ker, hφr, haugr]
      constructor
      · intro h0
        have hc0 : c 0 = 0 := by
          by_contra hne
          have hxzero : x = 0 := by
            rw [← one_smul k x, ← inv_mul_cancel₀ hne, mul_smul, h0, smul_zero]
          exact hx0 hxzero
        simp [hc0]
      · intro h0
        have hc0 : c 0 = 0 := by
          have h1 := congrArg (Representation.trivial k G k).asModuleEquiv h0
          rw [map_smul, kleinAugMap_one, smul_eq_mul, mul_one, map_zero] at h1
          exact h1
        simp [hc0]
    exact ⟨(φ.quotKerEquivOfSurjective hφ_surj).symm.trans
      ((Submodule.quotEquivOfEq _ _ hker).trans
        ((kleinAugMap k (G := G)).quotKerEquivOfSurjective haug_surj))⟩
  · rintro ⟨e⟩
    exact e.isSimpleModule_iff.mpr (klein_isSimpleModule_trivial k (G := G))

/-- The regular module `k[G]` is the unique projective indecomposable `k[G]`-module up to
isomorphism (Remark 2.1(iv)). -/
theorem klein_projective_indecomposable_iff_regular {M : Type*} [AddCommGroup M]
    [Module k[G] M] :
    (Module.Projective k[G] M ∧ TauCeti.IsIndecomposableModule k[G] M) ↔
      Nonempty (M ≃ₗ[k[G]] k[G]) := by
  let _ := klein_isLocalRing k (G := G)
  constructor
  · rintro ⟨hP, hI⟩
    have _ : Module.Free k[G] M := (klein_moduleProjective_iff_moduleFree k M).mp hP
    exact hI.nonempty_linearEquiv_of_free
  · rintro ⟨e⟩
    refine ⟨Module.Projective.of_equiv e.symm, ?_⟩
    exact (TauCeti.isIndecomposableModule_self k[G]).of_linearEquiv e.symm

/-- Lift a `k`-linear map between `k[G]`-modules to a `k[G]`-linear map by checking commutation
with `aGen k σ` and `bGen k τ`. -/
def linearMapKG_of_aGen_bGen {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)
    {M N : Type*} [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    [AddCommGroup N] [Module k N] [Module k[G] N] [IsScalarTower k k[G] N]
    (f : M →ₗ[k] N)
    (ha : ∀ m, f (aGen k σ • m) = aGen k σ • f m)
    (hb : ∀ m, f (bGen k τ • m) = bGen k τ • f m) : M →ₗ[k[G]] N :=
  linearMapKG_of_groupEquiv f fun g m ↦ by
    rcases klein_elems σ τ hσ hτ hστ g with hg | hg | hg | hg <;> rw [hg]
    · rw [← MonoidAlgebra.one_def, one_smul, one_smul]
    · have h1 : MonoidAlgebra.single σ (1 : k) = aGen k σ + 1 := by
        rw [aGen_def, add_assoc, monoidAlgebra_add_self, add_zero]
      rw [h1, add_smul, add_smul, one_smul, one_smul, map_add, ha m]
    · have h1 : MonoidAlgebra.single τ (1 : k) = bGen k τ + 1 := by
        rw [bGen_def, add_assoc, monoidAlgebra_add_self, add_zero]
      rw [h1, add_smul, add_smul, one_smul, one_smul, map_add, hb m]
    · have h1 : MonoidAlgebra.single (σ * τ) (1 : k) =
          aGen k σ * bGen k τ + aGen k σ + bGen k τ + 1 := by
        rw [aGen_mul_bGen_eq, aGen_def, bGen_def]
        have h2s : MonoidAlgebra.single σ (1 : k) + MonoidAlgebra.single σ 1 = 0 :=
          monoidAlgebra_add_self k _
        have h2t : MonoidAlgebra.single τ (1 : k) + MonoidAlgebra.single τ 1 = 0 :=
          monoidAlgebra_add_self k _
        have h2o : (1 : k[G]) + 1 = 0 := monoidAlgebra_add_self k _
        calc MonoidAlgebra.single (σ * τ) (1 : k)
            = MonoidAlgebra.single (σ * τ) (1 : k) + (MonoidAlgebra.single σ 1 +
                MonoidAlgebra.single σ 1) + (MonoidAlgebra.single τ 1 +
                MonoidAlgebra.single τ 1) + ((1 + 1) + (1 + 1)) := by
              rw [h2s, h2t, h2o, add_zero, add_zero, add_zero, add_zero]
          _ = _ := by abel
      rw [h1, add_smul, add_smul, add_smul, one_smul, add_smul, add_smul, add_smul, one_smul,
        map_add, map_add, map_add, mul_smul, mul_smul, ha, hb, ha]

lemma linearMapKG_of_aGen_bGen_apply {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)
    {M N : Type*} [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    [AddCommGroup N] [Module k N] [Module k[G] N] [IsScalarTower k k[G] N]
    (f : M →ₗ[k] N)
    (ha : ∀ m, f (aGen k σ • m) = aGen k σ • f m)
    (hb : ∀ m, f (bGen k τ • m) = bGen k τ • f m) (m : M) :
    linearMapKG_of_aGen_bGen k hσ hτ hστ f ha hb m = f m := rfl

/-- Construct a `k[G]`-representation from two commuting square-zero `k`-linear endomorphisms
`A, B : V →ₗ[k] V` representing `a = σ + 1` and `b = τ + 1`. -/
noncomputable def mkKleinRep {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)
    {V : Type*} [AddCommGroup V] [Module k V] (A B : V →ₗ[k] V)
    (hA2 : A ∘ₗ A = 0) (hB2 : B ∘ₗ B = 0) (hAB : A ∘ₗ B = B ∘ₗ A) :
    Representation k G V where
  toFun g := by
    classical
    exact if g = 1 then 1
      else if g = σ then 1 + A
      else if g = τ then 1 + B
      else (1 + A) * (1 + B)
  map_one' := by classical simp
  map_mul' x y := by
    classical
    have htwo : ∀ T : Module.End k V, T + T = 0 := fun T ↦ by
      ext v; exact charTwo_add_self_smul k (T v)
    have hA_mul : A * A = 0 := hA2
    have hB_mul : B * B = 0 := hB2
    have hAB_mul : A * B = B * A := hAB
    have h1A : (1 + A) * (1 + A) = 1 := by
      calc (1 + A) * (1 + A) = 1 + (A + A) + A * A := by noncomm_ring
        _ = 1 := by rw [htwo A, hA_mul, add_zero, add_zero]
    have h1B : (1 + B) * (1 + B) = 1 := by
      calc (1 + B) * (1 + B) = 1 + (B + B) + B * B := by noncomm_ring
        _ = 1 := by rw [htwo B, hB_mul, add_zero, add_zero]
    have h1AB : (1 + A) * (1 + B) = (1 + B) * (1 + A) := by
      calc (1 + A) * (1 + B) = 1 + A + B + A * B := by noncomm_ring
        _ = 1 + B + A + B * A := by rw [hAB_mul]; abel
        _ = (1 + B) * (1 + A) := by noncomm_ring
    have hne := klein_mul_ne_one hσ hτ hστ
    rcases klein_elems σ τ hσ hτ hστ x with hx | hx | hx | hx <;>
    rcases klein_elems σ τ hσ hτ hστ y with hy | hy | hy | hy <;>
    rw [hx, hy]
    · simp
    · simp [hσ]
    · simp [hτ, hστ.symm]
    · simp [hne.1, hne.2.1, hne.2.2]
    · simp [hσ]
    · simp [hσ, klein_sq, h1A]
    · simp [hσ, hτ, hστ.symm, hne.1, hne.2.1, hne.2.2]
    · simp only [hσ, hne.1, hne.2.1, hne.2.2, ↓reduceIte]
      rw [show σ * (σ * τ) = τ by rw [← mul_assoc, klein_sq, one_mul]]
      simp only [hτ, hστ.symm, ↓reduceIte]
      calc (1 + B) = ((1 + A) * (1 + A)) * (1 + B) := by rw [h1A, one_mul]
        _ = (1 + A) * ((1 + A) * (1 + B)) := by rw [mul_assoc]
    · simp [hτ, hστ.symm]
    · simp only [hτ, hστ.symm, hσ, ↓reduceIte]
      simp only [klein_mul_comm τ σ, hne.1, hne.2.1, hne.2.2, ↓reduceIte, h1AB]
    · simp [hτ, hστ.symm, klein_sq, h1B]
    · simp only [hτ, hστ.symm, hne.1, hne.2.1, hne.2.2, ↓reduceIte]
      rw [show τ * (σ * τ) = σ by rw [klein_mul_comm σ τ, ← mul_assoc, klein_sq, one_mul]]
      simp only [hσ, ↓reduceIte]
      calc (1 + A) = (1 + A) * ((1 + B) * (1 + B)) := by rw [h1B, mul_one]
        _ = ((1 + A) * (1 + B)) * (1 + B) := by rw [← mul_assoc]
        _ = (1 + B) * ((1 + A) * (1 + B)) := by rw [h1AB, mul_assoc, ← h1AB, ← mul_assoc]
    · simp [hne.1, hne.2.1, hne.2.2]
    · simp only [hne.1, hne.2.1, hne.2.2, hσ, ↓reduceIte]
      rw [show σ * τ * σ = τ by rw [klein_mul_comm σ τ, mul_assoc, klein_sq, mul_one]]
      simp only [hτ, hστ.symm, ↓reduceIte]
      calc (1 + B) = ((1 + A) * (1 + A)) * (1 + B) := by rw [h1A, one_mul]
        _ = (1 + A) * ((1 + A) * (1 + B)) := by rw [mul_assoc]
        _ = (1 + A) * ((1 + B) * (1 + A)) := by rw [h1AB]
        _ = (1 + A) * (1 + B) * (1 + A) := by rw [mul_assoc]
    · simp only [hne.1, hne.2.1, hne.2.2, hτ, hστ.symm, ↓reduceIte]
      rw [mul_assoc, klein_sq, mul_one]
      simp only [hσ, ↓reduceIte]
      calc (1 + A) = (1 + A) * ((1 + B) * (1 + B)) := by rw [h1B, mul_one]
        _ = (1 + A) * (1 + B) * (1 + B) := by rw [mul_assoc]
    · simp only [hne.1, hne.2.1, hne.2.2, ↓reduceIte, klein_sq]
      calc (1 : Module.End k V)
          = (1 + A) * (1 + A) * ((1 + B) * (1 + B)) := by rw [h1A, h1B, mul_one]
        _ = (1 + A) * ((1 + A) * (1 + B)) * (1 + B) := by simp only [mul_assoc]
        _ = (1 + A) * ((1 + B) * (1 + A)) * (1 + B) := by rw [h1AB]
        _ = ((1 + A) * (1 + B)) * ((1 + A) * (1 + B)) := by simp only [mul_assoc]

lemma mkKleinRep_aGen_smul {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)
    {V : Type*} [AddCommGroup V] [Module k V] (A B : V →ₗ[k] V)
    (hA2 : A ∘ₗ A = 0) (hB2 : B ∘ₗ B = 0) (hAB : A ∘ₗ B = B ∘ₗ A) (v : V) :
    (aGen k σ : k[G]) •
        ((mkKleinRep k hσ hτ hστ A B hA2 hB2 hAB).asModuleEquiv.symm v) =
      (mkKleinRep k hσ hτ hστ A B hA2 hB2 hAB).asModuleEquiv.symm (A v) := by
  let ρ := mkKleinRep k hσ hτ hστ A B hA2 hB2 hAB
  apply ρ.asModuleEquiv.injective
  rw [LinearEquiv.apply_symm_apply, aGen_def, add_smul, one_smul, map_add,
    ← MonoidAlgebra.of_apply, Representation.asModuleEquiv_map_smul,
    Representation.asAlgebraHom_of, LinearEquiv.apply_symm_apply]
  have hρ : ρ σ = 1 + A := by classical dsimp [ρ, mkKleinRep]; simp [hσ]
  rw [hρ, LinearMap.add_apply, one_apply_eq_self, add_right_comm, charTwo_add_self_smul k v,
    zero_add]

lemma mkKleinRep_bGen_smul {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)
    {V : Type*} [AddCommGroup V] [Module k V] (A B : V →ₗ[k] V)
    (hA2 : A ∘ₗ A = 0) (hB2 : B ∘ₗ B = 0) (hAB : A ∘ₗ B = B ∘ₗ A) (v : V) :
    (bGen k τ : k[G]) •
        ((mkKleinRep k hσ hτ hστ A B hA2 hB2 hAB).asModuleEquiv.symm v) =
      (mkKleinRep k hσ hτ hστ A B hA2 hB2 hAB).asModuleEquiv.symm (B v) := by
  let ρ := mkKleinRep k hσ hτ hστ A B hA2 hB2 hAB
  apply ρ.asModuleEquiv.injective
  rw [LinearEquiv.apply_symm_apply, bGen_def, add_smul, one_smul, map_add,
    ← MonoidAlgebra.of_apply, Representation.asModuleEquiv_map_smul,
    Representation.asAlgebraHom_of, LinearEquiv.apply_symm_apply]
  have hρ : ρ τ = 1 + B := by classical dsimp [ρ, mkKleinRep]; simp [hτ, hστ.symm]
  rw [hρ, LinearMap.add_apply, one_apply_eq_self, add_right_comm, charTwo_add_self_smul k v,
    zero_add]

/-- A `k`-linear map between `mkKleinRep` modules is `k[G]`-linear iff it intertwines `A` and
`B`. -/
theorem klein_linearMap_iff {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)
    {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (A₁ B₁ : V →ₗ[k] V) (hA₁ : A₁ ∘ₗ A₁ = 0) (hB₁ : B₁ ∘ₗ B₁ = 0) (hAB₁ : A₁ ∘ₗ B₁ = B₁ ∘ₗ A₁)
    (A₂ B₂ : W →ₗ[k] W) (hA₂ : A₂ ∘ₗ A₂ = 0) (hB₂ : B₂ ∘ₗ B₂ = 0) (hAB₂ : A₂ ∘ₗ B₂ = B₂ ∘ₗ A₂)
    (f : V →ₗ[k] W) :
    (∃ F : (mkKleinRep k hσ hτ hστ A₁ B₁ hA₁ hB₁ hAB₁).asModule →ₗ[k[G]]
        (mkKleinRep k hσ hτ hστ A₂ B₂ hA₂ hB₂ hAB₂).asModule,
      ∀ v, (mkKleinRep k hσ hτ hστ A₂ B₂ hA₂ hB₂ hAB₂).asModuleEquiv
        (F ((mkKleinRep k hσ hτ hστ A₁ B₁ hA₁ hB₁ hAB₁).asModuleEquiv.symm v)) = f v) ↔
      (f ∘ₗ A₁ = A₂ ∘ₗ f ∧ f ∘ₗ B₁ = B₂ ∘ₗ f) := by
  let ρ₁ := mkKleinRep k hσ hτ hστ A₁ B₁ hA₁ hB₁ hAB₁
  let ρ₂ := mkKleinRep k hσ hτ hστ A₂ B₂ hA₂ hB₂ hAB₂
  constructor
  · rintro ⟨F, hF⟩
    constructor
    · ext v
      have h := congrArg ρ₂.asModuleEquiv (F.map_smul (aGen k σ) (ρ₁.asModuleEquiv.symm v))
      change ρ₂.asModuleEquiv (F (aGen k σ • ρ₁.asModuleEquiv.symm v)) =
        ρ₂.asModuleEquiv (aGen k σ • F (ρ₁.asModuleEquiv.symm v)) at h
      rw [mkKleinRep_aGen_smul, hF (A₁ v)] at h
      have h' : ρ₂.asModuleEquiv (aGen k σ • F (ρ₁.asModuleEquiv.symm v)) = A₂ (f v) := by
        have hm := ρ₂.asModuleEquiv.symm_apply_apply (F (ρ₁.asModuleEquiv.symm v))
        rw [← hm, hF v, mkKleinRep_aGen_smul, LinearEquiv.apply_symm_apply]
      exact h.trans h'
    · ext v
      have h := congrArg ρ₂.asModuleEquiv (F.map_smul (bGen k τ) (ρ₁.asModuleEquiv.symm v))
      change ρ₂.asModuleEquiv (F (bGen k τ • ρ₁.asModuleEquiv.symm v)) =
        ρ₂.asModuleEquiv (bGen k τ • F (ρ₁.asModuleEquiv.symm v)) at h
      rw [mkKleinRep_bGen_smul, hF (B₁ v)] at h
      have h' : ρ₂.asModuleEquiv (bGen k τ • F (ρ₁.asModuleEquiv.symm v)) = B₂ (f v) := by
        have hm := ρ₂.asModuleEquiv.symm_apply_apply (F (ρ₁.asModuleEquiv.symm v))
        rw [← hm, hF v, mkKleinRep_bGen_smul, LinearEquiv.apply_symm_apply]
      exact h.trans h'
  · rintro ⟨hfA, hfB⟩
    let f' : ρ₁.asModule →ₗ[k] ρ₂.asModule :=
      ρ₂.asModuleEquiv.symm.toLinearMap ∘ₗ f ∘ₗ ρ₁.asModuleEquiv.toLinearMap
    refine ⟨linearMapKG_of_aGen_bGen k hσ hτ hστ f' ?_ ?_, ?_⟩
    · intro m
      let v := ρ₁.asModuleEquiv m
      have hm : m = ρ₁.asModuleEquiv.symm v := (ρ₁.asModuleEquiv.symm_apply_apply m).symm
      rw [hm, mkKleinRep_aGen_smul]
      change ρ₂.asModuleEquiv.symm (f (ρ₁.asModuleEquiv (ρ₁.asModuleEquiv.symm (A₁ v)))) =
        aGen k σ • ρ₂.asModuleEquiv.symm (f (ρ₁.asModuleEquiv (ρ₁.asModuleEquiv.symm v)))
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, mkKleinRep_aGen_smul]
      exact congrArg ρ₂.asModuleEquiv.symm (LinearMap.congr_fun hfA v)
    · intro m
      let v := ρ₁.asModuleEquiv m
      have hm : m = ρ₁.asModuleEquiv.symm v := (ρ₁.asModuleEquiv.symm_apply_apply m).symm
      rw [hm, mkKleinRep_bGen_smul]
      change ρ₂.asModuleEquiv.symm (f (ρ₁.asModuleEquiv (ρ₁.asModuleEquiv.symm (B₁ v)))) =
        bGen k τ • ρ₂.asModuleEquiv.symm (f (ρ₁.asModuleEquiv (ρ₁.asModuleEquiv.symm v)))
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, mkKleinRep_bGen_smul]
      exact congrArg ρ₂.asModuleEquiv.symm (LinearMap.congr_fun hfB v)
    · intro v
      rw [linearMapKG_of_aGen_bGen_apply]
      change ρ₂.asModuleEquiv (ρ₂.asModuleEquiv.symm (f (ρ₁.asModuleEquiv
        (ρ₁.asModuleEquiv.symm v)))) = f v
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end KleinModules

end Papers.arxiv_2507_11469

