module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Umans, Siki Wang, "A number-theoretic
   conjecture implying faster algorithms for polynomial factorization and integer
   factorization", arXiv:2511.10851, https://arxiv.org/abs/2511.10851. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10851.AlgebraicComputation
public import Mathlib.FieldTheory.Finite.Extension

import Mathlib.Algebra.Polynomial.SpecificDegree
import TauCeti.RingTheory.Polynomial.Factors

/-!
# Distinct-Degree Factorization and Frobenius Difference-Polynomial GCDs

This module formalizes the foundational algebraic definitions and identities underlying the
polynomial distinct-degree factorization framework of Chris Umans and Siki Wang,
`arXiv:2511.10851` (Section 1, Section 1.1, and the classical `X ^ q ^ i - X` remark opening
Section 2), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_10851.monicIrreducibleDivisors`: finite set of monic irreducible divisors of
  a polynomial `f : F[X]` over an arbitrary field `F`.
* `Papers.arxiv_2511_10851.distinctDegreeFactor`,
  `Papers.arxiv_2511_10851.distinctDegreeFactors`,
  `Papers.arxiv_2511_10851.IsDistinctDegreeFactorization`: degree-`i` monic irreducible-divisor
  product, canonical degree-indexed factor list, and distinct-degree factorization specification.
* `Papers.arxiv_2511_10851.isDistinctDegreeFactorization_distinctDegreeFactors`,
  `Papers.arxiv_2511_10851.eq_distinctDegreeFactors_of_isDistinctDegreeFactorization`,
  `Papers.arxiv_2511_10851.existsUnique_isDistinctDegreeFactorization`,
  `Papers.arxiv_2511_10851.distinctDegreeFactor_mul`: existence, uniqueness, and multiplicative
  splitting compatibility of distinct-degree factorizations for monic squarefree polynomials.
* `Papers.arxiv_2511_10851.comp_X_pow_card_pow`,
  `Papers.arxiv_2511_10851.frobenius_modByMonic_comp`: Frobenius substitution identity
  `u.comp (X ^ (|F| ^ t)) = u ^ (|F| ^ t)` and modular composition law
  `((X ^ (|F| ^ s) %ₘ h).comp (X ^ (|F| ^ t) %ₘ h)) %ₘ h = X ^ (|F| ^ (s + t)) %ₘ h`.
* `Papers.arxiv_2511_10851.irreducible_dvd_X_pow_card_pow_sub_X_iff`,
  `Papers.arxiv_2511_10851.dvd_prod_Icc_X_pow_card_pow_sub_X`: irreducible divisor
  characterization of `X ^ (|F| ^ m) - X` and divisibility of every degree-`n` monic squarefree
  polynomial into `∏ i ∈ Finset.Icc 1 n, (X ^ (|F| ^ i) - X)`.
* `Papers.arxiv_2511_10851.X_pow_card_pow_sub_of_le`,
  `Papers.arxiv_2511_10851.X_pow_card_pow_sub_of_ge`,
  `Papers.arxiv_2511_10851.dvdDegFactor`,
  `Papers.arxiv_2511_10851.difference_polys_gcd`,
  `Papers.arxiv_2511_10851.associated_gcd_difference_polys`: Frobenius difference-power
  identities and exact characterization of `monicGcd (X ^ (|F| ^ s) - X ^ (|F| ^ t)) h` as the
  product of monic irreducible divisors of `h` whose degree divides `|s - t|`.
* `Papers.arxiv_2511_10851.zmod2WitnessPoly`,
  `Papers.arxiv_2511_10851.zmod2WitnessPoly_ddf_and_gcd`: concrete degree-`4` non-vacuity witness
  over `ZMod 2`.

## Source correspondence

* `distinct_degree_factor.tex` (`arXiv:2511.10851`):
  * Problem 1.1 (`\label{ddf}`, lines 30–31):
    `distinctDegreeFactor`, `distinctDegreeFactors`, `IsDistinctDegreeFactorization`,
    `isDistinctDegreeFactorization_distinctDegreeFactors`,
    `eq_distinctDegreeFactors_of_isDistinctDegreeFactorization`,
    `existsUnique_isDistinctDegreeFactorization`, `distinctDegreeFactor_mul`.
  * Proposition 1.2 modular composition step (`\label{prop:high-q-power}`, lines 51–53):
    `comp_modByMonic`, `pow_modByMonic`, `comp_X_pow_card_pow`, `frobenius_modByMonic_comp`.
  * Classical `X ^ (q ^ i) - X` divisibility remark (Section 1 line 32; Section 2 lines 86–88):
    `irreducible_dvd_X_pow_card_pow_sub_X_iff`, `monic_X_pow_card_pow_sub_X`,
    `separable_X_pow_card_pow_sub_X`, `squarefree_X_pow_card_pow_sub_X`,
    `dvd_prod_Icc_X_pow_card_pow_sub_X_of_natDegree_le`, `dvd_prod_Icc_X_pow_card_pow_sub_X`.
  * Lemma 1.3 (`\label{lem:difference-polys}`, lines 57–66):
    `X_pow_card_pow_sub_of_le`, `X_pow_card_pow_sub_of_ge`,
    `X_pow_card_pow_sub_eq_X_sub_pow_of_ge`, `irreducible_dvd_X_pow_card_pow_sub_iff`,
    `dvdDegFactor`, `difference_polys_gcd`, `monicGcd_X_pow_card_pow_sub_X`,
    `associated_dvdDegFactor_of_dvd_iff`, `associated_gcd_difference_polys`.

-/

public section

namespace Papers.arxiv_2511_10851

open Polynomial Papers.arxiv_2511_10851.Computability
open scoped BigOperators Function

/-! ### Monic Irreducible Divisors and Squarefree Uniqueness -/

section IrreducibleDivisors

variable {F : Type*} [Field F]

/-- The finite set of monic irreducible divisors of `f : F[X]` when `f ≠ 0`, and `∅` when
`f = 0`. -/
noncomputable def monicIrreducibleDivisors (f : F[X]) : Finset F[X] := by
  classical
  exact if hf : f = 0 then ∅
    else
      have : Finite f.Factors := Factors.finite hf
      let _ : Fintype f.Factors := Fintype.ofFinite f.Factors
      (Finset.univ : Finset f.Factors).map ⟨Subtype.val, Subtype.val_injective⟩

@[simp]
theorem monicIrreducibleDivisors_zero : monicIrreducibleDivisors (0 : F[X]) = ∅ := by
  classical simp [monicIrreducibleDivisors]

@[simp, grind =]
theorem mem_monicIrreducibleDivisors_iff {f p : F[X]} :
    p ∈ monicIrreducibleDivisors f ↔ f ≠ 0 ∧ Irreducible p ∧ p.Monic ∧ p ∣ f := by
  classical
  by_cases hf : f = 0
  · simp [monicIrreducibleDivisors, hf]
  · dsimp only [monicIrreducibleDivisors]
    rw [dite_eq_right hf]
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk,
      ne_eq, hf, not_false_eq_true]
    exact ⟨fun ⟨q, hq⟩ ↦ hq ▸ q.2, fun hp ↦ ⟨⟨p, hp⟩, rfl⟩⟩

/-- Characterizing membership identity for `monicIrreducibleDivisors`. -/
theorem monicIrreducibleDivisors_def (f p : F[X]) :
    p ∈ monicIrreducibleDivisors f ↔ f ≠ 0 ∧ Irreducible p ∧ p.Monic ∧ p ∣ f :=
  mem_monicIrreducibleDivisors_iff

@[simp]
theorem monicIrreducibleDivisors_one : monicIrreducibleDivisors (1 : F[X]) = ∅ := by
  ext p
  simp only [mem_monicIrreducibleDivisors_iff, Finset.notMem_empty, iff_false, not_and]
  intro _ hp _ hdvd
  exact hp.not_isUnit (isUnit_of_dvd_one hdvd)

private lemma natDegree_eq_of_associated {p q : F[X]} (h : Associated p q) :
    p.natDegree = q.natDegree := by
  by_cases hp : p = 0
  · rw [hp, h.eq_zero_iff.mp hp]
  · have hq : q ≠ 0 := fun hq ↦ hp (h.eq_zero_iff.mpr hq)
    exact le_antisymm (natDegree_le_of_dvd h.dvd hq) (natDegree_le_of_dvd h.symm.dvd hp)

private lemma prime_dvd_finset_prod_iff {ι : Type*} {p : F[X]} (hp : Prime p)
    (s : Finset ι) (g : ι → F[X]) :
    p ∣ ∏ i ∈ s, g i ↔ ∃ i ∈ s, p ∣ g i := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [hp.not_dvd_one]
  | cons a s _ ih =>
    rw [Finset.prod_cons, hp.dvd_mul, ih]
    simp

private lemma prime_dvd_list_prod_iff {p : F[X]} (hp : Prime p) (fs : List F[X]) :
    p ∣ fs.prod ↔ ∃ g ∈ fs, p ∣ g := by
  induction fs with
  | nil => simp [hp.not_dvd_one]
  | cons g gs ih =>
    rw [List.prod_cons, hp.dvd_mul, ih]
    simp

private lemma isCoprime_of_mem_monicIrreducibleDivisors {f p q : F[X]}
    (hp : p ∈ monicIrreducibleDivisors f) (hq : q ∈ monicIrreducibleDivisors f) (hne : p ≠ q) :
    IsCoprime p q := by
  obtain ⟨_, hp_irr, hp_mon, hp_dvd⟩ := mem_monicIrreducibleDivisors_iff.mp hp
  obtain ⟨_, hq_irr, hq_mon, hq_dvd⟩ := mem_monicIrreducibleDivisors_iff.mp hq
  exact Factors.isCoprime (f := f) (p := ⟨p, hp_irr, hp_mon, hp_dvd⟩)
    (q := ⟨q, hq_irr, hq_mon, hq_dvd⟩) fun h ↦ hne (congrArg Subtype.val h)

private lemma monic_prod_subset_monicIrreducibleDivisors {f : F[X]} {s : Finset F[X]}
    (hs : s ⊆ monicIrreducibleDivisors f) : (∏ p ∈ s, p).Monic :=
  monic_prod_of_monic _ _ fun _ hp ↦ (mem_monicIrreducibleDivisors_iff.mp (hs hp)).2.2.1

private lemma squarefree_prod_subset_monicIrreducibleDivisors {f : F[X]} {s : Finset F[X]}
    (hs : s ⊆ monicIrreducibleDivisors f) : Squarefree (∏ p ∈ s, p) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ fun p hp ↦
    (mem_monicIrreducibleDivisors_iff.mp (hs hp)).2.1.squarefree
  intro p hp q hq hne
  exact (isCoprime_of_mem_monicIrreducibleDivisors (hs hp) (hs hq) hne).isRelPrime

private lemma prod_subset_monicIrreducibleDivisors_dvd {f : F[X]} {s : Finset F[X]}
    (hs : s ⊆ monicIrreducibleDivisors f) : (∏ p ∈ s, p) ∣ f := by
  refine Finset.prod_dvd_of_coprime ?_ fun p hp ↦
    (mem_monicIrreducibleDivisors_iff.mp (hs hp)).2.2.2
  intro p hp q hq hne
  exact isCoprime_of_mem_monicIrreducibleDivisors (hs hp) (hs hq) hne

private lemma irreducible_dvd_prod_filter_natDegree_iff {f q : F[X]} (hf : f ≠ 0)
    (hq : Irreducible q) (P : ℕ → Prop) [DecidablePred P] :
    q ∣ ∏ p ∈ (monicIrreducibleDivisors f).filter (fun p ↦ P p.natDegree), p ↔
      q ∣ f ∧ P q.natDegree := by
  rw [prime_dvd_finset_prod_iff hq.prime]
  constructor
  · rintro ⟨p, hp_mem, hqp⟩
    rw [Finset.mem_filter, mem_monicIrreducibleDivisors_iff] at hp_mem
    obtain ⟨⟨_, hp_irr, _, hp_dvd⟩, hP⟩ := hp_mem
    have hassoc : Associated q p := hq.associated_of_dvd hp_irr hqp
    exact ⟨hqp.trans hp_dvd, (natDegree_eq_of_associated hassoc).symm ▸ hP⟩
  · rintro ⟨hq_dvd, hP⟩
    set q₀ : F[X] := q * C q.leadingCoeff⁻¹
    have hq₀_mon : q₀.Monic := monic_mul_leadingCoeff_inv hq.ne_zero
    have hq₀_irr : Irreducible q₀ := irreducible_mul_leadingCoeff_inv.mpr hq
    have hq₀_deg : q₀.natDegree = q.natDegree := natDegree_mul_leadingCoeff_inv q hq.ne_zero
    have hc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq.ne_zero
    have hq₀_dvd : q₀ ∣ f := by
      obtain ⟨r, rfl⟩ := hq_dvd
      refine ⟨C q.leadingCoeff * r, ?_⟩
      dsimp [q₀]
      rw [mul_assoc, ← mul_assoc (C _), ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
    refine ⟨q₀, Finset.mem_filter.mpr
      ⟨mem_monicIrreducibleDivisors_iff.mpr ⟨hf, hq₀_irr, hq₀_mon, hq₀_dvd⟩,
        hq₀_deg.symm ▸ hP⟩, dvd_mul_right q _⟩

/-- Every monic squarefree polynomial equals the product of its monic irreducible divisors. -/
theorem prod_monicIrreducibleDivisors {f : F[X]} (hf_mon : f.Monic) (hf_sq : Squarefree f) :
    ∏ p ∈ monicIrreducibleDivisors f, p = f := by
  have hf_ne : f ≠ 0 := hf_mon.ne_zero
  have : Finite f.Factors := Factors.finite hf_ne
  let _ : Fintype f.Factors := Fintype.ofFinite f.Factors
  have hprod : ∏ p ∈ monicIrreducibleDivisors f, p = ∏ p : f.Factors, (p : F[X]) := by
    refine (Finset.prod_bij (fun (p : f.Factors) _ ↦ (p : F[X])) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
    · intro p _
      exact mem_monicIrreducibleDivisors_iff.mpr ⟨hf_ne, p.irreducible, p.monic, p.dvd⟩
    · intro _ _ _ _ h
      exact Subtype.ext h
    · intro p hp
      obtain ⟨_, hp_irr, hp_mon, hp_dvd⟩ := mem_monicIrreducibleDivisors_iff.mp hp
      exact ⟨⟨p, hp_irr, hp_mon, hp_dvd⟩, Finset.mem_univ _, rfl⟩
  rw [hprod]
  exact eq_of_monic_of_associated
    (monic_prod_of_monic _ _ fun p _ ↦ p.monic) hf_mon (Factors.associated_prod hf_sq)

/-- Two monic squarefree polynomials over a field are equal whenever they have the same monic
irreducible divisors. -/
theorem eq_of_monic_of_squarefree_of_irreducible_dvd_iff {a b : F[X]}
    (ha_mon : a.Monic) (hb_mon : b.Monic) (ha_sq : Squarefree a) (hb_sq : Squarefree b)
    (hiff : ∀ p : F[X], p.Monic → Irreducible p → (p ∣ a ↔ p ∣ b)) :
    a = b := by
  rw [← prod_monicIrreducibleDivisors ha_mon ha_sq, ← prod_monicIrreducibleDivisors hb_mon hb_sq]
  congr 1
  ext p
  rw [mem_monicIrreducibleDivisors_iff, mem_monicIrreducibleDivisors_iff]
  exact ⟨fun ⟨_, hp_irr, hp_mon, hd⟩ ↦
      ⟨hb_mon.ne_zero, hp_irr, hp_mon, (hiff p hp_mon hp_irr).mp hd⟩,
    fun ⟨_, hp_irr, hp_mon, hd⟩ ↦
      ⟨ha_mon.ne_zero, hp_irr, hp_mon, (hiff p hp_mon hp_irr).mpr hd⟩⟩

end IrreducibleDivisors

/-! ### Distinct-Degree Factorization -/

section DistinctDegreeFactorization

variable {F : Type*} [Field F]

/-- The degree-`i` distinct-degree factor of `f : F[X]`: the product of all monic irreducible
divisors of `f` of natural degree `i` when `f ≠ 0` and `1 ≤ i`, and `1` otherwise. -/
noncomputable def distinctDegreeFactor (f : F[X]) (i : ℕ) : F[X] :=
  ∏ p ∈ (monicIrreducibleDivisors f).filter (fun p ↦ p.natDegree = i), p

/-- Unfolding identity for `distinctDegreeFactor`. -/
theorem distinctDegreeFactor_def (f : F[X]) (i : ℕ) :
    distinctDegreeFactor f i =
      ∏ p ∈ (monicIrreducibleDivisors f).filter (fun p ↦ p.natDegree = i), p := by
  rfl

@[simp]
theorem distinctDegreeFactor_zero_left (i : ℕ) : distinctDegreeFactor (0 : F[X]) i = 1 := by
  simp [distinctDegreeFactor]

@[simp]
theorem distinctDegreeFactor_zero_right (f : F[X]) : distinctDegreeFactor f 0 = 1 := by
  refine Finset.prod_eq_one fun p hp ↦ ?_
  rw [Finset.mem_filter, mem_monicIrreducibleDivisors_iff] at hp
  exact absurd hp.2 hp.1.2.1.natDegree_pos.ne'

@[simp]
theorem distinctDegreeFactor_one_left (i : ℕ) : distinctDegreeFactor (1 : F[X]) i = 1 := by
  simp [distinctDegreeFactor]

/-- Every distinct-degree factor `distinctDegreeFactor f i` is monic. -/
theorem monic_distinctDegreeFactor (f : F[X]) (i : ℕ) :
    (distinctDegreeFactor f i).Monic :=
  monic_prod_subset_monicIrreducibleDivisors (Finset.filter_subset _ _)

/-- Every distinct-degree factor `distinctDegreeFactor f i` is squarefree. -/
theorem squarefree_distinctDegreeFactor (f : F[X]) (i : ℕ) :
    Squarefree (distinctDegreeFactor f i) :=
  squarefree_prod_subset_monicIrreducibleDivisors (Finset.filter_subset _ _)

/-- Every distinct-degree factor `distinctDegreeFactor f i` divides `f`. -/
theorem dvd_of_distinctDegreeFactor (f : F[X]) (i : ℕ) :
    distinctDegreeFactor f i ∣ f :=
  prod_subset_monicIrreducibleDivisors_dvd (Finset.filter_subset _ _)

/-- Over a field, an irreducible polynomial `p` divides `distinctDegreeFactor f i` (for `f ≠ 0`)
if and only if `p` divides `f` and has natural degree `i`. -/
theorem irreducible_dvd_distinctDegreeFactor_iff {f p : F[X]} {i : ℕ}
    (hf : f ≠ 0) (hp : Irreducible p) :
    p ∣ distinctDegreeFactor f i ↔ p ∣ f ∧ p.natDegree = i :=
  irreducible_dvd_prod_filter_natDegree_iff hf hp (· = i)

/-- Distinct-degree factors of `f` for distinct degrees `i ≠ j` are coprime. -/
theorem pairwise_isCoprime_distinctDegreeFactor (f : F[X]) :
    Pairwise fun i j ↦ IsCoprime (distinctDegreeFactor f i) (distinctDegreeFactor f j) := by
  intro i j hij
  by_cases hf : f = 0
  · simp only [hf, distinctDegreeFactor_zero_left]
    exact isCoprime_one_left
  · refine IsCoprime.prod_left fun p hp ↦ IsCoprime.prod_right fun q hq ↦ ?_
    rw [Finset.mem_filter] at hp hq
    exact isCoprime_of_mem_monicIrreducibleDivisors hp.1 hq.1 fun hpq ↦
      hij (hp.2.symm.trans ((congrArg natDegree hpq).trans hq.2))

/-- For `f ≠ 0` and `f.natDegree < i`, the degree-`i` distinct-degree factor of `f` equals `1`. -/
theorem distinctDegreeFactor_eq_one_of_natDegree_lt {f : F[X]} {i : ℕ}
    (hf : f ≠ 0) (hdeg : f.natDegree < i) :
    distinctDegreeFactor f i = 1 := by
  refine Finset.prod_eq_one fun p hp ↦ ?_
  rw [Finset.mem_filter, mem_monicIrreducibleDivisors_iff] at hp
  have hle : p.natDegree ≤ f.natDegree := natDegree_le_of_dvd hp.1.2.2.2 hf
  have heq : p.natDegree = i := hp.2
  omega

/-- Multiplicative splitting compatibility of `distinctDegreeFactor` on monic squarefree products:
for `g * h` squarefree with `g, h` monic, the degree-`i` factor of `g * h` is the product of the
degree-`i` factors of `g` and `h`. -/
theorem distinctDegreeFactor_mul {g h : F[X]} (hg : g.Monic) (hh : h.Monic)
    (hsq : Squarefree (g * h)) (i : ℕ) :
    distinctDegreeFactor (g * h) i = distinctDegreeFactor g i * distinctDegreeFactor h i := by
  have hgh : (g * h).Monic := hg.mul hh
  have hsq_rhs : Squarefree (distinctDegreeFactor g i * distinctDegreeFactor h i) :=
    hsq.squarefree_of_dvd (mul_dvd_mul (dvd_of_distinctDegreeFactor g i)
      (dvd_of_distinctDegreeFactor h i))
  refine eq_of_monic_of_squarefree_of_irreducible_dvd_iff
    (monic_distinctDegreeFactor (g * h) i)
    ((monic_distinctDegreeFactor g i).mul (monic_distinctDegreeFactor h i))
    (squarefree_distinctDegreeFactor (g * h) i) hsq_rhs fun p _ hp ↦ ?_
  rw [irreducible_dvd_distinctDegreeFactor_iff hgh.ne_zero hp, hp.prime.dvd_mul,
    hp.prime.dvd_mul, irreducible_dvd_distinctDegreeFactor_iff hg.ne_zero hp,
    irreducible_dvd_distinctDegreeFactor_iff hh.ne_zero hp]
  tauto

/-- The canonical list `[f₁, ..., fₙ]` of distinct-degree factors of `f` for degrees
`1, ..., f.natDegree`. -/
noncomputable def distinctDegreeFactors (f : F[X]) : List F[X] :=
  (List.range f.natDegree).map fun j ↦ distinctDegreeFactor f (j + 1)

/-- Unfolding identity for `distinctDegreeFactors`. -/
theorem distinctDegreeFactors_def (f : F[X]) :
    distinctDegreeFactors f =
      (List.range f.natDegree).map fun j ↦ distinctDegreeFactor f (j + 1) := by
  rfl

@[simp]
theorem length_distinctDegreeFactors (f : F[X]) :
    (distinctDegreeFactors f).length = f.natDegree := by
  simp [distinctDegreeFactors]

theorem getElem_distinctDegreeFactors (f : F[X]) (i : ℕ)
    (hi : i < (distinctDegreeFactors f).length) :
    (distinctDegreeFactors f)[i] = distinctDegreeFactor f (i + 1) := by
  simp [distinctDegreeFactors]

private lemma list_prod_map_range (n : ℕ) (g : ℕ → F[X]) :
    ((List.range n).map g).prod = ∏ j ∈ Finset.range n, g j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, Finset.prod_range_succ, ih]

/-- Specification of a distinct-degree factorization `fs = [f₁, ..., fₙ]` of `f : F[X]`: `fs` has
length `f.natDegree`, each entry `fs[i]` is monic with all irreducible divisors of degree `i + 1`,
and `fs.prod = f`. -/
def IsDistinctDegreeFactorization (f : F[X]) (fs : List F[X]) : Prop :=
  fs.length = f.natDegree ∧
    (∀ i (hi : i < fs.length),
      (fs[i]).Monic ∧ ∀ p : F[X], Irreducible p → p ∣ fs[i] → p.natDegree = i + 1) ∧
    fs.prod = f

/-- Unfolding equivalence for `IsDistinctDegreeFactorization`. -/
theorem isDistinctDegreeFactorization_def (f : F[X]) (fs : List F[X]) :
    IsDistinctDegreeFactorization f fs =
      (fs.length = f.natDegree ∧
        (∀ i (hi : i < fs.length),
          (fs[i]).Monic ∧ ∀ p : F[X], Irreducible p → p ∣ fs[i] → p.natDegree = i + 1) ∧
        fs.prod = f) := by
  rfl

@[simp, grind =]
theorem isDistinctDegreeFactorization_iff {f : F[X]} {fs : List F[X]} :
    IsDistinctDegreeFactorization f fs ↔
      fs.length = f.natDegree ∧
        (∀ i (hi : i < fs.length),
          (fs[i]).Monic ∧ ∀ p : F[X], Irreducible p → p ∣ fs[i] → p.natDegree = i + 1) ∧
        fs.prod = f := by
  rfl

/-- Every monic squarefree polynomial `f : F[X]` admits `distinctDegreeFactors f` as a valid
distinct-degree factorization. -/
theorem isDistinctDegreeFactorization_distinctDegreeFactors {f : F[X]}
    (hf_mon : f.Monic) (hf_sq : Squarefree f) :
    IsDistinctDegreeFactorization f (distinctDegreeFactors f) := by
  refine ⟨length_distinctDegreeFactors f, fun i hi ↦ ?_, ?_⟩
  · rw [getElem_distinctDegreeFactors f i hi]
    exact ⟨monic_distinctDegreeFactor f (i + 1), fun p hp hdvd ↦
      ((irreducible_dvd_distinctDegreeFactor_iff hf_mon.ne_zero hp).mp hdvd).2⟩
  · rw [distinctDegreeFactors_def, list_prod_map_range]
    have hmon_lhs : (∏ j ∈ Finset.range f.natDegree, distinctDegreeFactor f (j + 1)).Monic :=
      monic_prod_of_monic _ _ fun j _ ↦ monic_distinctDegreeFactor f (j + 1)
    have hsq_lhs : Squarefree (∏ j ∈ Finset.range f.natDegree, distinctDegreeFactor f (j + 1)) := by
      refine Finset.squarefree_prod_of_pairwise_isCoprime ?_
        fun j _ ↦ squarefree_distinctDegreeFactor f (j + 1)
      intro j _ k _ hjk
      exact (pairwise_isCoprime_distinctDegreeFactor f (by omega : j + 1 ≠ k + 1)).isRelPrime
    refine eq_of_monic_of_squarefree_of_irreducible_dvd_iff hmon_lhs hf_mon hsq_lhs hf_sq
      fun p _ hp ↦ ?_
    rw [prime_dvd_finset_prod_iff hp.prime]
    constructor
    · rintro ⟨j, _, hdvd⟩
      exact ((irreducible_dvd_distinctDegreeFactor_iff hf_mon.ne_zero hp).mp hdvd).1
    · intro hdvd
      have hp_pos : 1 ≤ p.natDegree := hp.natDegree_pos
      have hp_le : p.natDegree ≤ f.natDegree := natDegree_le_of_dvd hdvd hf_mon.ne_zero
      refine ⟨p.natDegree - 1, Finset.mem_range.mpr (by omega), ?_⟩
      rw [irreducible_dvd_distinctDegreeFactor_iff hf_mon.ne_zero hp]
      exact ⟨hdvd, by omega⟩

/-- Uniqueness of monic distinct-degree factorization: any list `fs` satisfying
`IsDistinctDegreeFactorization f fs` for a monic squarefree `f` equals `distinctDegreeFactors f`. -/
theorem eq_distinctDegreeFactors_of_isDistinctDegreeFactorization {f : F[X]} {fs : List F[X]}
    (hf_mon : f.Monic) (hf_sq : Squarefree f) (hfs : IsDistinctDegreeFactorization f fs) :
    fs = distinctDegreeFactors f := by
  obtain ⟨hlen, hdeg, hprod⟩ := hfs
  refine List.ext_getElem (hlen.trans (length_distinctDegreeFactors f).symm) fun i hi₁ hi₂ ↦ ?_
  rw [getElem_distinctDegreeFactors f i hi₂]
  have hfs_dvd : fs[i] ∣ f := hprod ▸ List.dvd_prod (List.getElem_mem hi₁)
  have hfs_sq : Squarefree fs[i] := hf_sq.squarefree_of_dvd hfs_dvd
  refine eq_of_monic_of_squarefree_of_irreducible_dvd_iff (hdeg i hi₁).1
    (monic_distinctDegreeFactor f (i + 1)) hfs_sq
    (squarefree_distinctDegreeFactor f (i + 1)) fun p _ hp ↦ ?_
  rw [irreducible_dvd_distinctDegreeFactor_iff hf_mon.ne_zero hp]
  refine ⟨fun hdvd ↦ ⟨hdvd.trans hfs_dvd, (hdeg i hi₁).2 p hp hdvd⟩, ?_⟩
  rintro ⟨hdvd_f, hp_deg⟩
  rw [← hprod, prime_dvd_list_prod_iff hp.prime] at hdvd_f
  obtain ⟨g, hg_mem, hpg⟩ := hdvd_f
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg_mem
  have hj_eq : j + 1 = i + 1 := ((hdeg j hj).2 p hp hpg).symm.trans hp_deg
  obtain rfl : j = i := Nat.succ.inj hj_eq
  exact hpg

/-- Every monic squarefree polynomial over a field has a unique distinct-degree factorization. -/
theorem existsUnique_isDistinctDegreeFactorization {f : F[X]}
    (hf_mon : f.Monic) (hf_sq : Squarefree f) :
    ∃! fs : List F[X], IsDistinctDegreeFactorization f fs :=
  ⟨distinctDegreeFactors f, isDistinctDegreeFactorization_distinctDegreeFactors hf_mon hf_sq,
    fun _ hfs ↦ eq_distinctDegreeFactors_of_isDistinctDegreeFactorization hf_mon hf_sq hfs⟩

end DistinctDegreeFactorization

/-! ### Frobenius Substitution and Modular Composition Law -/

section FrobeniusComposition

/-- Congruence of polynomial composition in the inner argument modulo a monic polynomial `h`. -/
theorem comp_modByMonic {R : Type*} [CommRing R] (p g : R[X]) {h : R[X]} (hh : h.Monic) :
    (p.comp (g %ₘ h)) %ₘ h = (p.comp g) %ₘ h := by
  refine modByMonic_eq_of_dvd_sub hh ((dvd_modByMonic_sub g h).trans ?_)
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [add_comp, add_comp, add_sub_add_comm]
    exact dvd_add ih₁ ih₂
  | monomial n c =>
    rw [monomial_comp, monomial_comp, ← mul_sub]
    exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow (g %ₘ h) g n) (C c)

/-- Congruence of polynomial powers modulo a monic polynomial `h`. -/
theorem pow_modByMonic {R : Type*} [CommRing R] (p : R[X]) (k : ℕ) {h : R[X]} (hh : h.Monic) :
    ((p %ₘ h) ^ k) %ₘ h = (p ^ k) %ₘ h :=
  modByMonic_eq_of_dvd_sub hh
    ((dvd_modByMonic_sub p h).trans (sub_dvd_pow_sub_pow (p %ₘ h) p k))

variable {F : Type*} [Field F] [Fintype F]

private lemma pow_card_pow (c : F) (t : ℕ) : c ^ (Fintype.card F ^ t) = c := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, pow_mul, ih, FiniteField.pow_card]

private lemma add_pow_card_pow (u v : F[X]) (t : ℕ) :
    (u + v) ^ (Fintype.card F ^ t) =
      u ^ (Fintype.card F ^ t) + v ^ (Fintype.card F ^ t) := by
  obtain ⟨p, _, k, hp_prime, hcard⟩ := FiniteField.card' F
  have : Fact p.Prime := ⟨hp_prime⟩
  rw [hcard, ← pow_mul]
  exact add_pow_char_pow u v p ((k : ℕ) * t)

private lemma neg_pow_card_pow (u : F[X]) (t : ℕ) :
    (-u) ^ (Fintype.card F ^ t) = -(u ^ (Fintype.card F ^ t)) := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← add_pow_card_pow, neg_add_cancel, zero_pow (pow_ne_zero t Fintype.card_ne_zero)]

private lemma sub_pow_card_pow (u v : F[X]) (t : ℕ) :
    (u - v) ^ (Fintype.card F ^ t) =
      u ^ (Fintype.card F ^ t) - v ^ (Fintype.card F ^ t) := by
  rw [sub_eq_add_neg, add_pow_card_pow, neg_pow_card_pow, ← sub_eq_add_neg]

/-- Substituting `X ^ (|F| ^ t)` into any polynomial `u : F[X]` over a finite field `F` equals
`u ^ (|F| ^ t)`, since every coefficient of `u` is fixed by the `|F| ^ t`-th power map. -/
theorem comp_X_pow_card_pow (u : F[X]) (t : ℕ) :
    u.comp (X ^ (Fintype.card F ^ t)) = u ^ (Fintype.card F ^ t) := by
  induction u using Polynomial.induction_on' with
  | add u₁ u₂ ih₁ ih₂ =>
    rw [add_comp, ih₁, ih₂, add_pow_card_pow]
  | monomial n c =>
    rw [monomial_comp, ← C_mul_X_pow_eq_monomial, mul_pow, ← map_pow, pow_card_pow, ← pow_mul,
      ← pow_mul, mul_comm (Fintype.card F ^ t) n]

/-- Modular composition law for iterated Frobenius powers of `X`: for every monic `h : F[X]` over a
finite field `F` and all `s t : ℕ`, composing `X ^ (|F| ^ s) %ₘ h` with `X ^ (|F| ^ t) %ₘ h`
modulo `h` yields `X ^ (|F| ^ (s + t)) %ₘ h`. -/
theorem frobenius_modByMonic_comp {h : F[X]} (hh : h.Monic) (s t : ℕ) :
    ((X ^ (Fintype.card F ^ s) %ₘ h).comp (X ^ (Fintype.card F ^ t) %ₘ h)) %ₘ h =
      X ^ (Fintype.card F ^ (s + t)) %ₘ h := by
  rw [comp_modByMonic _ _ hh, comp_X_pow_card_pow, pow_modByMonic _ _ hh, ← pow_mul, ← pow_add]

end FrobeniusComposition

/-! ### Irreducible Divisors of $X^{q^m} - X$ and Full-Product Divisibility -/

section GaloisPolynomials

variable {F : Type*} [Field F] [Fintype F]

/-- Over a finite field `F`, an irreducible polynomial `p : F[X]` divides
`X ^ (|F| ^ m) - X` if and only if `p.natDegree ∣ m`. -/
theorem irreducible_dvd_X_pow_card_pow_sub_X_iff {p : F[X]} (hp : Irreducible p) (m : ℕ) :
    p ∣ X ^ (Fintype.card F ^ m) - X ↔ p.natDegree ∣ m := by
  simpa [Nat.card_eq_fintype_card] using hp.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.symm

/-- For every `1 ≤ m`, the polynomial `X ^ (|F| ^ m) - X` over a finite field `F` is monic. -/
theorem monic_X_pow_card_pow_sub_X {m : ℕ} (hm : 1 ≤ m) :
    (X ^ (Fintype.card F ^ m) - X : F[X]).Monic :=
  (monic_X_pow _).sub_of_left <| by
    rw [degree_X, degree_X_pow]
    exact_mod_cast one_lt_pow₀ Fintype.one_lt_card (by omega)

/-- For every `1 ≤ m`, the polynomial `X ^ (|F| ^ m) - X` over a finite field `F` is separable. -/
theorem separable_X_pow_card_pow_sub_X {m : ℕ} (hm : 1 ≤ m) :
    (X ^ (Fintype.card F ^ m) - X : F[X]).Separable := by
  have hq0 : ((Fintype.card F ^ m : ℕ) : F) = 0 := by
    rw [Nat.cast_pow, FiniteField.cast_card_eq_zero, zero_pow (by omega)]
  have hderiv : derivative (X ^ (Fintype.card F ^ m) - X : F[X]) = -1 := by
    rw [derivative_sub, derivative_X_pow, derivative_X, hq0, map_zero, zero_mul, zero_sub]
  change IsCoprime _ _
  rw [hderiv]
  exact ⟨0, -1, by ring⟩

/-- For every `1 ≤ m`, the polynomial `X ^ (|F| ^ m) - X` over a finite field `F` is squarefree. -/
theorem squarefree_X_pow_card_pow_sub_X {m : ℕ} (hm : 1 ≤ m) :
    Squarefree (X ^ (Fintype.card F ^ m) - X : F[X]) :=
  (separable_X_pow_card_pow_sub_X hm).squarefree

/-- Every monic squarefree polynomial `f : F[X]` of degree at most `n` divides the product
`∏ i ∈ Finset.Icc 1 n, (X ^ (|F| ^ i) - X)`. -/
theorem dvd_prod_Icc_X_pow_card_pow_sub_X_of_natDegree_le {f : F[X]} {n : ℕ}
    (hf_mon : f.Monic) (hf_sq : Squarefree f) (hf_deg : f.natDegree ≤ n) :
    f ∣ ∏ i ∈ Finset.Icc 1 n, (X ^ (Fintype.card F ^ i) - X) := by
  rw [← prod_monicIrreducibleDivisors hf_mon hf_sq]
  refine Finset.prod_dvd_of_coprime
    (fun _ hp _ hq hne ↦ isCoprime_of_mem_monicIrreducibleDivisors hp hq hne) fun p hp ↦ ?_
  obtain ⟨_, hp_irr, _, hp_dvd⟩ := mem_monicIrreducibleDivisors_iff.mp hp
  have hp_mem : p.natDegree ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr
    ⟨hp_irr.natDegree_pos, (natDegree_le_of_dvd hp_dvd hf_mon.ne_zero).trans hf_deg⟩
  exact ((irreducible_dvd_X_pow_card_pow_sub_X_iff hp_irr p.natDegree).mpr dvd_rfl).trans
    (Finset.dvd_prod_of_mem _ hp_mem)

/-- Every monic squarefree polynomial `f : F[X]` of exact degree `n` divides the product
`∏ i ∈ Finset.Icc 1 n, (X ^ (|F| ^ i) - X)`. -/
theorem dvd_prod_Icc_X_pow_card_pow_sub_X {f : F[X]} {n : ℕ}
    (hf_mon : f.Monic) (hf_sq : Squarefree f) (hf_deg : f.natDegree = n) :
    f ∣ ∏ i ∈ Finset.Icc 1 n, (X ^ (Fintype.card F ^ i) - X) :=
  dvd_prod_Icc_X_pow_card_pow_sub_X_of_natDegree_le hf_mon hf_sq hf_deg.le

end GaloisPolynomials

/-! ### Difference-Power Identities and GCD Divisor-Degree Extraction -/

section DifferencePolynomials

variable {F : Type*} [Field F]

/-- The monic product of all monic irreducible divisors `p` of `h : F[X]` whose natural degree
divides `m` (when `h ≠ 0`, and `1` when `h = 0`). -/
noncomputable def dvdDegFactor (h : F[X]) (m : ℕ) : F[X] :=
  ∏ p ∈ (monicIrreducibleDivisors h).filter (fun p ↦ p.natDegree ∣ m), p

/-- Unfolding identity for `dvdDegFactor`. -/
theorem dvdDegFactor_def (h : F[X]) (m : ℕ) :
    dvdDegFactor h m =
      ∏ p ∈ (monicIrreducibleDivisors h).filter (fun p ↦ p.natDegree ∣ m), p := by
  rfl

@[simp]
theorem dvdDegFactor_zero_left (m : ℕ) : dvdDegFactor (0 : F[X]) m = 1 := by
  simp [dvdDegFactor]

@[simp]
theorem dvdDegFactor_one_left (m : ℕ) : dvdDegFactor (1 : F[X]) m = 1 := by
  simp [dvdDegFactor]

/-- Every divisor-degree factor `dvdDegFactor h m` is monic. -/
theorem monic_dvdDegFactor (h : F[X]) (m : ℕ) : (dvdDegFactor h m).Monic :=
  monic_prod_subset_monicIrreducibleDivisors (Finset.filter_subset _ _)

/-- Every divisor-degree factor `dvdDegFactor h m` is squarefree. -/
theorem squarefree_dvdDegFactor (h : F[X]) (m : ℕ) : Squarefree (dvdDegFactor h m) :=
  squarefree_prod_subset_monicIrreducibleDivisors (Finset.filter_subset _ _)

/-- Every divisor-degree factor `dvdDegFactor h m` divides `h`. -/
theorem dvdDegFactor_dvd (h : F[X]) (m : ℕ) : dvdDegFactor h m ∣ h :=
  prod_subset_monicIrreducibleDivisors_dvd (Finset.filter_subset _ _)

/-- For `h ≠ 0` over a field, an irreducible polynomial `p` divides `dvdDegFactor h m` if and only
if `p` divides `h` and `p.natDegree ∣ m`. -/
theorem irreducible_dvd_dvdDegFactor_iff {h p : F[X]} {m : ℕ}
    (hh : h ≠ 0) (hp : Irreducible p) :
    p ∣ dvdDegFactor h m ↔ p ∣ h ∧ p.natDegree ∣ m :=
  irreducible_dvd_prod_filter_natDegree_iff hh hp (· ∣ m)

/-- At `m = 0`, every degree divides `0`, so `dvdDegFactor h 0 = h` for monic squarefree `h`. -/
theorem dvdDegFactor_zero {h : F[X]} (hh_mon : h.Monic) (hh_sq : Squarefree h) :
    dvdDegFactor h 0 = h := by
  refine eq_of_monic_of_squarefree_of_irreducible_dvd_iff (monic_dvdDegFactor h 0) hh_mon
    (squarefree_dvdDegFactor h 0) hh_sq fun p _ hp ↦ ?_
  simp [irreducible_dvd_dvdDegFactor_iff hh_mon.ne_zero hp]

/-- Multiplicative splitting compatibility of `dvdDegFactor` on monic squarefree products. -/
theorem dvdDegFactor_mul {g h : F[X]} (hg : g.Monic) (hh : h.Monic)
    (hsq : Squarefree (g * h)) (m : ℕ) :
    dvdDegFactor (g * h) m = dvdDegFactor g m * dvdDegFactor h m := by
  have hgh : (g * h).Monic := hg.mul hh
  have hsq_rhs : Squarefree (dvdDegFactor g m * dvdDegFactor h m) :=
    hsq.squarefree_of_dvd (mul_dvd_mul (dvdDegFactor_dvd g m) (dvdDegFactor_dvd h m))
  refine eq_of_monic_of_squarefree_of_irreducible_dvd_iff (monic_dvdDegFactor (g * h) m)
    ((monic_dvdDegFactor g m).mul (monic_dvdDegFactor h m)) (squarefree_dvdDegFactor (g * h) m)
    hsq_rhs fun p _ hp ↦ ?_
  rw [irreducible_dvd_dvdDegFactor_iff hgh.ne_zero hp, hp.prime.dvd_mul, hp.prime.dvd_mul,
    irreducible_dvd_dvdDegFactor_iff hg.ne_zero hp, irreducible_dvd_dvdDegFactor_iff hh.ne_zero hp]
  tauto

/-- For `1 ≤ m`, `dvdDegFactor h m` decomposes as the product over positive divisors `d ∣ m` of
`distinctDegreeFactor h d`. -/
theorem dvdDegFactor_eq_prod_divisors (h : F[X]) {m : ℕ} (hm : 1 ≤ m) :
    dvdDegFactor h m = ∏ d ∈ m.divisors, distinctDegreeFactor h d := by
  by_cases hh : h = 0
  · simp [hh]
  · have hmon_rhs : (∏ d ∈ m.divisors, distinctDegreeFactor h d).Monic :=
      monic_prod_of_monic _ _ fun d _ ↦ monic_distinctDegreeFactor h d
    have hsq_rhs : Squarefree (∏ d ∈ m.divisors, distinctDegreeFactor h d) := by
      refine Finset.squarefree_prod_of_pairwise_isCoprime ?_
        fun d _ ↦ squarefree_distinctDegreeFactor h d
      intro d₁ _ d₂ _ hne
      exact (pairwise_isCoprime_distinctDegreeFactor h hne).isRelPrime
    refine eq_of_monic_of_squarefree_of_irreducible_dvd_iff (monic_dvdDegFactor h m) hmon_rhs
      (squarefree_dvdDegFactor h m) hsq_rhs fun p _ hp ↦ ?_
    rw [irreducible_dvd_dvdDegFactor_iff hh hp, prime_dvd_finset_prod_iff hp.prime]
    constructor
    · rintro ⟨hp_dvd, hdvd_m⟩
      exact ⟨p.natDegree, Nat.mem_divisors.mpr ⟨hdvd_m, by omega⟩,
        (irreducible_dvd_distinctDegreeFactor_iff hh hp).mpr ⟨hp_dvd, rfl⟩⟩
    · rintro ⟨d, hd, hdvd_d⟩
      obtain ⟨hp_dvd, rfl⟩ := (irreducible_dvd_distinctDegreeFactor_iff hh hp).mp hdvd_d
      exact ⟨hp_dvd, Nat.dvd_of_mem_divisors hd⟩

section FiniteFieldDifference

variable [Fintype F]

/-- Difference-power identity for `t ≤ s`: over a finite field `F` of size `q`,
`X ^ (q ^ s) - X ^ (q ^ t) = (X ^ (q ^ (s - t)) - X) ^ (q ^ t)`. -/
theorem X_pow_card_pow_sub_of_le {s t : ℕ} (hst : t ≤ s) :
    (X ^ (Fintype.card F ^ s) - X ^ (Fintype.card F ^ t) : F[X]) =
      (X ^ (Fintype.card F ^ (s - t)) - X) ^ (Fintype.card F ^ t) := by
  rw [sub_pow_card_pow, ← pow_mul, ← pow_add, Nat.sub_add_cancel hst]

/-- Difference-power identity for `s ≤ t` in negated normal form: over a finite field `F` of size
`q`, `X ^ (q ^ s) - X ^ (q ^ t) = -((X ^ (q ^ (t - s)) - X) ^ (q ^ s))`. -/
theorem X_pow_card_pow_sub_of_ge {s t : ℕ} (hst : s ≤ t) :
    (X ^ (Fintype.card F ^ s) - X ^ (Fintype.card F ^ t) : F[X]) =
      -((X ^ (Fintype.card F ^ (t - s)) - X) ^ (Fintype.card F ^ s)) := by
  rw [← neg_sub (X ^ (Fintype.card F ^ t)), X_pow_card_pow_sub_of_le hst]

/-- Difference-power identity for `s ≤ t` in `(X - X ^ (q ^ (t - s))) ^ (q ^ s)` form. -/
theorem X_pow_card_pow_sub_eq_X_sub_pow_of_ge {s t : ℕ} (hst : s ≤ t) :
    (X ^ (Fintype.card F ^ s) - X ^ (Fintype.card F ^ t) : F[X]) =
      (X - X ^ (Fintype.card F ^ (t - s))) ^ (Fintype.card F ^ s) := by
  rw [sub_pow_card_pow, ← pow_mul, ← pow_add, Nat.sub_add_cancel hst]

/-- An irreducible polynomial `p : F[X]` divides `X ^ (|F| ^ s) - X ^ (|F| ^ t)` if and only if
`p.natDegree ∣ Int.natAbs ((s : ℤ) - (t : ℤ))`. -/
theorem irreducible_dvd_X_pow_card_pow_sub_iff {p : F[X]} (hp : Irreducible p) (s t : ℕ) :
    p ∣ X ^ (Fintype.card F ^ s) - X ^ (Fintype.card F ^ t) ↔
      p.natDegree ∣ Int.natAbs ((s : ℤ) - (t : ℤ)) := by
  rcases le_total t s with hts | hst
  · have habs : Int.natAbs ((s : ℤ) - (t : ℤ)) = s - t := by omega
    rw [habs, X_pow_card_pow_sub_of_le hts,
      hp.prime.dvd_pow_iff_dvd (pow_ne_zero t Fintype.card_ne_zero),
      irreducible_dvd_X_pow_card_pow_sub_X_iff hp]
  · have habs : Int.natAbs ((s : ℤ) - (t : ℤ)) = t - s := by omega
    rw [habs, X_pow_card_pow_sub_of_ge hst, dvd_neg,
      hp.prime.dvd_pow_iff_dvd (pow_ne_zero s Fintype.card_ne_zero),
      irreducible_dvd_X_pow_card_pow_sub_X_iff hp]

/-- Exact normalized GCD characterization for Frobenius difference polynomials: for every monic
squarefree `h : F[X]` over a finite field `F` and all `s t : ℕ`,
`monicGcd (X ^ (|F| ^ s) - X ^ (|F| ^ t)) h` equals `dvdDegFactor h |s - t|`. -/
theorem difference_polys_gcd {h : F[X]} (hh_mon : h.Monic) (hh_sq : Squarefree h) (s t : ℕ) :
    monicGcd (X ^ (Fintype.card F ^ s) - X ^ (Fintype.card F ^ t)) h =
      dvdDegFactor h (Int.natAbs ((s : ℤ) - (t : ℤ))) := by
  set D : F[X] := X ^ (Fintype.card F ^ s) - X ^ (Fintype.card F ^ t)
  have hg_mon : (monicGcd D h).Monic := monic_monicGcd (Or.inr hh_mon.ne_zero)
  have hg_sq : Squarefree (monicGcd D h) := hh_sq.squarefree_of_dvd (monicGcd_dvd_right D h)
  refine eq_of_monic_of_squarefree_of_irreducible_dvd_iff hg_mon (monic_dvdDegFactor h _) hg_sq
    (squarefree_dvdDegFactor h _) fun p _ hp ↦ ?_
  rw [dvd_monicGcd_iff, irreducible_dvd_X_pow_card_pow_sub_iff hp s t,
    irreducible_dvd_dvdDegFactor_iff hh_mon.ne_zero hp, and_comm]

/-- Specialization of `difference_polys_gcd` at `t = 0`: for monic squarefree `h : F[X]` and any
`m : ℕ`, `monicGcd (X ^ (|F| ^ m) - X) h = dvdDegFactor h m`. -/
theorem monicGcd_X_pow_card_pow_sub_X {h : F[X]} (hh_mon : h.Monic) (hh_sq : Squarefree h)
    (m : ℕ) :
    monicGcd (X ^ (Fintype.card F ^ m) - X) h = dvdDegFactor h m := by
  simpa using difference_polys_gcd hh_mon hh_sq m 0

/-- Universal-property form of Frobenius difference-polynomial GCD extraction: any greatest common
divisor `g` of `X ^ (|F| ^ s) - X ^ (|F| ^ t)` and a monic squarefree `h` is associated to
`dvdDegFactor h |s - t|`. -/
theorem associated_dvdDegFactor_of_dvd_iff {h g : F[X]} (hh_mon : h.Monic) (hh_sq : Squarefree h)
    (s t : ℕ)
    (hg : ∀ d : F[X], d ∣ g ↔
      d ∣ X ^ (Fintype.card F ^ s) - X ^ (Fintype.card F ^ t) ∧ d ∣ h) :
    Associated g (dvdDegFactor h (Int.natAbs ((s : ℤ) - (t : ℤ)))) := by
  rw [← difference_polys_gcd hh_mon hh_sq s t]
  exact associated_of_dvd_dvd (dvd_monicGcd_iff.mpr ((hg g).mp dvd_rfl))
    ((hg _).mpr (dvd_monicGcd_iff.mp dvd_rfl))

/-- Ideal-generator `IsBezout.gcd` form of Frobenius difference-polynomial GCD extraction:
`IsBezout.gcd (X ^ (|F| ^ s) - X ^ (|F| ^ t)) h` is associated to
`dvdDegFactor h |s - t|` for every monic squarefree `h : F[X]` over a finite field `F`. -/
theorem associated_gcd_difference_polys {h : F[X]} (hh_mon : h.Monic) (hh_sq : Squarefree h)
    (s t : ℕ) :
    Associated (IsBezout.gcd (X ^ (Fintype.card F ^ s) - X ^ (Fintype.card F ^ t)) h)
      (dvdDegFactor h (Int.natAbs ((s : ℤ) - (t : ℤ)))) :=
  associated_dvdDegFactor_of_dvd_iff hh_mon hh_sq s t fun _ ↦
    ⟨fun hd ↦ ⟨hd.trans (IsBezout.gcd_dvd_left _ _), hd.trans (IsBezout.gcd_dvd_right _ _)⟩,
      fun ⟨hd₁, hd₂⟩ ↦ IsBezout.dvd_gcd hd₁ hd₂⟩

end FiniteFieldDifference

end DifferencePolynomials

/-! ### Concrete Non-Vacuity Witness over $\mathbb{F}_2$ -/

section ConcreteWitness

/-- Concrete degree-`4` monic squarefree polynomial `X * (X + 1) * (X ^ 2 + X + 1)` over
`ZMod 2`. -/
noncomputable def zmod2WitnessPoly : (ZMod 2)[X] :=
  X * (X + 1) * (X ^ 2 + X + 1)

/-- Unfolding identity for `zmod2WitnessPoly`. -/
theorem zmod2WitnessPoly_def :
    zmod2WitnessPoly = (X * (X + 1) * (X ^ 2 + X + 1) : (ZMod 2)[X]) := by
  rfl

private lemma monic_X_sq_add_X_add_one_zmod2 : ((X ^ 2 + X + 1 : (ZMod 2)[X])).Monic := by
  monicity!

private lemma natDegree_X_sq_add_X_add_one_zmod2 :
    (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by
  compute_degree!

private lemma irreducible_X_sq_add_X_add_one_zmod2 :
    Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  refine irreducible_of_degree_le_three_of_not_isRoot
    (by rw [natDegree_X_sq_add_X_add_one_zmod2]; decide) fun x hx ↦ ?_
  rw [IsRoot.def, eval_add, eval_add, eval_pow, eval_X, eval_one] at hx
  fin_cases x <;> revert hx <;> decide

/-- Non-vacuity witness over `ZMod 2`: `zmod2WitnessPoly = X * (X + 1) * (X ^ 2 + X + 1)` is monic
and squarefree of degree `4` with canonical distinct-degree factorization
`[X ^ 2 + X, X ^ 2 + X + 1, 1, 1]`, and `difference_polys_gcd` (together with unnormalized
`EuclideanDomain.gcd`) extracts `X ^ 2 + X` at `(s, t) = (3, 2)` and the full polynomial at
`(s, t) = (1, 3)`. -/
theorem zmod2WitnessPoly_ddf_and_gcd :
    zmod2WitnessPoly.Monic ∧
      Squarefree zmod2WitnessPoly ∧
      zmod2WitnessPoly.natDegree = 4 ∧
      distinctDegreeFactors zmod2WitnessPoly = [X ^ 2 + X, X ^ 2 + X + 1, 1, 1] ∧
      monicGcd (X ^ (2 ^ 3) - X ^ (2 ^ 2)) zmod2WitnessPoly = X ^ 2 + X ∧
      Associated (EuclideanDomain.gcd (X ^ (2 ^ 3) - X ^ (2 ^ 2)) zmod2WitnessPoly)
        (X ^ 2 + X) ∧
      monicGcd (X ^ (2 ^ 1) - X ^ (2 ^ 3)) zmod2WitnessPoly = zmod2WitnessPoly := by
  have hX1_eq : (X + 1 : (ZMod 2)[X]) = X - C (-1) := by
    simp only [map_neg, map_one, sub_neg_eq_add]
  have hX1_mon : (X + 1 : (ZMod 2)[X]).Monic := hX1_eq ▸ monic_X_sub_C (-1)
  have hX1_irr : Irreducible (X + 1 : (ZMod 2)[X]) := hX1_eq ▸ irreducible_X_sub_C (-1)
  have hX1_deg : (X + 1 : (ZMod 2)[X]).natDegree = 1 := hX1_eq ▸ natDegree_X_sub_C (-1)
  have hq_mon := monic_X_sq_add_X_add_one_zmod2
  have hq_irr := irreducible_X_sq_add_X_add_one_zmod2
  have hq_deg := natDegree_X_sq_add_X_add_one_zmod2
  have hcop₁ : IsCoprime (X : (ZMod 2)[X]) (X + 1) := ⟨-1, 1, by ring⟩
  have hcop₂ : IsCoprime (X * (X + 1) : (ZMod 2)[X]) (X ^ 2 + X + 1) := ⟨-1, 1, by ring⟩
  have hlin_eq : (X ^ 2 + X : (ZMod 2)[X]) = X * (X + 1) := by ring
  have hlin_mon : (X * (X + 1) : (ZMod 2)[X]).Monic := monic_X.mul hX1_mon
  have hlin_sq : Squarefree (X * (X + 1) : (ZMod 2)[X]) :=
    squarefree_mul_iff.mpr ⟨hcop₁.isRelPrime, irreducible_X.squarefree, hX1_irr.squarefree⟩
  have hf_mon : zmod2WitnessPoly.Monic := hlin_mon.mul hq_mon
  have hf_sq : Squarefree zmod2WitnessPoly :=
    squarefree_mul_iff.mpr ⟨hcop₂.isRelPrime, hlin_sq, hq_irr.squarefree⟩
  have hf_deg : zmod2WitnessPoly.natDegree = 4 := by
    rw [zmod2WitnessPoly_def, hlin_mon.natDegree_mul hq_mon, monic_X.natDegree_mul hX1_mon,
      natDegree_X, hX1_deg, hq_deg]
  have his_ddf : IsDistinctDegreeFactorization zmod2WitnessPoly
      [X ^ 2 + X, X ^ 2 + X + 1, 1, 1] := by
    refine ⟨by simp [hf_deg], fun i hi ↦ ?_, ?_⟩
    · simp only [List.length_cons, List.length_nil] at hi
      rcases i with _ | _ | _ | _ | i
      · change (X ^ 2 + X : (ZMod 2)[X]).Monic ∧
          ∀ p : (ZMod 2)[X], Irreducible p → p ∣ X ^ 2 + X → p.natDegree = 1
        refine ⟨hlin_eq.symm ▸ hlin_mon, fun p hp hdvd ↦ ?_⟩
        rw [hlin_eq] at hdvd
        rcases hp.prime.dvd_mul.mp hdvd with hpX | hpX1
        · exact (natDegree_eq_of_associated (hp.associated_of_dvd irreducible_X hpX)).trans
            natDegree_X
        · exact (natDegree_eq_of_associated (hp.associated_of_dvd hX1_irr hpX1)).trans hX1_deg
      · change (X ^ 2 + X + 1 : (ZMod 2)[X]).Monic ∧
          ∀ p : (ZMod 2)[X], Irreducible p → p ∣ X ^ 2 + X + 1 → p.natDegree = 2
        exact ⟨hq_mon, fun p hp hdvd ↦
          (natDegree_eq_of_associated (hp.associated_of_dvd hq_irr hdvd)).trans hq_deg⟩
      · exact ⟨monic_one, fun p hp hdvd ↦ (hp.not_isUnit (isUnit_of_dvd_one hdvd)).elim⟩
      · exact ⟨monic_one, fun p hp hdvd ↦ (hp.not_isUnit (isUnit_of_dvd_one hdvd)).elim⟩
      · omega
    · rw [zmod2WitnessPoly_def, List.prod_cons, List.prod_cons, List.prod_cons, List.prod_cons,
        List.prod_nil]
      ring
  have hddf_eq : distinctDegreeFactors zmod2WitnessPoly = [X ^ 2 + X, X ^ 2 + X + 1, 1, 1] :=
    (eq_distinctDegreeFactors_of_isDistinctDegreeFactorization hf_mon hf_sq his_ddf).symm
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hf1 : distinctDegreeFactor zmod2WitnessPoly 1 = X ^ 2 + X := by
    have h0 := getElem_distinctDegreeFactors zmod2WitnessPoly 0 (by simp [hf_deg])
    simpa [hddf_eq] using h0.symm
  have hf2 : distinctDegreeFactor zmod2WitnessPoly 2 = X ^ 2 + X + 1 := by
    have h1 := getElem_distinctDegreeFactors zmod2WitnessPoly 1 (by simp [hf_deg])
    simpa [hddf_eq] using h1.symm
  have habs1 : Int.natAbs (((3 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)) = 1 := by decide
  have habs2 : Int.natAbs (((1 : ℕ) : ℤ) - ((3 : ℕ) : ℤ)) = 2 := by decide
  have hdvd1 : dvdDegFactor zmod2WitnessPoly 1 = X ^ 2 + X := by
    rw [dvdDegFactor_eq_prod_divisors _ le_rfl, Nat.divisors_one, Finset.prod_singleton, hf1]
  have hgcd1 : monicGcd (X ^ (2 ^ 3) - X ^ (2 ^ 2)) zmod2WitnessPoly = X ^ 2 + X := by
    have h := difference_polys_gcd hf_mon hf_sq 3 2
    rwa [hcard, habs1, hdvd1] at h
  have hassoc1 : Associated (EuclideanDomain.gcd (X ^ (2 ^ 3) - X ^ (2 ^ 2)) zmod2WitnessPoly)
      (X ^ 2 + X) := by
    have h := associated_dvdDegFactor_of_dvd_iff hf_mon hf_sq 3 2
      (g := EuclideanDomain.gcd (X ^ (Fintype.card (ZMod 2) ^ 3) - X ^ (Fintype.card (ZMod 2) ^ 2))
        zmod2WitnessPoly)
      fun d ↦ ⟨fun hd ↦ ⟨hd.trans (EuclideanDomain.gcd_dvd_left _ _),
        hd.trans (EuclideanDomain.gcd_dvd_right _ _)⟩,
        fun ⟨hd₁, hd₂⟩ ↦ EuclideanDomain.dvd_gcd hd₁ hd₂⟩
    rwa [hcard, habs1, hdvd1] at h
  have hgcd2 : monicGcd (X ^ (2 ^ 1) - X ^ (2 ^ 3)) zmod2WitnessPoly = zmod2WitnessPoly := by
    have h := difference_polys_gcd hf_mon hf_sq 1 3
    have hdiv2 : (2 : ℕ).divisors = {1, 2} := by decide
    rw [hcard, habs2, dvdDegFactor_eq_prod_divisors _ (by decide), hdiv2,
      Finset.prod_pair (by decide), hf1, hf2] at h
    rw [h, zmod2WitnessPoly_def]
    ring
  exact ⟨hf_mon, hf_sq, hf_deg, hddf_eq, hgcd1, hassoc1, hgcd2⟩

end ConcreteWitness

end Papers.arxiv_2511_10851
