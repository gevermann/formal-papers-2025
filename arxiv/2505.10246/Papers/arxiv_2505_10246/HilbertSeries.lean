module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kosuke Sakata, Tsuyoshi Takagi, "An
   Algorithm for Computing the Leading Monomials of a Minimal Groebner Basis of Generic
   Sequences", arXiv:2505.10246, https://arxiv.org/abs/2505.10246. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Papers.arxiv_2505_10246.Defs
public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm

import TauCeti.RingTheory.MvPolynomial.Groebner.Homogeneous

/-!
# Hilbert Functions, Hilbert Series, and Gröbner Basis Characterizations

This module formalizes Section 2.3 of Sakata–Takagi (`arXiv:2505.10246`,
`main.tex` lines 172–223):

* `hilbertFunction` and `hilbertSeries` (Definition 3, `main.tex:188-199`).
* Standard-monomial counting formulas `hilbertFunction_eq_ncard_standardMonomials` and
  `hilbertFunction_monomialIdeal_finset_eq_card`.
* Proposition 1 (`main.tex:201-207`): `hilbertFunction_le_span_leadingTerm` and
  `isGroebnerBasis_iff_forall_hilbertFunction_eq`.
* Proposition 2 (`main.tex:209-215`): `isGroebnerBasisUpToDeg_iff_hilbertFunction_eq_le`,
  `isGroebnerBasisUpToDeg_iff_trunc_hilbertSeries_eq`, and `isGroebnerBasis_iff_hilbertSeries_eq`.
* Remark 1 (`main.tex:217-223`): `exists_isMinimalGroebnerBasis_leadingMonomials_eq`.
-/

public section

namespace Papers.arxiv_2505_10246

open MvPolynomial Finsupp
open scoped MonomialOrder

attribute [local instance] MvPolynomial.gradedAlgebra

section Definitions

/-- The Hilbert function `h_{R/I}(d) = dim_k (R/I)_d` of a quotient `k[σ] / I` in degree `d`
(Definition 3, `main.tex:191`). -/
noncomputable def hilbertFunction {k σ : Type*} [Field k] (I : Ideal (MvPolynomial σ k))
    (d : ℕ) : ℕ :=
  Module.finrank k
    ((MvPolynomial.homogeneousSubmodule σ k d).map (Ideal.Quotient.mkₐ k I).toLinearMap)

/-- The Hilbert function equals the `k`-vector space dimension of the degree-`d` graded piece
of the quotient `k[σ] / I`. -/
theorem hilbertFunction_eq_finrank {k σ : Type*} [Field k] (I : Ideal (MvPolynomial σ k))
    (d : ℕ) :
    hilbertFunction I d =
      Module.finrank k
        ((MvPolynomial.homogeneousSubmodule σ k d).map (Ideal.Quotient.mkₐ k I).toLinearMap) := by
  rfl

/-- The Hilbert series `H_{R/I}(z) = ∑_{d ≥ 0} h_{R/I}(d) z^d ∈ ℤ⟦z⟧` of `k[σ] / I`
(Definition 3, `main.tex:196`). -/
noncomputable def hilbertSeries {k σ : Type*} [Field k] (I : Ideal (MvPolynomial σ k)) :
    PowerSeries ℤ :=
  PowerSeries.mk fun d ↦ (hilbertFunction I d : ℤ)

/-- The `d`-th coefficient of `hilbertSeries I` is `hilbertFunction I d`. -/
@[simp]
theorem coeff_hilbertSeries {k σ : Type*} [Field k] (I : Ideal (MvPolynomial σ k)) (d : ℕ) :
    PowerSeries.coeff d (hilbertSeries I) = (hilbertFunction I d : ℤ) :=
  PowerSeries.coeff_mk d _

/-- Two ideals have equal Hilbert series iff their Hilbert functions agree in every degree. -/
theorem hilbertSeries_eq_iff {k σ : Type*} [Field k] {I J : Ideal (MvPolynomial σ k)} :
    hilbertSeries I = hilbertSeries J ↔ ∀ d, hilbertFunction I d = hilbertFunction J d := by
  rw [PowerSeries.ext_iff]
  simp only [coeff_hilbertSeries, Nat.cast_inj]

/-- Two Hilbert series agree up to degree `d` (`trunc (d + 1)`) iff the Hilbert functions agree
at every degree `i ≤ d`. -/
theorem trunc_hilbertSeries_eq_iff {k σ : Type*} [Field k] {I J : Ideal (MvPolynomial σ k)}
    (d : ℕ) :
    PowerSeries.trunc (d + 1) (hilbertSeries I) = PowerSeries.trunc (d + 1) (hilbertSeries J) ↔
      ∀ i ≤ d, hilbertFunction I i = hilbertFunction J i := by
  constructor
  · intro h i hi
    have hi' := congrArg (fun p : Polynomial ℤ ↦ p.coeff i) h
    simp only [PowerSeries.coeff_trunc, Nat.lt_succ_iff.2 hi, ↓reduceIte, coeff_hilbertSeries,
      Nat.cast_inj] at hi'
    exact hi'
  · intro h
    ext i
    simp only [PowerSeries.coeff_trunc, coeff_hilbertSeries]
    split_ifs with hi
    · exact congrArg (Nat.cast : ℕ → ℤ) (h i (Nat.lt_succ_iff.1 hi))
    · rfl

end Definitions

section StandardMonomials

/-- For any ideal `I` in finitely many variables, the set of degree-`d` monomials is finite. -/
theorem finite_degree_eq {σ : Type*} [Finite σ] (d : ℕ) :
    {c : σ →₀ ℕ | c.degree = d}.Finite := by
  let _ : Fintype σ := Fintype.ofFinite σ
  classical
  have hset : {c : σ →₀ ℕ | c.degree = d} = (monomialsOfDegree σ d : Set (σ →₀ ℕ)) := by
    ext c
    simp [mem_monomialsOfDegree]
  rw [hset]
  exact Finset.finite_toSet _

/-- For a homogeneous ideal `I` and any monomial order `m`, the Hilbert function `h_{R/I}(d)`
counts the standard monomials of `I` of degree `d`. -/
theorem hilbertFunction_eq_ncard_standardMonomials {k σ : Type*} [Field k] (m : MonomialOrder σ)
    {I : Ideal (MvPolynomial σ k)} (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (d : ℕ) :
    hilbertFunction I d = (m.standardMonomials I ∩ {c : σ →₀ ℕ | c.degree = d}).ncard := by
  have h1 := MonomialOrder.finrank_map_weightedHomogeneousSubmodule (k := k) (w := (1 : σ → ℕ))
    m hI d
  change hilbertFunction I d = Nat.card ↥(m.standardMonomials I ∩ {c | Finsupp.weight 1 c = d})
    at h1
  rw [h1, Nat.card_coe_set_eq]
  congr 1
  ext c
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finsupp.degree_eq_weight_one]
  rfl

/-- The Hilbert function of a homogeneous ideal `I` equals that of its leading-term ideal
`⟨LT(I)⟩`. -/
theorem hilbertFunction_span_leadingTerm {k σ : Type*} [Field k] (m : MonomialOrder σ)
    {I : Ideal (MvPolynomial σ k)} (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (d : ℕ) :
    hilbertFunction (Ideal.span (m.leadingTerm '' (I : Set (MvPolynomial σ k)))) d =
      hilbertFunction I d :=
  MonomialOrder.finrank_map_weightedHomogeneousSubmodule_span_leadingTerm (k := k)
    (w := (1 : σ → ℕ)) (m := m) hI d

/-- The standard monomials of a monomial ideal `monomialIdeal k S` are precisely the exponent
vectors not divisible by any element of `S` (independent of the monomial order `m`). -/
theorem standardMonomials_monomialIdeal {k σ : Type*} [Field k] (m : MonomialOrder σ)
    (S : Set (σ →₀ ℕ)) :
    m.standardMonomials (monomialIdeal k S) = {a | ∀ s ∈ S, ¬ s ≤ a} := by
  ext a
  rw [MonomialOrder.mem_standardMonomials_iff, Set.mem_ofPred_eq]
  constructor
  · intro ha s hs hsa
    classical
    exact ha (monomial s 1) (monomial_mem_monomialIdeal_iff.2 ⟨s, hs, le_rfl⟩)
      (MvPolynomial.monomial_eq_zero.not.2 one_ne_zero)
      (by simpa [MonomialOrder.degree_monomial] using hsa)
  · intro ha p hp hp0 hpa
    have hmem := mem_monomialIdeal_iff.1 hp (m.degree p) (m.degree_mem_support hp0)
    obtain ⟨s, hs, hsp⟩ := hmem
    exact ha s hs (hsp.trans hpa)

/-- The Hilbert function of `monomialIdeal k S` in degree `d` counts degree-`d` monomials not
divisible by any element of `S`. -/
theorem hilbertFunction_monomialIdeal_eq_ncard {k σ : Type*} [Field k] [Finite σ]
    (S : Set (σ →₀ ℕ)) (d : ℕ) :
    hilbertFunction (monomialIdeal k S) d =
      ({a : σ →₀ ℕ | a.degree = d ∧ ∀ s ∈ S, ¬ s ≤ a}).ncard := by
  let _ : Fintype σ := Fintype.ofFinite σ
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let _ : LinearOrder σ := LinearOrder.lift' e e.injective
  rw [hilbertFunction_eq_ncard_standardMonomials (degRevLex (σ := σ))
    (isHomogeneous_monomialIdeal S) d, standardMonomials_monomialIdeal]
  congr 1
  ext a
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact and_comm

/-- For a finite generating set `L : Finset (σ →₀ ℕ)`, the Hilbert function of
`monomialIdeal k (L : Set _)` in degree `d` equals the cardinality of the filtered `Finset` of
degree-`d` monomials not divisible by any element of `L`. -/
theorem hilbertFunction_monomialIdeal_finset_eq_card {k σ : Type*} [Field k] [Fintype σ]
    [DecidableEq σ] (L : Finset (σ →₀ ℕ)) (d : ℕ) :
    hilbertFunction (monomialIdeal k (L : Set (σ →₀ ℕ))) d =
      ((monomialsOfDegree σ d).filter (fun a ↦ ∀ s ∈ L, ¬ s ≤ a)).card := by
  rw [hilbertFunction_monomialIdeal_eq_ncard]
  have hset : {a : σ →₀ ℕ | a.degree = d ∧ ∀ s ∈ (L : Set (σ →₀ ℕ)), ¬ s ≤ a} =
      (((monomialsOfDegree σ d).filter (fun a ↦ ∀ s ∈ L, ¬ s ≤ a)) : Set (σ →₀ ℕ)) := by
    ext a
    simp [mem_monomialsOfDegree]
  rw [hset, Set.ncard_coe_finset]

/-- The Hilbert function of a monomial ideal `J` in degree `d` counts degree-`d` monomials not
belonging to `J`. -/
theorem hilbertFunction_isMonomialIdeal_eq_ncard {k σ : Type*} [Field k] [Finite σ]
    {J : Ideal (MvPolynomial σ k)} (hJ : IsMonomialIdeal J) (d : ℕ) :
    hilbertFunction J d =
      ({a : σ →₀ ℕ | a.degree = d ∧ a ∉ monomialExponents J}).ncard := by
  conv_lhs => rw [hJ.eq_monomialIdeal_exponents]
  rw [hilbertFunction_monomialIdeal_eq_ncard]
  congr 1
  ext a
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro _
  constructor
  · intro h ha
    exact h a ha le_rfl
  · intro ha s hs hsa
    exact ha (monomialExponents_upward_closed hs hsa)

/-- The Hilbert function of the zero ideal is `C(n + d - 1, d)`. -/
theorem hilbertFunction_bot {k σ : Type*} [Field k] [Fintype σ] (d : ℕ) :
    hilbertFunction (⊥ : Ideal (MvPolynomial σ k)) d = (Fintype.card σ + d - 1).choose d := by
  classical
  have hbot : (⊥ : Ideal (MvPolynomial σ k)) = monomialIdeal k (∅ : Finset (σ →₀ ℕ)) := by
    simp
  rw [hbot, hilbertFunction_monomialIdeal_finset_eq_card]
  simp [card_monomialsOfDegree]

/-- The Hilbert function of the unit ideal is `0` in every degree. -/
@[simp]
theorem hilbertFunction_top {k σ : Type*} [Field k] [Finite σ] (d : ℕ) :
    hilbertFunction (⊤ : Ideal (MvPolynomial σ k)) d = 0 := by
  rw [← monomialIdeal_singleton_zero k (σ := σ), hilbertFunction_monomialIdeal_eq_ncard]
  have hempty : {a : σ →₀ ℕ | a.degree = d ∧ ∀ s ∈ ({0} : Set (σ →₀ ℕ)), ¬ s ≤ a} = ∅ := by
    ext a
    simp
  rw [hempty, Set.ncard_empty]

/-- Larger homogeneous ideals have smaller or equal Hilbert functions in every degree. -/
theorem hilbertFunction_antitone_ideal {k σ : Type*} [Field k] [Finite σ]
    {I J : Ideal (MvPolynomial σ k)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) (hIJ : I ≤ J) (d : ℕ) :
    hilbertFunction J d ≤ hilbertFunction I d := by
  let _ : Fintype σ := Fintype.ofFinite σ
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let _ : LinearOrder σ := LinearOrder.lift' e e.injective
  rw [hilbertFunction_eq_ncard_standardMonomials (degRevLex (σ := σ)) hJ d,
    hilbertFunction_eq_ncard_standardMonomials (degRevLex (σ := σ)) hI d]
  refine Set.ncard_le_ncard ?_ ((finite_degree_eq (σ := σ) d).subset Set.inter_subset_right)
  rintro a ⟨haJ, hadeg⟩
  refine ⟨?_, hadeg⟩
  rw [MonomialOrder.mem_standardMonomials_iff] at haJ ⊢
  exact fun p hpI hp0 ↦ haJ p (hIJ hpI) hp0

/-- Every exponent vector of degree `d' ≥ d` admits a divisor of degree `d`. -/
theorem exists_le_degree_eq {σ : Type*} {a : σ →₀ ℕ} {d : ℕ} (hd : d ≤ a.degree) :
    ∃ b ≤ a, b.degree = d := by
  induction d with
  | zero => exact ⟨0, bot_le, by simp⟩
  | succ m ih =>
    obtain ⟨b, hba, hbm⟩ := ih (Nat.le_of_succ_le hd)
    have hne : b ≠ a := by
      intro h
      subst h
      omega
    have hlt : b < a := lt_of_le_of_ne hba hne
    have hex_i : ∃ i, b i < a i := by
      by_contra hall
      push Not at hall
      exact hlt.not_ge (fun i ↦ hall i)
    obtain ⟨i, hi⟩ := hex_i
    classical
    refine ⟨b + Finsupp.single i 1, ?_, by simp [map_add, hbm]⟩
    intro j
    by_cases hji : j = i
    · subst hji; simpa using Nat.succ_le_of_lt hi
    · simp [hji, hba j]

/-- If a homogeneous ideal `I` has `h_{R/I}(d) = 0`, then `h_{R/I}(d') = 0` for all `d' ≥ d`. -/
theorem hilbertFunction_eq_zero_of_le {k σ : Type*} [Field k] [Finite σ]
    {I : Ideal (MvPolynomial σ k)} (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d d' : ℕ} (hd : hilbertFunction I d = 0) (hdd' : d ≤ d') :
    hilbertFunction I d' = 0 := by
  let _ : Fintype σ := Fintype.ofFinite σ
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let _ : LinearOrder σ := LinearOrder.lift' e e.injective
  rw [hilbertFunction_eq_ncard_standardMonomials (degRevLex (σ := σ)) hI d] at hd
  rw [hilbertFunction_eq_ncard_standardMonomials (degRevLex (σ := σ)) hI d']
  have hfin_d : ((degRevLex (σ := σ)).standardMonomials I ∩ {c : σ →₀ ℕ | c.degree = d}).Finite :=
    (finite_degree_eq (σ := σ) d).subset Set.inter_subset_right
  have hemp_d : (degRevLex (σ := σ)).standardMonomials I ∩ {c : σ →₀ ℕ | c.degree = d} = ∅ :=
    (Set.ncard_eq_zero hfin_d).1 hd
  have hemp_d' : (degRevLex (σ := σ)).standardMonomials I ∩ {c : σ →₀ ℕ | c.degree = d'} = ∅ := by
    ext a
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hstd hdeg
    obtain ⟨b, hba, hbd⟩ := exists_le_degree_eq (hdeg ▸ hdd')
    have hb_std : b ∈ (degRevLex (σ := σ)).standardMonomials I := by
      rw [MonomialOrder.mem_standardMonomials_iff] at hstd ⊢
      exact fun p hp hp0 hpb ↦ hstd p hp hp0 (hpb.trans hba)
    have hmem : b ∈ (degRevLex (σ := σ)).standardMonomials I ∩ {c : σ →₀ ℕ | c.degree = d} :=
      ⟨hb_std, hbd⟩
    rw [hemp_d] at hmem
    exact hmem
  rw [hemp_d', Set.ncard_empty]

end StandardMonomials

section Propositions

private theorem isHomogeneous_span_leadingTerm_set {k σ : Type*} [Field k] (m : MonomialOrder σ)
    (G : Set (MvPolynomial σ k)) :
    (Ideal.span (m.leadingTerm '' G)).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k) := by
  rw [← monomialIdeal_leadingMonomials_eq_span_leadingTerm]
  exact isHomogeneous_monomialIdeal _

/-- **Proposition 1 (part 1)** (`main.tex:201-205`): for any homogeneous ideal `I` and subset
`G ⊆ I`, `h_{R/I}(d) ≤ h_{R/⟨LT(G)⟩}(d)` for all `d ≥ 0`. -/
theorem hilbertFunction_le_span_leadingTerm {k σ : Type*} [Field k] [Finite σ]
    (m : MonomialOrder σ) {I : Ideal (MvPolynomial σ k)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {G : Set (MvPolynomial σ k)} (hGI : G ⊆ I) (d : ℕ) :
    hilbertFunction I d ≤ hilbertFunction (Ideal.span (m.leadingTerm '' G)) d := by
  rw [← hilbertFunction_span_leadingTerm m hI d]
  exact hilbertFunction_antitone_ideal (isHomogeneous_span_leadingTerm_set m G)
    (isHomogeneous_span_leadingTerm_set m (I : Set (MvPolynomial σ k)))
    (Ideal.span_mono (Set.image_mono hGI)) d

/-- Equivalent form of Proposition 1 (part 1) using `monomialIdeal k (leadingMonomials m G)`. -/
theorem hilbertFunction_le_monomialIdeal_leadingMonomials {k σ : Type*} [Field k] [Finite σ]
    (m : MonomialOrder σ) {I : Ideal (MvPolynomial σ k)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {G : Set (MvPolynomial σ k)} (hGI : G ⊆ I) (d : ℕ) :
    hilbertFunction I d ≤ hilbertFunction (monomialIdeal k (leadingMonomials m G)) d := by
  rw [monomialIdeal_leadingMonomials_eq_span_leadingTerm]
  exact hilbertFunction_le_span_leadingTerm m hI hGI d

private theorem standardMonomials_subset_of_subset {k σ : Type*} [Field k] (m : MonomialOrder σ)
    {I : Ideal (MvPolynomial σ k)} {G : Set (MvPolynomial σ k)} (hGI : G ⊆ I) :
    m.standardMonomials I ⊆ m.standardMonomials (Ideal.span (m.leadingTerm '' G)) := by
  intro c hc
  rw [MonomialOrder.mem_standardMonomials_iff] at hc ⊢
  intro q hq hq0 hqc
  obtain ⟨g, hgG, hg0, hgq⟩ := MonomialOrder.exists_degree_le_of_mem_span_leadingTerm hq
    (m.degree_mem_support hq0)
  exact hc g (hGI hgG) hg0 (hgq.trans hqc)

/-- **Proposition 1 (part 2)** (`main.tex:206`): for a homogeneous ideal `I` and `G ⊆ I`, `G` is
a Gröbner basis of `I` iff `h_{R/I}(d) = h_{R/⟨LM(G)⟩}(d)` for every `d ≥ 0`. -/
theorem isGroebnerBasis_iff_forall_hilbertFunction_eq {k σ : Type*} [Field k] [Finite σ]
    (m : MonomialOrder σ) {I : Ideal (MvPolynomial σ k)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {G : Set (MvPolynomial σ k)} (hGI : G ⊆ I) :
    m.IsGroebnerBasis G I ↔
      ∀ d, hilbertFunction I d = hilbertFunction (Ideal.span (m.leadingTerm '' G)) d := by
  constructor
  · intro hG d
    rw [← hilbertFunction_span_leadingTerm m hI d, hG.span_leadingTerm_image]
  · intro heq
    refine MonomialOrder.IsGroebnerBasis.mk hGI
      (le_antisymm ?_ (Ideal.span_mono (Set.image_mono hGI)))
    rw [← monomialIdeal_leadingMonomials_eq_span_leadingTerm m (I : Set (MvPolynomial σ k)),
      ← monomialIdeal_leadingMonomials_eq_span_leadingTerm m G, monomialIdeal_le_iff]
    intro a ha
    obtain ⟨p, hpI, hp0, rfl⟩ := mem_leadingMonomials_iff.1 ha
    rw [monomial_mem_monomialIdeal_iff]
    set d := (m.degree p).degree
    have hcard := heq d
    rw [hilbertFunction_eq_ncard_standardMonomials m hI d,
      hilbertFunction_eq_ncard_standardMonomials m (isHomogeneous_span_leadingTerm_set m G) d]
      at hcard
    have hsub : m.standardMonomials I ∩ {c : σ →₀ ℕ | c.degree = d} ⊆
        m.standardMonomials (Ideal.span (m.leadingTerm '' G)) ∩ {c : σ →₀ ℕ | c.degree = d} :=
      Set.inter_subset_inter_left _ (standardMonomials_subset_of_subset m hGI)
    have hfin : (m.standardMonomials (Ideal.span (m.leadingTerm '' G)) ∩
        {c : σ →₀ ℕ | c.degree = d}).Finite :=
      (finite_degree_eq (σ := σ) d).subset Set.inter_subset_right
    have hfeq : m.standardMonomials I ∩ {c : σ →₀ ℕ | c.degree = d} =
        m.standardMonomials (Ideal.span (m.leadingTerm '' G)) ∩ {c : σ →₀ ℕ | c.degree = d} :=
      Set.eq_of_subset_of_ncard_le hsub hcard.ge hfin
    have hnot : m.degree p ∉ m.standardMonomials I ∩ {c : σ →₀ ℕ | c.degree = d} := by
      rintro ⟨hstd, -⟩
      exact MonomialOrder.mem_standardMonomials_iff.1 hstd p hpI hp0 le_rfl
    rw [hfeq] at hnot
    have hnot' : m.degree p ∉ m.standardMonomials (Ideal.span (m.leadingTerm '' G)) :=
      fun h ↦ hnot ⟨h, rfl⟩
    rw [← monomialIdeal_leadingMonomials_eq_span_leadingTerm,
      standardMonomials_monomialIdeal, Set.mem_ofPred_eq] at hnot'
    push Not at hnot'
    exact hnot'

/-- **Proposition 2 (part 1)** (`main.tex:209-212`): for a homogeneous ideal `I` and `G ⊆ I`,
the Hilbert functions of `R/I` and `R/⟨LM(G)⟩` agree up to degree `d` iff `G_{≤ d}` is a
Gröbner basis of `I` up to degree `d` (under `degRevLex`). -/
theorem isGroebnerBasisUpToDeg_iff_hilbertFunction_eq_le {k σ : Type*} [Field k] [Finite σ]
    [LinearOrder σ] {I : Ideal (MvPolynomial σ k)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {G : Set (MvPolynomial σ k)} (hGI : G ⊆ I) (d : ℕ) :
    (∀ i ≤ d, hilbertFunction I i =
        hilbertFunction (Ideal.span ((degRevLex (σ := σ)).leadingTerm '' G)) i) ↔
      IsGroebnerBasisUpToDeg (degRevLex (σ := σ)) G I d := by
  have hLG_hom := isHomogeneous_span_leadingTerm_set (degRevLex (σ := σ)) G
  constructor
  · intro heq
    refine ⟨hGI, fun f hfI hf0 hfd ↦ ?_⟩
    set i := ((degRevLex (σ := σ)).degree f).degree
    have hid : i ≤ d := by
      simpa [i, degRevLex_degree_eq_totalDegree] using hfd
    have hcard := heq i hid
    rw [hilbertFunction_eq_ncard_standardMonomials (degRevLex (σ := σ)) hI i,
      hilbertFunction_eq_ncard_standardMonomials (degRevLex (σ := σ)) hLG_hom i] at hcard
    have hsub : (degRevLex (σ := σ)).standardMonomials I ∩ {c : σ →₀ ℕ | c.degree = i} ⊆
        (degRevLex (σ := σ)).standardMonomials
          (Ideal.span ((degRevLex (σ := σ)).leadingTerm '' G)) ∩ {c : σ →₀ ℕ | c.degree = i} :=
      Set.inter_subset_inter_left _ (standardMonomials_subset_of_subset _ hGI)
    have hfin : ((degRevLex (σ := σ)).standardMonomials
          (Ideal.span ((degRevLex (σ := σ)).leadingTerm '' G)) ∩
          {c : σ →₀ ℕ | c.degree = i}).Finite :=
      (finite_degree_eq (σ := σ) i).subset Set.inter_subset_right
    have hfeq := Set.eq_of_subset_of_ncard_le hsub hcard.ge hfin
    have hnot : (degRevLex (σ := σ)).degree f ∉
        (degRevLex (σ := σ)).standardMonomials I ∩ {c : σ →₀ ℕ | c.degree = i} := by
      rintro ⟨hstd, -⟩
      exact MonomialOrder.mem_standardMonomials_iff.1 hstd f hfI hf0 le_rfl
    rw [hfeq] at hnot
    have hnot' : (degRevLex (σ := σ)).degree f ∉
        (degRevLex (σ := σ)).standardMonomials
          (Ideal.span ((degRevLex (σ := σ)).leadingTerm '' G)) :=
      fun h ↦ hnot ⟨h, rfl⟩
    rw [← monomialIdeal_leadingMonomials_eq_span_leadingTerm,
      standardMonomials_monomialIdeal, Set.mem_ofPred_eq] at hnot'
    push Not at hnot'
    obtain ⟨a, ha, haf⟩ := hnot'
    obtain ⟨g, hgG, hg0, rfl⟩ := mem_leadingMonomials_iff.1 ha
    refine ⟨g, mem_truncDeg_iff.2 ⟨hgG, ?_⟩, hg0, haf⟩
    rw [← degRevLex_degree_eq_totalDegree g]
    exact (Finsupp.degree_mono haf).trans hid
  · intro hGB i hid
    rw [hilbertFunction_eq_ncard_standardMonomials (degRevLex (σ := σ)) hI i,
      hilbertFunction_eq_ncard_standardMonomials (degRevLex (σ := σ)) hLG_hom i]
    congr 1
    ext c
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_congr_left_iff]
    intro hcdeg
    constructor
    · exact fun hstd ↦ standardMonomials_subset_of_subset (degRevLex (σ := σ)) hGI hstd
    · intro hstd
      rw [MonomialOrder.mem_standardMonomials_iff]
      intro p hpI hp0 hpc
      have hpdeg : p.totalDegree ≤ d := by
        rw [← degRevLex_degree_eq_totalDegree p]
        exact (Finsupp.degree_mono hpc).trans (hcdeg ▸ hid)
      obtain ⟨g, hgTr, hg0, hgp⟩ := hGB.exists_degree_le p hpI hp0 hpdeg
      have hgG : g ∈ G := (mem_truncDeg_iff.1 hgTr).1
      rw [← monomialIdeal_leadingMonomials_eq_span_leadingTerm, standardMonomials_monomialIdeal,
        Set.mem_ofPred_eq] at hstd
      exact hstd ((degRevLex (σ := σ)).degree g) (mem_leadingMonomials_iff.2 ⟨g, hgG, hg0, rfl⟩)
        (hgp.trans hpc)

/-- **Proposition 2 (part 1, truncated power-series form)** (`main.tex:212`): the truncated
Hilbert series `H_{R/I}(z)` and `H_{R/⟨LM(G)⟩}(z)` agree up to degree `d` iff `G_{≤ d}` is a
Gröbner basis of `I` up to degree `d`. -/
theorem isGroebnerBasisUpToDeg_iff_trunc_hilbertSeries_eq {k σ : Type*} [Field k] [Finite σ]
    [LinearOrder σ] {I : Ideal (MvPolynomial σ k)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {G : Set (MvPolynomial σ k)} (hGI : G ⊆ I) (d : ℕ) :
    PowerSeries.trunc (d + 1) (hilbertSeries I) =
        PowerSeries.trunc (d + 1)
          (hilbertSeries (Ideal.span ((degRevLex (σ := σ)).leadingTerm '' G))) ↔
      IsGroebnerBasisUpToDeg (degRevLex (σ := σ)) G I d := by
  rw [trunc_hilbertSeries_eq_iff, isGroebnerBasisUpToDeg_iff_hilbertFunction_eq_le hI hGI d]

/-- **Proposition 2 (part 2)** (`main.tex:213`): `H_{R/I}(z) = H_{R/⟨LM(G)⟩}(z)` iff `G` is a
Gröbner basis of `I`. -/
theorem isGroebnerBasis_iff_hilbertSeries_eq {k σ : Type*} [Field k] [Finite σ]
    (m : MonomialOrder σ) {I : Ideal (MvPolynomial σ k)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {G : Set (MvPolynomial σ k)} (hGI : G ⊆ I) :
    hilbertSeries I = hilbertSeries (Ideal.span (m.leadingTerm '' G)) ↔
      m.IsGroebnerBasis G I := by
  rw [hilbertSeries_eq_iff, isGroebnerBasis_iff_forall_hilbertFunction_eq m hI hGI]

/-- **Remark 1** (`main.tex:217-223`): if `G ⊆ I` has `h_{R/I}(d) = h_{R/⟨LM(G)⟩}(d)` for all
`d ≥ 0` and no strict divisibility relation holds among elements of `LM(G)`, then `LM(G)` is
precisely the set of leading monomials of a minimal Gröbner basis of `I`. -/
theorem exists_isMinimalGroebnerBasis_leadingMonomials_eq {k σ : Type*} [Field k] [Finite σ]
    (m : MonomialOrder σ) {I : Ideal (MvPolynomial σ k)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {G : Set (MvPolynomial σ k)} (hGI : G ⊆ I)
    (heq : ∀ d, hilbertFunction I d = hilbertFunction (monomialIdeal k (leadingMonomials m G)) d)
    (hanti : ∀ a ∈ leadingMonomials m G, ∀ b ∈ leadingMonomials m G, b ≤ a → b = a) :
    ∃ G', IsMinimalGroebnerBasis m G' I ∧ leadingMonomials m G' = leadingMonomials m G := by
  have hGB : m.IsGroebnerBasis G I := by
    rw [isGroebnerBasis_iff_forall_hilbertFunction_eq m hI hGI]
    intro d
    simpa [monomialIdeal_leadingMonomials_eq_span_leadingTerm] using heq d
  obtain ⟨G', hG'⟩ := exists_isMinimalGroebnerBasis m I
  refine ⟨G', hG', ?_⟩
  rw [hG'.leadingMonomials_eq_minGenerators, hGB.span_leadingTerm_image,
    ← monomialIdeal_leadingMonomials_eq_span_leadingTerm,
    minGenerators_monomialIdeal_of_antichain hanti]

end Propositions

end Papers.arxiv_2505_10246
