module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Da Silva, Emma Naguit, Jenna
   Rajchgot, "A note on toric ideals of graphs and Knutson-Miller-Yong decompositions",
   arXiv:2502.08069, https://arxiv.org/abs/2502.08069, DOI:
   https://doi.org/10.1142/s0219498828500727. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.EvenCircuit
public import PaperLib.RingTheory.Groebner.UniversalBasis
public import PaperLib.RingTheory.ReesAlgebra.EdgeIdealRees

import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Primitive Binomials, Universal Gröbner Bases, and Realizing Even Closed Walks

This module develops the theory of primitive binomials in the edge toric ideal
`G.edgeToricIdeal K` of a simple graph `G : SimpleGraph V`:

1. **Basic properties of `G.edgeToricIdeal K`**: primality (`edgeToricIdeal_isPrime`), radicality
   (`edgeToricIdeal_isRadical`), domain quotient (`isDomain_quotient_edgeToricIdeal`), and
   absence of nonzero monomials (`monomial_notMem_edgeToricIdeal`).
2. **Primitive binomials and universal Gröbner basis**: `IsPrimitiveBinomial`, symmetry
   (`IsPrimitiveBinomial.symm`), ideal membership and nonvanishing
   (`IsPrimitiveBinomial.mem_edgeToricIdeal`, `IsPrimitiveBinomial.ne_zero`), equal total degree
   (`IsPrimitiveBinomial.sum_eq`), disjoint support (`IsPrimitiveBinomial.disjoint_support`,
   `IsPrimitiveBinomial.eq_zero_of_pos`), the set `primitiveBinomialSet`, the universal Gröbner
   basis theorem over any field (`isUniversalGroebnerBasis_primitiveBinomialSet`), and the
   nonvanishing characterization (`edgeToricIdeal_ne_bot_iff_exists_isPrimitiveBinomial`).
3. **Realization by primitive indexed even closed walks**: every primitive binomial `(u, v)` is
   realized by a primitive indexed even closed walk `W : G.EvenClosedWalk t` of half-length
   `t ≥ 2` (`IsPrimitiveBinomial.exists_evenClosedWalk`,
   `IsPrimitiveBinomial.exists_evenClosedWalk_binomial`), together with exponent-sum invariance
   helpers on `SimpleGraph.EvenClosedWalk`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2502.08069»`:

* `Papers.«arxiv-2502.08069».edgeToricIdeal_isPrime`,
  `Papers.«arxiv-2502.08069».edgeToricIdeal_isRadical`,
  `Papers.«arxiv-2502.08069».isDomain_quotient_edgeToricIdeal`,
  `Papers.«arxiv-2502.08069».monomial_notMem_edgeToricIdeal`.
* `Papers.«arxiv-2502.08069».IsPrimitiveBinomial`,
  `Papers.«arxiv-2502.08069».isPrimitiveBinomial_def`,
  `Papers.«arxiv-2502.08069».IsPrimitiveBinomial.symm`,
  `Papers.«arxiv-2502.08069».IsPrimitiveBinomial.mem_edgeToricIdeal`,
  `Papers.«arxiv-2502.08069».IsPrimitiveBinomial.ne_zero`,
  `Papers.«arxiv-2502.08069».IsPrimitiveBinomial.sum_eq`,
  `Papers.«arxiv-2502.08069».IsPrimitiveBinomial.disjoint_support`,
  `Papers.«arxiv-2502.08069».IsPrimitiveBinomial.eq_zero_of_pos`.
* `Papers.«arxiv-2502.08069».primitiveBinomialSet`,
  `Papers.«arxiv-2502.08069».primitiveBinomialSet_def`,
  `Papers.«arxiv-2502.08069».primitiveBinomialSet_subset_edgeToricIdeal`,
  `Papers.«arxiv-2502.08069».isUniversalGroebnerBasis_primitiveBinomialSet`,
  `Papers.«arxiv-2502.08069».edgeToricIdeal_ne_bot_iff_exists_isPrimitiveBinomial`.
* `Papers.«arxiv-2502.08069».evenClosedWalk_linearCombination_oddEdgeElem_eq_evenEdgeElem`,
  `Papers.«arxiv-2502.08069».evenClosedWalk_sum_single_oddEdgeElem_rotate`,
  `Papers.«arxiv-2502.08069».evenClosedWalk_sum_single_evenEdgeElem_rotate`,
  `Papers.«arxiv-2502.08069».evenClosedWalk_sum_single_evenEdgeElem_swap`,
  `Papers.«arxiv-2502.08069».IsPrimitiveBinomial.exists_evenClosedWalk`,
  `Papers.«arxiv-2502.08069».IsPrimitiveBinomial.exists_evenClosedWalk_binomial`.

## Source correspondence

Corresponds to `RevisedManuscript.tex` (`arXiv:2502.08069v2`):
* Introduction (toric ideals of graphs and universal Gröbner basis of primitive binomials):
  `Papers.«arxiv-2502.08069».edgeToricIdeal_isPrime`,
  `Papers.«arxiv-2502.08069».monomial_notMem_edgeToricIdeal`,
  `Papers.«arxiv-2502.08069».IsPrimitiveBinomial`,
  `Papers.«arxiv-2502.08069».primitiveBinomialSet`,
  `Papers.«arxiv-2502.08069».isUniversalGroebnerBasis_primitiveBinomialSet`,
  `Papers.«arxiv-2502.08069».IsPrimitiveBinomial.exists_evenClosedWalk`,
  `Papers.«arxiv-2502.08069».IsPrimitiveBinomial.exists_evenClosedWalk_binomial`.
* Theorem 1.3 (`\label{theorem: pcew classification}`), part (iv):
  `Papers.«arxiv-2502.08069».IsPrimitiveBinomial.disjoint_support`,
  `Papers.«arxiv-2502.08069».IsPrimitiveBinomial.eq_zero_of_pos`.
-/

public section

namespace Papers.arxiv_2502_08069

open Finset MvPolynomial SimpleGraph
open scoped MonomialOrder

variable {V : Type*}

/-! ### 1. Basic properties of `G.edgeToricIdeal K` -/

section BasicEdgeToricIdeal

/-- The edge toric ideal `G.edgeToricIdeal K` is a prime ideal whenever `K` is an integral
domain. -/
theorem edgeToricIdeal_isPrime (K : Type*) [CommRing K] [IsDomain K] (G : SimpleGraph V) :
    (G.edgeToricIdeal K).IsPrime := by
  rw [edgeToricIdeal_eq_ker_edgeToricHom]
  exact RingHom.ker_isPrime (G.edgeToricHom K).toRingHom

/-- The edge toric ideal `G.edgeToricIdeal K` is radical whenever `K` is an integral domain. -/
theorem edgeToricIdeal_isRadical (K : Type*) [CommRing K] [IsDomain K] (G : SimpleGraph V) :
    (G.edgeToricIdeal K).IsRadical :=
  (edgeToricIdeal_isPrime K G).isRadical

/-- The quotient `MvPolynomial G.edgeSet K ⧸ G.edgeToricIdeal K` is an integral domain whenever
`K` is an integral domain. -/
theorem isDomain_quotient_edgeToricIdeal (K : Type*) [CommRing K] [IsDomain K]
    (G : SimpleGraph V) :
    IsDomain (MvPolynomial G.edgeSet K ⧸ G.edgeToricIdeal K) :=
  (Ideal.Quotient.isDomain_iff_prime (G.edgeToricIdeal K)).2 (edgeToricIdeal_isPrime K G)

/-- No nonzero monomial belongs to `G.edgeToricIdeal K` over any commutative ring `K`. -/
theorem monomial_notMem_edgeToricIdeal {K : Type*} [CommRing K] {G : SimpleGraph V}
    {α : G.edgeSet →₀ ℕ} {c : K} (hc : c ≠ 0) :
    MvPolynomial.monomial α c ∉ G.edgeToricIdeal K := by
  classical
  rw [mem_edgeToricIdeal_iff, edgeToricHom_monomial]
  intro h0
  have h1 := congrArg
    (fun p : MvPolynomial V K ↦ p.coeff (Finsupp.linearCombination ℕ G.edgeExponent α)) h0
  rw [MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
  exact hc h1

end BasicEdgeToricIdeal

/-! ### 2. Primitive binomials and Universal Gröbner Basis -/

section PrimitiveBinomials

/-- An ordered pair of edge exponent vectors `(u, v)` defines a *primitive binomial* of `G` if
`u ≠ v`, `u` and `v` have equal vertex-incidence multidegrees
`Finsupp.linearCombination ℕ G.edgeExponent u = Finsupp.linearCombination ℕ G.edgeExponent v`, and
no strictly smaller pair `(u', v') ≤ (u, v)` with `u' ≠ v'` satisfies the same multidegree
equation. -/
def IsPrimitiveBinomial (G : SimpleGraph V) (u v : G.edgeSet →₀ ℕ) : Prop :=
  u ≠ v ∧
    Finsupp.linearCombination ℕ G.edgeExponent u = Finsupp.linearCombination ℕ G.edgeExponent v ∧
    ∀ u' v' : G.edgeSet →₀ ℕ, u' ≠ v' →
      Finsupp.linearCombination ℕ G.edgeExponent u' =
        Finsupp.linearCombination ℕ G.edgeExponent v' →
      u' ≤ u → v' ≤ v → u' = u ∧ v' = v

/-- Definitional unfolding of `IsPrimitiveBinomial`. -/
theorem isPrimitiveBinomial_def (G : SimpleGraph V) (u v : G.edgeSet →₀ ℕ) :
    IsPrimitiveBinomial G u v =
      (u ≠ v ∧
        Finsupp.linearCombination ℕ G.edgeExponent u =
          Finsupp.linearCombination ℕ G.edgeExponent v ∧
        ∀ u' v' : G.edgeSet →₀ ℕ, u' ≠ v' →
          Finsupp.linearCombination ℕ G.edgeExponent u' =
            Finsupp.linearCombination ℕ G.edgeExponent v' →
          u' ≤ u → v' ≤ v → u' = u ∧ v' = v) := by
  rfl

/-- Symmetry of `IsPrimitiveBinomial`. -/
theorem IsPrimitiveBinomial.symm {G : SimpleGraph V} {u v : G.edgeSet →₀ ℕ}
    (h : IsPrimitiveBinomial G u v) : IsPrimitiveBinomial G v u :=
  ⟨h.1.symm, h.2.1.symm, fun u' v' hne heq hu' hv' ↦
    let ⟨h1, h2⟩ := h.2.2 v' u' hne.symm heq.symm hv' hu'
    ⟨h2, h1⟩⟩

/-- Every primitive binomial lies in `G.edgeToricIdeal K`. -/
theorem IsPrimitiveBinomial.mem_edgeToricIdeal (K : Type*) [CommRing K] {G : SimpleGraph V}
    {u v : G.edgeSet →₀ ℕ} (h : IsPrimitiveBinomial G u v) :
    MvPolynomial.monomial u (1 : K) - MvPolynomial.monomial v 1 ∈ G.edgeToricIdeal K := by
  rw [mem_edgeToricIdeal_iff, map_sub, edgeToricHom_monomial, edgeToricHom_monomial, h.2.1,
    sub_self]

/-- Over a nontrivial commutative ring `K`, every primitive binomial is nonzero. -/
theorem IsPrimitiveBinomial.ne_zero (K : Type*) [CommRing K] [Nontrivial K] {G : SimpleGraph V}
    {u v : G.edgeSet →₀ ℕ} (h : IsPrimitiveBinomial G u v) :
    MvPolynomial.monomial u (1 : K) - MvPolynomial.monomial v 1 ≠ 0 := by
  classical
  intro h0
  have hc := congrArg (fun p : MvPolynomial G.edgeSet K ↦ p.coeff u) h0
  simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, ↓reduceIte,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, h.1.symm, sub_zero] at hc
  exact one_ne_zero hc

private lemma sum_linearCombination_edgeExponent_eq {G : SimpleGraph V} (β : G.edgeSet →₀ ℕ) :
    (Finsupp.linearCombination ℕ G.edgeExponent β).sum (fun _ n ↦ n) =
      2 * (β.sum fun _ n ↦ n) := by
  induction β using Finsupp.induction with
  | zero => simp
  | single_add e m f _ _ ih =>
    rw [map_add, Finsupp.linearCombination_single,
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, ih, mul_add]
    rcases e with ⟨s, _⟩
    induction s using Sym2.ind with
    | _ a b =>
      change (m • (Finsupp.single a 1 + Finsupp.single b 1)).sum (fun _ n ↦ n) + _ = _
      rw [smul_add, Finsupp.smul_single', Finsupp.smul_single', mul_one,
        Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]; omega

/-- Both monomials of a primitive binomial have the same total degree. -/
theorem IsPrimitiveBinomial.sum_eq {G : SimpleGraph V} {u v : G.edgeSet →₀ ℕ}
    (h : IsPrimitiveBinomial G u v) : (u.sum fun _ n ↦ n) = (v.sum fun _ n ↦ n) := by
  have h2 := congrArg (fun f : V →₀ ℕ ↦ f.sum fun _ n ↦ n) h.2.1
  rw [sum_linearCombination_edgeExponent_eq, sum_linearCombination_edgeExponent_eq] at h2; omega

/-- The two monomials of a primitive binomial have disjoint supports. -/
theorem IsPrimitiveBinomial.disjoint_support {G : SimpleGraph V} {u v : G.edgeSet →₀ ℕ}
    (h : IsPrimitiveBinomial G u v) : Disjoint u.support v.support := by
  classical
  rw [Finset.disjoint_left]; intro e hu hv
  obtain ⟨u', hu'⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hu)))
  obtain ⟨v', hv'⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)))
  have hlin' : Finsupp.linearCombination ℕ G.edgeExponent u' =
      Finsupp.linearCombination ℕ G.edgeExponent v' := by
    ext z; have hz := congrArg (fun f : V →₀ ℕ ↦ f z) h.2.1
    rw [hu', hv', map_add, map_add, Finsupp.add_apply, Finsupp.add_apply] at hz; omega
  have heq_u := (h.2.2 u' v' (fun heq ↦ h.1 (by rw [hu', hv', heq])) hlin'
    (hu' ▸ le_add_self) (hv' ▸ le_add_self)).1
  have hce := congrArg (fun f : G.edgeSet →₀ ℕ ↦ f e) hu'
  rw [heq_u, Finsupp.add_apply, Finsupp.single_eq_same] at hce; omega

/-- If an edge variable `y` divides `u` (i.e. `0 < u y`), then `y` does not divide `v`
(i.e. `v y = 0`) for any primitive binomial `(u, v)`. -/
theorem IsPrimitiveBinomial.eq_zero_of_pos {G : SimpleGraph V} {u v : G.edgeSet →₀ ℕ}
    (h : IsPrimitiveBinomial G u v) {y : G.edgeSet} (hy : 0 < u y) : v y = 0 := by
  by_contra hv
  exact Finset.disjoint_left.mp h.disjoint_support
    (Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hy)) (Finsupp.mem_support_iff.mpr hv)

/-- The set of all primitive binomials `monomial u 1 - monomial v 1` of `G` in
`MvPolynomial G.edgeSet K`. -/
def primitiveBinomialSet (K : Type*) [CommRing K] (G : SimpleGraph V) :
    Set (MvPolynomial G.edgeSet K) :=
  {f | ∃ u v : G.edgeSet →₀ ℕ, IsPrimitiveBinomial G u v ∧
    f = MvPolynomial.monomial u 1 - MvPolynomial.monomial v 1}

/-- Definitional unfolding of `primitiveBinomialSet`. -/
theorem primitiveBinomialSet_def (K : Type*) [CommRing K] (G : SimpleGraph V) :
    primitiveBinomialSet K G =
      {f | ∃ u v : G.edgeSet →₀ ℕ, IsPrimitiveBinomial G u v ∧
        f = MvPolynomial.monomial u 1 - MvPolynomial.monomial v 1} := by rfl

/-- Every primitive binomial in `primitiveBinomialSet K G` belongs to `G.edgeToricIdeal K`. -/
theorem primitiveBinomialSet_subset_edgeToricIdeal (K : Type*) [CommRing K] (G : SimpleGraph V) :
    primitiveBinomialSet K G ⊆ G.edgeToricIdeal K := by
  rintro _ ⟨u, v, h, rfl⟩; exact h.mem_edgeToricIdeal K

private lemma finsupp_sum_le_of_le {α : Type*} {f g : α →₀ ℕ} (h : f ≤ g) :
    (f.sum fun _ m ↦ m) ≤ (g.sum fun _ m ↦ m) := by
  obtain ⟨c, rfl⟩ := exists_add_of_le h
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]; omega

private lemma finsupp_eq_zero_of_sum_eq_zero {α : Type*} {f : α →₀ ℕ}
    (h : (f.sum fun _ m ↦ m) = 0) : f = 0 := by
  classical
  ext a
  rw [Finsupp.zero_apply]
  by_contra ha
  have hle : f a ≤ f.sum fun _ m ↦ m :=
    Finset.single_le_sum (f := fun x ↦ f x) (fun _ _ ↦ Nat.zero_le _)
      (Finsupp.mem_support_iff.mpr ha)
  omega

private lemma finsupp_sum_lt_of_lt {α : Type*} {f g : α →₀ ℕ} (h : f < g) :
    (f.sum fun _ n ↦ n) < (g.sum fun _ n ↦ n) := by
  classical
  obtain ⟨c, hc⟩ := exists_add_of_le h.le
  have hc0 : c ≠ 0 := fun h0 ↦ h.ne (by rw [hc, h0, add_zero])
  have hpos : 0 < c.sum fun _ n ↦ n :=
    Nat.pos_of_ne_zero fun hz ↦ hc0 (finsupp_eq_zero_of_sum_eq_zero hz)
  rw [hc, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]; omega

private lemma exists_primitive_of_lt_sum {G : SimpleGraph V} :
    ∀ (s : ℕ) {u v : G.edgeSet →₀ ℕ},
      (u.sum fun _ n ↦ n) + (v.sum fun _ n ↦ n) = s → u ≠ v →
      Finsupp.linearCombination ℕ G.edgeExponent u =
        Finsupp.linearCombination ℕ G.edgeExponent v →
      ∃ u₀ v₀ : G.edgeSet →₀ ℕ, IsPrimitiveBinomial G u₀ v₀ := by
  intro s; induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro u v hs hne hlin
    by_cases hprim : IsPrimitiveBinomial G u v
    · exact ⟨u, v, hprim⟩
    · rw [isPrimitiveBinomial_def] at hprim; push Not at hprim
      obtain ⟨u', v', hne', hlin', hu'le, hv'le, hnot_eq⟩ := hprim hne hlin
      have hlt_sum : (u'.sum fun _ n ↦ n) + (v'.sum fun _ n ↦ n) < s := by
        have h1 := finsupp_sum_le_of_le hu'le; have h2 := finsupp_sum_le_of_le hv'le
        by_cases hu'eq : u' = u
        · have := finsupp_sum_lt_of_lt (lt_of_le_of_ne hv'le (hnot_eq hu'eq)); omega
        · have := finsupp_sum_lt_of_lt (lt_of_le_of_ne hu'le hu'eq); omega
      exact ih _ hlt_sum rfl hne' hlin'

private lemma exists_primitive_lt_le {G : SimpleGraph V} (m : MonomialOrder G.edgeSet) :
    ∀ (s : ℕ) {u v : G.edgeSet →₀ ℕ},
      (u.sum fun _ n ↦ n) + (v.sum fun _ n ↦ n) = s → v ≺[m] u →
      Finsupp.linearCombination ℕ G.edgeExponent u =
        Finsupp.linearCombination ℕ G.edgeExponent v →
      ∃ u₀ v₀ : G.edgeSet →₀ ℕ,
        IsPrimitiveBinomial G u₀ v₀ ∧ v₀ ≺[m] u₀ ∧ u₀ ≤ u := by
  intro s; induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro u v hs hlt hlin
    have hne : u ≠ v := fun h ↦ (h ▸ hlt).false
    by_cases hprim : IsPrimitiveBinomial G u v
    · exact ⟨u, v, hprim, hlt, le_rfl⟩
    · rw [isPrimitiveBinomial_def] at hprim; push Not at hprim
      obtain ⟨u', v', hne', hlin', hu'le, hv'le, hnot_eq⟩ := hprim hne hlin
      have hlt_sum : (u'.sum fun _ n ↦ n) + (v'.sum fun _ n ↦ n) < s := by
        have h1 := finsupp_sum_le_of_le hu'le; have h2 := finsupp_sum_le_of_le hv'le
        by_cases hu'eq : u' = u
        · have := finsupp_sum_lt_of_lt (lt_of_le_of_ne hv'le (hnot_eq hu'eq)); omega
        · have := finsupp_sum_lt_of_lt (lt_of_le_of_ne hu'le hu'eq); omega
      rcases lt_trichotomy (m.toSyn v') (m.toSyn u') with hlt' | heq' | hgt'
      · obtain ⟨u₀, v₀, hp, hlt₀, hle₀⟩ := ih _ hlt_sum rfl hlt' hlin'
        exact ⟨u₀, v₀, hp, hlt₀, hle₀.trans hu'le⟩
      · exact False.elim (hne' (m.toSyn.injective heq').symm)
      · obtain ⟨u'', hu''⟩ := exists_add_of_le hu'le; obtain ⟨v'', hv''⟩ := exists_add_of_le hv'le
        have hlin'' : Finsupp.linearCombination ℕ G.edgeExponent u'' =
            Finsupp.linearCombination ℕ G.edgeExponent v'' := by
          ext z; have hz := congrArg (fun f : V →₀ ℕ ↦ f z) hlin
          have hz' := congrArg (fun f : V →₀ ℕ ↦ f z) hlin'
          rw [hu'', hv'', map_add, map_add, Finsupp.add_apply, Finsupp.add_apply] at hz; omega
        have hlt'' : v'' ≺[m] u'' := by
          by_contra hnot
          have hlt_tot : m.toSyn (u' + u'') < m.toSyn (v' + v'') := by
            rw [map_add, map_add]; exact add_lt_add_of_lt_of_le hgt' (le_of_not_gt hnot)
          rw [← hu'', ← hv''] at hlt_tot; exact not_lt_of_gt hlt hlt_tot
        have hpos' : 0 < (u'.sum fun _ n ↦ n) + (v'.sum fun _ n ↦ n) := by
          by_contra h0
          exact hne' ((finsupp_eq_zero_of_sum_eq_zero (by omega)).trans
            (finsupp_eq_zero_of_sum_eq_zero (by omega)).symm)
        have hsum'' : (u''.sum fun _ n ↦ n) + (v''.sum fun _ n ↦ n) < s := by
          have h1 : (u.sum fun _ n ↦ n) = (u'.sum fun _ n ↦ n) + (u''.sum fun _ n ↦ n) := by
            rw [hu'', Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
          have h2 : (v.sum fun _ n ↦ n) = (v'.sum fun _ n ↦ n) + (v''.sum fun _ n ↦ n) := by
            rw [hv'', Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
          omega
        obtain ⟨u₀, v₀, hp, hlt₀, hle₀⟩ := ih _ hsum'' rfl hlt'' hlin''
        exact ⟨u₀, v₀, hp, hlt₀, hle₀.trans (hu'' ▸ le_add_self)⟩

private lemma degree_monomial_sub_monomial_of_lt {σ K : Type*} [CommRing K] [Nontrivial K]
    (m : MonomialOrder σ) {u v : σ →₀ ℕ} (h : v ≺[m] u) :
    m.degree (MvPolynomial.monomial u (1 : K) - MvPolynomial.monomial v 1) = u := by
  classical
  have hcoeff : (MvPolynomial.monomial u (1 : K) - MvPolynomial.monomial v 1).coeff u = 1 := by
    have hne : v ≠ u := fun heq ↦ (heq ▸ h).false
    simp [hne]
  have hu_mem : u ∈ (MvPolynomial.monomial u (1 : K) - MvPolynomial.monomial v 1).support :=
    MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero)
  refine m.toSyn.injective <| le_antisymm (m.degree_le_iff.2 fun c hc ↦ ?_) (m.le_degree hu_mem)
  rcases Finset.mem_union.1 (MvPolynomial.support_sub σ _ _ hc) with hcu | hcv
  · rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hcu)]
  · rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hcv)]; exact h.le

/-- **Universal Gröbner basis theorem for edge toric ideals**: over any field `K` and simple graph
`G`, the set `primitiveBinomialSet K G` of primitive binomials is a universal Gröbner basis of
`G.edgeToricIdeal K`. -/
theorem isUniversalGroebnerBasis_primitiveBinomialSet (K : Type*) [Field K] (G : SimpleGraph V) :
    MonomialOrder.IsUniversalGroebnerBasis (primitiveBinomialSet K G) (G.edgeToricIdeal K) := by
  classical
  intro m
  refine (m.isGroebnerBasis_iff_forall_exists_degree_le_degree
    (fun _ _ hg0 ↦ m.isUnit_leadingCoeff.2 hg0)).2
    ⟨primitiveBinomialSet_subset_edgeToricIdeal K G, fun f hf hf0 ↦ ?_⟩
  let u := m.degree f
  have hu_supp : u ∈ f.support := m.degree_mem_support hf0
  have hcoeff0 : (G.edgeToricHom K f).coeff (Finsupp.linearCombination ℕ G.edgeExponent u) = 0 := by
    rw [mem_edgeToricIdeal_iff.mp hf, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  rw [f.as_sum, map_sum, MvPolynomial.coeff_sum] at hcoeff0
  simp only [edgeToricHom_monomial, MvPolynomial.coeff_monomial] at hcoeff0
  have hex_v : ∃ v ∈ f.support, v ≠ u ∧
      Finsupp.linearCombination ℕ G.edgeExponent v =
        Finsupp.linearCombination ℕ G.edgeExponent u := by
    by_contra! hall
    have hsum_single :
        (∑ x ∈ f.support, if Finsupp.linearCombination ℕ G.edgeExponent x =
            Finsupp.linearCombination ℕ G.edgeExponent u then f.coeff x else 0) = f.coeff u := by
      rw [Finset.sum_eq_single u (fun x hx hxu ↦ by simp [hall x hx hxu])
        (fun hu_not ↦ False.elim (hu_not hu_supp))]
      simp
    rw [hsum_single] at hcoeff0; exact MvPolynomial.mem_support_iff.mp hu_supp hcoeff0
  obtain ⟨v, hv_supp, hvu, hlin⟩ := hex_v
  obtain ⟨u₀, v₀, hprim, hlt₀, hle₀⟩ := exists_primitive_lt_le m _ rfl
    (lt_of_le_of_ne (m.le_degree hv_supp) (m.toSyn.injective.ne hvu)) hlin.symm
  refine ⟨MvPolynomial.monomial u₀ 1 - MvPolynomial.monomial v₀ 1,
    ⟨u₀, v₀, hprim, rfl⟩, hprim.ne_zero K, ?_⟩
  rw [degree_monomial_sub_monomial_of_lt m hlt₀]; exact hle₀

/-- Over a nontrivial commutative ring `K`, `G.edgeToricIdeal K` is nonzero if and only if `G`
admits a primitive binomial. -/
theorem edgeToricIdeal_ne_bot_iff_exists_isPrimitiveBinomial (K : Type*) [CommRing K] [Nontrivial K]
    (G : SimpleGraph V) :
    G.edgeToricIdeal K ≠ ⊥ ↔ ∃ u v : G.edgeSet →₀ ℕ, IsPrimitiveBinomial G u v := by
  constructor
  · intro hne
    have hex : ∃ u v : G.edgeSet →₀ ℕ, u ≠ v ∧
        Finsupp.linearCombination ℕ G.edgeExponent u =
          Finsupp.linearCombination ℕ G.edgeExponent v := by
      by_contra! hall; apply hne
      rw [edgeToricIdeal_def, TauCeti.toricIdeal_eq_span, Ideal.span_eq_bot]
      rintro _ ⟨u, v, heq, rfl⟩
      by_cases huv : u = v
      · rw [huv, sub_self]
      · exact False.elim (hall u v huv heq)
    obtain ⟨u, v, hne', hlin⟩ := hex
    exact exists_primitive_of_lt_sum _ rfl hne' hlin
  · rintro ⟨u, v, hprim⟩ hbot
    exact hprim.ne_zero K ((Submodule.eq_bot_iff _).mp hbot _ (hprim.mem_edgeToricIdeal K))

end PrimitiveBinomials

/-! ### 3. Primitive closed even walks realizing primitive binomials -/

section RealizingWalk

private structure AltTrail {G : SimpleGraph V} (u v : G.edgeSet →₀ ℕ) (n : ℕ) where
  vert : Fin (n + 1) → V
  edge : Fin n → G.edgeSet
  inc : ∀ j : Fin n, s(vert j.castSucc, vert j.succ) = (edge j).1
  le_u : (∑ j : Fin n, if Even j.val then Finsupp.single (edge j) 1 else 0) ≤ u
  le_v : (∑ j : Fin n, if Odd j.val then Finsupp.single (edge j) 1 else 0) ≤ v

private lemma finsupp_sum_finset_sum {ι α : Type*} (s : Finset ι) (f : ι → α →₀ ℕ) :
    ((∑ j ∈ s, f j).sum fun _ m ↦ m) = ∑ j ∈ s, (f j).sum fun _ m ↦ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), ih,
      Finset.sum_insert ha]

private lemma finsupp_finset_sum_apply {ι α : Type*} (s : Finset ι) (f : ι → α →₀ ℕ) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finsupp.add_apply, ih, Finset.sum_insert hj]

private lemma sum_finsupp_single_fin_card {α : Type*} {t : ℕ} (f : Fin t → α) :
    ((∑ i : Fin t, Finsupp.single (f i) 1).sum fun _ n ↦ n) = t := by
  rw [finsupp_sum_finset_sum]; simp

private lemma sum_single_pos_at {α : Type*} {t : ℕ} (f : Fin t → α) (i : Fin t) :
    0 < (∑ j : Fin t, Finsupp.single (f j) 1) (f i) := by
  classical
  rw [finsupp_finset_sum_apply]
  exact lt_of_lt_of_le (by simp : 0 < Finsupp.single (f i) 1 (f i))
    (Finset.single_le_sum (f := fun j : Fin t ↦ Finsupp.single (f j) 1 (f i))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))

private lemma le_linearCombination_of_le {G : SimpleGraph V} {f g : G.edgeSet →₀ ℕ} (h : f ≤ g)
    (z : V) :
    Finsupp.linearCombination ℕ G.edgeExponent f z ≤
      Finsupp.linearCombination ℕ G.edgeExponent g z := by
  obtain ⟨c, rfl⟩ := exists_add_of_le h
  rw [map_add, Finsupp.add_apply]; omega

private lemma altTrail_sum_le {G : SimpleGraph V} {u v : G.edgeSet →₀ ℕ} {n : ℕ}
    (T : AltTrail u v n) : n ≤ (u.sum fun _ m ↦ m) + (v.sum fun _ m ↦ m) := by
  classical
  have h1 : ∀ P : ℕ → Prop, ∀ [DecidablePred P],
      ((∑ j : Fin n, if P j.val then Finsupp.single (T.edge j) 1
        else (0 : G.edgeSet →₀ ℕ)).sum fun _ m ↦ m) = ∑ j : Fin n, if P j.val then 1 else 0 := by
    intro P _; rw [finsupp_sum_finset_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  have hu := (h1 Even).symm ▸ finsupp_sum_le_of_le T.le_u
  have hv := (h1 Odd).symm ▸ finsupp_sum_le_of_le T.le_v
  have htot : (∑ j : Fin n, if Even j.val then 1 else 0) +
      (∑ j : Fin n, if Odd j.val then 1 else 0) = n := by
    rw [← Finset.sum_add_distrib]
    have hall : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        (if Even j.val then 1 else 0) + (if Odd j.val then 1 else 0) = 1 := fun j _ ↦ by
      by_cases he : Even j.val
      · simp [he, Nat.not_odd_iff_even.mpr he]
      · simp [he, Nat.not_even_iff_odd.mp he]
    rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  omega

private lemma altTrail_vertex_balance [DecidableEq V] {G : SimpleGraph V}
    {u v : G.edgeSet →₀ ℕ} :
    ∀ (n : ℕ) (T : AltTrail u v n) (z : V),
      (Finsupp.linearCombination ℕ G.edgeExponent
        (∑ j : Fin n, if Even j.val then Finsupp.single (T.edge j) 1 else 0)) z +
      (if Even n then (if T.vert (Fin.last n) = z then 1 else 0) else 0) =
      (Finsupp.linearCombination ℕ G.edgeExponent
        (∑ j : Fin n, if Odd j.val then Finsupp.single (T.edge j) 1 else 0)) z +
      (if Even n then (if T.vert 0 = z then 1 else 0) else
        (if T.vert 0 = z then 1 else 0) + (if T.vert (Fin.last n) = z then 1 else 0))
  | 0, _, _ => by simp
  | m + 1, T, z => by
    let T' : AltTrail u v m :=
      { vert := fun i ↦ T.vert i.castSucc, edge := fun j ↦ T.edge j.castSucc
        inc := fun j ↦ T.inc j.castSucc
        le_u := le_trans (by rw [Fin.sum_univ_castSucc]; exact le_self_add) T.le_u
        le_v := le_trans (by rw [Fin.sum_univ_castSucc]; exact le_self_add) T.le_v }
    have ihz := altTrail_vertex_balance m T' z
    have hedge : G.edgeExponent (T.edge (Fin.last m)) z =
        (if T.vert (Fin.last m).castSucc = z then 1 else 0) +
        (if T.vert (Fin.last (m + 1)) = z then 1 else 0) := by
      have hinc := T.inc (Fin.last m)
      change s(T.vert (Fin.last m).castSucc, T.vert (Fin.last (m + 1))) = _ at hinc
      rw [edgeExponent_apply, ← hinc, edgeSym2Exponent_mk, Finsupp.add_apply,
        Finsupp.single_apply, Finsupp.single_apply]
    have hlin : ∀ P : ℕ → Prop, ∀ [DecidablePred P],
        (Finsupp.linearCombination ℕ G.edgeExponent
          (∑ j : Fin (m + 1), if P j.val then Finsupp.single (T.edge j) 1 else 0)) z =
        (Finsupp.linearCombination ℕ G.edgeExponent
          (∑ j : Fin m, if P j.val then Finsupp.single (T'.edge j) 1 else 0)) z +
        (if P m then G.edgeExponent (T.edge (Fin.last m)) z else 0) := fun P _ ↦ by
      rw [Fin.sum_univ_castSucc, map_add, Finsupp.add_apply, Fin.val_last]
      congr 1; split_ifs <;> simp
    rw [show T'.vert 0 = T.vert 0 from rfl,
      show T'.vert (Fin.last m) = T.vert (Fin.last m).castSucc from rfl] at ihz
    rw [hlin Even, hlin Odd]
    by_cases hm : Even m
    · have hne_s : ¬ Even (m + 1) := by rcases hm with ⟨r, rfl⟩; rintro ⟨k, hk⟩; omega
      simp only [hm, hne_s, Nat.not_odd_iff_even.mpr hm, ↓reduceIte, add_zero] at ihz ⊢
      rw [hedge]; omega
    · have hodd : Odd m := Nat.not_even_iff_odd.mp hm
      have hev_s : Even (m + 1) := by rcases hodd with ⟨r, rfl⟩; exact ⟨r + 1, by omega⟩
      simp only [hm, hodd, hev_s, ↓reduceIte, add_zero] at ihz ⊢
      rw [hedge]; omega

private lemma exists_edge_of_lt_linearCombination {G : SimpleGraph V}
    {used total : G.edgeSet →₀ ℕ} {z : V}
    (hlt : Finsupp.linearCombination ℕ G.edgeExponent used z <
      Finsupp.linearCombination ℕ G.edgeExponent total z) :
    ∃ (e : G.edgeSet) (w : V), used e < total e ∧ s(z, w) = e.1 := by
  classical
  have hex : ∃ e : G.edgeSet, used e < total e ∧ 0 < G.edgeExponent e z := by
    by_contra! hall
    have heval : ∀ f : G.edgeSet →₀ ℕ,
        Finsupp.linearCombination ℕ G.edgeExponent f z =
          ∑ e ∈ f.support, f e * G.edgeExponent e z := fun f ↦ by
      rw [Finsupp.linearCombination_apply, Finsupp.sum, finsupp_finset_sum_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    have hle : Finsupp.linearCombination ℕ G.edgeExponent total z ≤
        Finsupp.linearCombination ℕ G.edgeExponent used z := by
      rw [heval total, heval used]
      calc ∑ e ∈ total.support, total e * G.edgeExponent e z
          ≤ ∑ e ∈ total.support ∪ used.support, used e * G.edgeExponent e z :=
            le_trans (Finset.sum_le_sum fun e _ ↦ by
              rcases lt_or_ge (used e) (total e) with h1 | h1
              · rw [Nat.eq_zero_of_le_zero (hall e h1), mul_zero, mul_zero]
              · exact Nat.mul_le_mul_right _ h1)
              (Finset.sum_le_sum_of_subset Finset.subset_union_left)
        _ = ∑ e ∈ used.support, used e * G.edgeExponent e z :=
            (Finset.sum_subset Finset.subset_union_right fun e _ he ↦ by
              rw [Finsupp.notMem_support_iff.mp he, zero_mul]).symm
    omega
  obtain ⟨e, he_lt, he_pos⟩ := hex
  rw [edgeExponent_apply, edgeSym2Exponent_pos_iff] at he_pos
  obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp he_pos
  exact ⟨e, w, he_lt, hw.symm⟩

private lemma altTrail_snoc_inc {G : SimpleGraph V} {u v : G.edgeSet →₀ ℕ} {r : ℕ}
    (T : AltTrail u v r) {w : V} {e_next : G.edgeSet} (hzw : s(T.vert (Fin.last r), w) = e_next.1)
    (j : Fin (r + 1)) :
    s((Fin.snoc T.vert w : Fin (r + 2) → V) j.castSucc,
      (Fin.snoc T.vert w : Fin (r + 2) → V) j.succ) =
      ((Fin.snoc T.edge e_next : Fin (r + 1) → G.edgeSet) j).1 := by
  refine Fin.lastCases (by simp [Fin.snoc, hzw]) (fun i ↦ ?_) j
  rw [Fin.snoc_castSucc, Fin.snoc_castSucc, show i.castSucc.succ = i.succ.castSucc from rfl,
    Fin.snoc_castSucc]
  exact T.inc i

private lemma snoc_sum_le {ι : Type*} (r : ℕ) (edge : Fin r → ι)
    (e_next : ι) (total : ι →₀ ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hle : (∑ j : Fin r, if P j.val then Finsupp.single (edge j) 1 else 0) ≤ total)
    (hPr : P r) (hlt : (∑ j : Fin r, if P j.val then Finsupp.single (edge j) 1 else 0) e_next <
      total e_next) :
    (∑ j : Fin (r + 1), if P j.val then Finsupp.single (Fin.snoc edge e_next j) 1 else 0) ≤
      total := by
  classical
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.val_last, hPr, ↓reduceIte, Fin.snoc_last]
  intro e; rw [Finsupp.add_apply]
  by_cases he : e = e_next
  · subst he; simp only [Finsupp.single_eq_same, Fin.val_castSucc]; omega
  · rw [Finsupp.single_eq_of_ne he, add_zero]; exact hle e

private lemma snoc_sum_le_skip {ι : Type*} (r : ℕ) (edge : Fin r → ι) (e_next : ι)
    (total : ι →₀ ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hle : (∑ j : Fin r, if P j.val then Finsupp.single (edge j) 1 else 0) ≤ total)
    (hnPr : ¬ P r) :
    (∑ j : Fin (r + 1), if P j.val then Finsupp.single (Fin.snoc edge e_next j) 1 else 0) ≤
      total := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.val_last, hnPr, ↓reduceIte, add_zero]; exact hle

private lemma sum_fin_two_mul_even_odd {M : Type*} [AddCommMonoid M] :
    ∀ (t : ℕ) (g : Fin (2 * t) → M),
      (∑ j : Fin (2 * t), if Even j.val then g j else 0) =
        ∑ i : Fin t, g ⟨2 * i.val, by omega⟩ ∧
      (∑ j : Fin (2 * t), if Odd j.val then g j else 0) =
        ∑ i : Fin t, g ⟨2 * i.val + 1, by omega⟩
  | 0, _ => by simp
  | t + 1, g => by
    have ih := sum_fin_two_mul_even_odd t (fun j ↦ g ⟨j.val, by omega⟩)
    have hsplit : ∀ h : Fin (2 * (t + 1)) → M, (∑ j : Fin (2 * (t + 1)), h j) =
        (∑ j : Fin (2 * t), h ⟨j.val, by omega⟩) + h ⟨2 * t, by omega⟩ +
          h ⟨2 * t + 1, by omega⟩ := fun h ↦ by
      rw [← (finCongr (by omega : 2 * t + 1 + 1 = 2 * (t + 1))).sum_comp,
        Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; rfl
    refine ⟨?_, ?_⟩
    · rw [hsplit, ih.1, Fin.sum_univ_castSucc]
      simp [show Even (2 * t) from ⟨t, by omega⟩,
        show ¬ Even (2 * t + 1) from fun ⟨k, hk⟩ ↦ by omega]
    · rw [hsplit, ih.2, Fin.sum_univ_castSucc]
      simp [show ¬ Odd (2 * t) from fun ⟨k, hk⟩ ↦ by omega, show Odd (2 * t + 1) from ⟨t, rfl⟩]

private lemma exists_evenClosedWalk_le {G : SimpleGraph V} {u v : G.edgeSet →₀ ℕ}
    (heq : Finsupp.linearCombination ℕ G.edgeExponent u =
      Finsupp.linearCombination ℕ G.edgeExponent v)
    (hpos : 0 < u.sum fun _ m ↦ m) :
    ∃ (t : ℕ) (_ : 1 ≤ t) (W : G.EvenClosedWalk t),
      (∑ i : Fin t, Finsupp.single (W.oddEdgeElem i) 1) ≤ u ∧
      (∑ i : Fin t, Finsupp.single (W.evenEdgeElem i) 1) ≤ v := by
  classical
  have hex_e0 : u.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h0
    rw [Finsupp.support_eq_empty.mp h0, Finsupp.sum_zero_index] at hpos; omega
  obtain ⟨⟨s₀, hs₀⟩, he₀_mem⟩ := hex_e0
  have he₀_pos : 1 ≤ u ⟨s₀, hs₀⟩ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he₀_mem)
  obtain ⟨a₀, b₀, hab₀⟩ : ∃ a₀ b₀, s(a₀, b₀) = s₀ := by
    induction s₀ using Sym2.ind with | _ a b => exact ⟨a, b, rfl⟩
  let B := (u.sum fun _ m ↦ m) + (v.sum fun _ m ↦ m)
  let P : ℕ → Prop := fun n ↦ 1 ≤ n ∧ Nonempty (AltTrail u v n)
  have hP1 : P 1 := ⟨le_rfl, ⟨{
    vert := ![a₀, b₀], edge := ![⟨s₀, hs₀⟩], inc := fun j ↦ by fin_cases j; exact hab₀
    le_u := by
      rw [Fin.sum_univ_one]; simp only [Fin.val_zero, Even.zero, ↓reduceIte, Matrix.cons_val_zero]
      exact Finsupp.single_le_iff.mpr he₀_pos
    le_v := by rw [Fin.sum_univ_one]; simp }⟩⟩
  have hP_bdd : ∀ n, P n → n ≤ B := fun _ ⟨_, ⟨T⟩⟩ ↦ altTrail_sum_le T
  let S : Finset ℕ := (Finset.Icc 1 B).filter P
  have hS_ne : S.Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hP_bdd 1 hP1⟩, hP1⟩⟩
  let r := S.max' hS_ne
  obtain ⟨_, hr1, ⟨T⟩⟩ := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
  have hr_max : ∀ n, P n → n ≤ r := fun n hn ↦
    Finset.le_max' S n (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn.1, hP_bdd n hn⟩, hn⟩)
  have hr_even : Even r := by
    by_contra hnot_even
    have hodd : Odd r := Nat.not_even_iff_odd.mp hnot_even
    let z := T.vert (Fin.last r)
    have hbal := altTrail_vertex_balance r T z
    simp only [hnot_even, ↓reduceIte, add_zero] at hbal
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)] at hbal
    have hlt_v : (Finsupp.linearCombination ℕ G.edgeExponent
        (∑ j : Fin r, if Odd j.val then Finsupp.single (T.edge j) 1 else 0)) z <
        Finsupp.linearCombination ℕ G.edgeExponent v z := by
      calc _ < (Finsupp.linearCombination ℕ G.edgeExponent
              (∑ j : Fin r, if Even j.val then Finsupp.single (T.edge j) 1 else 0)) z := by
            rw [hbal]; omega
        _ ≤ Finsupp.linearCombination ℕ G.edgeExponent u z := le_linearCombination_of_le T.le_u z
        _ = Finsupp.linearCombination ℕ G.edgeExponent v z := congrArg (fun f : V →₀ ℕ ↦ f z) heq
    obtain ⟨e_next, w, he_lt, hzw⟩ := exists_edge_of_lt_linearCombination hlt_v
    have := hr_max (r + 1) ⟨by omega, ⟨{
      vert := Fin.snoc T.vert w, edge := Fin.snoc T.edge e_next, inc := altTrail_snoc_inc T hzw
      le_u := snoc_sum_le_skip r T.edge e_next u Even T.le_u hnot_even
      le_v := snoc_sum_le r T.edge e_next v Odd T.le_v hodd he_lt }⟩⟩
    omega
  have hclosed : T.vert (Fin.last r) = T.vert 0 := by
    by_contra hne
    let z := T.vert (Fin.last r)
    have hbal := altTrail_vertex_balance r T z
    have h0z : T.vert 0 ≠ z := Ne.symm hne
    simp only [hr_even, ↓reduceIte, h0z, add_zero] at hbal
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)] at hbal
    have hlt_u : (Finsupp.linearCombination ℕ G.edgeExponent
        (∑ j : Fin r, if Even j.val then Finsupp.single (T.edge j) 1 else 0)) z <
        Finsupp.linearCombination ℕ G.edgeExponent u z := by
      calc _ < (Finsupp.linearCombination ℕ G.edgeExponent
              (∑ j : Fin r, if Odd j.val then Finsupp.single (T.edge j) 1 else 0)) z := by omega
        _ ≤ Finsupp.linearCombination ℕ G.edgeExponent v z := le_linearCombination_of_le T.le_v z
        _ = Finsupp.linearCombination ℕ G.edgeExponent u z :=
            (congrArg (fun f : V →₀ ℕ ↦ f z) heq).symm
    obtain ⟨e_next, w, he_lt, hzw⟩ := exists_edge_of_lt_linearCombination hlt_u
    have := hr_max (r + 1) ⟨by omega, ⟨{
      vert := Fin.snoc T.vert w, edge := Fin.snoc T.edge e_next, inc := altTrail_snoc_inc T hzw
      le_u := snoc_sum_le r T.edge e_next u Even T.le_u hr_even he_lt
      le_v := snoc_sum_le_skip r T.edge e_next v Odd T.le_v (Nat.not_odd_iff_even.mpr hr_even) }⟩⟩
    omega
  rcases hr_even with ⟨t, hr_eq⟩
  have ht1 : 1 ≤ t := by omega
  have hr2t : r = 2 * t := by omega
  let T2 : AltTrail u v (2 * t) :=
    { vert := fun i ↦ T.vert (i.cast (by omega)), edge := fun j ↦ T.edge (j.cast hr2t.symm)
      inc := fun j ↦ T.inc (j.cast hr2t.symm)
      le_u := (Fintype.sum_equiv (finCongr hr2t.symm) _ _ fun _ ↦ rfl).trans_le T.le_u
      le_v := (Fintype.sum_equiv (finCongr hr2t.symm) _ _ fun _ ↦ rfl).trans_le T.le_v }
  have hclosed2 : T2.vert (Fin.last (2 * t)) = T2.vert 0 := by
    have hlast : (Fin.last (2 * t)).cast (show 2 * t + 1 = r + 1 by omega) = Fin.last r := by
      ext; simp [Fin.val_last, hr2t]
    change T.vert ((Fin.last (2 * t)).cast _) = T.vert 0; rw [hlast, hclosed]
  have hsucc_vert : ∀ i : Fin t,
      T2.vert (⟨2 * i.val + 1, by omega⟩ : Fin (2 * t)).succ =
        T2.vert ⟨2 * (finCyclicSucc i).val, by omega⟩ := fun i ↦ by
    rcases Nat.lt_or_ge (i.val + 1) t with hlt | hge
    · congr 1; ext; simp [val_finCyclicSucc, Nat.mod_eq_of_lt hlt]; omega
    · rw [show (⟨2 * i.val + 1, by omega⟩ : Fin (2 * t)).succ = Fin.last (2 * t) by
          ext; simp [Fin.val_last]; omega,
        show (⟨2 * (finCyclicSucc i).val, by omega⟩ : Fin (2 * t + 1)) = 0 by
          ext; simp [val_finCyclicSucc, show i.val + 1 = t by omega], hclosed2]
  let W : G.EvenClosedWalk t :=
    { x := fun i ↦ T2.vert ⟨2 * i.val, by omega⟩, y := fun i ↦ T2.vert ⟨2 * i.val + 1, by omega⟩
      adj_odd := fun i ↦ G.mem_edgeSet.mp (T2.inc ⟨2 * i.val, by omega⟩ ▸
        (T2.edge ⟨2 * i.val, by omega⟩).2)
      adj_even := fun i ↦ G.mem_edgeSet.mp ((hsucc_vert i ▸ T2.inc ⟨2 * i.val + 1, by omega⟩) ▸
        (T2.edge ⟨2 * i.val + 1, by omega⟩).2) }
  have hsplit := sum_fin_two_mul_even_odd t (fun j ↦ Finsupp.single (T2.edge j) 1)
  have hu₀ : (∑ i : Fin t, Finsupp.single (W.oddEdgeElem i) 1) =
      ∑ j : Fin (2 * t), if Even j.val then Finsupp.single (T2.edge j) 1 else 0 := by
    rw [hsplit.1]
    exact Finset.sum_congr rfl fun i _ ↦
      congrArg (fun e ↦ Finsupp.single e 1) (Subtype.ext (T2.inc ⟨2 * i.val, by omega⟩))
  have hv₀ : (∑ i : Fin t, Finsupp.single (W.evenEdgeElem i) 1) =
      ∑ j : Fin (2 * t), if Odd j.val then Finsupp.single (T2.edge j) 1 else 0 := by
    rw [hsplit.2]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (fun e ↦ Finsupp.single e 1) (Subtype.ext ?_)
    have h := T2.inc ⟨2 * i.val + 1, by omega⟩; rwa [hsucc_vert i] at h
  exact ⟨t, ht1, W, hu₀ ▸ T2.le_u, hv₀ ▸ T2.le_v⟩

/-- The vertex-incidence multidegrees of the odd and even edge exponent vectors of any indexed
even closed walk `W` are equal. -/
theorem evenClosedWalk_linearCombination_oddEdgeElem_eq_evenEdgeElem {G : SimpleGraph V} {t : ℕ}
    (W : G.EvenClosedWalk t) :
    Finsupp.linearCombination ℕ G.edgeExponent (∑ i : Fin t, Finsupp.single (W.oddEdgeElem i) 1) =
      Finsupp.linearCombination ℕ G.edgeExponent
        (∑ i : Fin t, Finsupp.single (W.evenEdgeElem i) 1) := by
  simp only [map_sum, Finsupp.linearCombination_single, one_smul, edgeExponent_apply,
    EvenClosedWalk.coe_oddEdgeElem, EvenClosedWalk.coe_evenEdgeElem, EvenClosedWalk.oddEdge_def,
    EvenClosedWalk.evenEdge_def, edgeSym2Exponent_mk, Finset.sum_add_distrib]
  rw [add_comm]; congr 1
  exact (Fintype.sum_bijective finCyclicSucc (finCyclicSucc_bijective t) _ _ fun _ ↦ rfl).symm

private lemma finRotateIdx_bij (t r : ℕ) :
    Function.Bijective (fun i : Fin t ↦ (⟨(i.val + r) % t, Nat.mod_lt _ i.pos⟩ : Fin t)) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun j ↦ ⟨(j.val + t - r % t) % t, Nat.mod_lt _ j.pos⟩, fun i ↦ ?_, fun j ↦ ?_⟩
  · ext; dsimp only; have hi := i.isLt; have hr := Nat.mod_lt r i.pos
    rw [show (i.val + r) % t + t - r % t = (i.val + r) % t + (t - r % t) by omega,
      Nat.mod_add_mod, show i.val + r + (t - r % t) = i.val + t + t * (r / t) by
        have := Nat.div_add_mod r t; omega,
      Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · ext; dsimp only; have hj := j.isLt; have hr := Nat.mod_lt r j.pos; have hle := Nat.mod_le r t
    rw [Nat.mod_add_mod, show j.val + t - r % t + r = j.val + t + (r - r % t) by omega,
      show r - r % t = t * (r / t) by have := Nat.div_add_mod r t; omega,
      Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

/-- Cyclic rotation preserves the odd edge exponent vector of an indexed even closed walk. -/
theorem evenClosedWalk_sum_single_oddEdgeElem_rotate {G : SimpleGraph V} {t : ℕ}
    (W : G.EvenClosedWalk t) (r : ℕ) :
    (∑ i : Fin t, Finsupp.single ((W.rotate r).oddEdgeElem i) 1) =
      ∑ i : Fin t, Finsupp.single (W.oddEdgeElem i) 1 :=
  Fintype.sum_bijective _ (finRotateIdx_bij t r) _ _ fun i ↦
    congrArg (fun e ↦ Finsupp.single e 1) (Subtype.ext (W.oddEdge_rotate r i))

/-- Cyclic rotation preserves the even edge exponent vector of an indexed even closed walk. -/
theorem evenClosedWalk_sum_single_evenEdgeElem_rotate {G : SimpleGraph V} {t : ℕ}
    (W : G.EvenClosedWalk t) (r : ℕ) :
    (∑ i : Fin t, Finsupp.single ((W.rotate r).evenEdgeElem i) 1) =
      ∑ i : Fin t, Finsupp.single (W.evenEdgeElem i) 1 :=
  Fintype.sum_bijective _ (finRotateIdx_bij t r) _ _ fun i ↦
    congrArg (fun e ↦ Finsupp.single e 1) (Subtype.ext (W.evenEdge_rotate r i))

/-- Half-step swapping turns the even edge exponent vector of `W` into its odd edge exponent
vector. -/
theorem evenClosedWalk_sum_single_evenEdgeElem_swap {G : SimpleGraph V} {t : ℕ}
    (W : G.EvenClosedWalk t) :
    (∑ i : Fin t, Finsupp.single (W.swap.evenEdgeElem i) 1) =
      ∑ i : Fin t, Finsupp.single (W.oddEdgeElem i) 1 :=
  Fintype.sum_bijective finCyclicSucc (finCyclicSucc_bijective t) _ _ fun _ ↦ rfl

private lemma spliceLeft_odd_even_le {G : SimpleGraph V} {t t₁ t₂ : ℕ}
    (W : G.EvenClosedWalk t) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (hsum : t₁ + t₂ = t)
    (hx : W.x ⟨0, by omega⟩ = W.x ⟨t₁, by omega⟩) :
    (∑ a : Fin t₁, Finsupp.single ((W.spliceLeft ht₁ ht₂ hsum hx).oddEdgeElem a) 1) ≤
        (∑ i : Fin t, Finsupp.single (W.oddEdgeElem i) 1) ∧
      (∑ a : Fin t₁, Finsupp.single ((W.spliceLeft ht₁ ht₂ hsum hx).evenEdgeElem a) 1) ≤
        (∑ i : Fin t, Finsupp.single (W.evenEdgeElem i) 1) := by
  let W₁ := W.spliceLeft ht₁ ht₂ hsum hx; let W₂ := W.spliceRight ht₁ ht₂ hsum hx
  let eSplit : Fin t₁ ⊕ Fin t₂ ≃ Fin t := finSumFinEquiv.trans (finCongr hsum)
  refine ⟨(by rw [← eSplit.sum_comp, Fintype.sum_sum_type]; exact le_self_add), ?_⟩
  have heven : (∑ i : Fin t, Finsupp.single (W.evenEdgeElem i) 1) =
      (∑ a : Fin t₁, Finsupp.single (W₁.evenEdgeElem a) 1) +
        (∑ b : Fin t₂, Finsupp.single (W₂.evenEdgeElem b) 1) := by
    rw [← eSplit.sum_comp, Fintype.sum_sum_type]; congr 1
    · refine Finset.sum_congr rfl fun a _ ↦ congrArg (fun e ↦ Finsupp.single e 1) (Subtype.ext ?_)
      change s(W.y ⟨a.val, by omega⟩, W.x (finCyclicSucc ⟨a.val, by omega⟩)) =
        s(W.y ⟨a.val, by omega⟩, W.x ⟨(finCyclicSucc a).val, by omega⟩); congr 1
      rcases Nat.lt_or_ge (a.val + 1) t₁ with hlt | hge
      · congr 1; ext; simp [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : a.val + 1 < t)]
      · have ha : a.val + 1 = t₁ := by omega
        rw [show finCyclicSucc (⟨a.val, by omega⟩ : Fin t) = ⟨t₁, by omega⟩ by
            ext; simp [ha, Nat.mod_eq_of_lt (by omega : t₁ < t)],
          show (⟨(finCyclicSucc a).val, by omega⟩ : Fin t) = ⟨0, by omega⟩ by ext; simp [ha]]
        exact hx.symm
    · refine Finset.sum_congr rfl fun b _ ↦ congrArg (fun e ↦ Finsupp.single e 1) (Subtype.ext ?_)
      change s(W.y ⟨t₁ + b.val, by omega⟩, W.x (finCyclicSucc ⟨t₁ + b.val, by omega⟩)) =
        s(W.y ⟨t₁ + b.val, by omega⟩, W.x ⟨t₁ + (finCyclicSucc b).val, by omega⟩); congr 1
      rcases Nat.lt_or_ge (b.val + 1) t₂ with hlt | hge
      · congr 1; ext; simp [Nat.mod_eq_of_lt hlt, show t₁ + b.val + 1 = t₁ + (b.val + 1) by omega,
          Nat.mod_eq_of_lt (by omega : t₁ + (b.val + 1) < t)]
      · have hb : b.val + 1 = t₂ := by omega
        rw [show finCyclicSucc (⟨t₁ + b.val, by omega⟩ : Fin t) = ⟨0, by omega⟩ by
            ext; simp [show t₁ + b.val + 1 = t by omega],
          show (⟨t₁ + (finCyclicSucc b).val, by omega⟩ : Fin t) = ⟨t₁, by omega⟩ by ext; simp [hb]]
        exact hx
  exact heven ▸ le_self_add

private lemma eq_of_evenClosedWalk_le {G : SimpleGraph V} {s : ℕ} {u v : G.edgeSet →₀ ℕ}
    (h : IsPrimitiveBinomial G u v) (W' : G.EvenClosedWalk s) (hs : 1 ≤ s)
    (hle_u : (∑ i : Fin s, Finsupp.single (W'.oddEdgeElem i) 1) ≤ u)
    (hle_v : (∑ i : Fin s, Finsupp.single (W'.evenEdgeElem i) 1) ≤ v) :
    (∑ i : Fin s, Finsupp.single (W'.oddEdgeElem i) 1) = u ∧
      (∑ i : Fin s, Finsupp.single (W'.evenEdgeElem i) 1) = v := by
  refine h.2.2 _ _ (fun heq ↦ ?_)
    (evenClosedWalk_linearCombination_oddEdgeElem_eq_evenEdgeElem W') hle_u hle_v
  have h0 : 0 < (∑ i : Fin s, Finsupp.single (W'.oddEdgeElem i) 1) (W'.oddEdgeElem ⟨0, by omega⟩) :=
    sum_single_pos_at W'.oddEdgeElem _
  have hu_e : 0 < u (W'.oddEdgeElem ⟨0, by omega⟩) := lt_of_lt_of_le h0 (hle_u _)
  have hv0 : 0 < (∑ i : Fin s, Finsupp.single (W'.evenEdgeElem i) 1)
      (W'.oddEdgeElem ⟨0, by omega⟩) := by rwa [← heq]
  exact absurd (h.eq_zero_of_pos hu_e) (Nat.ne_of_gt (lt_of_lt_of_le hv0 (hle_v _)))

private lemma injective_x_of_isPrimitiveBinomial {G : SimpleGraph V} {t : ℕ}
    {u v : G.edgeSet →₀ ℕ} (h : IsPrimitiveBinomial G u v) (U : G.EvenClosedWalk t)
    (hUu : u = ∑ i : Fin t, Finsupp.single (U.oddEdgeElem i) 1)
    (hUv : v = ∑ i : Fin t, Finsupp.single (U.evenEdgeElem i) 1) :
    Function.Injective U.x := by
  have hlt_case : ∀ (i j : Fin t), i.val < j.val → U.x i ≠ U.x j := fun i j hlt hij ↦ by
    let U' := U.rotate i.val; let t₁ := j.val - i.val; let t₂ := t - t₁
    have ht₁ : 1 ≤ t₁ := by omega
    have ht₂ : 1 ≤ t₂ := by have := j.isLt; omega
    have hx0 : U'.x ⟨0, by omega⟩ = U'.x ⟨t₁, by omega⟩ := by
      simp only [U', EvenClosedWalk.rotate_x, zero_add, Nat.mod_eq_of_lt i.isLt]
      have hidx : j = ⟨(t₁ + i.val) % t, Nat.mod_lt _ (by omega)⟩ := by
        ext; dsimp only; rw [show t₁ + i.val = j.val by omega, Nat.mod_eq_of_lt j.isLt]
      exact hij.trans (congrArg U.x hidx)
    let W₁ := U'.spliceLeft ht₁ ht₂ (by omega : t₁ + t₂ = t) hx0
    have hle := spliceLeft_odd_even_le U' ht₁ ht₂ (by omega) hx0
    rw [evenClosedWalk_sum_single_oddEdgeElem_rotate U, ← hUu,
      evenClosedWalk_sum_single_evenEdgeElem_rotate U, ← hUv] at hle
    have heq₁ := (eq_of_evenClosedWalk_le h W₁ ht₁ hle.1 hle.2).1
    have hs1 : ((∑ a : Fin t₁, Finsupp.single (W₁.oddEdgeElem a) 1).sum fun _ n ↦ n) = t₁ :=
      sum_finsupp_single_fin_card _
    have hs : (u.sum fun _ n ↦ n) = t := by rw [hUu]; exact sum_finsupp_single_fin_card _
    rw [heq₁, hs] at hs1; omega
  intro i j hij
  rcases lt_trichotomy i.val j.val with h1 | h1 | h1
  · exact False.elim (hlt_case i j h1 hij)
  · exact Fin.ext h1
  · exact False.elim (hlt_case j i h1 hij.symm)

private lemma prod_X_eq_monomial_sum_single {ι K : Type*} [CommRing K] {t : ℕ} (f : Fin t → ι) :
    (∏ i : Fin t, MvPolynomial.X (R := K) (f i)) =
      MvPolynomial.monomial (∑ i : Fin t, Finsupp.single (f i) 1) 1 := by
  induction t with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, ih (fun i ↦ f i.castSucc),
      MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]

/-- Every primitive binomial `(u, v)` of `G` is realized by a primitive indexed even closed walk
`W : G.EvenClosedWalk t` of half-length `2 ≤ t`, whose odd and even edge exponent vectors equal
`u` and `v`, respectively. -/
theorem IsPrimitiveBinomial.exists_evenClosedWalk {G : SimpleGraph V} {u v : G.edgeSet →₀ ℕ}
    (h : IsPrimitiveBinomial G u v) :
    ∃ (t : ℕ) (W : G.EvenClosedWalk t),
      2 ≤ t ∧ W.IsPrimitive ∧
      u = ∑ i : Fin t, Finsupp.single (W.oddEdgeElem i) 1 ∧
      v = ∑ i : Fin t, Finsupp.single (W.evenEdgeElem i) 1 := by
  have hu_pos : 0 < u.sum fun _ n ↦ n := by
    by_contra h0; have hsum0 : (u.sum fun _ n ↦ n) = 0 := by omega
    exact h.1 ((finsupp_eq_zero_of_sum_eq_zero hsum0).trans
      (finsupp_eq_zero_of_sum_eq_zero (h.sum_eq.symm.trans hsum0)).symm)
  obtain ⟨t, ht1, W, hu_le, hv_le⟩ := exists_evenClosedWalk_le h.2.1 hu_pos
  obtain ⟨hu_eq, hv_eq⟩ := eq_of_evenClosedWalk_le h W ht1 hu_le hv_le
  have ht2 : 2 ≤ t := by
    by_contra hlt
    have ht_eq : t = 1 := by omega
    let z0 : Fin t := ⟨0, by omega⟩
    have hsucc : finCyclicSucc z0 = z0 := by ext; simp [z0, ht_eq]
    have heq : W.evenEdgeElem z0 = W.oddEdgeElem z0 := Subtype.ext (by
      rw [EvenClosedWalk.coe_evenEdgeElem, EvenClosedWalk.coe_oddEdgeElem,
        EvenClosedWalk.evenEdge_def, EvenClosedWalk.oddEdge_def, hsucc, Sym2.eq_swap])
    have h0 : 0 < u (W.oddEdgeElem z0) := hu_eq ▸ sum_single_pos_at W.oddEdgeElem z0
    have h1 : 0 < v (W.oddEdgeElem z0) := hv_eq ▸ heq ▸ sum_single_pos_at W.evenEdgeElem z0
    exact absurd (h.eq_zero_of_pos h0) (Nat.ne_of_gt h1)
  exact ⟨t, W, ht2,
    ⟨injective_x_of_isPrimitiveBinomial h W hu_eq.symm hv_eq.symm,
      injective_x_of_isPrimitiveBinomial h.symm W.swap hv_eq.symm
        (hu_eq.symm.trans (evenClosedWalk_sum_single_evenEdgeElem_swap W).symm)⟩,
    hu_eq.symm, hv_eq.symm⟩

/-- Polynomial realization of a primitive binomial `(u, v)` as `W.binomial K` (after swapping `W`
so `W.evenMonomial K = monomial u 1` and `W.oddMonomial K = monomial v 1`). -/
theorem IsPrimitiveBinomial.exists_evenClosedWalk_binomial (K : Type*) [CommRing K]
    {G : SimpleGraph V} {u v : G.edgeSet →₀ ℕ} (h : IsPrimitiveBinomial G u v) :
    ∃ (t : ℕ) (W : G.EvenClosedWalk t),
      2 ≤ t ∧ W.IsPrimitive ∧
      W.evenMonomial K = MvPolynomial.monomial u 1 ∧
      W.oddMonomial K = MvPolynomial.monomial v 1 ∧
      W.binomial K = MvPolynomial.monomial u 1 - MvPolynomial.monomial v 1 := by
  obtain ⟨t, W, ht2, hprim, hv, hu⟩ := h.symm.exists_evenClosedWalk
  have hodd_m : W.oddMonomial K = MvPolynomial.monomial v 1 := by
    rw [EvenClosedWalk.oddMonomial_def, prod_X_eq_monomial_sum_single, ← hv]
  have heven_m : W.evenMonomial K = MvPolynomial.monomial u 1 := by
    rw [EvenClosedWalk.evenMonomial_def, prod_X_eq_monomial_sum_single, ← hu]
  exact ⟨t, W, ht2, hprim, heven_m, hodd_m, by rw [EvenClosedWalk.binomial_def, heven_m, hodd_m]⟩

end RealizingWalk

end Papers.arxiv_2502_08069
