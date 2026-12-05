module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung T. Nguyen, Nguyễn Duy Tân, "On
   gcd-graphs over finite rings", arXiv:2503.04086, https://arxiv.org/abs/2503.04086. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Artinian.QuasiFrobenius
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.NumberTheory.FunctionField
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

import Mathlib.Algebra.Group.Pi.Units
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.RingTheory.LocalRing.RingHom.Basic


/-!
# Section 2: Gcd-Graphs over Finite Rings

This module formalizes Section 2 of Tung T. Nguyen and Nguyễn Duy Tân,
"On gcd-graphs over finite rings" (`arXiv:2503.04086`), under standard Lean axioms:

1. **Artinian local decomposition, Kaplansky's lemma, and unit lifting**:
   every commutative Artinian ring `R` decomposes into a finite product of local quotients
   `R ⧸ I.asIdeal ^ (n + 1)` over `I : MaximalSpectrum R` (`artinianLocalRingEquivPi`).
   Using this decomposition, we prove Kaplansky's lemma (`kaplansky_lemma`: equal principal
   ideals have unit-associated generators) and surjectivity of the units map `Rˣ →* (R ⧸ I)ˣ`
   for any ideal `I` of a commutative Artinian ring (`unitsMap_quotient_surjective`).
2. **Cayley graphs and gcd-graphs**:
   we define additive Cayley graphs `cayleyGraph S` via `SimpleGraph.circulantGraph`, unitary
   Cayley graphs `unitaryCayleyGraph R`, gcd generating sets `IsGcdGeneratingSet S`, the
   predicate `IsGcdGraph S`, and ideal-indexed gcd-graphs `gcdGraphOfIdeals D`, proving the
   finite-ring characterization of gcd-graphs by finite sets and injective families of nonzero
   principal ideals.
3. **Explicit generating-set representation**:
   we connect `(Ideal.span {x}).annihilator` to elementwise annihilation and prove that elements
   generating a fixed ideal `I = Ideal.span {x}` correspond uniquely to units in
   `(R ⧸ I.annihilator)ˣ` lifting to `Rˣ` (`exists_unique_unit_quotient_annihilator` and
   `exists_unique_ideal_unit_of_mem_gcdGeneratingSet`).
4. **Quotients of Dedekind domains and rings of integers in global fields**:
   we prove that every quotient `A ⧸ a` of a Dedekind domain by a nonzero ideal `a ≠ ⊥` is a
   principal ideal ring (`isPrincipalIdealRing_quotient_of_ne_bot`), and specialize to rings of
   integers of number fields (`NumberField.RingOfIntegers`) and separable function fields
   (`FunctionField.ringOfIntegers`).
5. **Algebraic integrality of adjacency eigenvalues**:
   we prove that every complex adjacency eigenvalue of a finite simple graph is an algebraic
   integer (`isIntegral_eigenvalue_adjMatrix`).

## Main declarations

- `artinianLocalRingEquivPi`, `kaplansky_lemma_local`, `kaplansky_lemma`,
  `unitsMap_quotient_surjective`: Artinian local product decomposition, Kaplansky's lemma, and
  surjectivity of quotient unit maps.
- `cayleyGraph`, `unitaryCayleyGraph`, `IsGcdGeneratingSet`, `IsGcdGraph`,
  `gcdGeneratingSet`, `gcdGraphOfIdeals`,
  `isGcdGraph_iff_exists_finset_principal_ideals`,
  `isGcdGraph_iff_exists_injective_principal_ideals`: Cayley graphs and gcd-graphs.
- `mem_annihilator_span_singleton_iff`, `exists_unique_unit_quotient_annihilator`,
  `exists_unique_ideal_unit_of_mem_gcdGeneratingSet`, `unitsQuotientAnnihilatorEquiv`,
  `gcdGeneratingSetEquiv`: explicit unit-coset representation of gcd generating sets.
- `isPrincipalIdealRing_quotient_prime_pow`, `isPrincipalIdealRing_quotient_of_ne_bot`,
  `isPrincipalIdealRing_quotient_ringOfIntegers_numberField`,
  `isPrincipalIdealRing_quotient_ringOfIntegers_functionField`: principal ideal ring quotients of
  Dedekind domains and global-field integer rings.
- `isIntegral_of_hasEigenvalue_adjMatrix`, `isIntegral_eigenvalue_adjMatrix`: algebraic
  integrality of adjacency matrix eigenvalues over `ℤ`.

## Source correspondence

- Section 2 (`generalized_gcd_graphs_new.tex`, lines 271–358).
- Lemma 2.2: `kaplansky_lemma_local`, `kaplansky_lemma`,
  `artinianLocalRingEquivPi`, `unitsMap_quotient_surjective`.
- Definition 2.3: `cayleyGraph`, `unitaryCayleyGraph`, `IsGcdGeneratingSet`, `IsGcdGraph`.
- Proposition 2.5: `gcdGeneratingSet`, `gcdGraphOfIdeals`,
  `isGcdGraph_iff_exists_finset_principal_ideals`,
  `isGcdGraph_iff_exists_injective_principal_ideals`.
- Corollary 2.7: `mem_annihilator_ideal_iff`,
  `mem_annihilator_span_singleton_iff`, `annihilator_span_singleton_eq_ideal`,
  `exists_unique_unit_quotient_annihilator`,
  `exists_unique_ideal_unit_of_mem_gcdGeneratingSet`, `unitsQuotientAnnihilatorEquiv`,
  `gcdGeneratingSetEquiv`.
- Lemma 2.8: `isPrincipalIdealRing_quotient_prime_pow`,
  `isPrincipalIdealRing_quotient_of_ne_bot`,
  `isPrincipalIdealRing_quotient_ringOfIntegers_numberField`,
  `isPrincipalIdealRing_quotient_ringOfIntegers_functionField`.
- Remark 2.9 (`generalized_gcd_graphs_new.tex`, lines 355–357):
  `isIntegral_of_hasEigenvalue_adjMatrix`, `isIntegral_eigenvalue_adjMatrix`.
-/

@[expose] public section

namespace Papers.arxiv_2503_04086

/-! ### 1. Artinian Local Decomposition, Kaplansky's Lemma, and Unit Lifting -/

section ArtinianAndKaplansky

/-- The maximal spectrum of a commutative Artinian ring `R` is finite. -/
theorem finite_maximalSpectrum (R : Type*) [CommRing R] [IsArtinianRing R] :
    Finite (MaximalSpectrum R) :=
  inferInstance

/-- A `Fintype` structure on the maximal spectrum of a commutative Artinian ring `R`. -/
@[instance_reducible]
noncomputable def fintypeMaximalSpectrum (R : Type*) [CommRing R] [IsArtinianRing R] :
    Fintype (MaximalSpectrum R) :=
  Fintype.ofFinite (MaximalSpectrum R)

/-- For every maximal ideal `I` of `R` and `k : ℕ`, `R ⧸ I.asIdeal ^ (k + 1)` is a local ring. -/
theorem isLocalRing_quotient_maximal_pow_succ {R : Type*} [CommRing R]
    (I : MaximalSpectrum R) (k : ℕ) : IsLocalRing (R ⧸ I.asIdeal ^ (k + 1)) := by
  let : I.asIdeal.IsMaximal := I.isMaximal
  exact Ideal.isLocalRing_quotient_pow_of_isMaximal I.asIdeal (k + 1) (Nat.succ_ne_zero k)

/-- In a commutative Artinian ring `R`, some positive power of `nilradical R` vanishes. -/
theorem exists_nilradical_pow_succ_eq_bot (R : Type*) [CommRing R] [IsArtinianRing R] :
    ∃ n : ℕ, nilradical R ^ (n + 1) = ⊥ := by
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_nilradical (R := R)
  refine ⟨n, ?_⟩
  rw [pow_succ, hn, zero_mul, Ideal.zero_eq_bot]

/-- Decomposition of a commutative Artinian ring `R` as a finite product of local rings
`R ⧸ I.asIdeal ^ (n + 1)` indexed by `I : MaximalSpectrum R`. -/
noncomputable def artinianLocalRingEquivPi (R : Type*) [CommRing R] [IsArtinianRing R]
    {n : ℕ} (hn : nilradical R ^ (n + 1) = ⊥) :
    R ≃+* ∀ I : MaximalSpectrum R, R ⧸ I.asIdeal ^ (n + 1) :=
  ((RingEquiv.quotientBot R).symm.trans (Ideal.quotEquivOfEq hn.symm)).trans
    (IsArtinianRing.quotNilradicalPowEquivPi R (n + 1)).toRingEquiv

/-- Coordinate evaluation of `artinianLocalRingEquivPi`. -/
@[simp, grind =]
theorem artinianLocalRingEquivPi_apply (R : Type*) [CommRing R] [IsArtinianRing R]
    {n : ℕ} (hn : nilradical R ^ (n + 1) = ⊥) (x : R) (I : MaximalSpectrum R) :
    artinianLocalRingEquivPi R hn x I = Ideal.Quotient.mk (I.asIdeal ^ (n + 1)) x :=
  rfl

/-- Local version of Kaplansky's lemma: in any commutative local ring `T`, if `Ideal.span {a} =
Ideal.span {b}`, then `b = (u : T) * a` for some unit `u : Tˣ`. -/
theorem kaplansky_lemma_local {T : Type*} [CommRing T] [IsLocalRing T] {a b : T}
    (h : Ideal.span {a} = Ideal.span {b}) : ∃ u : Tˣ, b = (u : T) * a := by
  have hb : b ∈ Ideal.span {a} := h ▸ Ideal.mem_span_singleton_self b
  have ha : a ∈ Ideal.span {b} := h.symm ▸ Ideal.mem_span_singleton_self a
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hb
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp ha
  by_cases hru : IsUnit r
  · obtain ⟨u, rfl⟩ := hru
    exact ⟨u, hr.symm⟩
  · have hsr : ¬ IsUnit (s * r) := fun hunit ↦ hru (isUnit_of_mul_isUnit_right hunit)
    have h1sr : IsUnit (1 - s * r) := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ hsr
    have hmul : (1 - s * r) * a = 0 := by
      calc
        (1 - s * r) * a = a - s * (r * a) := by ring
        _ = a - s * b := by rw [hr]
        _ = 0 := by rw [hs, sub_self]
    have ha0 : a = 0 := h1sr.mul_right_eq_zero.mp hmul
    refine ⟨1, ?_⟩
    rw [ha0, mul_zero, ← hr, ha0, mul_zero]

/-- **Kaplansky's Lemma**: in a commutative Artinian ring `R`, if `Ideal.span {a} = Ideal.span {b}`,
then there exists `u : Rˣ` such that `b = (u : R) * a`. -/
theorem kaplansky_lemma {R : Type*} [CommRing R] [IsArtinianRing R] {a b : R}
    (h : Ideal.span {a} = Ideal.span {b}) : ∃ u : Rˣ, b = (u : R) * a := by
  obtain ⟨n, hn⟩ := exists_nilradical_pow_succ_eq_bot R
  let e := artinianLocalRingEquivPi R hn
  have hb : b ∈ Ideal.span {a} := h ▸ Ideal.mem_span_singleton_self b
  have ha : a ∈ Ideal.span {b} := h.symm ▸ Ideal.mem_span_singleton_self a
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hb
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp ha
  have hcomp : ∀ I : MaximalSpectrum R,
      ∃ u : (R ⧸ I.asIdeal ^ (n + 1))ˣ, e b I = (u : R ⧸ I.asIdeal ^ (n + 1)) * e a I := by
    intro I
    let : IsLocalRing (R ⧸ I.asIdeal ^ (n + 1)) := isLocalRing_quotient_maximal_pow_succ I n
    have hspan : Ideal.span {e a I} = Ideal.span {e b I} := by
      refine le_antisymm ?_ ?_
      · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton']
        refine ⟨e s I, ?_⟩
        rw [← Pi.mul_apply, ← map_mul, hs]
      · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton']
        refine ⟨e r I, ?_⟩
        rw [← Pi.mul_apply, ← map_mul, hr]
    exact kaplansky_lemma_local hspan
  choose u hu using hcomp
  let uPi : (∀ I : MaximalSpectrum R, R ⧸ I.asIdeal ^ (n + 1))ˣ := MulEquiv.piUnits.symm u
  let uR : Rˣ := Units.map e.symm.toMonoidHom uPi
  refine ⟨uR, e.injective ?_⟩
  ext I
  have heu : e (uR : R) I = (u I : R ⧸ I.asIdeal ^ (n + 1)) :=
    congrFun (e.apply_symm_apply (uPi : ∀ J : MaximalSpectrum R, R ⧸ J.asIdeal ^ (n + 1))) I
  rw [map_mul, Pi.mul_apply, heu, ← hu I]

/-- Every ideal `J` of a finite product of rings `∀ i, T i` splits as `Ideal.pi` of its
coordinate projections `J.map (Pi.evalRingHom T i)`. -/
theorem ideal_eq_pi_map_eval {ι : Type*} [Finite ι] {T : ι → Type*} [∀ i, Ring (T i)]
    (J : Ideal (∀ i, T i)) : J = Ideal.pi (fun i ↦ J.map (Pi.evalRingHom T i)) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  refine le_antisymm (fun x hx i ↦ Ideal.mem_map_of_mem (Pi.evalRingHom T i) hx) fun x hx ↦ ?_
  have hsingle : ∀ i : ι, Pi.single i (x i) ∈ J := by
    intro i
    obtain ⟨y, hy, hyi⟩ :=
      (Ideal.mem_map_iff_of_surjective (Pi.evalRingHom T i) (Function.surjective_eval i)).mp
        (hx i)
    have hmul : Pi.single i (x i) = Pi.single i (1 : T i) * y := by
      ext j
      by_cases hij : j = i
      · subst hij
        simpa using hyi.symm
      · simp [hij]
    rw [hmul]
    exact J.mul_mem_left _ hy
  have hsum : x = ∑ i : ι, Pi.single i (x i) := by
    ext j
    simp [Finset.sum_apply]
  rw [hsum]
  exact J.sum_mem fun i _ ↦ hsingle i

/-- For any ideal `I` of a commutative Artinian ring `R`, the canonical group homomorphism
`Rˣ →* (R ⧸ I)ˣ` induced by `Ideal.Quotient.mk I` is surjective. -/
theorem unitsMap_quotient_surjective {R : Type*} [CommRing R] [IsArtinianRing R]
    (I : Ideal R) : Function.Surjective (Units.map (Ideal.Quotient.mk I).toMonoidHom) := by
  classical
  obtain ⟨n, hn⟩ := exists_nilradical_pow_succ_eq_bot R
  let e := artinianLocalRingEquivPi R hn
  let T : MaximalSpectrum R → Type _ := fun i ↦ R ⧸ i.asIdeal ^ (n + 1)
  have : Finite (MaximalSpectrum R) := finite_maximalSpectrum R
  let J : Ideal (∀ i, T i) := I.map e.toRingHom
  let K : ∀ i, Ideal (T i) := fun i ↦ J.map (Pi.evalRingHom T i)
  have hJK : J = Ideal.pi K := ideal_eq_pi_map_eval J
  let q : (∀ i, T i) →+* ∀ i, T i ⧸ K i :=
    RingHom.pi fun i ↦ (Ideal.Quotient.mk (K i)).comp (Pi.evalRingHom T i)
  let ψ : R →+* ∀ i, T i ⧸ K i := q.comp e.toRingHom
  have hψ_surj : Function.Surjective ψ := by
    intro y
    choose z hz using fun i ↦ Ideal.Quotient.mk_surjective (y i)
    obtain ⟨r, rfl⟩ := e.surjective z
    exact ⟨r, funext fun i ↦ hz i⟩
  have hψ_ker : RingHom.ker ψ = I := by
    ext r
    rw [RingHom.mem_ker]
    change (fun i ↦ Ideal.Quotient.mk (K i) (e r i)) = 0 ↔ r ∈ I
    rw [funext_iff]
    simp only [Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
    rw [← Ideal.mem_pi, ← hJK]
    exact ⟨fun h ↦ by simpa [J, e.symm_apply_apply] using Ideal.mem_map_of_mem e.symm.toRingHom h,
      fun h ↦ Ideal.mem_map_of_mem e.toRingHom h⟩
  let φ : R ⧸ I ≃+* ∀ i, T i ⧸ K i :=
    (Ideal.quotEquivOfEq hψ_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hψ_surj)
  intro u
  let v : ∀ i, (T i ⧸ K i)ˣ := MulEquiv.piUnits (Units.mapEquiv φ.toMulEquiv u)
  have hcomp : ∀ i : MaximalSpectrum R,
      ∃ w : (T i)ˣ, Units.map (Ideal.Quotient.mk (K i)).toMonoidHom w = v i := by
    intro i
    rcases subsingleton_or_nontrivial (T i ⧸ K i) with hsub | hnt
    · exact ⟨1, Units.ext (Subsingleton.elim _ _)⟩
    · let : IsLocalRing (T i) := isLocalRing_quotient_maximal_pow_succ i n
      have hloc : IsLocalHom (Ideal.Quotient.mk (K i)) :=
        IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
      exact IsLocalRing.surjective_units_map_of_local_ringHom
        (Ideal.Quotient.mk (K i)) Ideal.Quotient.mk_surjective hloc (v i)
  choose w hw using hcomp
  let uPi : (∀ i, T i)ˣ := MulEquiv.piUnits.symm w
  let uHat : Rˣ := Units.map e.symm.toMonoidHom uPi
  refine ⟨uHat, Units.ext (φ.injective (funext fun i ↦ ?_))⟩
  have heu : e (uHat : R) i = (w i : T i) :=
    congrFun (e.apply_symm_apply (uPi : ∀ j : MaximalSpectrum R, T j)) i
  change Ideal.Quotient.mk (K i) (e (uHat : R) i) = φ (u : R ⧸ I) i
  rw [heu]
  have hwi := congrArg Units.val (hw i)
  simpa [v] using hwi

end ArtinianAndKaplansky

/-! ### 2. Cayley Graphs and Gcd-Graphs -/

section CayleyAndGcdGraphs

/-- The Cayley graph `cayleyGraph S` on an additive group `R` with generating set `S`, defined
via `SimpleGraph.circulantGraph S`. -/
def cayleyGraph {R : Type*} [AddGroup R] (S : Set R) : SimpleGraph R :=
  SimpleGraph.circulantGraph S

/-- Definitional unfolding of `cayleyGraph`. -/
theorem cayleyGraph_def {R : Type*} [AddGroup R] (S : Set R) :
    cayleyGraph S = SimpleGraph.circulantGraph S :=
  rfl

/-- Decidability of adjacency in `cayleyGraph S`. -/
instance instDecidableRelCayleyGraphAdj {R : Type*} [AddGroup R] [DecidableEq R]
    (S : Set R) [DecidablePred (· ∈ S)] : DecidableRel (cayleyGraph S).Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.circulantGraph S).Adj)

/-- Adjacency characterization for `cayleyGraph S`. -/
theorem cayleyGraph_adj {R : Type*} [AddGroup R] {S : Set R} {x y : R} :
    (cayleyGraph S).Adj x y ↔ x ≠ y ∧ (x - y ∈ S ∨ y - x ∈ S) := by
  rw [cayleyGraph_def, SimpleGraph.circulantGraph_adj]

/-- Adjacency simplification for `cayleyGraph S` when `S` is symmetric (`∀ s ∈ S, -s ∈ S`). -/
@[simp]
theorem cayleyGraph_adj_of_symm {R : Type*} [AddGroup R] {S : Set R}
    (hsymm : ∀ s ∈ S, -s ∈ S) (x y : R) :
    (cayleyGraph S).Adj x y ↔ x ≠ y ∧ x - y ∈ S := by
  rw [cayleyGraph_adj]
  refine and_congr_right' ⟨?_, Or.inl⟩
  rintro (h | h)
  · exact h
  · simpa [neg_sub] using hsymm (y - x) h

/-- Adjacency characterization for `cayleyGraph S` when `S` is symmetric and `0 ∉ S`. -/
theorem cayleyGraph_adj_iff_sub_mem {R : Type*} [AddGroup R] {S : Set R}
    (hsymm : ∀ s ∈ S, -s ∈ S) (h0 : (0 : R) ∉ S) (x y : R) :
    (cayleyGraph S).Adj x y ↔ x - y ∈ S := by
  rw [cayleyGraph_adj_of_symm hsymm]
  exact ⟨And.right, fun h ↦ ⟨fun hxy ↦ h0 (by simpa [hxy] using h), h⟩⟩

/-- The unitary Cayley graph `unitaryCayleyGraph R` on a ring `R`, with connection set
`{r : R | IsUnit r}`. -/
def unitaryCayleyGraph (R : Type*) [Ring R] : SimpleGraph R :=
  cayleyGraph {r : R | IsUnit r}

/-- Definitional unfolding of `unitaryCayleyGraph`. -/
theorem unitaryCayleyGraph_def (R : Type*) [Ring R] :
    unitaryCayleyGraph R = cayleyGraph {r : R | IsUnit r} :=
  rfl

/-- Adjacency characterization in `unitaryCayleyGraph R`. -/
theorem unitaryCayleyGraph_adj {R : Type*} [Ring R] (x y : R) :
    (unitaryCayleyGraph R).Adj x y ↔ x ≠ y ∧ IsUnit (x - y) := by
  rw [unitaryCayleyGraph_def]
  exact cayleyGraph_adj_of_symm (fun s hs ↦ IsUnit.neg hs) x y

/-- In a nontrivial ring `R`, two vertices `x, y : R` are adjacent in `unitaryCayleyGraph R`
if and only if `x - y` is a unit. -/
@[simp, grind =]
theorem unitaryCayleyGraph_adj_of_nontrivial {R : Type*} [Ring R] [Nontrivial R] (x y : R) :
    (unitaryCayleyGraph R).Adj x y ↔ IsUnit (x - y) := by
  rw [unitaryCayleyGraph_def]
  exact cayleyGraph_adj_iff_sub_mem (fun s hs ↦ IsUnit.neg hs) not_isUnit_zero x y

/-- A subset `S ⊆ R` is a *gcd generating set* if `0 ∉ S` and `S` is stable under left
multiplication by `Rˣ`. -/
def IsGcdGeneratingSet {R : Type*} [Ring R] (S : Set R) : Prop :=
  (0 : R) ∉ S ∧ ∀ (u : Rˣ) (s : R), s ∈ S → (u : R) * s ∈ S

/-- Definitional unfolding of `IsGcdGeneratingSet`. -/
theorem isGcdGeneratingSet_def {R : Type*} [Ring R] (S : Set R) :
    IsGcdGeneratingSet S = ((0 : R) ∉ S ∧ ∀ (u : Rˣ) (s : R), s ∈ S → (u : R) * s ∈ S) :=
  rfl

/-- Logical equivalence unfolding `IsGcdGeneratingSet`. -/
@[simp, grind =]
theorem isGcdGeneratingSet_iff {R : Type*} [Ring R] (S : Set R) :
    IsGcdGeneratingSet S ↔ (0 : R) ∉ S ∧ ∀ (u : Rˣ) (s : R), s ∈ S → (u : R) * s ∈ S :=
  Iff.rfl

/-- Any gcd generating set `S` excludes `0`. -/
theorem IsGcdGeneratingSet.notMem_zero {R : Type*} [Ring R] {S : Set R}
    (hS : IsGcdGeneratingSet S) : (0 : R) ∉ S :=
  hS.1

/-- Any gcd generating set `S` is closed under left multiplication by units. -/
theorem IsGcdGeneratingSet.units_mul_mem {R : Type*} [Ring R] {S : Set R}
    (hS : IsGcdGeneratingSet S) (u : Rˣ) {s : R} (hs : s ∈ S) : (u : R) * s ∈ S :=
  hS.2 u s hs

/-- Any gcd generating set `S` is symmetric under negation (`∀ s ∈ S, -s ∈ S`), via `u = -1`. -/
theorem IsGcdGeneratingSet.symm {R : Type*} [Ring R] {S : Set R}
    (hS : IsGcdGeneratingSet S) : ∀ s ∈ S, -s ∈ S := by
  intro s hs
  have h := hS.2 (-1 : Rˣ) s hs
  simpa using h

/-- Adjacency in `cayleyGraph S` simplifies to `x - y ∈ S` whenever `IsGcdGeneratingSet S`. -/
theorem IsGcdGeneratingSet.cayleyGraph_adj_iff {R : Type*} [Ring R] {S : Set R}
    (hS : IsGcdGeneratingSet S) (x y : R) :
    (cayleyGraph S).Adj x y ↔ x - y ∈ S :=
  cayleyGraph_adj_iff_sub_mem hS.symm hS.notMem_zero x y

/-- In a nontrivial ring `R`, the set of units `{r : R | IsUnit r}` is a gcd generating set. -/
theorem isGcdGeneratingSet_units (R : Type*) [Ring R] [Nontrivial R] :
    IsGcdGeneratingSet {r : R | IsUnit r} :=
  ⟨not_isUnit_zero, fun u _ hs ↦ u.isUnit.mul hs⟩

/-- A Cayley graph `cayleyGraph S` over a ring `R` is a *gcd-graph* if `S` is a gcd generating
set (`0 ∉ S` and `Rˣ`-invariant). -/
def IsGcdGraph {R : Type*} [Ring R] (S : Set R) : Prop :=
  IsGcdGeneratingSet S

/-- Definitional unfolding of `IsGcdGraph`. -/
theorem isGcdGraph_def {R : Type*} [Ring R] (S : Set R) :
    IsGcdGraph S = IsGcdGeneratingSet S :=
  rfl

/-- Logical equivalence unfolding `IsGcdGraph` to `IsGcdGeneratingSet`. -/
theorem isGcdGraph_iff_isGcdGeneratingSet {R : Type*} [Ring R] (S : Set R) :
    IsGcdGraph S ↔ IsGcdGeneratingSet S :=
  Iff.rfl

/-- Logical equivalence unfolding `IsGcdGraph` directly to its defining conditions. -/
@[simp, grind =]
theorem isGcdGraph_iff {R : Type*} [Ring R] (S : Set R) :
    IsGcdGraph S ↔ (0 : R) ∉ S ∧ ∀ (u : Rˣ) (s : R), s ∈ S → (u : R) * s ∈ S :=
  Iff.rfl

/-- In a nontrivial ring `R`, the unitary Cayley graph is a gcd-graph. -/
theorem isGcdGraph_units (R : Type*) [Ring R] [Nontrivial R] :
    IsGcdGraph {r : R | IsUnit r} :=
  isGcdGeneratingSet_units R

/-- The generating set `{r : R | Ideal.span {r} ∈ D}` associated with a finite set `D` of
ideals of a commutative ring `R`. -/
def gcdGeneratingSet {R : Type*} [CommRing R] (D : Finset (Ideal R)) : Set R :=
  {r : R | Ideal.span {r} ∈ D}

/-- Definitional unfolding of `gcdGeneratingSet`. -/
theorem gcdGeneratingSet_def {R : Type*} [CommRing R] (D : Finset (Ideal R)) :
    gcdGeneratingSet D = {r : R | Ideal.span {r} ∈ D} :=
  rfl

/-- Membership characterization for `gcdGeneratingSet D`. -/
@[simp, grind =]
theorem mem_gcdGeneratingSet {R : Type*} [CommRing R] (D : Finset (Ideal R)) (r : R) :
    r ∈ gcdGeneratingSet D ↔ Ideal.span {r} ∈ D :=
  Iff.rfl

/-- The gcd-graph `gcdGraphOfIdeals D` on a commutative ring `R` associated with a finite set
`D : Finset (Ideal R)`. -/
def gcdGraphOfIdeals {R : Type*} [CommRing R] (D : Finset (Ideal R)) : SimpleGraph R :=
  cayleyGraph (gcdGeneratingSet D)

/-- Definitional unfolding of `gcdGraphOfIdeals`. -/
theorem gcdGraphOfIdeals_def {R : Type*} [CommRing R] (D : Finset (Ideal R)) :
    gcdGraphOfIdeals D = cayleyGraph (gcdGeneratingSet D) :=
  rfl

/-- If every ideal in `D` is nonzero, then `gcdGeneratingSet D` is a gcd generating set. -/
theorem isGcdGeneratingSet_gcdGeneratingSet {R : Type*} [CommRing R] {D : Finset (Ideal R)}
    (hD : ∀ I ∈ D, I ≠ ⊥) : IsGcdGeneratingSet (gcdGeneratingSet D) := by
  refine ⟨?_, ?_⟩
  · intro h0
    rw [mem_gcdGeneratingSet, Ideal.span_singleton_zero] at h0
    exact hD ⊥ h0 rfl
  · intro u s hs
    rw [mem_gcdGeneratingSet, Ideal.span_singleton_mul_left_unit u.isUnit s]
    exact hs

/-- If every ideal in `D` is nonzero, then `gcdGeneratingSet D` defines a gcd-graph. -/
theorem isGcdGraph_gcdGeneratingSet {R : Type*} [CommRing R] {D : Finset (Ideal R)}
    (hD : ∀ I ∈ D, I ≠ ⊥) : IsGcdGraph (gcdGeneratingSet D) :=
  isGcdGeneratingSet_gcdGeneratingSet hD

/-- Adjacency characterization in `gcdGraphOfIdeals D` without excluding `⊥ ∈ D`. -/
theorem gcdGraphOfIdeals_adj' {R : Type*} [CommRing R] (D : Finset (Ideal R)) (x y : R) :
    (gcdGraphOfIdeals D).Adj x y ↔ x ≠ y ∧ Ideal.span {x - y} ∈ D := by
  rw [gcdGraphOfIdeals_def]
  refine cayleyGraph_adj_of_symm (fun s hs ↦ ?_) x y
  simpa [mem_gcdGeneratingSet, Ideal.span_singleton_neg] using hs

/-- If every ideal in `D` is nonzero, two vertices `x, y : R` are adjacent in
`gcdGraphOfIdeals D` if and only if `Ideal.span {x - y} ∈ D`. -/
theorem gcdGraphOfIdeals_adj {R : Type*} [CommRing R] {D : Finset (Ideal R)}
    (hD : ∀ I ∈ D, I ≠ ⊥) (x y : R) :
    (gcdGraphOfIdeals D).Adj x y ↔ Ideal.span {x - y} ∈ D := by
  rw [gcdGraphOfIdeals_def, (isGcdGeneratingSet_gcdGeneratingSet hD).cayleyGraph_adj_iff,
    mem_gcdGeneratingSet]

/-- **Characterization of gcd-graphs (finite set form)**: over a finite commutative ring `R`,
`S` defines a gcd-graph if and only if there exists a finite set `D` of nonzero principal ideals
such that `r ∈ S ↔ Ideal.span {r} ∈ D` for all `r : R`. -/
theorem isGcdGraph_iff_exists_finset_principal_ideals {R : Type*} [CommRing R] [Finite R]
    (S : Set R) :
    IsGcdGraph S ↔
      ∃ D : Finset (Ideal R),
        (∀ I ∈ D, I ≠ ⊥ ∧ I.IsPrincipal) ∧ ∀ r : R, r ∈ S ↔ Ideal.span {r} ∈ D := by
  classical
  constructor
  · intro hS
    have : Fintype R := Fintype.ofFinite R
    have : IsArtinianRing R := Finite.wellFounded_of_trans_of_irrefl _
    let D : Finset (Ideal R) := (Finset.univ.filter (· ∈ S)).image (fun r : R ↦ Ideal.span {r})
    refine ⟨D, ?_, ?_⟩
    · intro I hI
      rw [Finset.mem_image] at hI
      obtain ⟨s, hs, rfl⟩ := hI
      rw [Finset.mem_filter] at hs
      refine ⟨?_, ⟨s, rfl⟩⟩
      intro hbot
      rw [Ideal.span_singleton_eq_bot] at hbot
      exact hS.notMem_zero (hbot ▸ hs.2)
    · intro r
      simp only [D, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hr ↦ ⟨r, hr, rfl⟩, ?_⟩
      rintro ⟨s, hs, hspan⟩
      obtain ⟨u, rfl⟩ := kaplansky_lemma hspan
      exact hS.units_mul_mem u hs
  · rintro ⟨D, hD, hmem⟩
    have hEq : S = gcdGeneratingSet D := Set.ext hmem
    rw [hEq]
    exact isGcdGraph_gcdGeneratingSet fun I hI ↦ (hD I hI).1

/-- **Characterization of gcd-graphs (distinct-sequence form)**: over a finite commutative ring
`R`, `S` defines a gcd-graph if and only if there exist `k : ℕ` and an injective family
`I : Fin k → Ideal R` of nonzero principal ideals such that `r ∈ S ↔ ∃ i, I i = Ideal.span {r}`. -/
theorem isGcdGraph_iff_exists_injective_principal_ideals {R : Type*} [CommRing R] [Finite R]
    (S : Set R) :
    IsGcdGraph S ↔
      ∃ (k : ℕ) (I : Fin k → Ideal R),
        Function.Injective I ∧
        (∀ i : Fin k, I i ≠ ⊥ ∧ (I i).IsPrincipal) ∧
        ∀ r : R, r ∈ S ↔ ∃ i : Fin k, I i = Ideal.span {r} := by
  classical
  rw [isGcdGraph_iff_exists_finset_principal_ideals]
  constructor
  · rintro ⟨D, hD, hmem⟩
    refine ⟨D.card, fun i ↦ (D.equivFin.symm i).1,
      Subtype.coe_injective.comp D.equivFin.symm.injective,
      fun i ↦ hD _ (D.equivFin.symm i).2, fun r ↦ (hmem r).trans ⟨?_, ?_⟩⟩
    · intro hr
      refine ⟨D.equivFin ⟨Ideal.span {r}, hr⟩, ?_⟩
      simp
    · rintro ⟨i, hi⟩
      rw [← hi]
      exact (D.equivFin.symm i).2
  · rintro ⟨k, I, _, hI, hmem⟩
    refine ⟨Finset.univ.image I, ?_, ?_⟩
    · intro J hJ
      rw [Finset.mem_image] at hJ
      obtain ⟨i, _, rfl⟩ := hJ
      exact hI i
    · intro r
      rw [hmem r, Finset.mem_image]
      simp only [Finset.mem_univ, true_and]

end CayleyAndGcdGraphs

/-! ### 3. Explicit Unit-Coset Description of Generating Sets -/

section GeneratingSetDescription

/-- Elementwise characterization of the annihilator `I.annihilator` of an ideal `I`. -/
theorem mem_annihilator_ideal_iff {R : Type*} [CommRing R] (I : Ideal R) (a : R) :
    a ∈ I.annihilator ↔ ∀ t ∈ I, a * t = 0 := by
  simp [Submodule.mem_annihilator, smul_eq_mul]

/-- Characterization of the annihilator of a principal ideal `Ideal.span {x}`. -/
theorem mem_annihilator_span_singleton_iff {R : Type*} [CommRing R] (x a : R) :
    a ∈ (Ideal.span {x}).annihilator ↔ a * x = 0 := by
  rw [← Ideal.submodule_span_eq, Submodule.mem_annihilator_span_singleton, smul_eq_mul]

/-- **Explicit unit-coset representation of principal generators**: over a commutative Artinian
ring `R`, `Ideal.span {s} = Ideal.span {x}` holds if and only if there is a unique unit
`u : (R ⧸ (Ideal.span {x}).annihilator)ˣ` admitting a lift `u_hat : Rˣ` with
`s = (u_hat : R) * x`. -/
theorem exists_unique_unit_quotient_annihilator {R : Type*} [CommRing R] [IsArtinianRing R]
    (x s : R) :
    Ideal.span {s} = Ideal.span {x} ↔
      ∃! u : (R ⧸ (Ideal.span {x}).annihilator)ˣ,
        ∃ u_hat : Rˣ,
          Ideal.Quotient.mk (Ideal.span {x}).annihilator (u_hat : R) =
            (u : R ⧸ (Ideal.span {x}).annihilator) ∧
          s = (u_hat : R) * x := by
  constructor
  · intro hspan
    obtain ⟨u_hat, hs⟩ := kaplansky_lemma hspan.symm
    let q := Ideal.Quotient.mk (Ideal.span {x}).annihilator
    let u : (R ⧸ (Ideal.span {x}).annihilator)ˣ := Units.map q.toMonoidHom u_hat
    refine ⟨u, ⟨u_hat, rfl, hs⟩, ?_⟩
    rintro v ⟨v_hat, hv_eq, hv_mul⟩
    apply Units.ext
    rw [← hv_eq]
    change q (v_hat : R) = q (u_hat : R)
    apply Ideal.Quotient.eq.mpr
    rw [mem_annihilator_span_singleton_iff, sub_mul, ← hv_mul, ← hs, sub_self]
  · rintro ⟨u, ⟨u_hat, _, hs⟩, _⟩
    rw [hs]
    exact Ideal.span_singleton_mul_left_unit u_hat.isUnit x

/-- **Unique `(I, u)` representation in `gcdGeneratingSet D`**: given a finite set `D` of ideals
with chosen generators `x : D → R` (`I.1 = Ideal.span {x I}`), every `s ∈ gcdGeneratingSet D`
admits a unique pair `⟨I, u⟩ : Σ I : D, (R ⧸ I.1.annihilator)ˣ` having a unit lift `u_hat : Rˣ`
with `s = (u_hat : R) * x I`. -/
theorem exists_unique_ideal_unit_of_mem_gcdGeneratingSet {R : Type*} [CommRing R]
    [IsArtinianRing R] (D : Finset (Ideal R)) (x : D → R)
    (hx : ∀ I : D, I.1 = Ideal.span {x I}) {s : R} (hs : s ∈ gcdGeneratingSet D) :
    ∃! p : Σ I : D, (R ⧸ I.1.annihilator)ˣ,
      ∃ u_hat : Rˣ,
        Ideal.Quotient.mk p.1.1.annihilator (u_hat : R) = (p.2 : R ⧸ p.1.1.annihilator) ∧
        s = (u_hat : R) * x p.1 := by
  let I0 : D := ⟨Ideal.span {s}, hs⟩
  have hI0 : Ideal.span {s} = Ideal.span {x I0} := hx I0
  obtain ⟨u0, ⟨u0_hat, hu0_mk, hu0_mul⟩, hu0_uniq⟩ :=
    (exists_unique_unit_quotient_annihilator (x I0) s).mp hI0
  let hAnn0 : I0.1.annihilator = (Ideal.span {x I0}).annihilator :=
    congrArg Submodule.annihilator (hx I0)
  let e0 := (Ideal.quotEquivOfEq hAnn0).toMulEquiv
  let u0' : (R ⧸ I0.1.annihilator)ˣ := (Units.mapEquiv e0).symm u0
  refine ⟨⟨I0, u0'⟩, ⟨u0_hat, ?_, hu0_mul⟩, ?_⟩
  · apply (Ideal.quotEquivOfEq hAnn0).injective
    change Ideal.Quotient.mk (Ideal.span {x I0}).annihilator (u0_hat : R) =
      (Units.mapEquiv e0 u0' : R ⧸ (Ideal.span {x I0}).annihilator)
    rw [hu0_mk]
    exact (congrArg Units.val ((Units.mapEquiv e0).apply_symm_apply u0)).symm
  · rintro ⟨I1, u1⟩ ⟨u1_hat, hu1_mk, hu1_mul⟩
    have hI1_eq : I1 = I0 := by
      apply Subtype.ext
      rw [hx I1, ← Ideal.span_singleton_mul_left_unit u1_hat.isUnit (x I1), ← hu1_mul]
    subst hI1_eq
    have hu1_eq : Units.mapEquiv e0 u1 = u0 := by
      refine hu0_uniq _ ⟨u1_hat, ?_, hu1_mul⟩
      simpa [e0] using congrArg (Ideal.quotEquivOfEq hAnn0) hu1_mk
    congr 1
    exact (Units.mapEquiv e0).injective
      (hu1_eq.trans ((Units.mapEquiv e0).apply_symm_apply u0).symm)

/-- Explicit bijection between `(R ⧸ (Ideal.span {x}).annihilator)ˣ` and elements generating
`Ideal.span {x}` in a commutative Artinian ring `R`. -/
noncomputable def unitsQuotientAnnihilatorEquiv {R : Type*} [CommRing R] [IsArtinianRing R]
    (x : R) :
    (R ⧸ (Ideal.span {x}).annihilator)ˣ ≃ {s : R // Ideal.span {s} = Ideal.span {x}} where
  toFun u :=
    let uHat : Rˣ := Classical.choose (unitsMap_quotient_surjective (Ideal.span {x}).annihilator u)
    ⟨(uHat : R) * x, Ideal.span_singleton_mul_left_unit uHat.isUnit x⟩
  invFun s :=
    Classical.choose ((exists_unique_unit_quotient_annihilator x s.1).mp s.2)
  left_inv u := by
    let uHat : Rˣ :=
      Classical.choose (unitsMap_quotient_surjective (Ideal.span {x}).annihilator u)
    have huHat : Units.map (Ideal.Quotient.mk (Ideal.span {x}).annihilator).toMonoidHom uHat = u :=
      Classical.choose_spec (unitsMap_quotient_surjective (Ideal.span {x}).annihilator u)
    let s : {s : R // Ideal.span {s} = Ideal.span {x}} :=
      ⟨(uHat : R) * x, Ideal.span_singleton_mul_left_unit uHat.isUnit x⟩
    have hspec :=
      Classical.choose_spec ((exists_unique_unit_quotient_annihilator x s.1).mp s.2)
    refine (hspec.2 u ⟨uHat, ?_, rfl⟩).symm
    exact congrArg Units.val huHat
  right_inv s := by
    let u := Classical.choose ((exists_unique_unit_quotient_annihilator x s.1).mp s.2)
    obtain ⟨u_hat, hu_mk, hs_eq⟩ :=
      (Classical.choose_spec ((exists_unique_unit_quotient_annihilator x s.1).mp s.2)).1
    let v_hat : Rˣ :=
      Classical.choose (unitsMap_quotient_surjective (Ideal.span {x}).annihilator u)
    have hv_spec :
        Units.map (Ideal.Quotient.mk (Ideal.span {x}).annihilator).toMonoidHom v_hat = u :=
      Classical.choose_spec (unitsMap_quotient_surjective (Ideal.span {x}).annihilator u)
    have hv_mk :
        Ideal.Quotient.mk (Ideal.span {x}).annihilator (v_hat : R) =
          Ideal.Quotient.mk (Ideal.span {x}).annihilator (u_hat : R) := by
      rw [hu_mk]
      exact congrArg Units.val hv_spec
    have hdiff : (v_hat : R) - (u_hat : R) ∈ (Ideal.span {x}).annihilator :=
      Ideal.Quotient.eq.mp hv_mk
    rw [mem_annihilator_span_singleton_iff, sub_mul, sub_eq_zero] at hdiff
    exact Subtype.ext (hdiff.trans hs_eq.symm)

/-- Evaluation formula for `unitsQuotientAnnihilatorEquiv`: for any lift `u_hat : Rˣ` of `u`,
`unitsQuotientAnnihilatorEquiv x u = (u_hat : R) * x`. -/
theorem unitsQuotientAnnihilatorEquiv_apply_eq {R : Type*} [CommRing R] [IsArtinianRing R]
    (x : R) (u : (R ⧸ (Ideal.span {x}).annihilator)ˣ) (u_hat : Rˣ)
    (hu : Ideal.Quotient.mk (Ideal.span {x}).annihilator (u_hat : R) =
      (u : R ⧸ (Ideal.span {x}).annihilator)) :
    (unitsQuotientAnnihilatorEquiv x u : R) = (u_hat : R) * x := by
  let v_hat : Rˣ :=
    Classical.choose (unitsMap_quotient_surjective (Ideal.span {x}).annihilator u)
  have hv_spec :
      Units.map (Ideal.Quotient.mk (Ideal.span {x}).annihilator).toMonoidHom v_hat = u :=
    Classical.choose_spec (unitsMap_quotient_surjective (Ideal.span {x}).annihilator u)
  have hmk :
      Ideal.Quotient.mk (Ideal.span {x}).annihilator (v_hat : R) =
        Ideal.Quotient.mk (Ideal.span {x}).annihilator (u_hat : R) := by
    rw [hu]
    exact congrArg Units.val hv_spec
  have hdiff : (v_hat : R) - (u_hat : R) ∈ (Ideal.span {x}).annihilator :=
    Ideal.Quotient.eq.mp hmk
  rw [mem_annihilator_span_singleton_iff, sub_mul, sub_eq_zero] at hdiff
  exact hdiff

/-- Explicit bijection `(Σ I : D, (R ⧸ I.1.annihilator)ˣ) ≃ gcdGeneratingSet D` for a finite
set of ideals `D` with chosen generators `x : D → R`. -/
noncomputable def gcdGeneratingSetEquiv {R : Type*} [CommRing R] [IsArtinianRing R]
    (D : Finset (Ideal R)) (x : D → R) (hx : ∀ I : D, I.1 = Ideal.span {x I}) :
    (Σ I : D, (R ⧸ I.1.annihilator)ˣ) ≃ gcdGeneratingSet D where
  toFun p :=
    let hAnn : p.1.1.annihilator = (Ideal.span {x p.1}).annihilator :=
      congrArg Submodule.annihilator (hx p.1)
    let u' : (R ⧸ (Ideal.span {x p.1}).annihilator)ˣ :=
      Units.mapEquiv (Ideal.quotEquivOfEq hAnn).toMulEquiv p.2
    let s := unitsQuotientAnnihilatorEquiv (x p.1) u'
    ⟨s.1, by rw [mem_gcdGeneratingSet, s.2, ← hx p.1]; exact p.1.2⟩
  invFun s :=
    let I0 : D := ⟨Ideal.span {s.1}, s.2⟩
    let hAnn : I0.1.annihilator = (Ideal.span {x I0}).annihilator :=
      congrArg Submodule.annihilator (hx I0)
    let u0 := (unitsQuotientAnnihilatorEquiv (x I0)).symm ⟨s.1, hx I0⟩
    ⟨I0, (Units.mapEquiv (Ideal.quotEquivOfEq hAnn).toMulEquiv).symm u0⟩
  left_inv p := by
    obtain ⟨I, u⟩ := p
    dsimp only
    let hAnn : I.1.annihilator = (Ideal.span {x I}).annihilator :=
      congrArg Submodule.annihilator (hx I)
    let u' : (R ⧸ (Ideal.span {x I}).annihilator)ˣ :=
      Units.mapEquiv (Ideal.quotEquivOfEq hAnn).toMulEquiv u
    let s := unitsQuotientAnnihilatorEquiv (x I) u'
    have hIeq : (⟨Ideal.span {s.1}, by rw [s.2, ← hx I]; exact I.2⟩ : D) = I :=
      Subtype.ext (s.2.trans (hx I).symm)
    refine Sigma.ext hIeq ?_
    have haux : ∀ (I' : D) (hs' : Ideal.span {s.1} = Ideal.span {x I'}) (h : I' = I),
        HEq ((Units.mapEquiv
            (Ideal.quotEquivOfEq (congrArg Submodule.annihilator (hx I'))).toMulEquiv).symm
          ((unitsQuotientAnnihilatorEquiv (x I')).symm ⟨s.1, hs'⟩)) u := by
      rintro I' hs' rfl
      rw [heq_iff_eq]
      have hleft : (unitsQuotientAnnihilatorEquiv (x I')).symm ⟨s.1, hs'⟩ = u' :=
        (unitsQuotientAnnihilatorEquiv (x I')).left_inv u'
      rw [hleft]
      exact (Units.mapEquiv (Ideal.quotEquivOfEq hAnn).toMulEquiv).symm_apply_apply u
    exact haux ⟨Ideal.span {s.1}, _⟩ _ hIeq
  right_inv s := by
    dsimp only
    let I0 : D := ⟨Ideal.span {s.1}, s.2⟩
    let hAnn : I0.1.annihilator = (Ideal.span {x I0}).annihilator :=
      congrArg Submodule.annihilator (hx I0)
    let u0 := (unitsQuotientAnnihilatorEquiv (x I0)).symm ⟨s.1, hx I0⟩
    apply Subtype.ext
    have h1 :
        Units.mapEquiv (Ideal.quotEquivOfEq hAnn).toMulEquiv
          ((Units.mapEquiv (Ideal.quotEquivOfEq hAnn).toMulEquiv).symm u0) = u0 :=
      (Units.mapEquiv (Ideal.quotEquivOfEq hAnn).toMulEquiv).apply_symm_apply u0
    change ((unitsQuotientAnnihilatorEquiv (x I0))
      (Units.mapEquiv (Ideal.quotEquivOfEq hAnn).toMulEquiv
        ((Units.mapEquiv (Ideal.quotEquivOfEq hAnn).toMulEquiv).symm u0))).1 = s.1
    rw [h1]
    exact congrArg Subtype.val ((unitsQuotientAnnihilatorEquiv (x I0)).apply_symm_apply
      ⟨s.1, hx I0⟩)

end GeneratingSetDescription

/-! ### 4. Quotients of Dedekind Domains and Global Fields -/

section DedekindAndGlobalFields

open UniqueFactorizationMonoid

private lemma ideal_eq_pow_of_prime_pow_le {A : Type*} [CommRing A] [IsDedekindDomain A]
    {P K : Ideal A} (hP0 : P ≠ ⊥) (hP : P.IsPrime) {e : ℕ} (hK : P ^ e ≤ K) :
    ∃ m : ℕ, m ≤ e ∧ K = P ^ m := by
  classical
  have hP_prime : Prime P := Ideal.prime_of_isPrime hP0 hP
  have hK0 : K ≠ ⊥ := fun hbot ↦ by
    apply pow_ne_zero e hP0
    rw [Ideal.zero_eq_bot, ← le_bot_iff, ← hbot]
    exact hK
  have hdvd : normalizedFactors K ≤ normalizedFactors (P ^ e) :=
    (dvd_iff_normalizedFactors_le_normalizedFactors hK0 (pow_ne_zero e hP0)).mp
      (Ideal.dvd_iff_le.mpr hK)
  have hnf_pow : normalizedFactors (P ^ e) = Multiset.replicate e P := by
    rw [normalizedFactors_of_irreducible_pow hP_prime.irreducible, normalize_eq]
  rw [hnf_pow] at hdvd
  let m := (normalizedFactors K).card
  have hm_le : m ≤ e := by
    simpa [m] using Multiset.card_le_card hdvd
  have hmem : ∀ Q ∈ normalizedFactors K, Q = P := fun Q hQ ↦
    Multiset.eq_of_mem_replicate (Multiset.subset_of_le hdvd hQ)
  have hnf_K : normalizedFactors K = Multiset.replicate m P :=
    Multiset.eq_replicate.mpr ⟨rfl, hmem⟩
  refine ⟨m, hm_le, ?_⟩
  rw [← Ideal.prod_normalizedFactors_eq_self hK0, hnf_K, Multiset.prod_replicate]

/-- Every quotient `A ⧸ P ^ e` of a Dedekind domain `A` by a power of a nonzero prime ideal `P`
is a principal ideal ring. -/
theorem isPrincipalIdealRing_quotient_prime_pow {A : Type*} [CommRing A] [IsDedekindDomain A]
    {P : Ideal A} (hP0 : P ≠ ⊥) (hP : P.IsPrime) (e : ℕ) :
    IsPrincipalIdealRing (A ⧸ P ^ e) := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · have htop : (P ^ 0 : Ideal A) = ⊤ := by simp
    have hsub : Subsingleton (A ⧸ P ^ 0) := Ideal.Quotient.subsingleton_iff.mpr htop
    exact ⟨fun J ↦ ⟨0, Subsingleton.elim J (Ideal.span {0})⟩⟩
  · have hP_top : P ≠ ⊤ := hP.ne_top
    obtain ⟨π, hπ1, hπ2⟩ := Ideal.exists_mem_pow_notMem_pow_succ P hP0 hP_top 1
    rw [pow_one] at hπ1
    have hsup : Ideal.span {π} ⊔ P ^ e = P := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt he) with rfl | he2
      · rw [pow_one, sup_eq_right]
        simpa using hπ1
      · have hle : Ideal.span {π} ⊔ P ^ e ≤ P :=
          sup_le (by simpa using hπ1) (Ideal.pow_le_self he.ne')
        obtain ⟨m, _, hm⟩ :=
          ideal_eq_pow_of_prime_pow_le hP0 hP (le_sup_right : P ^ e ≤ Ideal.span {π} ⊔ P ^ e)
        rw [hm] at hle ⊢
        rcases Nat.lt_trichotomy m 1 with hm0 | hm1 | hm2
        · obtain rfl : m = 0 := Nat.lt_one_iff.mp hm0
          exfalso
          exact hP_top (top_unique (by simpa using hle))
        · rw [hm1, pow_one]
        · exfalso
          have hπ_mem : π ∈ P ^ m := by
            rw [← hm]
            exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self π)
          exact hπ2 (Ideal.pow_le_pow_right hm2 hπ_mem)
    refine ⟨fun J ↦ ?_⟩
    let q := Ideal.Quotient.mk (P ^ e)
    let K := J.comap q
    have hPeK : P ^ e ≤ K := by
      rw [← Ideal.mk_ker (I := P ^ e)]
      exact Ideal.ker_le_comap q
    obtain ⟨m, _, hm⟩ := ideal_eq_pow_of_prime_pow_le hP0 hP hPeK
    refine ⟨q π ^ m, ?_⟩
    have hJ : J = K.map q := (Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective J).symm
    have hPq : P.map q = Ideal.span {q π} := by
      refine (congrArg (Ideal.map q) hsup.symm).trans ?_
      rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, Ideal.map_quotient_self, sup_bot_eq]
    rw [hJ, hm, Ideal.map_pow, hPq, Ideal.span_singleton_pow]

/-- Every quotient `A ⧸ a` of a Dedekind domain `A` by a nonzero ideal `a ≠ ⊥` is a principal
ideal ring. -/
theorem isPrincipalIdealRing_quotient_of_ne_bot {A : Type*} [CommRing A] [IsDedekindDomain A]
    {a : Ideal A} (ha : a ≠ ⊥) : IsPrincipalIdealRing (A ⧸ a) := by
  let e := IsDedekindDomain.quotientEquivPiFactors ha
  have hpi :
      IsPrincipalIdealRing
        (∀ P : (factors a).toFinset, A ⧸ (P : Ideal A) ^ (factors a).count (P : Ideal A)) := by
    rw [isPrincipalIdealRing_pi_iff]
    intro P
    have hP_prime : Prime (P : Ideal A) :=
      prime_of_factor (P : Ideal A) (Multiset.mem_toFinset.mp P.prop)
    exact isPrincipalIdealRing_quotient_prime_pow hP_prime.ne_zero
      (Ideal.isPrime_of_prime hP_prime) _
  exact IsPrincipalIdealRing.of_surjective e.symm.toRingHom e.symm.surjective

/-- Every quotient of the ring of integers `NumberField.RingOfIntegers K` of a number field `K`
by a nonzero ideal is a principal ideal ring. -/
theorem isPrincipalIdealRing_quotient_ringOfIntegers_numberField {K : Type*} [Field K]
    [NumberField K] {a : Ideal (NumberField.RingOfIntegers K)} (ha : a ≠ ⊥) :
    IsPrincipalIdealRing (NumberField.RingOfIntegers K ⧸ a) :=
  isPrincipalIdealRing_quotient_of_ne_bot ha

/-- Every quotient of the ring of integers `FunctionField.ringOfIntegers F K` of a separable
function field `K` over `F` by a nonzero ideal is a principal ideal ring. -/
theorem isPrincipalIdealRing_quotient_ringOfIntegers_functionField {F K : Type*} [Field F]
    [Field K] [Algebra (Polynomial F) K] [Algebra (RatFunc F) K]
    [IsScalarTower (Polynomial F) (RatFunc F) K] [FunctionField F K]
    [Algebra.IsSeparable (RatFunc F) K]
    {a : Ideal (FunctionField.ringOfIntegers F K)} (ha : a ≠ ⊥) :
    IsPrincipalIdealRing (FunctionField.ringOfIntegers F K ⧸ a) :=
  isPrincipalIdealRing_quotient_of_ne_bot ha

end DedekindAndGlobalFields

/-! ### 5. Algebraic Integrality of Graph Eigenvalues -/

section EigenvalueIntegrality

private lemma map_adjMatrix_intCast {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℤ).map (Int.castRingHom ℂ) = G.adjMatrix ℂ := by
  ext i j
  simp only [Matrix.map_apply, SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

/-- Every eigenvalue `μ : ℂ` of `Matrix.toLin' (G.adjMatrix ℂ)` for a finite simple graph `G`
is integral over `ℤ`. -/
theorem isIntegral_of_hasEigenvalue_adjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (G.adjMatrix ℂ)) μ) :
    IsIntegral ℤ μ := by
  have hroot : (G.adjMatrix ℂ).charpoly.IsRoot μ := by
    rw [← Matrix.charpoly_toLin' (G.adjMatrix ℂ)]
    exact (Module.End.hasEigenvalue_iff_isRoot_charpoly _ μ).mp hμ
  refine ⟨(G.adjMatrix ℤ).charpoly, Matrix.charpoly_monic (G.adjMatrix ℤ), ?_⟩
  have hmap :
      ((G.adjMatrix ℤ).charpoly.map (algebraMap ℤ ℂ)) = (G.adjMatrix ℂ).charpoly := by
    change ((G.adjMatrix ℤ).charpoly.map (Int.castRingHom ℂ)) = (G.adjMatrix ℂ).charpoly
    rw [← Matrix.charpoly_map, map_adjMatrix_intCast]
  rw [Polynomial.eval₂_eq_eval_map, hmap]
  exact hroot

/-- Every complex adjacency eigenvalue `μ : ℂ` (witnessed by a nonzero eigenvector `v` with
`(G.adjMatrix ℂ).mulVec v = μ • v`) of a finite simple graph `G` is integral over `ℤ`. -/
theorem isIntegral_eigenvalue_adjMatrix {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ : ℂ}
    (hμ : ∃ v : V → ℂ, v ≠ 0 ∧ (G.adjMatrix ℂ).mulVec v = μ • v) :
    IsIntegral ℤ μ := by
  classical
  obtain ⟨v, hv, hmul⟩ := hμ
  have hmem : v ∈ Module.End.eigenspace (Matrix.toLin' (G.adjMatrix ℂ)) μ := by
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    exact hmul
  have heig : Module.End.HasEigenvalue (Matrix.toLin' (G.adjMatrix ℂ)) μ :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨hmem, hv⟩
  exact isIntegral_of_hasEigenvalue_adjMatrix G heig

end EigenvalueIntegrality

/-! ### 6. Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- In `ZMod 6`, `{1, 5}` is a gcd generating set corresponding to `{⊤}`, and `0` and `1` are
adjacent in `unitaryCayleyGraph (ZMod 6)`. -/
theorem witness_unitaryCayleyGraph_zmod6 :
    IsGcdGraph {r : ZMod 6 | IsUnit r} ∧ (unitaryCayleyGraph (ZMod 6)).Adj 0 1 := by
  let : Nontrivial (ZMod 6) := ⟨⟨0, 1, by decide⟩⟩
  refine ⟨isGcdGraph_units (ZMod 6), ?_⟩
  rw [unitaryCayleyGraph_adj_of_nontrivial]
  exact IsUnit.neg isUnit_one

/-- In `ZMod 6`, the finite ideal set `{Ideal.span {(2 : ZMod 6)}}` defines a gcd-graph in which
`0` and `2` are adjacent while `0` and `3` are not adjacent. -/
theorem witness_gcdGraphOfIdeals_zmod6 :
    let D : Finset (Ideal (ZMod 6)) := {Ideal.span {(2 : ZMod 6)}}
    IsGcdGraph (gcdGeneratingSet D) ∧
      (gcdGraphOfIdeals D).Adj 0 2 ∧ ¬ (gcdGraphOfIdeals D).Adj 0 3 := by
  intro D
  have hD : ∀ I ∈ D, I ≠ ⊥ := by
    intro I hI
    rw [Finset.mem_singleton] at hI
    subst hI
    intro hbot
    have h2 : (2 : ZMod 6) = 0 := Ideal.span_singleton_eq_bot.mp hbot
    revert h2
    decide
  refine ⟨isGcdGraph_gcdGeneratingSet hD, ?_, ?_⟩
  · rw [gcdGraphOfIdeals_adj hD, Finset.mem_singleton, zero_sub, Ideal.span_singleton_neg]
  · rw [gcdGraphOfIdeals_adj hD, Finset.mem_singleton, zero_sub, Ideal.span_singleton_neg]
    intro heq
    have h3 : (3 : ZMod 6) ∈ Ideal.span {(2 : ZMod 6)} := heq ▸ Ideal.mem_span_singleton_self 3
    rw [Ideal.mem_span_singleton'] at h3
    obtain ⟨a, ha⟩ := h3
    revert a ha
    decide

end ConcreteWitnesses

end Papers.arxiv_2503_04086
