module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqiao Ouyang, "Morse-based Modular
   Homology for Evolving Simplicial Complexes", arXiv:2508.14429,
   https://arxiv.org/abs/2508.14429. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Logic.Relation
public import TauCeti.Algebra.Homology.Contraction.Perturbation
public import TauCeti.AlgebraicTopology.SimplicialComplex.ElementaryCollapse
public import Papers.arxiv_2508_14429.SimplicialHomology

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Discrete Morse Theory, Gradient-Flow Critical Complex, and Chain Homotopy Equivalence

This module formalizes Forman's discrete Morse matching, V-paths, acyclicity, critical chain
complexes, and the chain-homotopy equivalence `C_*(K; R) ≃ C_*^C(K; R)` from Section 2.2 of Anqiao
Ouyang, *Morse-based Modular Homology for Evolving Simplicial Complexes* (`arXiv:2508.14429`,
`main.tex:493-525`).

The proof constructs a `TauCeti.LinearSpecialContraction` on the total chain module for the
matched-pair differential `d₀` and perturbs it by `δ = ∂ - d₀` using TauCeti's Basic Perturbation
Lemma (`TauCeti.LinearSpecialContraction.perturb`). Acyclicity of the matching implies that every
V-path has length strictly less than `|Face K|`, making `δ ∘ h` nilpotent and `1 + δ ∘ h` a unit.
The resulting perturbed differential `∂^C = p ∘ (∑_j (-δ h)^j) ∘ δ ∘ i` is precisely Forman's
gradient-flow boundary operator, and its degreewise components yield a `HomotopyEquiv` in
`ChainComplex (ModuleCat R) ℕ` and homology isomorphisms `H_k(K; R) ≅ H_k(K^C; R)` over any ring.

## Main definitions

* `Papers.arxiv_2508_14429.IsCodimOneFace`: codimension-1 face relation `τ ≺ σ`.
* `Papers.arxiv_2508_14429.VStep`: single step of a gradient V-path `τ₀ ≺ σ ≻ τ₁` (`τ₁ ≠ τ₀`).
* `Papers.arxiv_2508_14429.DiscreteMorseMatching`: discrete Morse matching `V` on `K`.
* `Papers.arxiv_2508_14429.IsCritical`, `CriticalFace`, `CriticalCell`, `CriticalChain`,
  `criticalSimplexCount`.
* `Papers.arxiv_2508_14429.criticalBoundary`, `criticalChainComplex`.
* `Papers.arxiv_2508_14429.morseHomotopyEquiv`: chain-homotopy equivalence `C_*(K) ≃ C_*^C(K)`.

## Main results

* `exists_closed_vpath_iff_transGen`: equivalence between list-based alternating closed V-paths
  (`main.tex:497-500`) and `Relation.TransGen (VStep V.matchRel) τ τ`.
* `criticalBoundary_single_apply_eq_vpath_sum`: explicit alternating V-path expansion of `∂^C`
  (`main.tex:509`).
* `morseHomologyIso`: `H_k(K; R) ≅ H_k(K^C; R)` for every degree `k` and ring `R`
  (`main.tex:521`).
* `DiscreteMorseMatching.ofIsFreePair`: elementary collapses (`TauCeti`'s `IsFreePair`) induce
  valid 1-pair discrete Morse matchings (`main.tex:423`).
-/

public section

noncomputable section

open CategoryTheory Module Finsupp
open scoped BigOperators

namespace Papers.arxiv_2508_14429

universe u v

variable {ι : Type u}

/-! ### Faces, Codimension-1 Incidence, and Discrete Morse Matchings -/

/-- The dimension `dim σ = |σ| - 1` of a bundled face `σ` of `K`. -/
abbrev faceDim {K : AbstractSimplicialComplex ι} (σ : TauCeti.SetLike.Face K) : ℕ :=
  σ.1.card - 1

/-- Every face of `K` has positive cardinality, so `|σ| = faceDim σ + 1`. -/
theorem card_eq_faceDim_add_one {K : AbstractSimplicialComplex ι} (σ : TauCeti.SetLike.Face K) :
    σ.1.card = faceDim σ + 1 := by
  have hne : σ.1.Nonempty := (K.isRelLowerSet_faces σ.2).1
  have hpos : 0 < σ.1.card := Finset.card_pos.mpr hne
  dsimp [faceDim]
  omega

/-- `τ` is a codimension-1 face of `σ` (`τ ≺ σ`) when `τ ⊆ σ` and `|σ| = |τ| + 1`
(`main.tex:501`). -/
abbrev IsCodimOneFace {K : AbstractSimplicialComplex ι}
    (τ σ : TauCeti.SetLike.Face K) : Prop :=
  τ.1 ⊆ σ.1 ∧ σ.1.card = τ.1.card + 1

/-- Codimension-1 face relation increases dimension by `1`. -/
theorem IsCodimOneFace.faceDim_eq {K : AbstractSimplicialComplex ι}
    {τ σ : TauCeti.SetLike.Face K} (h : IsCodimOneFace τ σ) :
    faceDim σ = faceDim τ + 1 := by
  have hτ := card_eq_faceDim_add_one τ
  have hσ := card_eq_faceDim_add_one σ
  have := h.2
  omega

/-- A single step `τ₀ ≺ σ ≻ τ₁` (`τ₁ ≠ τ₀`) of a gradient V-path induced by a matching relation
`matchRel` (`main.tex:497-500`). -/
abbrev VStep {K : AbstractSimplicialComplex ι}
    (matchRel : TauCeti.SetLike.Face K → TauCeti.SetLike.Face K → Prop)
    (τ₀ τ₁ : TauCeti.SetLike.Face K) : Prop :=
  ∃ σ, matchRel τ₀ σ ∧ IsCodimOneFace τ₁ σ ∧ τ₁ ≠ τ₀

/-- A **discrete Morse matching** `V` on an abstract simplicial complex `K` (`main.tex:493-501`):
a set of codimension-1 pairs `(τ, σ)` such that every simplex appears in at most one pair and
the induced gradient graph has no closed V-paths. -/
@[ext]
structure DiscreteMorseMatching (K : AbstractSimplicialComplex ι) where
  /-- The set of matched codimension-1 pairs `(τ, σ) ∈ V`. -/
  pairs : Set (TauCeti.SetLike.Face K × TauCeti.SetLike.Face K)
  /-- Every matched pair `(τ, σ)` satisfies `τ ≺ σ`. -/
  codim_one : ∀ {τ σ}, (τ, σ) ∈ pairs → IsCodimOneFace τ σ
  /-- Each simplex appears as the lower face of at most one pair. -/
  unique_upper : ∀ {τ σ₁ σ₂}, (τ, σ₁) ∈ pairs → (τ, σ₂) ∈ pairs → σ₁ = σ₂
  /-- Each simplex appears as the upper face of at most one pair. -/
  unique_lower : ∀ {τ₁ τ₂ σ}, (τ₁, σ) ∈ pairs → (τ₂, σ) ∈ pairs → τ₁ = τ₂
  /-- No simplex appears as both an upper face and a lower face. -/
  disjoint_lower_upper : ∀ {τ σ ω}, (τ, σ) ∈ pairs → (σ, ω) ∉ pairs
  /-- Acyclicity: there is no closed V-path of positive length. -/
  acyclic : ∀ τ, ¬ Relation.TransGen (VStep fun a b => (a, b) ∈ pairs) τ τ

/-- Convenience predicate `V.matchRel τ σ` denoting `(τ, σ) ∈ V.pairs`. -/
abbrev DiscreteMorseMatching.matchRel {K : AbstractSimplicialComplex ι}
    (V : DiscreteMorseMatching K) (τ σ : TauCeti.SetLike.Face K) : Prop :=
  (τ, σ) ∈ V.pairs

/-- Every simplex appears in at most one pair of a `DiscreteMorseMatching`: any two pairs sharing
a lower or upper element coincide (`main.tex:497`). -/
theorem DiscreteMorseMatching.eq_of_shared_face {K : AbstractSimplicialComplex ι}
    (V : DiscreteMorseMatching K) {τ₁ σ₁ τ₂ σ₂ : TauCeti.SetLike.Face K}
    (h₁ : V.matchRel τ₁ σ₁) (h₂ : V.matchRel τ₂ σ₂)
    (hshared : τ₁ = τ₂ ∨ τ₁ = σ₂ ∨ σ₁ = τ₂ ∨ σ₁ = σ₂) :
    τ₁ = τ₂ ∧ σ₁ = σ₂ := by
  rcases hshared with rfl | rfl | rfl | rfl
  · exact ⟨rfl, V.unique_upper h₁ h₂⟩
  · exact (V.disjoint_lower_upper h₂ h₁).elim
  · exact (V.disjoint_lower_upper h₁ h₂).elim
  · exact ⟨V.unique_lower h₁ h₂, rfl⟩

/-- Explicit list representation of a nontrivial closed alternating V-path
`τ₀ ≺ σ₀ ≻ τ₁ ≺ σ₁ ≻ ⋯ ≺ σ_{m-1} ≻ τ_m = τ₀` (`main.tex:497-500`). -/
def IsClosedVPath {K : AbstractSimplicialComplex ι}
    (matchRel : TauCeti.SetLike.Face K → TauCeti.SetLike.Face K → Prop)
    (τs : List (TauCeti.SetLike.Face K)) : Prop :=
  ∃ (h : 1 < τs.length),
    τs[0]'(by omega) = τs[τs.length - 1]'(by omega) ∧
    ∀ (i : ℕ) (hi : i + 1 < τs.length),
      VStep matchRel (τs[i]'(by omega)) (τs[i + 1]'hi)

/-- Existence of a closed alternating V-path in the list sense is equivalent to a cycle in the
transitive closure `Relation.TransGen (VStep matchRel)` (`main.tex:497-500`). -/
theorem exists_closed_vpath_iff_transGen {K : AbstractSimplicialComplex ι}
    (matchRel : TauCeti.SetLike.Face K → TauCeti.SetLike.Face K → Prop) :
    (∃ τs, IsClosedVPath matchRel τs) ↔ ∃ τ, Relation.TransGen (VStep matchRel) τ τ := by
  constructor
  · rintro ⟨τs, hlen, hend, hsteps⟩
    have hreach : ∀ k (hk : k < τs.length), 0 < k →
        Relation.TransGen (VStep matchRel) (τs[0]'(by omega)) (τs[k]'hk) := by
      intro k
      induction k with
      | zero => intro _ h0; omega
      | succ m ih =>
        intro hm _
        cases m with
        | zero =>
          exact Relation.TransGen.single (hsteps 0 hm)
        | succ n =>
          have hprev := ih (by omega) (by omega)
          exact Relation.TransGen.tail hprev (hsteps (n + 1) hm)
    have hlast := hreach (τs.length - 1) (by omega) (by omega)
    rw [← hend] at hlast
    exact ⟨τs[0]'(by omega), hlast⟩
  · rintro ⟨τ, hcycle⟩
    have hbuild : ∀ {a b : TauCeti.SetLike.Face K},
        Relation.TransGen (VStep matchRel) a b →
        ∃ l : List (TauCeti.SetLike.Face K),
          ∃ (hl : 1 < l.length),
            l[0]'(by omega) = a ∧ l[l.length - 1]'(by omega) = b ∧
            ∀ (i : ℕ) (hi : i + 1 < l.length),
              VStep matchRel (l[i]'(by omega)) (l[i + 1]'hi) := by
      intro a b hab
      induction hab with
      | @single b' h =>
        refine ⟨[a, b'], by simp, rfl, by simp, fun i hi => ?_⟩
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0
        exact h
      | @tail b c _ hbc ih =>
        obtain ⟨l, hl, h0, hlast, hst⟩ := ih
        refine ⟨l ++ [c], by simp; omega, ?_, ?_, ?_⟩
        · rw [List.getElem_append_left (by omega)]
          exact h0
        · simp
        · intro i hi
          have hlen' : (l ++ [c]).length = l.length + 1 := by simp
          by_cases hlt : i + 1 < l.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
            exact hst i hlt
          · have hieq : i = l.length - 1 := by omega
            have hi1eq : i + 1 = l.length := by omega
            rw [List.getElem_append_left (by omega)]
            simp only [hi1eq, List.getElem_append_right (le_refl l.length), Nat.sub_self,
              List.getElem_singleton]
            simpa [hieq, hlast] using hbc
    obtain ⟨l, hl, h0, hlast, hst⟩ := hbuild hcycle
    exact ⟨l, hl, h0.trans hlast.symm, hst⟩

/-- The empty discrete Morse matching (every simplex is critical). -/
def DiscreteMorseMatching.empty (K : AbstractSimplicialComplex ι) : DiscreteMorseMatching K where
  pairs := ∅
  codim_one h := h.elim
  unique_upper h := h.elim
  unique_lower h := h.elim
  disjoint_lower_upper h := h.elim
  acyclic _ h := by
    cases h with
    | single hs => exact hs.choose_spec.1.elim
    | tail _ hs => exact hs.choose_spec.1.elim

/-- Any elementary collapse pair (`TauCeti`'s `IsFreePair`) induces a valid 1-pair discrete Morse
matching (`main.tex:423`). -/
def DiscreteMorseMatching.ofIsFreePair {K : AbstractSimplicialComplex ι}
    {σ τ : Finset ι}
    (hfree : PreAbstractSimplicialComplex.IsFreePair K.toPreAbstractSimplicialComplex σ τ) :
    DiscreteMorseMatching K where
  pairs := {p | p.1.1 = σ ∧ p.2.1 = τ}
  codim_one := by
    classical
    rintro a b ⟨ha, hb⟩
    refine ⟨?_, ?_⟩
    · rw [ha, hb]; exact hfree.lower_ssubset_upper.subset
    · have hss := hfree.lower_ssubset_upper
      obtain ⟨v, hvτ, hvσ⟩ := Finset.exists_of_ssubset hss
      have hsub : insert v σ ⊆ τ := Finset.insert_subset hvτ hss.subset
      have hlt : σ < insert v σ := Finset.ssubset_insert hvσ
      rcases lt_or_eq_of_le hsub with hlt' | heq
      · exact (hfree.covBy.2 hlt hlt').elim
      · rw [ha, hb, ← heq, Finset.card_insert_of_notMem hvσ]
  unique_upper := by
    rintro a b₁ b₂ ⟨_, hb₁⟩ ⟨_, hb₂⟩
    exact Subtype.ext (hb₁.trans hb₂.symm)
  unique_lower := by
    rintro a₁ a₂ b ⟨ha₁, _⟩ ⟨ha₂, _⟩
    exact Subtype.ext (ha₁.trans ha₂.symm)
  disjoint_lower_upper := by
    rintro a b c ⟨_, hb⟩ ⟨hb', _⟩
    exact hfree.lower_ssubset_upper.ne (hb'.symm.trans hb)
  acyclic a h := by
    have hhead : ∀ {x y : TauCeti.SetLike.Face K},
        Relation.TransGen (VStep (fun a b => a.1 = σ ∧ b.1 = τ)) x y → x.1 = σ := by
      intro x y hxy
      induction hxy with
      | single hs => exact hs.choose_spec.1.1
      | tail _ _ ih => exact ih
    have htail : a.1 ≠ σ := by
      cases h with
      | single hs =>
        obtain ⟨_, ⟨ha, _⟩, _, hne⟩ := hs
        exact fun h' => hne (Subtype.ext (h'.trans ha.symm))
      | tail _ hs =>
        obtain ⟨_, ⟨hc, _⟩, _, hne⟩ := hs
        exact fun h' => hne (Subtype.ext (h'.trans hc.symm))
    exact htail (hhead h)

/-! ### Critical Simplices and Critical Chain Groups (`main.tex:503-518`) -/

/-- A face `s` of `K` is **critical** for a discrete Morse matching `V` if it belongs to no pair
of `V` (`main.tex:503`). -/
abbrev IsCritical {K : AbstractSimplicialComplex ι}
    (V : DiscreteMorseMatching K) (s : TauCeti.SetLike.Face K) : Prop :=
  (∀ σ, ¬ V.matchRel s σ) ∧ (∀ τ, ¬ V.matchRel τ s)

/-- The subtype of all critical faces of `K` under `V`. -/
abbrev CriticalFace (K : AbstractSimplicialComplex ι) (V : DiscreteMorseMatching K) :=
  {s : TauCeti.SetLike.Face K // IsCritical V s}

/-- The subtype of critical `k`-simplices `S_k^C ⊆ K_k` (`main.tex:503`). -/
abbrev CriticalCell (K : AbstractSimplicialComplex ι) (V : DiscreteMorseMatching K) (k : ℕ) :=
  {c : AbstractSimplicialComplex.RealizationCell K k // IsCritical V c.1}

/-- The `k`-th critical chain group `C_k^C(K; R) = span_R(S_k^C)` (`main.tex:505`). -/
abbrev CriticalChain (K : AbstractSimplicialComplex ι) (V : DiscreteMorseMatching K)
    (R : Type v) [Semiring R] (k : ℕ) :=
  CriticalCell K V k →₀ R

/-- The number `n_k^C = |S_k^C|` of critical `k`-simplices (`main.tex:491`, `main.tex:525`). -/
def criticalSimplexCount (K : AbstractSimplicialComplex ι)
    (V : DiscreteMorseMatching K) (k : ℕ) : ℕ :=
  Nat.card (CriticalCell K V k)

/-- `criticalSimplexCount K V k` equals `Fintype.card (CriticalCell K V k)`. -/
theorem criticalSimplexCount_eq_card (K : AbstractSimplicialComplex ι)
    (V : DiscreteMorseMatching K) (k : ℕ) [Fintype (CriticalCell K V k)] :
    criticalSimplexCount K V k = Fintype.card (CriticalCell K V k) := by
  rw [criticalSimplexCount, Nat.card_eq_fintype_card]

/-- The dimension of `C_k^C(K; F)` equals `n_k^C`. -/
theorem finrank_criticalChain [Finite ι] (K : AbstractSimplicialComplex ι)
    (V : DiscreteMorseMatching K) (F : Type v) [Field F] (k : ℕ) :
    Module.finrank F (CriticalChain K V F k) = criticalSimplexCount K V k := by
  have : Fintype (CriticalCell K V k) := Fintype.ofFinite _
  rw [criticalSimplexCount, Nat.card_eq_fintype_card]
  exact Module.finrank_eq_card_basis Finsupp.basisSingleOne

/-- Every finitely supported function expands as a finite linear combination of `single x 1`. -/
private theorem finsupp_eq_sum_single {α : Type*} {R : Type v} [Semiring R] (x : α →₀ R) :
    x = ∑ s ∈ x.support, x s • Finsupp.single s (1 : R) := by
  conv_lhs => rw [← Finsupp.sum_single x]
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

/-! ### Total Chain Module, Incidence Signs, and Base Contraction -/

/-- The total simplicial chain module `⨁_k C_k(K; R) ≅ (Face K →₀ R)`. -/
abbrev TotalChain (K : AbstractSimplicialComplex ι) (R : Type v) [Semiring R] :=
  TauCeti.SetLike.Face K →₀ R

/-- The total critical chain module `K^C = ⨁_k C_k^C(K; R) ≅ (CriticalFace K V →₀ R)`
(`main.tex:509`). -/
abbrev CriticalTotalChain (K : AbstractSimplicialComplex ι) (V : DiscreteMorseMatching K)
    (R : Type v) [Semiring R] :=
  CriticalFace K V →₀ R

/-- Convert a bundled face `σ` of dimension `k` into a `RealizationCell K k`. -/
private def faceToCell {K : AbstractSimplicialComplex ι} (σ : TauCeti.SetLike.Face K) :
    AbstractSimplicialComplex.RealizationCell K (faceDim σ) :=
  ⟨σ, card_eq_faceDim_add_one σ⟩

/-- The oriented incidence coefficient `⟨∂σ, τ⟩ ∈ {-1, 0, +1} ⊆ R` between two faces of `K`. -/
def incidenceSign [LinearOrder ι] {K : AbstractSimplicialComplex ι} (R : Type v) [Ring R]
    (σ τ : TauCeti.SetLike.Face K) : R :=
  if h : σ.1.card = τ.1.card + 1 then
    let σ' : AbstractSimplicialComplex.RealizationCell K (faceDim τ + 1) :=
      ⟨σ, by have := card_eq_faceDim_add_one τ; omega⟩
    let τ' : AbstractSimplicialComplex.RealizationCell K (faceDim τ) := faceToCell τ
    TauCeti.OrderedSimplicialChain.boundaryCell R σ' τ'
  else
    0

/-- On bundled `RealizationCell`s of adjacent degrees, `incidenceSign` coincides with
`TauCeti.OrderedSimplicialChain.boundaryCell`. -/
theorem incidenceSign_eq_boundaryCell [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    (R : Type v) [Ring R] {k : ℕ}
    (σ : AbstractSimplicialComplex.RealizationCell K (k + 1))
    (τ : AbstractSimplicialComplex.RealizationCell K k) :
    incidenceSign R σ.1 τ.1 = TauCeti.OrderedSimplicialChain.boundaryCell R σ τ := by
  have hcard : σ.1.1.card = τ.1.1.card + 1 := by rw [σ.2, τ.2]
  have hdim : faceDim τ.1 = k := by simp [faceDim, τ.2]
  simp only [incidenceSign, hcard, ↓reduceDIte]
  have hgen : ∀ {m : ℕ} (_ : faceDim τ.1 = m)
      (a : AbstractSimplicialComplex.RealizationCell K (m + 1))
      (b : AbstractSimplicialComplex.RealizationCell K m),
      a.1 = σ.1 → b.1 = τ.1 →
      TauCeti.OrderedSimplicialChain.boundaryCell R
        ⟨σ.1, by have := card_eq_faceDim_add_one τ.1; omega⟩ (faceToCell τ.1) =
        TauCeti.OrderedSimplicialChain.boundaryCell R a b := by
    rintro m rfl a b ha hb
    have ha' : (⟨σ.1, by have := card_eq_faceDim_add_one τ.1; omega⟩ :
        AbstractSimplicialComplex.RealizationCell K (faceDim τ.1 + 1)) = a := Subtype.ext ha.symm
    have hb' : faceToCell τ.1 = b := Subtype.ext hb.symm
    rw [ha', hb']
  exact hgen hdim σ τ rfl rfl

/-- When `τ` is a codimension-1 face of `σ`, `incidenceSign R σ τ` is `±1`, hence self-inverse:
`incidenceSign R σ τ * incidenceSign R σ τ = 1`. -/
theorem incidenceSign_mul_self [LinearOrder ι] {K : AbstractSimplicialComplex ι} (R : Type v)
    [Ring R] {τ σ : TauCeti.SetLike.Face K} (h : IsCodimOneFace τ σ) :
    incidenceSign R σ τ * incidenceSign R σ τ = 1 := by
  let σ' : AbstractSimplicialComplex.RealizationCell K (faceDim τ + 1) :=
    ⟨σ, by have := card_eq_faceDim_add_one τ; have := h.2; omega⟩
  let τ' : AbstractSimplicialComplex.RealizationCell K (faceDim τ) := faceToCell τ
  change incidenceSign R σ'.1 τ'.1 * incidenceSign R σ'.1 τ'.1 = 1
  rw [incidenceSign_eq_boundaryCell R σ' τ']
  obtain ⟨j, hj⟩ := (σ'.exists_face_eq_iff_subset τ').mpr h.1
  rw [← hj, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]
  have hsq : (-1 : R) ^ 2 = 1 := by simp [sq]
  rw [← pow_add, ← two_mul, pow_mul, hsq, one_pow]

/-- `incidenceSign R σ τ = 0` whenever `τ` is not a codimension-1 face of `σ`. -/
theorem incidenceSign_eq_zero_of_not_codimOne [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    (R : Type v) [Ring R] {τ σ : TauCeti.SetLike.Face K} (h : ¬ IsCodimOneFace τ σ) :
    incidenceSign R σ τ = 0 := by
  by_cases hcard : σ.1.card = τ.1.card + 1
  · simp only [incidenceSign, hcard, ↓reduceDIte]
    have hnot : ¬ τ.1 ⊆ σ.1 := fun hsub => h ⟨hsub, hcard⟩
    exact TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset R
      ⟨σ, by have := card_eq_faceDim_add_one τ; omega⟩ (faceToCell τ) hnot
  · simp only [incidenceSign, hcard, ↓reduceDIte]

/-- Embed `OrderedSimplicialChain K R k` into `TotalChain K R`. -/
private def totalDegIncl (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] (k : ℕ) :
    TauCeti.OrderedSimplicialChain K R k →ₗ[R] TotalChain K R :=
  Finsupp.lmapDomain R R Subtype.val

/-- Project `TotalChain K R` onto degree `k`. -/
private def totalDegProj (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] (k : ℕ) :
    TotalChain K R →ₗ[R] TauCeti.OrderedSimplicialChain K R k :=
  Finsupp.linearCombination R fun s =>
    if h : s.1.card = k + 1 then Finsupp.single ⟨s, h⟩ 1 else 0

private theorem totalDegIncl_single (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    {k : ℕ} (c : AbstractSimplicialComplex.RealizationCell K k) (a : R) :
    totalDegIncl K R k (Finsupp.single c a) = Finsupp.single c.1 a := by
  simp [totalDegIncl, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

private theorem totalDegProj_single_of_card (K : AbstractSimplicialComplex ι) (R : Type v)
    [Ring R] {k : ℕ} (s : TauCeti.SetLike.Face K) (h : s.1.card = k + 1) :
    totalDegProj K R k (Finsupp.single s 1) = Finsupp.single ⟨s, h⟩ 1 := by
  simp [totalDegProj, h]

private theorem totalDegProj_single_of_ne (K : AbstractSimplicialComplex ι) (R : Type v)
    [Ring R] {k : ℕ} (s : TauCeti.SetLike.Face K) (h : s.1.card ≠ k + 1) :
    totalDegProj K R k (Finsupp.single s 1) = 0 := by
  simp [totalDegProj, h]

private theorem totalDegProj_comp_totalDegIncl (K : AbstractSimplicialComplex ι) (R : Type v)
    [Ring R] (k : ℕ) :
    totalDegProj K R k ∘ₗ totalDegIncl K R k = LinearMap.id := by
  refine Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_
  simp [totalDegIncl_single, totalDegProj_single_of_card K R c.1 c.2]

/-- The total simplicial boundary operator `∂ : TotalChain K R →ₗ[R] TotalChain K R`. -/
def totalBoundary [LinearOrder ι] (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] :
    Module.End R (TotalChain K R) :=
  Finsupp.linearCombination R fun σ =>
    match h : faceDim σ with
    | 0 => 0
    | k + 1 =>
      let c : AbstractSimplicialComplex.RealizationCell K (k + 1) :=
        ⟨σ, by have := card_eq_faceDim_add_one σ; omega⟩
      totalDegIncl K R k (TauCeti.OrderedSimplicialChain.boundaryCell R c)

private theorem totalBoundary_single_zero [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] (σ : TauCeti.SetLike.Face K) (h : faceDim σ = 0) :
    totalBoundary K R (Finsupp.single σ 1) = 0 := by
  unfold totalBoundary; rw [Finsupp.linearCombination_single, one_smul]
  split
  · rfl
  · rename_i heq; omega

private theorem totalBoundary_totalDegIncl_zero [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] :
    totalBoundary K R ∘ₗ totalDegIncl K R 0 = 0 := by
  refine Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
    totalDegIncl_single]
  exact totalBoundary_single_zero K R c.1 (by dsimp [faceDim]; have := c.2; omega)

private theorem totalBoundary_comp_totalDegIncl_succ [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] (k : ℕ) :
    totalBoundary K R ∘ₗ totalDegIncl K R (k + 1) =
      totalDegIncl K R k ∘ₗ TauCeti.OrderedSimplicialChain.boundary (K := K) R k := by
  refine Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, totalDegIncl_single,
    TauCeti.OrderedSimplicialChain.boundary_single_one]
  have hdim : faceDim c.1 = k + 1 := by dsimp [faceDim]; have := c.2; omega
  rw [totalBoundary, Finsupp.linearCombination_single, one_smul]
  generalize_proofs hp
  split
  · rename_i heq; omega
  · rename_i m heq
    have hm : m = k := by omega
    subst hm; rfl

/-- Matrix entry of `totalBoundary` on basis elements: `(∂ σ) τ = incidenceSign R σ τ`. -/
theorem totalBoundary_single_apply [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] (σ τ : TauCeti.SetLike.Face K) :
    totalBoundary K R (Finsupp.single σ 1) τ = incidenceSign R σ τ := by
  classical
  cases hdim : faceDim σ with
  | zero =>
    rw [totalBoundary_single_zero K R σ hdim, Finsupp.zero_apply]
    exact (incidenceSign_eq_zero_of_not_codimOne R fun h => by have := h.faceDim_eq; omega).symm
  | succ k =>
    let c : AbstractSimplicialComplex.RealizationCell K (k + 1) :=
      ⟨σ, by have := card_eq_faceDim_add_one σ; omega⟩
    have hcomp := LinearMap.congr_fun (totalBoundary_comp_totalDegIncl_succ K R k)
      (Finsupp.single c 1)
    simp only [LinearMap.coe_comp, Function.comp_apply, totalDegIncl_single,
      TauCeti.OrderedSimplicialChain.boundary_single_one] at hcomp
    rw [hcomp]
    by_cases hcard : σ.1.card = τ.1.card + 1
    · have hτcard : τ.1.card = k + 1 := by have := card_eq_faceDim_add_one σ; omega
      let τ' : AbstractSimplicialComplex.RealizationCell K k := ⟨τ, hτcard⟩
      change totalDegIncl K R k (TauCeti.OrderedSimplicialChain.boundaryCell R c) τ'.1 =
        incidenceSign R c.1 τ'.1
      rw [incidenceSign_eq_boundaryCell R c τ']
      simp [totalDegIncl, Finsupp.lmapDomain_apply]
    · simp only [incidenceSign, hcard, ↓reduceDIte]
      change (Finsupp.mapDomain Subtype.val
        (TauCeti.OrderedSimplicialChain.boundaryCell R c)) τ = 0
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨d, hd⟩
      have := d.2; have := card_eq_faceDim_add_one σ; rw [hd] at *; omega

/-- The total simplicial boundary squares to zero: `∂ ∘ ∂ = 0`. -/
theorem totalBoundary_comp_totalBoundary [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] :
    totalBoundary K R ∘ₗ totalBoundary K R = 0 := by
  refine Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
  cases hdim : faceDim σ with
  | zero =>
    rw [totalBoundary_single_zero K R σ hdim, map_zero]
  | succ k =>
    let c : AbstractSimplicialComplex.RealizationCell K (k + 1) :=
      ⟨σ, by have := card_eq_faceDim_add_one σ; omega⟩
    have h1 := LinearMap.congr_fun (totalBoundary_comp_totalDegIncl_succ K R k) (Finsupp.single c 1)
    simp only [LinearMap.coe_comp, Function.comp_apply, totalDegIncl_single] at h1
    change totalBoundary K R (totalBoundary K R (Finsupp.single c.1 1)) = 0
    rw [h1]
    cases k with
    | zero =>
      exact LinearMap.congr_fun (totalBoundary_totalDegIncl_zero K R) _
    | succ m =>
      have h2 := LinearMap.congr_fun (totalBoundary_comp_totalDegIncl_succ K R m)
        (TauCeti.OrderedSimplicialChain.boundary R (m + 1) (Finsupp.single c 1))
      simp only [LinearMap.coe_comp, Function.comp_apply] at h2
      rw [h2]
      have hbb := LinearMap.congr_fun
        (TauCeti.OrderedSimplicialChain.boundary_boundary (K := K) R m) (Finsupp.single c 1)
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply] at hbb
      rw [hbb, map_zero]

/-! ### Unperturbed Contraction and Basic Perturbation Construction -/

section Perturbation

variable [LinearOrder ι] (K : AbstractSimplicialComplex ι) (V : DiscreteMorseMatching K)
  (R : Type v) [Ring R]

/-- The matched-pair differential `d₀`: maps each matched upper simplex `σ` to `ε(σ, τ) · τ`,
and vanishes on lower and critical simplices. -/
def morseD0 : Module.End R (TotalChain K R) :=
  let _ := Classical.decPred fun s : TauCeti.SetLike.Face K => ∃ τ, V.matchRel τ s
  Finsupp.linearCombination R fun s =>
    if h : ∃ τ, V.matchRel τ s then
      let τ := Classical.choose h
      incidenceSign R s τ • Finsupp.single τ 1
    else
      0

/-- The base contracting homotopy `h₀`: maps each matched lower simplex `τ` to `ε(σ, τ) · σ`,
and vanishes on upper and critical simplices. -/
def morseH0 : Module.End R (TotalChain K R) :=
  let _ := Classical.decPred fun s : TauCeti.SetLike.Face K => ∃ σ, V.matchRel s σ
  Finsupp.linearCombination R fun s =>
    if h : ∃ σ, V.matchRel s σ then
      let σ := Classical.choose h
      incidenceSign R σ s • Finsupp.single σ 1
    else
      0

/-- Canonical inclusion of critical total chains into total chains. -/
private def morseIncl0 : CriticalTotalChain K V R →ₗ[R] TotalChain K R :=
  Finsupp.lmapDomain R R Subtype.val

/-- Canonical projection of total chains onto critical total chains. -/
private def morseProj0 : TotalChain K R →ₗ[R] CriticalTotalChain K V R :=
  let _ := Classical.decPred (IsCritical V)
  Finsupp.linearCombination R fun s =>
    if hs : IsCritical V s then Finsupp.single ⟨s, hs⟩ 1 else 0

/-- Value of `morseD0` on a matched upper simplex `σ`. -/
theorem morseD0_single_of_match {τ σ : TauCeti.SetLike.Face K} (h : V.matchRel τ σ) :
    morseD0 K V R (Finsupp.single σ 1) = incidenceSign R σ τ • Finsupp.single τ 1 := by
  unfold morseD0; rw [Finsupp.linearCombination_single, one_smul]; dsimp only
  split_ifs with hex
  · rw [V.unique_lower (Classical.choose_spec hex) h]
  · exact (hex ⟨τ, h⟩).elim

/-- `morseD0` vanishes on any simplex not appearing as an upper face of `V`. -/
theorem morseD0_single_of_not_upper {s : TauCeti.SetLike.Face K} (h : ∀ τ, ¬ V.matchRel τ s) :
    morseD0 K V R (Finsupp.single s 1) = 0 := by
  unfold morseD0; rw [Finsupp.linearCombination_single, one_smul]; dsimp only
  split_ifs with hex
  · obtain ⟨τ, hτ⟩ := hex; exact (h τ hτ).elim
  · rfl

/-- Value of `morseH0` on a matched lower simplex `τ`. -/
theorem morseH0_single_of_match {τ σ : TauCeti.SetLike.Face K} (h : V.matchRel τ σ) :
    morseH0 K V R (Finsupp.single τ 1) = incidenceSign R σ τ • Finsupp.single σ 1 := by
  unfold morseH0; rw [Finsupp.linearCombination_single, one_smul]; dsimp only
  split_ifs with hex
  · rw [V.unique_upper (Classical.choose_spec hex) h]
  · exact (hex ⟨σ, h⟩).elim

/-- `morseH0` vanishes on any simplex not appearing as a lower face of `V`. -/
theorem morseH0_single_of_not_lower {s : TauCeti.SetLike.Face K} (h : ∀ σ, ¬ V.matchRel s σ) :
    morseH0 K V R (Finsupp.single s 1) = 0 := by
  unfold morseH0; rw [Finsupp.linearCombination_single, one_smul]; dsimp only
  split_ifs with hex
  · obtain ⟨σ, hσ⟩ := hex; exact (h σ hσ).elim
  · rfl

omit [LinearOrder ι] in
private theorem morseIncl0_single (c : CriticalFace K V) :
    morseIncl0 K V R (Finsupp.single c 1) = Finsupp.single c.1 1 := by
  simp [morseIncl0, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

omit [LinearOrder ι] in
private theorem morseProj0_single_of_critical {s : TauCeti.SetLike.Face K} (hs : IsCritical V s) :
    morseProj0 K V R (Finsupp.single s 1) = Finsupp.single ⟨s, hs⟩ 1 := by
  unfold morseProj0; rw [Finsupp.linearCombination_single, one_smul]; split_ifs; rfl

omit [LinearOrder ι] in
private theorem morseProj0_single_of_not_critical {s : TauCeti.SetLike.Face K}
    (hs : ¬ IsCritical V s) :
    morseProj0 K V R (Finsupp.single s 1) = 0 := by
  unfold morseProj0; rw [Finsupp.linearCombination_single, one_smul]; split_ifs; rfl

private theorem morseD0_comp_morseD0 : morseD0 K V R ∘ₗ morseD0 K V R = 0 := by
  classical
  refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
  by_cases hu : ∃ τ, V.matchRel τ s
  · obtain ⟨τ, hτ⟩ := hu
    rw [morseD0_single_of_match K V R hτ, map_smul,
      morseD0_single_of_not_upper K V R (fun ω hω => V.disjoint_lower_upper hω hτ), smul_zero]
  · rw [morseD0_single_of_not_upper K V R (fun τ hτ => hu ⟨τ, hτ⟩), map_zero]

/-- The unperturbed `TauCeti.LinearSpecialContraction` collapsing matched pairs under `d₀`. -/
private def morseBaseContraction :
    TauCeti.LinearSpecialContraction (morseD0 K V R) (0 : Module.End R (CriticalTotalChain K V R))
    where
  incl := morseIncl0 K V R
  proj := morseProj0 K V R
  homotopy := morseH0 K V R
  dM_comp_incl := by
    refine Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
      map_zero, morseIncl0_single]
    exact morseD0_single_of_not_upper K V R c.2.2
  proj_comp_dM := by
    classical
    refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
    by_cases hu : ∃ τ, V.matchRel τ s
    · obtain ⟨τ, hτ⟩ := hu
      rw [morseD0_single_of_match K V R hτ, map_smul,
        morseProj0_single_of_not_critical K V R (fun hc => hc.1 s hτ), smul_zero]
    · rw [morseD0_single_of_not_upper K V R (fun τ hτ => hu ⟨τ, hτ⟩), map_zero]
  proj_comp_incl := by
    refine Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply,
      morseIncl0_single, morseProj0_single_of_critical K V R c.2]
  dM_comp_homotopy_add_homotopy_comp_dM := by
    classical
    refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
    simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      LinearMap.sub_apply, LinearMap.id_apply]
    by_cases hl : ∃ σ, V.matchRel s σ
    · obtain ⟨σ, hσ⟩ := hl
      have hnotu : ∀ τ, ¬ V.matchRel τ s := fun τ hτ => V.disjoint_lower_upper hτ hσ
      have hnotc : ¬ IsCritical V s := fun hc => hc.1 σ hσ
      rw [morseH0_single_of_match K V R hσ, map_smul, morseD0_single_of_match K V R hσ,
        morseD0_single_of_not_upper K V R hnotu, map_zero, add_zero,
        morseProj0_single_of_not_critical K V R hnotc, map_zero, sub_zero, smul_smul,
        incidenceSign_mul_self R (V.codim_one hσ), one_smul]
    · by_cases hu : ∃ τ, V.matchRel τ s
      · obtain ⟨τ, hτ⟩ := hu
        have hnotl : ∀ σ, ¬ V.matchRel s σ := fun σ hσ => hl ⟨σ, hσ⟩
        have hnotc : ¬ IsCritical V s := fun hc => hc.2 τ hτ
        rw [morseH0_single_of_not_lower K V R hnotl, map_zero, zero_add,
          morseD0_single_of_match K V R hτ, map_smul, morseH0_single_of_match K V R hτ,
          morseProj0_single_of_not_critical K V R hnotc, map_zero, sub_zero, smul_smul,
          incidenceSign_mul_self R (V.codim_one hτ), one_smul]
      · have hcrit : IsCritical V s := ⟨fun σ hσ => hl ⟨σ, hσ⟩, fun τ hτ => hu ⟨τ, hτ⟩⟩
        rw [morseH0_single_of_not_lower K V R hcrit.1, map_zero,
          morseD0_single_of_not_upper K V R hcrit.2, map_zero, add_zero,
          morseProj0_single_of_critical K V R hcrit, morseIncl0_single, sub_self]
  homotopy_comp_incl := by
    refine Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
      morseIncl0_single]
    exact morseH0_single_of_not_lower K V R c.2.1
  proj_comp_homotopy := by
    classical
    refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
    by_cases hl : ∃ σ, V.matchRel s σ
    · obtain ⟨σ, hσ⟩ := hl
      rw [morseH0_single_of_match K V R hσ, map_smul,
        morseProj0_single_of_not_critical K V R (fun hc => hc.2 s hσ), smul_zero]
    · rw [morseH0_single_of_not_lower K V R (fun σ hσ => hl ⟨σ, hσ⟩), map_zero]
  homotopy_comp_homotopy := by
    classical
    refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
    by_cases hl : ∃ σ, V.matchRel s σ
    · obtain ⟨σ, hσ⟩ := hl
      rw [morseH0_single_of_match K V R hσ, map_smul,
        morseH0_single_of_not_lower K V R (fun ω hω => V.disjoint_lower_upper hσ hω), smul_zero]
    · rw [morseH0_single_of_not_lower K V R (fun σ hσ => hl ⟨σ, hσ⟩), map_zero]

/-- The perturbation `δ = ∂ - d₀` on the total chain module. -/
def morseDelta : Module.End R (TotalChain K R) :=
  totalBoundary K R - morseD0 K V R

/-- Pointwise evaluation of the perturbation `δ = ∂ - d₀`. -/
theorem morseDelta_apply (x : TotalChain K R) :
    morseDelta K V R x = totalBoundary K R x - morseD0 K V R x := by
  rfl

private theorem morseD0_add_morseDelta :
    morseD0 K V R + morseDelta K V R = totalBoundary K R :=
  add_sub_cancel (morseD0 K V R) (totalBoundary K R)

private theorem morseDelta_sq :
    (morseD0 K V R + morseDelta K V R) ∘ₗ (morseD0 K V R + morseDelta K V R) =
      morseD0 K V R ∘ₗ morseD0 K V R := by
  rw [morseD0_add_morseDelta, totalBoundary_comp_totalBoundary, morseD0_comp_morseD0]

/-- V-walks of exact length `m` in the gradient graph of `V`. -/
private def VWalk : ℕ → TauCeti.SetLike.Face K → TauCeti.SetLike.Face K → Prop
  | 0, x, y => x = y
  | m + 1, x, z => ∃ y, VStep V.matchRel x y ∧ VWalk m y z

omit [LinearOrder ι] in
private theorem vwalk_exists_path {m : ℕ} {x y : TauCeti.SetLike.Face K}
    (hw : VWalk K V m x y) :
    ∃ f : Fin (m + 1) → TauCeti.SetLike.Face K,
      f 0 = x ∧ f (Fin.last m) = y ∧
      ∀ (i : Fin m), VStep V.matchRel (f i.castSucc) (f i.succ) := by
  induction m generalizing x with
  | zero =>
    rw [VWalk] at hw
    subst hw
    exact ⟨fun _ => x, rfl, rfl, fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨z, hstep, hrest⟩ := hw
    obtain ⟨g, hg0, hglast, hgstep⟩ := ih hrest
    refine ⟨Fin.cons x g, by simp, by simp [hglast], fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [hg0] using hstep
    · simpa using hgstep j

omit [LinearOrder ι] in
private theorem not_vwalk_of_card_le [Finite ι] {m : ℕ}
    (hm : Nat.card (TauCeti.SetLike.Face K) ≤ m) (x y : TauCeti.SetLike.Face K) :
    ¬ VWalk K V m x y := by
  have : Fintype (TauCeti.SetLike.Face K) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hm
  intro hw
  obtain ⟨f, _, _, hf⟩ := vwalk_exists_path K V hw
  have hlt : Fintype.card (TauCeti.SetLike.Face K) < Fintype.card (Fin (m + 1)) := by
    rw [Fintype.card_fin]; omega
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have hreach : ∀ a b : Fin (m + 1), a < b →
      Relation.TransGen (VStep V.matchRel) (f a) (f b) := by
    intro a b hab
    obtain ⟨d, hd⟩ : ∃ d : ℕ, b.1 = a.1 + (d + 1) := ⟨b.1 - a.1 - 1, by omega⟩
    induction d generalizing b with
    | zero =>
      have ha : a.1 < m := by omega
      have hst := hf ⟨a.1, ha⟩
      have hb : (⟨a.1, ha⟩ : Fin m).succ = b := Fin.ext (by simp; omega)
      simpa [hb] using Relation.TransGen.single hst
    | succ d ih =>
      have hmid_lt : a.1 + (d + 1) < m + 1 := by omega
      let mid : Fin (m + 1) := ⟨a.1 + (d + 1), hmid_lt⟩
      have h1 := ih mid (by change a.1 < a.1 + (d + 1); omega) rfl
      have hmid_m : mid.1 < m := by dsimp [mid]; omega
      have hst := hf ⟨mid.1, hmid_m⟩
      have hb : (⟨mid.1, hmid_m⟩ : Fin m).succ = b := Fin.ext (by simp [mid]; omega)
      exact Relation.TransGen.tail h1 (by simpa [hb] using hst)
  rcases lt_or_gt_of_ne hij with hltij | hgtij
  · have hc := hreach i j hltij
    rw [hfeq] at hc
    exact V.acyclic (f j) hc
  · have hc := hreach j i hgtij
    rw [hfeq] at hc
    exact V.acyclic (f j) hc

private theorem morseDelta_mul_morseH0_support (x y : TauCeti.SetLike.Face K)
    (hy : ((morseDelta K V R * morseH0 K V R) (Finsupp.single x 1)) y ≠ 0) :
    VStep V.matchRel x y := by
  classical
  rw [mul_apply_eq_comp] at hy
  by_cases hl : ∃ σ, V.matchRel x σ
  · obtain ⟨σ, hσ⟩ := hl
    rw [morseH0_single_of_match K V R hσ, map_smul, Finsupp.smul_apply, smul_eq_mul] at hy
    have hδne : (morseDelta K V R (Finsupp.single σ 1)) y ≠ 0 := fun h0 => hy (by simp [h0])
    rw [morseDelta, LinearMap.sub_apply, Finsupp.sub_apply, totalBoundary_single_apply,
      morseD0_single_of_match K V R hσ, Finsupp.smul_apply, smul_eq_mul] at hδne
    by_cases hyx : y = x
    · subst hyx
      simp at hδne
    · rw [Finsupp.single_eq_of_ne hyx, mul_zero, sub_zero] at hδne
      have hcodim : IsCodimOneFace y σ := by
        by_contra hnot
        exact hδne (incidenceSign_eq_zero_of_not_codimOne R hnot)
      exact ⟨σ, hσ, hcodim, hyx⟩
  · rw [morseH0_single_of_not_lower K V R (fun σ hσ => hl ⟨σ, hσ⟩), map_zero,
      Finsupp.zero_apply] at hy
    exact (hy rfl).elim

private theorem pow_morseDelta_mul_morseH0_support (m : ℕ) (x y : TauCeti.SetLike.Face K)
    (hy : (((morseDelta K V R * morseH0 K V R) ^ m) (Finsupp.single x 1)) y ≠ 0) :
    VWalk K V m x y := by
  classical
  induction m generalizing x with
  | zero =>
    simp only [pow_zero, one_apply_eq_self] at hy
    dsimp [VWalk]
    by_contra hne
    exact hy (Finsupp.single_eq_of_ne (Ne.symm hne))
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp] at hy
    set v := (morseDelta K V R * morseH0 K V R) (Finsupp.single x 1)
    rw [finsupp_eq_sum_single v, map_sum, Finsupp.finsetSum_apply] at hy
    obtain ⟨z, hzmem, hzne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at hzne
    have hkz : (((morseDelta K V R * morseH0 K V R) ^ k) (Finsupp.single z 1)) y ≠ 0 :=
      fun h0 => hzne (by simp [h0])
    have hvz : v z ≠ 0 := Finsupp.mem_support_iff.mp hzmem
    exact ⟨z, morseDelta_mul_morseH0_support K V R x z hvz, ih z hkz⟩

/-- Acyclicity of `V` makes `(δ ∘ h₀)^|Face K| = 0` on a finite simplicial complex. -/
private theorem pow_morseDelta_mul_morseH0_eq_zero [Finite ι] :
    (morseDelta K V R * morseH0 K V R) ^ Nat.card (TauCeti.SetLike.Face K) = 0 := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  ext y
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
    Finsupp.zero_apply]
  by_contra hne
  exact not_vwalk_of_card_le K V le_rfl x y
    (pow_morseDelta_mul_morseH0_support K V R _ x y hne)

/-- `1 + δ ∘ h₀` is a unit in `End_R(TotalChain K R)` because `δ ∘ h₀` is nilpotent. -/
private theorem isUnit_one_add_morseDelta_mul_morseH0 [Finite ι] :
    IsUnit (1 + morseDelta K V R * (morseBaseContraction K V R).homotopy) := by
  change IsUnit (1 + morseDelta K V R * morseH0 K V R)
  set u : Module.End R (TotalChain K R) := morseDelta K V R * morseH0 K V R
  set N : ℕ := Nat.card (TauCeti.SetLike.Face K)
  have huN : (-u) ^ N = 0 := by
    rw [neg_pow, pow_morseDelta_mul_morseH0_eq_zero K V R, mul_zero]
  have hleft : ∀ n : ℕ, (1 + u) * ∑ j ∈ Finset.range n, (-u) ^ j = 1 - (-u) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, add_mul, one_mul, pow_succ', neg_mul]
      abel
  have hright : ∀ n : ℕ, (∑ j ∈ Finset.range n, (-u) ^ j) * (1 + u) = 1 - (-u) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih, mul_add, mul_one, pow_succ, mul_neg]
      abel
  refine ⟨⟨1 + u, ∑ j ∈ Finset.range N, (-u) ^ j, ?_, ?_⟩, rfl⟩
  · rw [hleft N, huN, sub_zero]
  · rw [hright N, huN, sub_zero]

/-- The perturbed `TauCeti.LinearSpecialContraction` from the Basic Perturbation Lemma,
contracting `(TotalChain K R, ∂)` onto `(CriticalTotalChain K V R, ∂^C)`. -/
private def morseTotalContraction [Finite ι] :
    TauCeti.LinearSpecialContraction (totalBoundary K R)
      ((morseBaseContraction K V R).perturbedDifferential (morseDelta K V R)) :=
  let c := (morseBaseContraction K V R).perturb (morseDelta K V R)
    (morseDelta_sq K V R) (isUnit_one_add_morseDelta_mul_morseH0 K V R)
  { incl := c.incl
    proj := c.proj
    homotopy := c.homotopy
    dM_comp_incl := by rw [← morseD0_add_morseDelta K V R]; exact c.dM_comp_incl
    proj_comp_dM := by rw [← morseD0_add_morseDelta K V R]; exact c.proj_comp_dM
    proj_comp_incl := c.proj_comp_incl
    dM_comp_homotopy_add_homotopy_comp_dM := by
      rw [← morseD0_add_morseDelta K V R]; exact c.dM_comp_homotopy_add_homotopy_comp_dM
    homotopy_comp_incl := c.homotopy_comp_incl
    proj_comp_homotopy := c.proj_comp_homotopy
    homotopy_comp_homotopy := c.homotopy_comp_homotopy }

/-! ### Degree Grading Preservation -/

/-- A total chain `x` has degree `k` when every face in its support has dimension `k`. -/
private def degSubmodule (k : ℕ) : Submodule R (TotalChain K R) where
  carrier := {x | ∀ s, x s ≠ 0 → faceDim s = k}
  add_mem' {a b} ha hb s hs := by
    by_cases has : a s = 0
    · exact hb s (by simpa [has] using hs)
    · exact ha s has
  zero_mem' s hs := (hs rfl).elim
  smul_mem' r {a} ha s hs := ha s fun h0 => hs (by simp [h0])

private theorem single_mem_degSubmodule {k : ℕ} (s : TauCeti.SetLike.Face K) (h : faceDim s = k)
    (a : R) :
    Finsupp.single s a ∈ degSubmodule K R k := by
  intro t ht
  by_cases hst : s = t
  · rwa [← hst]
  · exact (ht (Finsupp.single_eq_of_ne (Ne.symm hst))).elim

private theorem totalDegIncl_mem_degSubmodule {k : ℕ} (x : TauCeti.OrderedSimplicialChain K R k) :
    totalDegIncl K R k x ∈ degSubmodule K R k := by
  refine Finsupp.induction_linear x (Submodule.zero_mem _)
    (fun _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb) fun c a => ?_
  rw [totalDegIncl_single]
  exact single_mem_degSubmodule K R c.1 (by dsimp [faceDim]; have := c.2; omega) a

omit [LinearOrder ι] in
private theorem totalDegIncl_totalDegProj_of_mem {k : ℕ} {x : TotalChain K R}
    (hx : x ∈ degSubmodule K R k) :
    totalDegIncl K R k (totalDegProj K R k x) = x := by
  classical
  conv_lhs => rw [finsupp_eq_sum_single x]
  conv_rhs => rw [finsupp_eq_sum_single x]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdim : faceDim s = k := hx s (Finsupp.mem_support_iff.mp hs)
  have hcard : s.1.card = k + 1 := by rw [card_eq_faceDim_add_one, hdim]
  rw [map_smul, map_smul, totalDegProj_single_of_card K R s hcard, totalDegIncl_single]

private theorem totalBoundary_deg_zero {x : TotalChain K R} (hx : x ∈ degSubmodule K R 0) :
    totalBoundary K R x = 0 := by
  rw [← totalDegIncl_totalDegProj_of_mem K R hx]
  exact LinearMap.congr_fun (totalBoundary_totalDegIncl_zero K R) _

private theorem totalBoundary_mem_degSubmodule {k : ℕ} {x : TotalChain K R}
    (hx : x ∈ degSubmodule K R (k + 1)) :
    totalBoundary K R x ∈ degSubmodule K R k := by
  rw [← totalDegIncl_totalDegProj_of_mem K R hx]
  have h := LinearMap.congr_fun (totalBoundary_comp_totalDegIncl_succ K R k)
    (totalDegProj K R (k + 1) x)
  simp only [LinearMap.coe_comp, Function.comp_apply] at h
  rw [h]
  exact totalDegIncl_mem_degSubmodule K R _

private theorem morseD0_deg_zero {x : TotalChain K R} (hx : x ∈ degSubmodule K R 0) :
    morseD0 K V R x = 0 := by
  classical
  rw [finsupp_eq_sum_single x, map_sum]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [map_smul, morseD0_single_of_not_upper K V R, smul_zero]
  intro τ hτ
  have hdim := hx s (Finsupp.mem_support_iff.mp hs)
  have hcodim := (V.codim_one hτ).faceDim_eq
  omega

private theorem morseD0_mem_degSubmodule {k : ℕ} {x : TotalChain K R}
    (hx : x ∈ degSubmodule K R (k + 1)) :
    morseD0 K V R x ∈ degSubmodule K R k := by
  classical
  rw [finsupp_eq_sum_single x, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hdim := hx s (Finsupp.mem_support_iff.mp hs)
  by_cases hu : ∃ τ, V.matchRel τ s
  · obtain ⟨τ, hτ⟩ := hu
    rw [morseD0_single_of_match K V R hτ]
    have hcodim := (V.codim_one hτ).faceDim_eq
    exact Submodule.smul_mem _ _ (single_mem_degSubmodule K R τ (by omega) 1)
  · rw [morseD0_single_of_not_upper K V R (fun τ hτ => hu ⟨τ, hτ⟩)]
    exact Submodule.zero_mem _

private theorem morseDelta_deg_zero {x : TotalChain K R} (hx : x ∈ degSubmodule K R 0) :
    morseDelta K V R x = 0 := by
  rw [morseDelta, LinearMap.sub_apply, totalBoundary_deg_zero K R hx,
    morseD0_deg_zero K V R hx, sub_self]

private theorem morseDelta_mem_degSubmodule {k : ℕ} {x : TotalChain K R}
    (hx : x ∈ degSubmodule K R (k + 1)) :
    morseDelta K V R x ∈ degSubmodule K R k := by
  rw [morseDelta, LinearMap.sub_apply]
  exact Submodule.sub_mem _ (totalBoundary_mem_degSubmodule K R hx)
    (morseD0_mem_degSubmodule K V R hx)

private theorem morseH0_mem_degSubmodule {k : ℕ} {x : TotalChain K R}
    (hx : x ∈ degSubmodule K R k) :
    morseH0 K V R x ∈ degSubmodule K R (k + 1) := by
  classical
  rw [finsupp_eq_sum_single x, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hdim := hx s (Finsupp.mem_support_iff.mp hs)
  by_cases hl : ∃ σ, V.matchRel s σ
  · obtain ⟨σ, hσ⟩ := hl
    rw [morseH0_single_of_match K V R hσ]
    have hcodim := (V.codim_one hσ).faceDim_eq
    exact Submodule.smul_mem _ _ (single_mem_degSubmodule K R σ (by omega) 1)
  · rw [morseH0_single_of_not_lower K V R (fun σ hσ => hl ⟨σ, hσ⟩)]
    exact Submodule.zero_mem _

private theorem perturbationSeries_deg_zero [Finite ι] {x : TotalChain K R}
    (hx : x ∈ degSubmodule K R 0) :
    (morseBaseContraction K V R).perturbationSeries (morseDelta K V R) x = 0 := by
  have hpow : ((morseDelta K V R * (morseBaseContraction K V R).homotopy) ^
      Nat.card (TauCeti.SetLike.Face K)) (morseDelta K V R x) = 0 := by
    rw [morseDelta_deg_zero K V R hx, map_zero]
  rw [(morseBaseContraction K V R).perturbationSeries_apply_eq_sum_of_pow_apply_eq_zero
    (morseDelta K V R) (isUnit_one_add_morseDelta_mul_morseH0 K V R) hpow]
  simp [morseDelta_deg_zero K V R hx]

private theorem perturbationSeries_mem_degSubmodule [Finite ι] {k : ℕ} {x : TotalChain K R}
    (hx : x ∈ degSubmodule K R (k + 1)) :
    (morseBaseContraction K V R).perturbationSeries (morseDelta K V R) x ∈
      degSubmodule K R k := by
  have hpow : ((morseDelta K V R * (morseBaseContraction K V R).homotopy) ^
      Nat.card (TauCeti.SetLike.Face K)) (morseDelta K V R x) = 0 := by
    change ((morseDelta K V R * morseH0 K V R) ^ Nat.card (TauCeti.SetLike.Face K)) _ = 0
    rw [pow_morseDelta_mul_morseH0_eq_zero K V R, LinearMap.zero_apply]
  rw [(morseBaseContraction K V R).perturbationSeries_apply_eq_sum_of_pow_apply_eq_zero
    (morseDelta K V R) (isUnit_one_add_morseDelta_mul_morseH0 K V R) hpow]
  refine Submodule.sum_mem _ fun j _ => ?_
  have hstep : ∀ n (y : TotalChain K R), y ∈ degSubmodule K R k →
      ((-(morseDelta K V R * morseH0 K V R)) ^ n) y ∈ degSubmodule K R k := by
    intro n
    induction n with
    | zero => intro y hy; simpa using hy
    | succ n ih =>
      intro y hy
      rw [pow_succ', mul_apply_eq_comp, LinearMap.neg_apply, mul_apply_eq_comp]
      exact Submodule.neg_mem _
        (morseDelta_mem_degSubmodule K V R (morseH0_mem_degSubmodule K V R (ih y hy)))
  exact hstep j _ (morseDelta_mem_degSubmodule K V R hx)

/-- Embed `CriticalChain K V R k` into `CriticalTotalChain K V R`. -/
private def critDegIncl (k : ℕ) : CriticalChain K V R k →ₗ[R] CriticalTotalChain K V R :=
  Finsupp.lmapDomain R R fun c => ⟨c.1.1, c.2⟩

/-- Project `CriticalTotalChain K V R` onto degree `k`. -/
private def critDegProj (k : ℕ) : CriticalTotalChain K V R →ₗ[R] CriticalChain K V R k :=
  Finsupp.linearCombination R fun c =>
    if h : c.1.1.card = k + 1 then Finsupp.single ⟨⟨c.1, h⟩, c.2⟩ 1 else 0

private def critDegSubmodule (k : ℕ) : Submodule R (CriticalTotalChain K V R) where
  carrier := {x | ∀ c, x c ≠ 0 → faceDim c.1 = k}
  add_mem' {a b} ha hb c hc := by
    by_cases hac : a c = 0
    · exact hb c (by simpa [hac] using hc)
    · exact ha c hac
  zero_mem' c hc := (hc rfl).elim
  smul_mem' r {a} ha c hc := ha c fun h0 => hc (by simp [h0])

omit [LinearOrder ι] in
private theorem critDegIncl_single {k : ℕ} (c : CriticalCell K V k) (a : R) :
    critDegIncl K V R k (Finsupp.single c a) = Finsupp.single ⟨c.1.1, c.2⟩ a := by
  simp [critDegIncl, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

omit [LinearOrder ι] in
private theorem critDegProj_comp_critDegIncl (k : ℕ) :
    critDegProj K V R k ∘ₗ critDegIncl K V R k = LinearMap.id := by
  refine Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_
  simp [critDegIncl_single, critDegProj, c.1.2]

private theorem critDegIncl_mem_critDegSubmodule {k : ℕ} (x : CriticalChain K V R k) :
    critDegIncl K V R k x ∈ critDegSubmodule K V R k := by
  refine Finsupp.induction_linear x (Submodule.zero_mem _)
    (fun _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb) fun c a => ?_
  rw [critDegIncl_single]
  intro d hd
  by_cases hcd : (⟨c.1.1, c.2⟩ : CriticalFace K V) = d
  · rw [← hcd]; dsimp [faceDim]; have := c.1.2; omega
  · exact (hd (Finsupp.single_eq_of_ne (Ne.symm hcd))).elim

omit [LinearOrder ι] in
private theorem critDegIncl_critDegProj_of_mem {k : ℕ} {x : CriticalTotalChain K V R}
    (hx : x ∈ critDegSubmodule K V R k) :
    critDegIncl K V R k (critDegProj K V R k x) = x := by
  classical
  conv_lhs => rw [finsupp_eq_sum_single x]
  conv_rhs => rw [finsupp_eq_sum_single x]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hdim : faceDim c.1 = k := hx c (Finsupp.mem_support_iff.mp hc)
  have hcard : c.1.1.card = k + 1 := by rw [card_eq_faceDim_add_one, hdim]
  rw [map_smul, map_smul]
  simp [critDegProj, hcard, critDegIncl_single]

private theorem morseIncl0_mem_degSubmodule {k : ℕ} {x : CriticalTotalChain K V R}
    (hx : x ∈ critDegSubmodule K V R k) :
    morseIncl0 K V R x ∈ degSubmodule K R k := by
  classical
  rw [finsupp_eq_sum_single x, map_sum]
  refine Submodule.sum_mem _ fun c hc => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  rw [morseIncl0_single]
  exact single_mem_degSubmodule K R c.1 (hx c (Finsupp.mem_support_iff.mp hc)) 1

private theorem morseProj0_mem_critDegSubmodule {k : ℕ} {x : TotalChain K R}
    (hx : x ∈ degSubmodule K R k) :
    morseProj0 K V R x ∈ critDegSubmodule K V R k := by
  classical
  rw [finsupp_eq_sum_single x, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  by_cases hcrit : IsCritical V s
  · rw [morseProj0_single_of_critical K V R hcrit]
    intro c hc
    by_cases heq : (⟨s, hcrit⟩ : CriticalFace K V) = c
    · rw [← heq]; exact hx s (Finsupp.mem_support_iff.mp hs)
    · exact (hc (Finsupp.single_eq_of_ne (Ne.symm heq))).elim
  · rw [morseProj0_single_of_not_critical K V R hcrit]
    exact Submodule.zero_mem _

private theorem perturbedDiff_deg_zero [Finite ι] {x : CriticalTotalChain K V R}
    (hx : x ∈ critDegSubmodule K V R 0) :
    (morseBaseContraction K V R).perturbedDifferential (morseDelta K V R) x = 0 := by
  rw [TauCeti.LinearSpecialContraction.perturbedDifferential_def, zero_add,
    LinearMap.comp_apply, LinearMap.comp_apply]
  change morseProj0 K V R
    ((morseBaseContraction K V R).perturbationSeries (morseDelta K V R) (morseIncl0 K V R x)) = 0
  rw [perturbationSeries_deg_zero K V R (morseIncl0_mem_degSubmodule K V R hx), map_zero]

private theorem perturbedDiff_mem_critDegSubmodule [Finite ι] {k : ℕ}
    {x : CriticalTotalChain K V R} (hx : x ∈ critDegSubmodule K V R (k + 1)) :
    (morseBaseContraction K V R).perturbedDifferential (morseDelta K V R) x ∈
      critDegSubmodule K V R k := by
  rw [TauCeti.LinearSpecialContraction.perturbedDifferential_def, zero_add,
    LinearMap.comp_apply, LinearMap.comp_apply]
  exact morseProj0_mem_critDegSubmodule K V R
    (perturbationSeries_mem_degSubmodule K V R (morseIncl0_mem_degSubmodule K V R hx))

private theorem morseTotalIncl_mem_degSubmodule [Finite ι] {k : ℕ}
    {x : CriticalTotalChain K V R} (hx : x ∈ critDegSubmodule K V R k) :
    (morseTotalContraction K V R).incl x ∈ degSubmodule K R k := by
  have hdef : (morseTotalContraction K V R).incl x =
      morseIncl0 K V R x -
        morseH0 K V R ((morseBaseContraction K V R).perturbationSeries (morseDelta K V R)
          (morseIncl0 K V R x)) := by
    change ((morseBaseContraction K V R).perturb (morseDelta K V R)
      (morseDelta_sq K V R) (isUnit_one_add_morseDelta_mul_morseH0 K V R)).incl x = _
    rw [TauCeti.LinearSpecialContraction.perturb_incl]
    rfl
  rw [hdef]
  refine Submodule.sub_mem _ (morseIncl0_mem_degSubmodule K V R hx) ?_
  cases k with
  | zero =>
    rw [perturbationSeries_deg_zero K V R (morseIncl0_mem_degSubmodule K V R hx), map_zero]
    exact Submodule.zero_mem _
  | succ m =>
    exact morseH0_mem_degSubmodule K V R
      (perturbationSeries_mem_degSubmodule K V R (morseIncl0_mem_degSubmodule K V R hx))

private theorem morseTotalProj_mem_critDegSubmodule [Finite ι] {k : ℕ} {x : TotalChain K R}
    (hx : x ∈ degSubmodule K R k) :
    (morseTotalContraction K V R).proj x ∈ critDegSubmodule K V R k := by
  have hdef : (morseTotalContraction K V R).proj x =
      morseProj0 K V R x -
        morseProj0 K V R ((morseBaseContraction K V R).perturbationSeries (morseDelta K V R)
          (morseH0 K V R x)) := by
    change ((morseBaseContraction K V R).perturb (morseDelta K V R)
      (morseDelta_sq K V R) (isUnit_one_add_morseDelta_mul_morseH0 K V R)).proj x = _
    rw [TauCeti.LinearSpecialContraction.perturb_proj]
    rfl
  rw [hdef]
  exact Submodule.sub_mem _ (morseProj0_mem_critDegSubmodule K V R hx)
    (morseProj0_mem_critDegSubmodule K V R
      (perturbationSeries_mem_degSubmodule K V R (morseH0_mem_degSubmodule K V R hx)))

private theorem morseTotalHomotopy_mem_degSubmodule [Finite ι] {k : ℕ} {x : TotalChain K R}
    (hx : x ∈ degSubmodule K R k) :
    (morseTotalContraction K V R).homotopy x ∈ degSubmodule K R (k + 1) := by
  have hdef : (morseTotalContraction K V R).homotopy x =
      morseH0 K V R x -
        morseH0 K V R ((morseBaseContraction K V R).perturbationSeries (morseDelta K V R)
          (morseH0 K V R x)) := by
    change ((morseBaseContraction K V R).perturb (morseDelta K V R)
      (morseDelta_sq K V R) (isUnit_one_add_morseDelta_mul_morseH0 K V R)).homotopy x = _
    rw [TauCeti.LinearSpecialContraction.perturb_homotopy]
    rfl
  rw [hdef]
  exact Submodule.sub_mem _ (morseH0_mem_degSubmodule K V R hx)
    (morseH0_mem_degSubmodule K V R
      (perturbationSeries_mem_degSubmodule K V R (morseH0_mem_degSubmodule K V R hx)))

/-! ### Critical Boundary Operators and Chain Complex (`main.tex:511-524`) -/

/-- The critical boundary operator `∂_{k+1}^C : C_{k+1}^C(K; R) →ₗ[R] C_k^C(K; R)` induced by
Forman's gradient flow along V-paths (`main.tex:511-515`). -/
def criticalBoundary (k : ℕ) :
    CriticalChain K V R (k + 1) →ₗ[R] CriticalChain K V R k :=
  critDegProj K V R k ∘ₗ
    (morseBaseContraction K V R).perturbedDifferential (morseDelta K V R) ∘ₗ
      critDegIncl K V R (k + 1)

/-- Explicit finite V-path geometric-series formula for the matrix entries of Forman's critical
boundary operator (`main.tex:515`):
`⟨∂^C σ, τ⟩ = ((∑_{j < |Face K|} (-δ h₀)^j) (δ σ)) τ`. -/
theorem criticalBoundary_single_apply_eq_vpath_sum [Finite ι] (k : ℕ)
    (σ : CriticalCell K V (k + 1)) (τ : CriticalCell K V k) :
    criticalBoundary K V R k (Finsupp.single σ 1) τ =
      (∑ j ∈ Finset.range (Nat.card (TauCeti.SetLike.Face K)),
        ((-(morseDelta K V R * morseH0 K V R)) ^ j)
          (morseDelta K V R (Finsupp.single σ.1.1 1))) τ.1.1 := by
  classical
  rw [criticalBoundary, LinearMap.comp_apply, LinearMap.comp_apply,
    TauCeti.LinearSpecialContraction.perturbedDifferential_def, zero_add,
    LinearMap.comp_apply, LinearMap.comp_apply, critDegIncl_single]
  have hi0 : (morseBaseContraction K V R).incl (Finsupp.single ⟨σ.1.1, σ.2⟩ 1) =
      Finsupp.single σ.1.1 1 := morseIncl0_single K V R ⟨σ.1.1, σ.2⟩
  rw [hi0]
  have hpow : ((morseDelta K V R * (morseBaseContraction K V R).homotopy) ^
      Nat.card (TauCeti.SetLike.Face K))
      (morseDelta K V R (Finsupp.single σ.1.1 1)) = 0 := by
    change ((morseDelta K V R * morseH0 K V R) ^ Nat.card (TauCeti.SetLike.Face K)) _ = 0
    rw [pow_morseDelta_mul_morseH0_eq_zero K V R, LinearMap.zero_apply]
  rw [(morseBaseContraction K V R).perturbationSeries_apply_eq_sum_of_pow_apply_eq_zero
    (morseDelta K V R) (isUnit_one_add_morseDelta_mul_morseH0 K V R) hpow]
  set S : TotalChain K R :=
    ∑ j ∈ Finset.range (Nat.card (TauCeti.SetLike.Face K)),
      ((-(morseDelta K V R * morseH0 K V R)) ^ j) (morseDelta K V R (Finsupp.single σ.1.1 1))
  have hproj : ∀ x : TotalChain K R, critDegProj K V R k (morseProj0 K V R x) τ = x τ.1.1 := by
    intro x
    refine Finsupp.induction_linear x (by simp) (fun _ _ ha hb => by simp [ha, hb]) fun s a => ?_
    have hsm : Finsupp.single s a = a • Finsupp.single s 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsm, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
    congr 1
    by_cases hcrit : IsCritical V s
    · rw [morseProj0_single_of_critical K V R hcrit, critDegProj, Finsupp.linearCombination_single,
        one_smul]
      by_cases hcard : s.1.card = k + 1
      · simp only [hcard, ↓reduceDIte]
        by_cases heq : s = τ.1.1
        · subst heq
          have hcell : (⟨⟨τ.1.1, hcard⟩, hcrit⟩ : CriticalCell K V k) = τ :=
            Subtype.ext (Subtype.ext rfl)
          simp [hcell]
        · rw [Finsupp.single_eq_of_ne (fun h => heq (congrArg (fun c => c.1.1) h.symm)),
            Finsupp.single_eq_of_ne (Ne.symm heq)]
      · simp only [hcard, ↓reduceDIte, Finsupp.zero_apply]
        exact (Finsupp.single_eq_of_ne (show τ.1.1 ≠ s from fun h => hcard (h ▸ τ.1.2))).symm
    · rw [morseProj0_single_of_not_critical K V R hcrit, map_zero, Finsupp.zero_apply]
      exact (Finsupp.single_eq_of_ne (show τ.1.1 ≠ s from fun h => hcrit (h ▸ τ.2))).symm
  exact hproj S

/-- The critical boundary operators satisfy `∂_k^C ∘ ∂_{k+1}^C = 0`. -/
theorem criticalBoundary_comp_criticalBoundary [Finite ι] (k : ℕ) :
    criticalBoundary K V R k ∘ₗ criticalBoundary K V R (k + 1) = 0 := by
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply, criticalBoundary]
  have hmem := perturbedDiff_mem_critDegSubmodule K V R
    (critDegIncl_mem_critDegSubmodule K V R x)
  rw [critDegIncl_critDegProj_of_mem K V R hmem]
  have hsq := (morseBaseContraction K V R).perturbedDifferential_comp_perturbedDifferential_eq_zero
    (morseDelta K V R) (morseDelta_sq K V R) (morseD0_comp_morseD0 K V R)
  have hzero := LinearMap.congr_fun hsq (critDegIncl K V R (k + 2) x)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply] at hzero
  rw [hzero, map_zero]

/-- The **critical chain complex** `K^C` (`main.tex:517`) in `ChainComplex (ModuleCat R) ℕ`. -/
def criticalChainComplex [Finite ι] : ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of R (CriticalChain K V R n))
    (fun n => ModuleCat.ofHom (criticalBoundary K V R n)) fun n => by
      rw [← ModuleCat.ofHom_comp, criticalBoundary_comp_criticalBoundary]
      rfl

@[simp]
theorem criticalChainComplex_X [Finite ι] (n : ℕ) :
    (criticalChainComplex K V R).X n = ModuleCat.of R (CriticalChain K V R n) := by
  rfl

@[simp]
theorem criticalChainComplex_d [Finite ι] (n : ℕ) :
    (criticalChainComplex K V R).d (n + 1) n =
      eqToHom (criticalChainComplex_X K V R (n + 1)) ≫
        ModuleCat.ofHom (criticalBoundary K V R n) ≫
          eqToHom (criticalChainComplex_X K V R n).symm := by
  simp only [criticalChainComplex, ChainComplex.of_d]
  rfl

/-! ### Chain Homotopy Equivalence `C_*(K; R) ≃ C_*^C(K; R)` (`main.tex:519-522`) -/

private def morseInclDeg [Finite ι] (k : ℕ) :
    CriticalChain K V R k →ₗ[R] TauCeti.OrderedSimplicialChain K R k :=
  totalDegProj K R k ∘ₗ (morseTotalContraction K V R).incl ∘ₗ critDegIncl K V R k

private def morseProjDeg [Finite ι] (k : ℕ) :
    TauCeti.OrderedSimplicialChain K R k →ₗ[R] CriticalChain K V R k :=
  critDegProj K V R k ∘ₗ (morseTotalContraction K V R).proj ∘ₗ totalDegIncl K R k

private def morseHomotopyDeg [Finite ι] (k : ℕ) :
    TauCeti.OrderedSimplicialChain K R k →ₗ[R] TauCeti.OrderedSimplicialChain K R (k + 1) :=
  totalDegProj K R (k + 1) ∘ₗ (morseTotalContraction K V R).homotopy ∘ₗ totalDegIncl K R k

private theorem boundary_comp_morseInclDeg [Finite ι] (k : ℕ) :
    TauCeti.OrderedSimplicialChain.boundary (K := K) R k ∘ₗ morseInclDeg K V R (k + 1) =
      morseInclDeg K V R k ∘ₗ criticalBoundary K V R k := by
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, morseInclDeg, criticalBoundary]
  have hmem1 := morseTotalIncl_mem_degSubmodule K V R (critDegIncl_mem_critDegSubmodule K V R x)
  have hmem2 := perturbedDiff_mem_critDegSubmodule K V R
    (critDegIncl_mem_critDegSubmodule K V R x)
  rw [critDegIncl_critDegProj_of_mem K V R hmem2]
  have hcomm := LinearMap.congr_fun (morseTotalContraction K V R).dM_comp_incl
    (critDegIncl K V R (k + 1) x)
  simp only [LinearMap.coe_comp, Function.comp_apply] at hcomm
  rw [← hcomm]
  have hbd := LinearMap.congr_fun (totalBoundary_comp_totalDegIncl_succ K R k)
    (totalDegProj K R (k + 1) ((morseTotalContraction K V R).incl (critDegIncl K V R (k + 1) x)))
  simp only [LinearMap.coe_comp, Function.comp_apply] at hbd
  rw [totalDegIncl_totalDegProj_of_mem K R hmem1] at hbd
  rw [hbd]
  exact (LinearMap.congr_fun (totalDegProj_comp_totalDegIncl K R k) _).symm

private theorem morseProjDeg_comp_boundary [Finite ι] (k : ℕ) :
    morseProjDeg K V R k ∘ₗ TauCeti.OrderedSimplicialChain.boundary (K := K) R k =
      criticalBoundary K V R k ∘ₗ morseProjDeg K V R (k + 1) := by
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, morseProjDeg, criticalBoundary]
  have hmem := morseTotalProj_mem_critDegSubmodule K V R
    (totalDegIncl_mem_degSubmodule K R x)
  rw [critDegIncl_critDegProj_of_mem K V R hmem]
  have hbd := LinearMap.congr_fun (totalBoundary_comp_totalDegIncl_succ K R k) x
  simp only [LinearMap.coe_comp, Function.comp_apply] at hbd
  rw [← hbd]
  have hcomm := LinearMap.congr_fun (morseTotalContraction K V R).proj_comp_dM
    (totalDegIncl K R (k + 1) x)
  simp only [LinearMap.coe_comp, Function.comp_apply] at hcomm
  rw [hcomm]

private theorem morseProjDeg_comp_morseInclDeg [Finite ι] (k : ℕ) :
    morseProjDeg K V R k ∘ₗ morseInclDeg K V R k = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply, morseProjDeg,
    morseInclDeg]
  have hmem := morseTotalIncl_mem_degSubmodule K V R (critDegIncl_mem_critDegSubmodule K V R x)
  rw [totalDegIncl_totalDegProj_of_mem K R hmem]
  have hret := LinearMap.congr_fun (morseTotalContraction K V R).proj_comp_incl
    (critDegIncl K V R k x)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply] at hret
  rw [hret]
  exact LinearMap.congr_fun (critDegProj_comp_critDegIncl K V R k) x

private theorem morseHomotopy_zero [Finite ι] :
    TauCeti.OrderedSimplicialChain.boundary (K := K) R 0 ∘ₗ morseHomotopyDeg K V R 0 =
      LinearMap.id - morseInclDeg K V R 0 ∘ₗ morseProjDeg K V R 0 := by
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    morseHomotopyDeg, morseInclDeg, morseProjDeg]
  have hmemH := morseTotalHomotopy_mem_degSubmodule K V R (totalDegIncl_mem_degSubmodule K R x)
  have hmemP := morseTotalProj_mem_critDegSubmodule K V R (totalDegIncl_mem_degSubmodule K R x)
  rw [critDegIncl_critDegProj_of_mem K V R hmemP]
  have hht := LinearMap.congr_fun
    (morseTotalContraction K V R).dM_comp_homotopy_add_homotopy_comp_dM (totalDegIncl K R 0 x)
  simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply] at hht
  rw [totalBoundary_deg_zero K R (totalDegIncl_mem_degSubmodule K R x), map_zero, add_zero] at hht
  have hbd := LinearMap.congr_fun (totalBoundary_comp_totalDegIncl_succ K R 0)
    (totalDegProj K R 1 ((morseTotalContraction K V R).homotopy (totalDegIncl K R 0 x)))
  simp only [LinearMap.coe_comp, Function.comp_apply] at hbd
  rw [totalDegIncl_totalDegProj_of_mem K R hmemH] at hbd
  have hproj := congrArg (totalDegProj K R 0) hht
  rw [hbd, map_sub] at hproj
  have hpi := fun y => LinearMap.congr_fun (totalDegProj_comp_totalDegIncl K R 0) y
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply] at hpi
  simpa only [hpi] using hproj

private theorem morseHomotopy_succ [Finite ι] (k : ℕ) :
    TauCeti.OrderedSimplicialChain.boundary (K := K) R (k + 1) ∘ₗ morseHomotopyDeg K V R (k + 1) +
      morseHomotopyDeg K V R k ∘ₗ TauCeti.OrderedSimplicialChain.boundary (K := K) R k =
        LinearMap.id - morseInclDeg K V R (k + 1) ∘ₗ morseProjDeg K V R (k + 1) := by
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply, morseHomotopyDeg, morseInclDeg, morseProjDeg]
  have hmemH := morseTotalHomotopy_mem_degSubmodule K V R (totalDegIncl_mem_degSubmodule K R x)
  have hmemP := morseTotalProj_mem_critDegSubmodule K V R (totalDegIncl_mem_degSubmodule K R x)
  rw [critDegIncl_critDegProj_of_mem K V R hmemP]
  have hht := LinearMap.congr_fun
    (morseTotalContraction K V R).dM_comp_homotopy_add_homotopy_comp_dM
      (totalDegIncl K R (k + 1) x)
  simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply] at hht
  have hbd1 := LinearMap.congr_fun (totalBoundary_comp_totalDegIncl_succ K R (k + 1))
    (totalDegProj K R (k + 2)
      ((morseTotalContraction K V R).homotopy (totalDegIncl K R (k + 1) x)))
  simp only [LinearMap.coe_comp, Function.comp_apply] at hbd1
  rw [totalDegIncl_totalDegProj_of_mem K R hmemH] at hbd1
  have hbd0 := LinearMap.congr_fun (totalBoundary_comp_totalDegIncl_succ K R k) x
  simp only [LinearMap.coe_comp, Function.comp_apply] at hbd0
  have hproj := congrArg (totalDegProj K R (k + 1)) hht
  rw [map_add, map_sub, hbd1, hbd0] at hproj
  have hpi := fun y => LinearMap.congr_fun (totalDegProj_comp_totalDegIncl K R (k + 1)) y
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply] at hpi
  simpa only [hpi] using hproj

/-- Chain map `C_*(K; R) ⟶ C_*^C(K; R)` induced by the discrete Morse matching `V`. -/
def morseProjChainMap [Finite ι] :
    TauCeti.orderedSimplicialChainComplex K R ⟶ criticalChainComplex K V R where
  f n := eqToHom (TauCeti.orderedSimplicialChainComplex_X R n) ≫
    ModuleCat.ofHom (morseProjDeg K V R n) ≫
      eqToHom (criticalChainComplex_X K V R n).symm
  comm' i j hij := by
    have hij' : j + 1 = i := hij
    subst hij'
    simp only [TauCeti.orderedSimplicialChainComplex_d, criticalChainComplex_d, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (ModuleCat.ofHom (morseProjDeg K V R (j + 1))),
      ← Category.assoc (ModuleCat.ofHom (TauCeti.OrderedSimplicialChain.boundary (K := K) R j)),
      ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp, morseProjDeg_comp_boundary]

/-- Chain map `C_*^C(K; R) ⟶ C_*(K; R)` induced by the discrete Morse matching `V`. -/
def morseInclChainMap [Finite ι] :
    criticalChainComplex K V R ⟶ TauCeti.orderedSimplicialChainComplex K R where
  f n := eqToHom (criticalChainComplex_X K V R n) ≫
    ModuleCat.ofHom (morseInclDeg K V R n) ≫
      eqToHom (TauCeti.orderedSimplicialChainComplex_X R n).symm
  comm' i j hij := by
    have hij' : j + 1 = i := hij
    subst hij'
    simp only [TauCeti.orderedSimplicialChainComplex_d, criticalChainComplex_d, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (ModuleCat.ofHom (morseInclDeg K V R (j + 1))),
      ← Category.assoc (ModuleCat.ofHom (criticalBoundary K V R j)),
      ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp, boundary_comp_morseInclDeg]

/-- **Forman's Discrete Morse Chain-Homotopy Equivalence** (`main.tex:519-522`): for any finite
abstract simplicial complex `K`, discrete Morse matching `V`, and ring `R`, the ordered simplicial
chain complex `C_*(K; R)` is chain-homotopy equivalent to the critical chain complex
`C_*^C(K; R)`. -/
def morseHomotopyEquiv [Finite ι] :
    HomotopyEquiv (TauCeti.orderedSimplicialChainComplex K R) (criticalChainComplex K V R) :=
  let H : ∀ i j, (TauCeti.orderedSimplicialChainComplex K R).X i ⟶
      (TauCeti.orderedSimplicialChainComplex K R).X j := fun i j =>
    if h : j = i + 1 then
      eqToHom (TauCeti.orderedSimplicialChainComplex_X R i) ≫
        ModuleCat.ofHom (morseHomotopyDeg K V R i) ≫
          eqToHom (by rw [h]; exact (TauCeti.orderedSimplicialChainComplex_X R (i + 1)).symm)
    else 0
  let conj (i : ℕ) (f : Module.End R (TauCeti.OrderedSimplicialChain K R i)) :=
    eqToHom (TauCeti.orderedSimplicialChainComplex_X R i) ≫ ModuleCat.ofHom f ≫
      eqToHom (TauCeti.orderedSimplicialChainComplex_X R i).symm
  { hom := morseProjChainMap K V R
    inv := morseInclChainMap K V R
    homotopyHomInvId := Homotopy.symm
      { hom := H
        zero := fun i j hij => by
          have hne : j ≠ i + 1 := fun h => hij h.symm
          simp [H, hne]
        comm := fun i => by
          have hcomp : (morseProjChainMap K V R ≫ morseInclChainMap K V R).f i =
              conj i (morseInclDeg K V R i ∘ₗ morseProjDeg K V R i) := by
            simp only [conj, HomologicalComplex.comp_f, morseProjChainMap, morseInclChainMap,
              Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
              ModuleCat.ofHom_comp]
          have hprev : prevD i H = conj i (TauCeti.OrderedSimplicialChain.boundary (K := K) R i ∘ₗ
              morseHomotopyDeg K V R i) := by
            rw [prevD_eq H (show (ComplexShape.down ℕ).Rel (i + 1) i by simp)]
            simp only [conj, H, ↓reduceDIte, TauCeti.orderedSimplicialChainComplex_d,
              Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
              ModuleCat.ofHom_comp]
          cases i with
          | zero =>
            rw [dNext_eq_zero H 0 (by simp), zero_add, hprev, hcomp, morseHomotopy_zero,
              HomologicalComplex.id_f]
            simp only [conj, ← Preadditive.comp_add, ← Preadditive.add_comp,
              ← ModuleCat.ofHom_add, sub_add_cancel, ModuleCat.ofHom_id, Category.id_comp,
              eqToHom_trans, eqToHom_refl]
          | succ k =>
            have hdnext : dNext (k + 1) H = conj (k + 1) (morseHomotopyDeg K V R k ∘ₗ
                TauCeti.OrderedSimplicialChain.boundary (K := K) R k) := by
              rw [dNext_eq H (show (ComplexShape.down ℕ).Rel (k + 1) k by simp)]
              simp only [conj, H, ↓reduceDIte, TauCeti.orderedSimplicialChainComplex_d,
                Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
                ModuleCat.ofHom_comp]
            rw [hdnext, hprev, hcomp, HomologicalComplex.id_f]
            simp only [conj, ← Preadditive.comp_add, ← Preadditive.add_comp, ← ModuleCat.ofHom_add]
            rw [add_comm (morseHomotopyDeg K V R k ∘ₗ _), morseHomotopy_succ, sub_add_cancel]
            simp }
    homotopyInvHomId := Homotopy.ofEq <| by
      refine HomologicalComplex.hom_ext _ _ fun n => ?_
      simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, morseInclChainMap,
        morseProjChainMap, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (ModuleCat.ofHom (morseInclDeg K V R n)),
        ← ModuleCat.ofHom_comp, morseProjDeg_comp_morseInclDeg]
      simp }

/-- **Forman's Discrete Morse Homology Isomorphism** (`main.tex:521`):
`H_k(K; R) ≅ H_k(K^C; R)` for every degree `k` and coefficient ring `R`. -/
def morseHomologyIso [Finite ι] (k : ℕ) :
    simplicialHomology K R k ≅ (criticalChainComplex K V R).homology k :=
  (morseHomotopyEquiv K V R).toHomologyIso k

end Perturbation

end Papers.arxiv_2508_14429
