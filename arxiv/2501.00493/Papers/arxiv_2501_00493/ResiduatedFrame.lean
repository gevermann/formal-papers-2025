module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Płaczek, "Complexity of
   Nonassociative Lambek Calculus with classical logic", arXiv:2501.00493v1,
   https://arxiv.org/abs/2501.00493v1, DOI: https://doi.org/10.4204/EPTCS.415.15. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Substructural.ResiduatedFrame
public import Papers.arxiv_2501_00493.PartialAlgebra

import Mathlib.Order.BooleanAlgebra.Set

/-!
# Residuated Frames, Complex Algebras, and Partial Algebra Characterization

Under standard Lean axioms, this module formalizes residuated frames, their complex residuated
Boolean algebras, prime filter frame relations, and the characterization theorem for partial
residuated Boolean algebras, following Section 3.3 of Płaczek (`arXiv:2501.00493v1`, `example.tex`).
It also records concrete nonassociative models and compiling counterexamples for two statement
discrepancies in Section 3.3.

## Main definitions

- `Papers.arxiv_2501_00493.ResiduatedFrame`, `Papers.arxiv_2501_00493.ComplexAlgebra`: 1-to-1
  recalls of residuated frames (`example.tex:345-354`) and complex residuated Boolean algebras
  (`example.tex:405-411`) from `PaperLib`.
- `Papers.arxiv_2501_00493.nonAssocFrame`: concrete 3-world residuated frame whose complex
  residuated Boolean algebra is genuinely nonassociative.
- `Papers.arxiv_2501_00493.relOfTotalRBA`, `Papers.arxiv_2501_00493.relOfPartialRBA`,
  `Papers.arxiv_2501_00493.associatedFrameOfTotal`,
  `Papers.arxiv_2501_00493.totalRBAEmbedding`: prime filter frame relations and representation
  embedding (`example.tex:358-365`, `442-444`).
- `Papers.arxiv_2501_00493.CondS`, `Papers.arxiv_2501_00493.CondMul`,
  `Papers.arxiv_2501_00493.CondLDiv`, `Papers.arxiv_2501_00493.CondRDiv`,
  `Papers.arxiv_2501_00493.CondOne`: filter-family conditions of Theorem 3.19
  (`example.tex:468-480`).

## Main results

- `Papers.arxiv_2501_00493.exists_unital_prime_filters`,
  `Papers.arxiv_2501_00493.relOfTotalRBA_iff_ldiv`,
  `Papers.arxiv_2501_00493.relOfTotalRBA_iff_rdiv`,
  `Papers.arxiv_2501_00493.exists_prime_filters_relOfTotalRBA`,
  `Papers.arxiv_2501_00493.relOfTotalRBA_exists_mul`,
  `Papers.arxiv_2501_00493.relOfTotalRBA_exists_ldiv`,
  `Papers.arxiv_2501_00493.relOfTotalRBA_exists_rdiv`,
  `Papers.arxiv_2501_00493.exists_partialPrimeFilter_separating`: Corollary 3.11,
  Proposition 3.14, Lemma 3.15, Lemma 3.16, and Lemma 3.17.
- `Papers.arxiv_2501_00493.totalRBA_embedsInto_complexFrame`: prime-filter frame representation
  theorem for total residuated Boolean algebras (Proposition 3.18, `example.tex:442-444`).
- `Papers.arxiv_2501_00493.partialRBA_iff_exists_primeFilters`,
  `Papers.arxiv_2501_00493.partialRBA_iff_exists_primeFilters_type0`: Theorem 3.19
  (`example.tex:468-480`).
- `Papers.arxiv_2501_00493.not_partialRBA_allPrimeFilters_embedding`,
  `Papers.arxiv_2501_00493.not_partialRBA_allPrimeFilters_mul`,
  `Papers.arxiv_2501_00493.not_partialB1_condRDivSwapped`: compiling counterexamples to the
  Section 3.3 statement discrepancies (see `README.md` `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2501_00493

open PaperLib

universe u v

/-! ### Residuated frames and complex residuated Boolean algebras (Section 3.3) -/

/-- Definition 3.12 (`example.tex:345-354`): a residuated frame `𝔉 = (P, I, R)` satisfying `(U4)`
and `(U5)` (`(U1)`--`(U3)` hold automatically for Lean equality). -/
abbrev ResiduatedFrame := PaperLib.ResiduatedFrame

/-- The complex Boolean algebra `B_𝔉` of a residuated frame `𝔉` (`example.tex:405-411`). -/
abbrev ComplexAlgebra (𝔉 : ResiduatedFrame.{u}) := PaperLib.ResiduatedFrame.ComplexAlgebra 𝔉

/-! ### Concrete genuinely nonassociative residuated Boolean algebra -/

/-- A 3-element residuated frame with unit `{0}` and nonassociative multiplication `(1, 1) ↦ 2`
and `(2, 1) ↦ 1`, witnessing non-vacuity of genuinely nonassociative residuated Boolean algebras. -/
abbrev nonAssocFrame : ResiduatedFrame.{0} where
  carrier := Fin 3
  unit := {0}
  rel := {t | (t.1 = 0 ∧ t.2.1 = t.2.2) ∨ (t.2.1 = 0 ∧ t.1 = t.2.2) ∨
    (t.1 = 1 ∧ t.2.1 = 1 ∧ t.2.2 = 2) ∨ (t.1 = 2 ∧ t.2.1 = 1 ∧ t.2.2 = 1)}
  unit_exists x := ⟨0, rfl, 0, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inl ⟨rfl, rfl⟩⟩
  unit_eq {x y z} hy h := by
    have hy0 : y = 0 := hy
    subst hy0
    rcases h with (⟨hx0, hz⟩ | ⟨_, hxz⟩ | ⟨_, h10, _⟩ | ⟨_, h10, _⟩) |
      (⟨_, hxz⟩ | ⟨hx0, hz⟩ | ⟨h10, _, _⟩ | ⟨h20, _, _⟩)
    · exact hx0.trans hz
    · exact hxz
    · cases h10
    · cases h10
    · exact hxz
    · exact hx0.trans hz
    · cases h10
    · cases h20

/-- The complex residuated Boolean algebra of `nonAssocFrame` has a genuinely nonassociative
product: `({1} * {1}) * {1} ≠ {1} * ({1} * {1})`. -/
theorem nonAssocComplexAlgebra_not_assoc :
    ∃ a b c : ComplexAlgebra nonAssocFrame, (a * b) * c ≠ a * (b * c) := by
  let a : ComplexAlgebra nonAssocFrame := ⟨{(1 : Fin 3)}⟩
  refine ⟨a, a, a, fun heq ↦ ?_⟩
  have h1_lhs : (1 : Fin 3) ∈ ((a * a) * a).val :=
    ⟨2, ⟨1, rfl, 1, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩,
      1, rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩
  have h1_rhs : (1 : Fin 3) ∈ (a * (a * a)).val := heq ▸ h1_lhs
  rcases h1_rhs with ⟨x, hx, y, ⟨u, hu, v, hv, huv⟩, hxy⟩
  have hx1 : x = 1 := hx
  have hu1 : u = 1 := hu
  have hv1 : v = 1 := hv
  subst hx1 hu1 hv1
  have hy2 : y = 2 := by
    simp only [nonAssocFrame, Set.mem_ofPred_eq] at huv
    rcases huv with ⟨h10, _⟩ | ⟨h10, _⟩ | ⟨_, _, hy⟩ | ⟨h12, _, _⟩
    · exact absurd h10 (by decide)
    · exact absurd h10 (by decide)
    · exact hy
    · exact absurd h12 (by decide)
  subst hy2
  simp only [nonAssocFrame, Set.mem_ofPred_eq] at hxy
  rcases hxy with ⟨h10, _⟩ | ⟨h20, _⟩ | ⟨_, h21, _⟩ | ⟨h12, _, _⟩
  · exact absurd h10 (by decide)
  · exact absurd h20 (by decide)
  · exact absurd h21 (by decide)
  · exact absurd h12 (by decide)

/-! ### Associated ternary relations on prime filters (`example.tex:358-365`) -/

/-- Ternary relation `ℛ_B(F, G, H)` on filters of a total residuated Boolean algebra `B`:
`∀ a b, a ∈ F → b ∈ G → a * b ∈ H`. -/
abbrev relOfTotalRBA {B : Type u} [ResiduatedBooleanAlgebra B] (F G H : Order.PFilter B) : Prop :=
  PaperLib.ResiduatedBooleanAlgebra.primeRel F G H

/-- Definition 3.13 (`example.tex:358-365`): ternary relation `ℛ_B(F, G, H)` on partial prime
filters of a partial residuated Boolean algebra `B`, requiring compatibility with all defined
products, left residuals, and right residuals. -/
@[expose]
def relOfPartialRBA (B : PartialRBA.{u}) (F G H : PartialPrimeFilter B) : Prop :=
  (∀ a b c, B.mul a b = some c → a ∈ F → b ∈ G → c ∈ H) ∧
  (∀ a b c, B.ldiv a b = some c → a ∈ F → c ∈ G → b ∈ H) ∧
  (∀ a b c, B.rdiv b a = some c → c ∈ F → a ∈ G → b ∈ H)

/-- Pulling back a `relOfTotalRBA`-related triple of prime filters along an embedding `e` yields a
`relOfPartialRBA`-related triple of partial prime filters. -/
theorem relOfPartialRBA_comap {B : PartialRBA.{u}} {A : Type v} [ResiduatedBooleanAlgebra A]
    (e : B.Embedding A) {F G H : Order.PFilter A} (hF : F.IsPrime) (hG : G.IsPrime)
    (hH : H.IsPrime) (hrel : relOfTotalRBA F G H) :
    relOfPartialRBA B (PartialPrimeFilter.comap e F hF)
      (PartialPrimeFilter.comap e G hG) (PartialPrimeFilter.comap e H hH) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c hc ha hb
    change e.toFun c ∈ H
    rw [e.map_mul a b c hc]
    exact (PaperLib.ResiduatedBooleanAlgebra.primeRel_iff_ldiv F G H).mp hrel
      (e.toFun a) (e.toFun a * e.toFun b) ha
      (G.mem_of_le (PaperLib.ResiduatedGroupoid.le_ldiv_mul (e.toFun a) (e.toFun b)) hb)
  · intro a b c hc ha hcG
    have hc' : PaperLib.ResiduatedGroupoid.ldiv (e.toFun a) (e.toFun b) ∈ G := by
      rwa [← e.map_ldiv a b c hc]
    exact (PaperLib.ResiduatedBooleanAlgebra.primeRel_iff_ldiv F G H).mp hrel
      (e.toFun a) (e.toFun b) ha hc'
  · intro a b c hc hcF haG
    have hc' : PaperLib.ResiduatedGroupoid.rdiv (e.toFun b) (e.toFun a) ∈ F := by
      rwa [← e.map_rdiv b a c hc]
    exact (PaperLib.ResiduatedBooleanAlgebra.primeRel_iff_rdiv F G H).mp hrel
      (e.toFun a) (e.toFun b) hc' haG

/-! ### Prime filter frame lemmas (`example.tex:335-440`) -/

/-- Lemma 3.15 (`r-eqv`, `(i) ↔ (ii)`, `example.tex:392-400`): equivalence of product and
left-residual clauses for `relOfTotalRBA`. -/
theorem relOfTotalRBA_iff_ldiv {B : Type u} [ResiduatedBooleanAlgebra B]
    (F G H : Order.PFilter B) :
    relOfTotalRBA F G H ↔
      ∀ a b : B, a ∈ F → PaperLib.ResiduatedGroupoid.ldiv a b ∈ G → b ∈ H :=
  PaperLib.ResiduatedBooleanAlgebra.primeRel_iff_ldiv F G H

/-- Lemma 3.15 (`r-eqv`, `(i) ↔ (iii)`, `example.tex:392-400`): equivalence of product and
right-residual clauses for `relOfTotalRBA`. -/
theorem relOfTotalRBA_iff_rdiv {B : Type u} [ResiduatedBooleanAlgebra B]
    (F G H : Order.PFilter B) :
    relOfTotalRBA F G H ↔
      ∀ a b : B, PaperLib.ResiduatedGroupoid.rdiv b a ∈ F → a ∈ G → b ∈ H :=
  PaperLib.ResiduatedBooleanAlgebra.primeRel_iff_rdiv F G H

/-- Proposition 3.14 (`unital-filters`, `example.tex:367-370`): existence of left and right unital
prime filters for any prime filter `F` of a total residuated Boolean algebra. -/
theorem exists_unital_prime_filters {B : Type u} [ResiduatedBooleanAlgebra B]
    {F : Order.PFilter B} (hF : F.IsPrime) :
    ∃ P Q : Order.PFilter B, P.IsPrime ∧ Q.IsPrime ∧ (1 : B) ∈ P ∧ (1 : B) ∈ Q ∧
      relOfTotalRBA F P F ∧ relOfTotalRBA Q F F :=
  PaperLib.ResiduatedBooleanAlgebra.exists_unital_primes hF

/-- Corollary 3.11 (`product2prime`, `example.tex:335-338`): simultaneous prime extensions
`F' ≥ F` and `G' ≥ G` satisfying `relOfTotalRBA F' G' H`. -/
theorem exists_prime_filters_relOfTotalRBA {B : Type u} [ResiduatedBooleanAlgebra B]
    {F G H : Order.PFilter B} (hH : H.IsPrime) (hmul : ∀ x ∈ F, ∀ y ∈ G, x * y ∈ H) :
    ∃ F' G' : Order.PFilter B, F'.IsPrime ∧ G'.IsPrime ∧ F ≤ F' ∧ G ≤ G' ∧
      relOfTotalRBA F' G' H :=
  PaperLib.ResiduatedBooleanAlgebra.exists_primes_primeRel hH hmul

/-- Lemma 3.16(1) (`r-exist`, `example.tex:417`): multiplicative witness prime filters. -/
theorem relOfTotalRBA_exists_mul {B : Type u} [ResiduatedBooleanAlgebra B]
    {H : Order.PFilter B} (hH : H.IsPrime) {a b : B} (hab : a * b ∈ H) :
    ∃ F G : Order.PFilter B, F.IsPrime ∧ G.IsPrime ∧ a ∈ F ∧ b ∈ G ∧ relOfTotalRBA F G H :=
  PaperLib.ResiduatedBooleanAlgebra.primeRel_exists_mul hH hab

/-- Lemma 3.16(2) (`r-exist`, `example.tex:418`): left-residual witness prime filters. -/
theorem relOfTotalRBA_exists_ldiv {B : Type u} [ResiduatedBooleanAlgebra B]
    {G : Order.PFilter B} {a b : B} (hnot : PaperLib.ResiduatedGroupoid.ldiv a b ∉ G) :
    ∃ F H : Order.PFilter B, F.IsPrime ∧ H.IsPrime ∧ a ∈ F ∧ b ∉ H ∧ relOfTotalRBA F G H :=
  PaperLib.ResiduatedBooleanAlgebra.primeRel_exists_ldiv hnot

/-- Lemma 3.16(3) (`r-exist`, `example.tex:419`): right-residual witness prime filters. -/
theorem relOfTotalRBA_exists_rdiv {B : Type u} [ResiduatedBooleanAlgebra B]
    {F : Order.PFilter B} {a b : B} (hnot : PaperLib.ResiduatedGroupoid.rdiv b a ∉ F) :
    ∃ G H : Order.PFilter B, G.IsPrime ∧ H.IsPrime ∧ a ∈ G ∧ b ∉ H ∧ relOfTotalRBA F G H :=
  PaperLib.ResiduatedBooleanAlgebra.primeRel_exists_rdiv hnot

/-- Lemma 3.17 (`sep-filter-partial`, `example.tex:434-437`): in any partial residuated Boolean
algebra `B`, if `¬ B.le a b`, there exists a partial prime filter containing `a` and omitting
`b`. -/
theorem exists_partialPrimeFilter_separating {B : PartialRBA.{u}} (hB : B.IsPartialRBA)
    {a b : B.carrier} (h : ¬ B.le a b) :
    ∃ F : PartialPrimeFilter B, a ∈ F ∧ b ∉ F := by
  rcases hB.1 with ⟨A, _, ⟨e⟩⟩
  have hnot : ¬ e.toFun a ≤ e.toFun b := fun hle ↦ h ((e.map_le_iff a b).mp hle)
  obtain ⟨P, hPp, haP, hbP⟩ := exists_prime_filter_separating hnot
  exact ⟨PartialPrimeFilter.comap e P hPp, haP, hbP⟩

/-! ### Associated residuated frame and representation of total RBAs (`example.tex:442-444`) -/

/-- Associated residuated frame `𝔉_B` of a total residuated Boolean algebra `B`. -/
abbrev associatedFrameOfTotal (B : Type u) [ResiduatedBooleanAlgebra B] : ResiduatedFrame.{u} :=
  PaperLib.ResiduatedBooleanAlgebra.associatedFrame B

/-- Canonical prime-filter embedding `a ↦ {F | a ∈ F}` of a total residuated Boolean algebra `B`
into the complex residuated Boolean algebra of `associatedFrameOfTotal B` (repaired Proposition
3.18, `example.tex:442-444`). -/
def totalRBAEmbedding (B : Type u) [ResiduatedBooleanAlgebra B] :
    (PartialRBA.ofTotal B).Embedding (ComplexAlgebra (associatedFrameOfTotal B)) where
  toFun := PaperLib.ResiduatedBooleanAlgebra.toComplexAlgebra
  injective := PaperLib.ResiduatedBooleanAlgebra.toComplexAlgebra_injective B
  map_one := PaperLib.ResiduatedBooleanAlgebra.toComplexAlgebra_one B
  map_top := PaperLib.ResiduatedBooleanAlgebra.toComplexAlgebra_top B
  map_bot := PaperLib.ResiduatedBooleanAlgebra.toComplexAlgebra_bot B
  map_mul a b c hc := by
    cases Option.some.inj hc
    exact PaperLib.ResiduatedBooleanAlgebra.toComplexAlgebra_mul a b
  map_ldiv a b c hc := by
    cases Option.some.inj hc
    exact PaperLib.ResiduatedBooleanAlgebra.toComplexAlgebra_ldiv a b
  map_rdiv a b c hc := by
    cases Option.some.inj hc
    exact PaperLib.ResiduatedBooleanAlgebra.toComplexAlgebra_rdiv a b
  map_sup a b c hc := by
    cases Option.some.inj hc
    exact PaperLib.ResiduatedBooleanAlgebra.toComplexAlgebra_sup a b
  map_inf a b c hc := by
    cases Option.some.inj hc
    exact PaperLib.ResiduatedBooleanAlgebra.toComplexAlgebra_inf a b
  map_neg a c hc := by
    cases Option.some.inj hc
    exact PaperLib.ResiduatedBooleanAlgebra.toComplexAlgebra_compl a
  map_le_iff := PaperLib.ResiduatedBooleanAlgebra.toComplexAlgebra_le_iff

/-- Representation theorem for total residuated Boolean algebras (repaired Proposition 3.18,
`example.tex:442-444`): every total residuated Boolean algebra `B` embeds into the complex
residuated Boolean algebra of its associated residuated frame `𝔉_B`. -/
theorem totalRBA_embedsInto_complexFrame (B : Type u) [ResiduatedBooleanAlgebra B] :
    (PartialRBA.ofTotal B).EmbedsInto (ComplexAlgebra (associatedFrameOfTotal B)) :=
  ⟨totalRBAEmbedding B⟩

/-! ### Characterization theorem `partial-B1` (`example.tex:468-480`) -/

/-- Separation condition `(S)` of Theorem 3.19 (`partial-B1`, `example.tex:472`). -/
@[expose]
def CondS (B : PartialRBA.{u}) (ℱ : Set (PartialPrimeFilter B)) : Prop :=
  ∀ a b : B.carrier, ¬ B.le a b → ∃ F ∈ ℱ, a ∈ F ∧ b ∉ F

/-- Product witness condition `(M⊗)` of Theorem 3.19 (`partial-B1`, `example.tex:473`). -/
@[expose]
def CondMul (B : PartialRBA.{u}) (ℱ : Set (PartialPrimeFilter B)) : Prop :=
  ∀ H ∈ ℱ, ∀ a b c : B.carrier, B.mul a b = some c → c ∈ H →
    ∃ F ∈ ℱ, ∃ G ∈ ℱ, a ∈ F ∧ b ∈ G ∧ relOfPartialRBA B F G H

/-- Left residual witness condition `(M\)` of Theorem 3.19 (`partial-B1`, `example.tex:474-475`). -/
@[expose]
def CondLDiv (B : PartialRBA.{u}) (ℱ : Set (PartialPrimeFilter B)) : Prop :=
  ∀ G ∈ ℱ, ∀ a b c : B.carrier, B.ldiv a b = some c → c ∉ G →
    ∃ F ∈ ℱ, ∃ H ∈ ℱ, a ∈ F ∧ b ∉ H ∧ relOfPartialRBA B F G H

/-- Repaired right residual witness condition `(M/)` of Theorem 3.19 (`partial-B1`), with `b / a`
matching Lemma 3.16(3) (`r-exist`) and Definition 3.13 (`example.tex:419`, `363`). -/
@[expose]
def CondRDiv (B : PartialRBA.{u}) (ℱ : Set (PartialPrimeFilter B)) : Prop :=
  ∀ F ∈ ℱ, ∀ a b c : B.carrier, B.rdiv b a = some c → c ∉ F →
    ∃ G ∈ ℱ, ∃ H ∈ ℱ, a ∈ G ∧ b ∉ H ∧ relOfPartialRBA B F G H

/-- Unit witness condition `(M1)` of Theorem 3.19 (`partial-B1`, `example.tex:478`). -/
@[expose]
def CondOne (B : PartialRBA.{u}) (ℱ ℐ : Set (PartialPrimeFilter B)) : Prop :=
  ∀ F ∈ ℱ, ∃ G₁ ∈ ℐ, ∃ G₂ ∈ ℐ, relOfPartialRBA B F G₁ F ∧ relOfPartialRBA B G₂ F F

/-- Literal swapped-argument `(M/)` condition from lines 476--477 of `example.tex`
(`arXiv:2501.00493v1`) (`a / b ∉ F → ∃ G H ∈ ℱ, a ∈ G ∧ b ∉ H ∧ ℛ_B(F, G, H)`), recorded for the
statement discrepancy counterexample. -/
@[expose]
def CondRDivSwapped (B : PartialRBA.{u}) (ℱ : Set (PartialPrimeFilter B)) : Prop :=
  ∀ F ∈ ℱ, ∀ a b c : B.carrier, B.rdiv a b = some c → c ∉ F →
    ∃ G ∈ ℱ, ∃ H ∈ ℱ, a ∈ G ∧ b ∉ H ∧ relOfPartialRBA B F G H

private abbrev frameOfFilterFamily (B : PartialRBA.{u}) (hneg : B.HasTotalNeg)
    (hunit : B.HasUnitMul) (ℱ ℐ : Set (PartialPrimeFilter B))
    (hℐsub : ℐ ⊆ ℱ) (hℐone : ∀ F ∈ ℐ, B.one ∈ F) (hM1 : CondOne B ℱ ℐ) :
    ResiduatedFrame.{u} where
  carrier := {F : PartialPrimeFilter B // F ∈ ℱ}
  unit := {F | F.1 ∈ ℐ}
  rel := {t | relOfPartialRBA B t.1.1 t.2.1.1 t.2.2.1}
  unit_exists F := by
    obtain ⟨G₁, hG₁, G₂, hG₂, h1, h2⟩ := hM1 F.1 F.2
    exact ⟨⟨G₁, hℐsub hG₁⟩, hG₁, ⟨G₂, hℐsub hG₂⟩, hG₂, h1, h2⟩
  unit_eq {F U H} hU hrel := by
    apply Subtype.ext
    apply PartialPrimeFilter.eq_of_subset hneg
    intro a ha
    have h1U : B.one ∈ U.1 := hℐone U.1 hU
    rcases hrel with hFUH | hUFH
    · exact hFUH.1 a B.one a (hunit a).2 ha h1U
    · exact hUFH.1 B.one a a (hunit a).1 h1U ha

/-- Theorem 3.19 (`partial-B1`, `example.tex:468-480`, repaired with `CondRDiv`): under
`HasTotalNeg` and `HasUnitMul`, a partial structure `B` is a partial residuated Boolean algebra iff
its underlying lattice part is a partial bounded lattice and there exist families `ℐ ⊆ ℱ` of
partial prime filters of `B` with `1 ∈ F` for all `F ∈ ℐ` satisfying `(S)`, `(M⊗)`, `(M\)`,
repaired `(M/)`, and `(M1)`. -/
theorem partialRBA_iff_exists_primeFilters (B : PartialRBA.{u})
    (hneg : B.HasTotalNeg) (hunit : B.HasUnitMul) :
    B.IsPartialRBA ↔
      B.toPartialBoundedLattice.IsPartialBoundedLattice ∧
      ∃ (ℱ ℐ : Set (PartialPrimeFilter B)),
        ℐ ⊆ ℱ ∧ (∀ F ∈ ℐ, B.one ∈ F) ∧
        CondS B ℱ ∧ CondMul B ℱ ∧ CondLDiv B ℱ ∧ CondRDiv B ℱ ∧ CondOne B ℱ ℐ := by
  constructor
  · rintro ⟨⟨A, _, ⟨e⟩⟩, _⟩
    refine ⟨⟨A, inferInstance, inferInstance, ⟨e.toPartialBoundedLatticeEmbedding⟩⟩, ?_⟩
    let ℱ : Set (PartialPrimeFilter B) :=
      {P | ∃ (F : Order.PFilter A) (hF : F.IsPrime), PartialPrimeFilter.comap e F hF = P}
    let ℐ : Set (PartialPrimeFilter B) := {P ∈ ℱ | B.one ∈ P}
    refine ⟨ℱ, ℐ, fun _ h ↦ h.1, fun _ h ↦ h.2, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b hnot
      have hnot' : ¬ e.toFun a ≤ e.toFun b := fun hle ↦ hnot ((e.map_le_iff a b).mp hle)
      obtain ⟨F, hFp, haF, hbF⟩ := exists_prime_filter_separating hnot'
      exact ⟨PartialPrimeFilter.comap e F hFp, ⟨F, hFp, rfl⟩, haF, hbF⟩
    · rintro H ⟨H', hH'p, rfl⟩ a b c hc hcH
      have habH' : e.toFun a * e.toFun b ∈ H' := by rwa [← e.map_mul a b c hc]
      obtain ⟨F', G', hF'p, hG'p, haF', hbG', hrel⟩ := relOfTotalRBA_exists_mul hH'p habH'
      exact ⟨PartialPrimeFilter.comap e F' hF'p, ⟨F', hF'p, rfl⟩,
        PartialPrimeFilter.comap e G' hG'p, ⟨G', hG'p, rfl⟩,
        haF', hbG', relOfPartialRBA_comap e hF'p hG'p hH'p hrel⟩
    · rintro G ⟨G', hG'p, rfl⟩ a b c hc hcG
      have hnot' : PaperLib.ResiduatedGroupoid.ldiv (e.toFun a) (e.toFun b) ∉ G' := by
        rwa [← e.map_ldiv a b c hc]
      obtain ⟨F', H', hF'p, hH'p, haF', hbH', hrel⟩ := relOfTotalRBA_exists_ldiv hnot'
      exact ⟨PartialPrimeFilter.comap e F' hF'p, ⟨F', hF'p, rfl⟩,
        PartialPrimeFilter.comap e H' hH'p, ⟨H', hH'p, rfl⟩,
        haF', hbH', relOfPartialRBA_comap e hF'p hG'p hH'p hrel⟩
    · rintro F ⟨F', hF'p, rfl⟩ a b c hc hcF
      have hnot' : PaperLib.ResiduatedGroupoid.rdiv (e.toFun b) (e.toFun a) ∉ F' := by
        rwa [← e.map_rdiv b a c hc]
      obtain ⟨G', H', hG'p, hH'p, haG', hbH', hrel⟩ := relOfTotalRBA_exists_rdiv hnot'
      exact ⟨PartialPrimeFilter.comap e G' hG'p, ⟨G', hG'p, rfl⟩,
        PartialPrimeFilter.comap e H' hH'p, ⟨H', hH'p, rfl⟩,
        haG', hbH', relOfPartialRBA_comap e hF'p hG'p hH'p hrel⟩
    · rintro F ⟨F', hF'p, rfl⟩
      obtain ⟨P', Q', hP'p, hQ'p, h1P', h1Q', hFPF, hQFF⟩ :=
        exists_unital_prime_filters hF'p
      have h1P : B.one ∈ PartialPrimeFilter.comap e P' hP'p := by
        change e.toFun B.one ∈ P'; rw [e.map_one]; exact h1P'
      have h1Q : B.one ∈ PartialPrimeFilter.comap e Q' hQ'p := by
        change e.toFun B.one ∈ Q'; rw [e.map_one]; exact h1Q'
      exact ⟨PartialPrimeFilter.comap e P' hP'p, ⟨⟨P', hP'p, rfl⟩, h1P⟩,
        PartialPrimeFilter.comap e Q' hQ'p, ⟨⟨Q', hQ'p, rfl⟩, h1Q⟩,
        relOfPartialRBA_comap e hF'p hP'p hF'p hFPF,
        relOfPartialRBA_comap e hQ'p hF'p hF'p hQFF⟩
  · rintro ⟨hlat, ℱ, ℐ, hℐsub, hℐone, hS, hMul, hLDiv, hRDiv, hOne⟩
    have hpos : B.toPartialBoundedLattice.IsCompatiblePoset :=
      (PartialBoundedLattice.isPartialBoundedLattice_iff_isCompatiblePoset _).mp hlat
    let 𝔉 : ResiduatedFrame.{u} := frameOfFilterFamily B hneg hunit ℱ ℐ hℐsub hℐone hOne
    refine ⟨⟨ComplexAlgebra 𝔉, inferInstance, ⟨?_⟩⟩, hneg⟩
    refine
      { toFun := fun a ↦ ⟨{F | a ∈ F.1}⟩
        injective := fun a b hab ↦ ?_
        map_one := ?_
        map_top := PaperLib.ResiduatedFrame.ComplexAlgebra.ext
          (Set.eq_univ_of_forall fun F ↦ F.1.top_mem)
        map_bot := PaperLib.ResiduatedFrame.ComplexAlgebra.ext
          (Set.eq_empty_of_forall_notMem fun F hbot ↦ F.1.bot_notMem hbot)
        map_mul := fun a b c hc ↦ ?_
        map_ldiv := fun a b c hc ↦ ?_
        map_rdiv := fun a b c hc ↦ ?_
        map_sup := fun a b c hc ↦ ?_
        map_inf := fun a b c hc ↦ ?_
        map_neg := fun a c hc ↦ ?_
        map_le_iff := fun a b ↦ ?_ }
    · have hset : {F : {F : PartialPrimeFilter B // F ∈ ℱ} | a ∈ F.1} = {F | b ∈ F.1} :=
        congrArg PaperLib.ResiduatedFrame.ComplexAlgebra.val hab
      apply hpos.le_antisymm
      · by_contra hnot
        obtain ⟨F, hFℱ, haF, hbF⟩ := hS a b hnot
        have hmem : (⟨F, hFℱ⟩ : {F : PartialPrimeFilter B // F ∈ ℱ}) ∈ {F | b ∈ F.1} := by
          rw [← hset]; exact haF
        exact hbF hmem
      · by_contra hnot
        obtain ⟨F, hFℱ, hbF, haF⟩ := hS b a hnot
        have hmem : (⟨F, hFℱ⟩ : {F : PartialPrimeFilter B // F ∈ ℱ}) ∈ {F | a ∈ F.1} := by
          rw [hset]; exact hbF
        exact haF hmem
    · apply PaperLib.ResiduatedFrame.ComplexAlgebra.ext
      ext F
      constructor
      · intro h1F
        obtain ⟨G₁, hG₁ℐ, _, _, hrel, _⟩ := hOne F.1 F.2
        have hGF : G₁ = F.1 := by
          apply PartialPrimeFilter.eq_of_subset hneg
          intro a ha
          exact hrel.1 B.one a a (hunit a).1 h1F ha
        change F.1 ∈ ℐ
        rwa [← hGF]
      · intro hFℐ
        exact hℐone F.1 hFℐ
    · apply PaperLib.ResiduatedFrame.ComplexAlgebra.ext
      ext H
      constructor
      · intro hcH
        obtain ⟨F, hFℱ, G, hGℱ, haF, hbG, hrel⟩ := hMul H.1 H.2 a b c hc hcH
        exact ⟨⟨F, hFℱ⟩, haF, ⟨G, hGℱ⟩, hbG, hrel⟩
      · rintro ⟨F, haF, G, hbG, hrel⟩
        exact hrel.1 a b c hc haF hbG
    · apply PaperLib.ResiduatedFrame.ComplexAlgebra.ext
      ext G
      constructor
      · intro hcG F H hrel haF
        exact hrel.2.1 a b c hc haF hcG
      · intro hG
        by_contra hcG
        obtain ⟨F, hFℱ, H, hHℱ, haF, hbH, hrel⟩ := hLDiv G.1 G.2 a b c hc hcG
        exact hbH (hG ⟨F, hFℱ⟩ ⟨H, hHℱ⟩ hrel haF)
    · apply PaperLib.ResiduatedFrame.ComplexAlgebra.ext
      ext F
      constructor
      · intro hcF G H hrel hbG
        exact hrel.2.2 b a c hc hcF hbG
      · intro hF
        by_contra hcF
        obtain ⟨G, hGℱ, H, hHℱ, hbG, haH, hrel⟩ := hRDiv F.1 F.2 b a c hc hcF
        exact haH (hF ⟨G, hGℱ⟩ ⟨H, hHℱ⟩ hrel hbG)
    · rcases hpos.sup_spec a b c hc with ⟨hac, hbc, _⟩
      apply PaperLib.ResiduatedFrame.ComplexAlgebra.ext
      ext F
      exact ⟨fun hcF ↦ F.1.sup_mem hc hcF,
        fun h ↦ h.elim (F.1.mem_of_le hac) (F.1.mem_of_le hbc)⟩
    · rcases hpos.inf_spec a b c hc with ⟨hca, hcb, _⟩
      apply PaperLib.ResiduatedFrame.ComplexAlgebra.ext
      ext F
      exact ⟨fun hcF ↦ ⟨F.1.mem_of_le hca hcF, F.1.mem_of_le hcb hcF⟩,
        fun ⟨haF, hbF⟩ ↦ F.1.inf_mem haF hbF hc⟩
    · apply PaperLib.ResiduatedFrame.ComplexAlgebra.ext
      ext F
      exact F.1.neg_mem_iff hneg hc
    · constructor
      · intro hsub
        by_contra hnot
        obtain ⟨F, hFℱ, haF, hbF⟩ := hS a b hnot
        exact hbF (hsub (a := ⟨F, hFℱ⟩) haF)
      · intro hab F haF
        exact F.1.mem_of_le hab haF

/-- Specialization of Theorem 3.19 (`partial-B1`) to `Type 0`. -/
theorem partialRBA_iff_exists_primeFilters_type0 (B : PartialRBA.{0})
    (hneg : B.HasTotalNeg) (hunit : B.HasUnitMul) :
    B.IsPartialRBA ↔
      B.toPartialBoundedLattice.IsPartialBoundedLattice ∧
      ∃ (ℱ ℐ : Set (PartialPrimeFilter B)),
        ℐ ⊆ ℱ ∧ (∀ F ∈ ℐ, B.one ∈ F) ∧
        CondS B ℱ ∧ CondMul B ℱ ∧ CondLDiv B ℱ ∧ CondRDiv B ℱ ∧ CondOne B ℱ ℐ :=
  partialRBA_iff_exists_primeFilters.{0} B hneg hunit

/-! ### Compiling counterexamples for Section 3.3 statement discrepancies -/

/-- Decidable check testing whether two elements of `Fin 3 → Bool` are comparable or
complementary. -/
def fin3CmpOrCompl (a b : Fin 3 → Bool) : Bool :=
  ((!a 0 || b 0) && (!a 1 || b 1) && (!a 2 || b 2)) ||
  ((!b 0 || a 0) && (!b 1 || a 1) && (!b 2 || a 2)) ||
  (decide (b 0 = !a 0) && decide (b 1 = !a 1) && decide (b 2 = !a 2))

private lemma bool_le_iff_imp (x y : Bool) : x ≤ y ↔ (!x || y) = true := by
  cases x <;> cases y <;> simp [Bool.le_iff_imp]

private lemma fin3CmpOrCompl_eq_true_iff (a b : Fin 3 → Bool) :
    fin3CmpOrCompl a b = true ↔ a ≤ b ∨ b ≤ a ∨ b = aᶜ := by
  have hle : ∀ x y : Fin 3 → Bool,
      ((!x 0 || y 0) && (!x 1 || y 1) && (!x 2 || y 2)) = true ↔ x ≤ y := by
    intro x y
    constructor
    · intro h i
      simp only [Bool.and_eq_true] at h
      rcases i with ⟨n, hn⟩
      match n with
      | 0 => exact (bool_le_iff_imp (x 0) (y 0)).mpr h.1.1
      | 1 => exact (bool_le_iff_imp (x 1) (y 1)).mpr h.1.2
      | 2 => exact (bool_le_iff_imp (x 2) (y 2)).mpr h.2
    · intro h
      simp only [Bool.and_eq_true]
      exact ⟨⟨(bool_le_iff_imp _ _).mp (h 0), (bool_le_iff_imp _ _).mp (h 1)⟩,
        (bool_le_iff_imp _ _).mp (h 2)⟩
  have hcompl :
      (decide (b 0 = !a 0) && decide (b 1 = !a 1) && decide (b 2 = !a 2)) = true ↔ b = aᶜ := by
    constructor
    · intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      funext i
      rcases i with ⟨n, hn⟩
      match n with
      | 0 => exact h.1.1
      | 1 => exact h.1.2
      | 2 => exact h.2
    · intro h
      subst h
      simp
  unfold fin3CmpOrCompl
  rw [Bool.or_eq_true, Bool.or_eq_true, hle a b, hle b a, hcompl, or_assoc]

/-- The 8-element partial substructure of `Fin 3 → Bool` with product `⊗ = ∧`, unit `1 = ⊤`, and
`sup`/`inf` defined only on comparable pairs and complementary pairs `(a, aᶜ)`. -/
abbrev partialFin3RBA : PartialRBA.{0} where
  carrier := Fin 3 → Bool
  mul a b := some (a * b)
  ldiv _ _ := none
  rdiv _ _ := none
  sup a b := if fin3CmpOrCompl a b then some (a ⊔ b) else none
  inf a b := if fin3CmpOrCompl a b then some (a ⊓ b) else none
  neg a := some aᶜ
  one := 1
  top := ⊤
  bot := ⊥
  leRel := {p | p.1 ≤ p.2}

/-- `partialFin3RBA` is a genuine partial residuated Boolean algebra. -/
theorem partialFin3RBA_isPartialRBA : partialFin3RBA.IsPartialRBA := by
  refine ⟨⟨Fin 3 → Bool, inferInstance, ⟨?_⟩⟩, ?_⟩
  · refine
      { toFun := id
        injective := Function.injective_id
        map_one := rfl
        map_top := rfl
        map_bot := rfl
        map_mul := fun _ _ _ h ↦ (Option.some.inj h).symm
        map_ldiv := fun _ _ _ h ↦ by cases h
        map_rdiv := fun _ _ _ h ↦ by cases h
        map_sup := fun (a : Fin 3 → Bool) (b : Fin 3 → Bool) (c : Fin 3 → Bool) h ↦ by
          change (if fin3CmpOrCompl a b then some (a ⊔ b) else none) = some c at h
          split_ifs at h
          exact (Option.some.inj h).symm
        map_inf := fun (a : Fin 3 → Bool) (b : Fin 3 → Bool) (c : Fin 3 → Bool) h ↦ by
          change (if fin3CmpOrCompl a b then some (a ⊓ b) else none) = some c at h
          split_ifs at h
          exact (Option.some.inj h).symm
        map_neg := fun _ _ h ↦ (Option.some.inj h).symm
        map_le_iff := fun _ _ ↦ Iff.rfl }
  · intro a
    let a' : Fin 3 → Bool := a
    let na : Fin 3 → Bool := a'ᶜ
    have hcmp : fin3CmpOrCompl a' na = true :=
      (fin3CmpOrCompl_eq_true_iff a' na).mpr (Or.inr (Or.inr rfl))
    refine ⟨na, rfl, ?_, ?_⟩
    · change (if fin3CmpOrCompl a' na then some (a' ⊔ na) else none) = some (⊤ : Fin 3 → Bool)
      simp [hcmp, na]
    · change (if fin3CmpOrCompl a' na then some (a' ⊓ na) else none) = some (⊥ : Fin 3 → Bool)
      simp [hcmp, na]

/-- `partialFin3RBA` satisfies two-sided unit multiplication `HasUnitMul`. -/
theorem partialFin3RBA_hasUnitMul : partialFin3RBA.HasUnitMul := fun a ↦
  let a' : Fin 3 → Bool := a
  ⟨by change some ((1 : Fin 3 → Bool) * a') = some a'
      rw [PaperLib.UnitalResiduatedGroupoid.one_mul_eq],
   by change some (a' * (1 : Fin 3 → Bool)) = some a'
      rw [PaperLib.UnitalResiduatedGroupoid.mul_one_eq]⟩

private def majPred (a : Fin 3 → Bool) : Prop :=
  ((a 0 && a 1) || (a 0 && a 2) || (a 1 && a 2)) = true

private lemma bool_not_true_le_false (h : true ≤ false) : False := by
  have := (bool_le_iff_imp true false).mp h
  simp at this

private lemma majPred_mono {a b : Fin 3 → Bool} (hab : a ≤ b) (ha : majPred a) : majPred b := by
  have h0 : (!a 0 || b 0) = true := (bool_le_iff_imp (a 0) (b 0)).mp (hab 0)
  have h1 : (!a 1 || b 1) = true := (bool_le_iff_imp (a 1) (b 1)).mp (hab 1)
  have h2 : (!a 2 || b 2) = true := (bool_le_iff_imp (a 2) (b 2)).mp (hab 2)
  unfold majPred at ha ⊢
  cases h0' : a 0 <;> cases h1' : a 1 <;> cases h2' : a 2 <;>
    cases hb0 : b 0 <;> cases hb1 : b 1 <;> cases hb2 : b 2 <;> simp_all

private def majorityPartialPrimeFilter : PartialPrimeFilter partialFin3RBA where
  carrier := {a | majPred a}
  top_mem := by change majPred (⊤ : Fin 3 → Bool); rfl
  bot_notMem := by change ¬ majPred (⊥ : Fin 3 → Bool); unfold majPred; decide
  mem_of_le hab ha := majPred_mono hab ha
  inf_mem {a b c} ha hb hc := by
    let a' : Fin 3 → Bool := a
    let b' : Fin 3 → Bool := b
    let c' : Fin 3 → Bool := c
    change (if fin3CmpOrCompl a' b' then some (a' ⊓ b') else none) = some c' at hc
    split_ifs at hc with hcmp
    have hce : a' ⊓ b' = c' := Option.some.inj hc
    rcases (fin3CmpOrCompl_eq_true_iff a' b').mp hcmp with hab | hba | hcomp
    · change majPred c'
      rw [← hce, inf_eq_left.mpr hab]
      exact ha
    · change majPred c'
      rw [← hce, inf_eq_right.mpr hba]
      exact hb
    · exfalso
      have ha' : ((a' 0 && a' 1) || (a' 0 && a' 2) || (a' 1 && a' 2)) = true := ha
      have hb' : ((b' 0 && b' 1) || (b' 0 && b' 2) || (b' 1 && b' 2)) = true := hb
      rw [hcomp] at hb'
      change ((!a' 0 && !a' 1) || (!a' 0 && !a' 2) || (!a' 1 && !a' 2)) = true at hb'
      cases h0 : a' 0 <;> cases h1 : a' 1 <;> cases h2 : a' 2 <;> simp_all
  sup_mem {a b c} hc hcH := by
    let a' : Fin 3 → Bool := a
    let b' : Fin 3 → Bool := b
    let c' : Fin 3 → Bool := c
    change (if fin3CmpOrCompl a' b' then some (a' ⊔ b') else none) = some c' at hc
    split_ifs at hc with hcmp
    have hce : a' ⊔ b' = c' := Option.some.inj hc
    rcases (fin3CmpOrCompl_eq_true_iff a' b').mp hcmp with hab | hba | hcomp
    · right
      change majPred b'
      rw [← sup_eq_right.mpr hab, hce]
      exact hcH
    · left
      change majPred a'
      rw [← sup_eq_left.mpr hba, hce]
      exact hcH
    · by_cases ha : majPred a'
      · exact Or.inl ha
      · right
        change majPred b'
        rw [hcomp]
        unfold majPred at ha ⊢
        change ((!a' 0 && !a' 1) || (!a' 0 && !a' 2) || (!a' 1 && !a' 2)) = true
        cases h0 : a' 0 <;> cases h1 : a' 1 <;> cases h2 : a' 2 <;> simp_all

/-- Counterexample to the unlabelled Proposition 3.18 in Section 3.3 (`example.tex:442-444`) on
arbitrary partial residuated Boolean algebras: `partialFin3RBA` is a genuine partial residuated
Boolean algebra with `HasUnitMul`, yet its majority partial prime filter `H` admits no partial
prime filter `G` with `relOfPartialRBA partialFin3RBA H G H`. -/
theorem not_partialRBA_allPrimeFilters_embedding :
    partialFin3RBA.IsPartialRBA ∧ partialFin3RBA.HasUnitMul ∧
    ∃ H : PartialPrimeFilter partialFin3RBA,
      ∀ G : PartialPrimeFilter partialFin3RBA, ¬ relOfPartialRBA partialFin3RBA H G H := by
  refine ⟨partialFin3RBA_isPartialRBA, partialFin3RBA_hasUnitMul,
    majorityPartialPrimeFilter, fun G hrel ↦ ?_⟩
  let a0 : Fin 3 → Bool := fun i ↦ decide (i ≠ 0)
  let a1 : Fin 3 → Bool := fun i ↦ decide (i ≠ 1)
  have ha0H : a0 ∈ majorityPartialPrimeFilter := by
    change majPred a0; unfold majPred; rfl
  have ha1H : a1 ∈ majorityPartialPrimeFilter := by
    change majPred a1; unfold majPred; rfl
  have ha0G : a0 ∉ G := by
    intro h
    have hprod : a1 * a0 ∈ majorityPartialPrimeFilter := hrel.1 a1 a0 (a1 * a0) rfl ha1H h
    have hfalse : ¬ majPred (a1 * a0) := by
      unfold majPred
      change ¬ (((a1 0 && a0 0) && (a1 1 && a0 1)) ||
        ((a1 0 && a0 0) && (a1 2 && a0 2)) ||
        ((a1 1 && a0 1) && (a1 2 && a0 2))) = true
      decide
    exact hfalse hprod
  have ha1G : a1 ∉ G := by
    intro h
    have hprod : a0 * a1 ∈ majorityPartialPrimeFilter := hrel.1 a0 a1 (a0 * a1) rfl ha0H h
    have hfalse : ¬ majPred (a0 * a1) := by
      unfold majPred
      change ¬ (((a0 0 && a1 0) && (a0 1 && a1 1)) ||
        ((a0 0 && a1 0) && (a0 2 && a1 2)) ||
        ((a0 1 && a1 1) && (a0 2 && a1 2))) = true
      decide
    exact hfalse hprod
  let na0 : Fin 3 → Bool := a0ᶜ
  have hc0G : na0 ∈ G :=
    (G.neg_mem_iff partialFin3RBA_isPartialRBA.2 (a := a0) (na := na0) rfl).mpr ha0G
  have hle : partialFin3RBA.le na0 a1 := by
    intro i
    rcases i with ⟨n, hn⟩
    match n with
    | 0 => exact (bool_le_iff_imp _ _).mpr rfl
    | 1 => exact (bool_le_iff_imp _ _).mpr rfl
    | 2 => exact (bool_le_iff_imp _ _).mpr rfl
  exact ha1G (G.mem_of_le hle hc0G)

/-- Direct multiplicative-embedding counterexample for Proposition 3.18 (`example.tex:442-444`):
on `partialFin3RBA`, `majorityPartialPrimeFilter` belongs to `ι(⊤)` (`⊤ ∈ H`, with `⊤ ⊗ ⊤ = ⊤`),
yet admits *no* partial prime filters `F, G` at all with `relOfPartialRBA partialFin3RBA F G H`,
so `ι(⊤ ⊗ ⊤) ≠ ι(⊤) ∘ ι(⊤)` even without invoking frame condition `(U4)`. -/
theorem not_partialRBA_allPrimeFilters_mul :
    partialFin3RBA.IsPartialRBA ∧ partialFin3RBA.HasUnitMul ∧
    ∃ H : PartialPrimeFilter partialFin3RBA,
      partialFin3RBA.mul partialFin3RBA.top partialFin3RBA.top = some partialFin3RBA.top ∧
      partialFin3RBA.top ∈ H ∧
      ∀ F G : PartialPrimeFilter partialFin3RBA,
        ¬ relOfPartialRBA partialFin3RBA F G H := by
  refine ⟨partialFin3RBA_isPartialRBA, partialFin3RBA_hasUnitMul,
    majorityPartialPrimeFilter, ?_, majorityPartialPrimeFilter.top_mem, fun F G hrel ↦ ?_⟩
  · change some ((⊤ : Fin 3 → Bool) * (⊤ : Fin 3 → Bool)) = some (⊤ : Fin 3 → Bool)
    exact congrArg some (funext fun _ ↦ rfl)
  · let e0 : Fin 3 → Bool := fun i ↦ decide (i = 0)
    let e1 : Fin 3 → Bool := fun i ↦ decide (i = 1)
    let c0 : Fin 3 → Bool := e0ᶜ
    let c1 : Fin 3 → Bool := e1ᶜ
    have he0F : e0 ∉ F := by
      intro hF0
      have hc0G : c0 ∉ G := by
        intro hG0
        have hbot : e0 * c0 ∈ majorityPartialPrimeFilter := hrel.1 e0 c0 (e0 * c0) rfl hF0 hG0
        have hfalse : ¬ majPred (e0 * c0) := by
          unfold majPred
          change ¬ (((e0 0 && c0 0) && (e0 1 && c0 1)) ||
            ((e0 0 && c0 0) && (e0 2 && c0 2)) ||
            ((e0 1 && c0 1) && (e0 2 && c0 2))) = true
          decide
        exact hfalse hbot
      have he0G : e0 ∈ G := by
        by_contra hnot
        exact hc0G ((G.neg_mem_iff partialFin3RBA_isPartialRBA.2 (a := e0) (na := c0) rfl).mpr hnot)
      have hsq : e0 * e0 ∈ majorityPartialPrimeFilter := hrel.1 e0 e0 (e0 * e0) rfl hF0 he0G
      have hfalse : ¬ majPred (e0 * e0) := by
        unfold majPred
        change ¬ (((e0 0 && e0 0) && (e0 1 && e0 1)) ||
          ((e0 0 && e0 0) && (e0 2 && e0 2)) ||
          ((e0 1 && e0 1) && (e0 2 && e0 2))) = true
        decide
      exact hfalse hsq
    have hc0F : c0 ∈ F :=
      (F.neg_mem_iff partialFin3RBA_isPartialRBA.2 (a := e0) (na := c0) rfl).mpr he0F
    have he1G : e1 ∉ G := by
      intro hG1
      have hprod : c0 * e1 ∈ majorityPartialPrimeFilter := hrel.1 c0 e1 (c0 * e1) rfl hc0F hG1
      have hfalse : ¬ majPred (c0 * e1) := by
        unfold majPred
        change ¬ (((c0 0 && e1 0) && (c0 1 && e1 1)) ||
          ((c0 0 && e1 0) && (c0 2 && e1 2)) ||
          ((c0 1 && e1 1) && (c0 2 && e1 2))) = true
        decide
      exact hfalse hprod
    have hc1G : c1 ∈ G :=
      (G.neg_mem_iff partialFin3RBA_isPartialRBA.2 (a := e1) (na := c1) rfl).mpr he1G
    have hprod : c0 * c1 ∈ majorityPartialPrimeFilter := hrel.1 c0 c1 (c0 * c1) rfl hc0F hc1G
    have hfalse : ¬ majPred (c0 * c1) := by
      unfold majPred
      change ¬ (((c0 0 && c1 0) && (c0 1 && c1 1)) ||
        ((c0 0 && c1 0) && (c0 2 && c1 2)) ||
        ((c0 1 && c1 1) && (c0 2 && c1 2))) = true
      decide
    exact hfalse hprod

/-- Counterexample to the literal swapped-argument `(M/)` condition (`CondRDivSwapped`,
`example.tex:476-477`) in Theorem 3.19 (`partial-B1`): even on the 2-element total residuated
Boolean algebra `Bool`, no family `ℱ` of partial prime filters satisfies both `(S)` and
`CondRDivSwapped`. -/
theorem not_partialB1_condRDivSwapped :
    (PartialRBA.ofTotal Bool).IsPartialRBA ∧
    (PartialRBA.ofTotal Bool).HasUnitMul ∧
    ¬ ∃ ℱ : Set (PartialPrimeFilter (PartialRBA.ofTotal Bool)),
        CondS (PartialRBA.ofTotal Bool) ℱ ∧ CondRDivSwapped (PartialRBA.ofTotal Bool) ℱ := by
  refine ⟨PartialRBA.ofTotal_isPartialRBA Bool, PartialRBA.ofTotal_hasUnitMul Bool, ?_⟩
  rintro ⟨ℱ, hS, hRDiv⟩
  have hnotle : ¬ (PartialRBA.ofTotal Bool).le true false := fun h ↦ bool_not_true_le_false h
  obtain ⟨F, hFℱ, _, _⟩ := hS true false hnotle
  have hrdiv : (PartialRBA.ofTotal Bool).rdiv false true = some false := rfl
  have hfnot : false ∉ F := F.bot_notMem
  obtain ⟨G, _, _, _, hfG, _, _⟩ := hRDiv F hFℱ false true false hrdiv hfnot
  exact G.bot_notMem hfG

end Papers.arxiv_2501_00493

end
