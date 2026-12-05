module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linda Green, Yadunand Sreelesh, Saanvi
   Arora, "Enumeration formulas for (3, 6)-fullerenes", arXiv:2501.09170 (v3),
   https://arxiv.org/abs/2501.09170, DOI: https://doi.org/10.61091/ars167-01. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Factorization.Basic
public import Papers.arxiv_2501_09170.EquivalenceAndGraphIso
public import Papers.arxiv_2501_09170.SignatureCounting
public import Papers.arxiv_2501_09170.Symmetry

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Enumeration of Oriented and Unoriented Trihexes

This module formalizes the main enumeration theorems in Sections 5, 7, 8, and 9 of Linda Green,
Yadunand Sreelesh, and Saanvi Arora, "Enumeration formulas for (3, 6)-fullerenes"
(`arXiv:2501.09170v3`):

- **Section 5 (`sec-(3,6)-fullereneCounts`)**:
  - **Theorem 5.1 (`thm-delta`)**: exact formula for `δ(V)`, the number of trihexes with `V`
    vertices and 3-fold rotational symmetry (`deltaCount_eq_zero_of_not_four_dvd`,
    `deltaCount_eq_zero_of_odd_mod_three_eq_two`, `deltaCount_eq_prod`).
  - **Theorem 5.2 (`thm-$(3,6)$-fullereneCount`)**: exact formula for the number of
    orientation-preserving trihex equivalence classes with `V` vertices
    (`trihexCount_eq_zero_of_not_four_dvd`, `three_mul_trihexCount_eq`,
    `trihexCount_eq_of_odd_mod_three_eq_two`, `trihexCount_eq_of_even_mod_three_eq_two`,
    `trihexCount_eq_split_of_odd_mod_three_eq_two`,
    `trihexCount_eq_split_of_even_mod_three_eq_two`).
- **Section 7 (`sec-mirrorCounts`)**:
  - **Proposition 7.2 (`prop-nu`)**: exact characterization and formula for `ν(V)`, the number of
    trihexes with `V` vertices having both mirror symmetry and 3-fold rotational symmetry
    (`nuCount_eq_zero_of_not_four_dvd`, `nuCount_eq_one_iff`, `nuCount_eq_zero_iff`,
    `trihex_mirror_and_threeFold_iff`).
  - **Proposition 7.3 (`prop-mu`)**: exact formula for `μ(V)`, the number of trihexes with `V`
    vertices and mirror symmetry (`muCount_eq_zero_of_not_four_dvd`,
    `muCount_eq_prod_of_two_factorization_zero`, `muCount_eq_prod_of_two_factorization_pos`).
- **Section 8 (`sec-(3,6)-fullereneGraphs`)**:
  - Graph isomorphism equivalence (`trihexGraphIso_equivalence`, `trihexGraphIso_iff_chiralPairRel`,
    `GraphIsoClass`, `graphIsoClassOfTrihex_eq_iff`, `gammaCount_eq_graphIso_quot_card`).
  - **Lemma 8.1 (`lem-$(3,6)$-fullereneGraphCount`)**: linear relation
    `6 * γ(V) = σ(V) + 2 * δ(V) + 3 * μ(V)` (`six_mul_gammaCount_eq`,
    `gammaCount_eq_zero_of_not_four_dvd`).
  - **Theorem 8.2 (`thm-gamma`)**: explicit 4-case prime-factorization formula for `γ(V)`
    (`thm_gamma_case1`, `thm_gamma_case2`, `thm_gamma_case3`, `thm_gamma_case4`).
  - **Corollary 8.3 (`cor-graphIsoWith3FoldSymm`)**: exact count of unoriented isomorphism classes
    of trihexes with `V` vertices and 3-fold rotational symmetry
    (`threeFoldRotationalUnorientedCount_eq_zero`, `two_mul_threeFoldRotationalUnorientedCount_odd`,
    `two_mul_threeFoldRotationalUnorientedCount_even`).
- **Section 9 (`sec-examples`)**:
  - **Table 1 (`table-sample1`)** (`table1_sample_V191100` for `V = 191,100`),
    **Table 2 (`table-sample2`)** (`table2_sample_V48400` for `V = 48,400`), and
    **Table 3 (`table:bigCounts`)** (`table3Entries`, `table3Entries_vertices`, `table3_all`,
    `table3_V4`, `table3_V24`, `table3_V480` for all 120 rows `V = 4, 8, ..., 480`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace Papers.arxiv_2501_09170

/-! ### Trihex Counts, Mirror Quotient, and Graph Isomorphism Compatibility -/

/-- Number `δ(V)` of trihexes with `V` vertices and 3-fold rotational symmetry. -/
noncomputable def deltaCount (V : ℕ) : ℕ := by
  classical
  exact ((trihexesWithVertices V).filter HasThreeFoldRotationalSymmetry).card

/-- Number of orientation-preserving equivalence classes of trihexes with `V` vertices. -/
noncomputable def trihexCount (V : ℕ) : ℕ :=
  (trihexesWithVertices V).card

/-- Number `μ(V)` of trihexes with `V` vertices and mirror symmetry. -/
noncomputable def muCount (V : ℕ) : ℕ := by
  classical
  exact ((trihexesWithVertices V).filter HasMirrorSymmetry).card

/-- Number `ν(V)` of trihexes with `V` vertices having both mirror symmetry and 3-fold rotational
symmetry. -/
noncomputable def nuCount (V : ℕ) : ℕ := by
  classical
  exact ((trihexesWithVertices V).filter
    fun T ↦ HasMirrorSymmetry T ∧ HasThreeFoldRotationalSymmetry T).card

/-- Equivalence relation identifying left-handed and right-handed mirror images of chiral
trihexes. -/
def ChiralPairRel (T₁ T₂ : Trihex) : Prop :=
  T₂ = T₁ ∨ T₂ = trihexMirror T₁

theorem chiralPairRel_equivalence : Equivalence ChiralPairRel where
  refl _ := Or.inl rfl
  symm := by
    rintro T₁ T₂ (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (trihexMirror_involutive T₁).symm
  trans := by
    rintro T₁ T₂ T₃ (rfl | rfl) (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl (trihexMirror_involutive T₁)

/-- Unoriented trihex classes obtained by identifying left-handed and right-handed mirror
images. -/
def UnorientedTrihex : Type :=
  Quotient ⟨ChiralPairRel, chiralPairRel_equivalence⟩

/-- Canonical projection from oriented trihexes `Trihex` to unoriented classes
`UnorientedTrihex`. -/
def unorientedTrihexOfTrihex : Trihex → UnorientedTrihex :=
  Quotient.mk _

/-- Graph isomorphism relation on `Trihex` via canonical signature representatives. -/
def TrihexGraphIso (T₁ T₂ : Trihex) : Prop :=
  Nonempty (trihexGraph (Quotient.out T₁) ≃g trihexGraph (Quotient.out T₂))

theorem trihexGraphIso_trihexOfSig_iff (sig₁ sig₂ : Signature) :
    TrihexGraphIso (trihexOfSig sig₁) (trihexOfSig sig₂) ↔
      Nonempty (trihexGraph sig₁ ≃g trihexGraph sig₂) := by
  have h1 : SigEquiv (Quotient.out (trihexOfSig sig₁)) sig₁ :=
    Quotient.exact (Quotient.out_eq (trihexOfSig sig₁))
  have h2 : SigEquiv (Quotient.out (trihexOfSig sig₂)) sig₂ :=
    Quotient.exact (Quotient.out_eq (trihexOfSig sig₂))
  exact ⟨fun ⟨e⟩ ↦
      ⟨(trihexGraphIsoOfSigEquiv h1).symm.trans (e.trans (trihexGraphIsoOfSigEquiv h2))⟩,
    fun ⟨e⟩ ↦
      ⟨(trihexGraphIsoOfSigEquiv h1).trans (e.trans (trihexGraphIsoOfSigEquiv h2).symm)⟩⟩

/-- Mirror-related trihexes have isomorphic quotient graphs (`trihexGraphIsoMirror`). -/
theorem chiralPairRel_imp_trihexGraphIso {T₁ T₂ : Trihex} (h : ChiralPairRel T₁ T₂) :
    TrihexGraphIso T₁ T₂ := by
  refine Quotient.inductionOn₂ T₁ T₂ (fun sig₁ sig₂ h' ↦ ?_) h
  change TrihexGraphIso (trihexOfSig sig₁) (trihexOfSig sig₂)
  rw [trihexGraphIso_trihexOfSig_iff]
  unfold ChiralPairRel at h'
  rcases h' with heq | hm
  · exact ⟨trihexGraphIsoOfSigEquiv (sigEquiv_symm (Quotient.exact heq))⟩
  · exact ⟨(trihexGraphIsoMirror sig₁).trans (trihexGraphIsoOfSigEquiv (Quotient.exact hm)).symm⟩

/-- `TrihexGraphIso` is an equivalence relation on `Trihex`. -/
theorem trihexGraphIso_equivalence : Equivalence TrihexGraphIso where
  refl _ := ⟨SimpleGraph.Iso.refl⟩
  symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
  trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩

/-- **Section 8 (`sec-(3,6)-fullereneGraphs`)**: two trihexes have isomorphic quotient graphs if
and only if they are equal or mirror images of each other. -/
theorem trihexGraphIso_iff_chiralPairRel {T₁ T₂ : Trihex} :
    TrihexGraphIso T₁ T₂ ↔ ChiralPairRel T₁ T₂ := by
  refine ⟨fun h ↦ ?_, chiralPairRel_imp_trihexGraphIso⟩
  refine Quotient.inductionOn₂ T₁ T₂ (fun sig₁ sig₂ h' ↦ ?_) h
  change TrihexGraphIso (trihexOfSig sig₁) (trihexOfSig sig₂) at h'
  rw [trihexGraphIso_trihexOfSig_iff] at h'
  rcases sig_graphIso_imp_sigEquiv_or_mirror sig₁ sig₂ h' with heq | hmir
  · exact Or.inl (Quotient.sound (sigEquiv_symm heq))
  · exact Or.inr (Quotient.sound (sigEquiv_symm hmir))

/-- Graph isomorphism classes of trihexes modulo `TrihexGraphIso`. -/
def GraphIsoClass : Type :=
  Quotient ⟨TrihexGraphIso, trihexGraphIso_equivalence⟩

noncomputable instance instDecidableEqGraphIsoClass : DecidableEq GraphIsoClass :=
  Classical.decEq _

/-- Canonical projection from oriented trihexes `Trihex` to graph isomorphism classes
`GraphIsoClass`. -/
def graphIsoClassOfTrihex : Trihex → GraphIsoClass :=
  Quotient.mk _

theorem graphIsoClassOfTrihex_eq_iff {T₁ T₂ : Trihex} :
    graphIsoClassOfTrihex T₁ = graphIsoClassOfTrihex T₂ ↔
      unorientedTrihexOfTrihex T₁ = unorientedTrihexOfTrihex T₂ := by
  change Quotient.mk ⟨TrihexGraphIso, trihexGraphIso_equivalence⟩ T₁ =
      Quotient.mk ⟨TrihexGraphIso, trihexGraphIso_equivalence⟩ T₂ ↔
    Quotient.mk ⟨ChiralPairRel, chiralPairRel_equivalence⟩ T₁ =
      Quotient.mk ⟨ChiralPairRel, chiralPairRel_equivalence⟩ T₂
  rw [Quotient.eq, Quotient.eq]
  exact trihexGraphIso_iff_chiralPairRel

/-- Number `γ(V)` of unoriented trihex isomorphism classes with `V` vertices. -/
noncomputable def gammaCount (V : ℕ) : ℕ := by
  classical
  exact ((trihexesWithVertices V).image unorientedTrihexOfTrihex).card

/-- `γ(V)` equals the cardinality of the image of `trihexesWithVertices V` in the graph
isomorphism quotient `GraphIsoClass`. -/
theorem gammaCount_eq_graphIso_quot_card (V : ℕ) :
    gammaCount V = ((trihexesWithVertices V).image graphIsoClassOfTrihex).card := by
  classical
  change ((trihexesWithVertices V).image unorientedTrihexOfTrihex).card =
    ((trihexesWithVertices V).image graphIsoClassOfTrihex).card
  let liftFn : UnorientedTrihex → GraphIsoClass :=
    Quotient.lift graphIsoClassOfTrihex
      (fun _ _ h ↦ graphIsoClassOfTrihex_eq_iff.mpr (Quotient.sound h))
  refine Finset.card_bij (fun U _ ↦ liftFn U) (fun U hU ↦ ?_)
    (fun U₁ _ U₂ _ heq ↦ ?_) (fun G hG ↦ ?_)
  · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hU
    exact Finset.mem_image_of_mem _ hT
  · refine Quotient.inductionOn₂ U₁ U₂ (fun T₁ T₂ h ↦ ?_) heq
    exact graphIsoClassOfTrihex_eq_iff.mp h
  · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hG
    exact ⟨unorientedTrihexOfTrihex T, Finset.mem_image_of_mem _ hT, rfl⟩

/-- Number of unoriented trihex isomorphism classes with `V` vertices and 3-fold rotational
symmetry. -/
noncomputable def threeFoldRotationalUnorientedCount (V : ℕ) : ℕ := by
  classical
  exact (((trihexesWithVertices V).filter HasThreeFoldRotationalSymmetry).image
    unorientedTrihexOfTrihex).card

/-! ### Fiber Cardinality Bridges Between Signatures and Trihexes -/

theorem mem_trihexesWithVertices {V : ℕ} {T : Trihex} :
    T ∈ trihexesWithVertices V ↔ trihexVerticesCount T = V := by
  classical
  change T ∈ (signaturesWithVertices V).image trihexOfSig ↔ trihexVerticesCount T = V
  simp only [Finset.mem_image, mem_signaturesWithVertices]
  constructor
  · rintro ⟨sig, rfl, rfl⟩; rfl
  · intro hV
    refine Quotient.inductionOn T (fun sig hV' ↦ ⟨sig, hV', rfl⟩) hV

theorem deltaCount_eq_coincidingSigCount (V : ℕ) :
    deltaCount V = coincidingSigCount V := by
  classical
  change ((trihexesWithVertices V).filter HasThreeFoldRotationalSymmetry).card =
    ((signaturesWithVertices V).filter coincidingSig).card
  symm
  refine Finset.card_bij (fun sig _ ↦ trihexOfSig sig)
    (fun sig hsig ↦ ?_) (fun sig₁ hsig₁ sig₂ _ heq ↦ ?_) (fun T hT ↦ ?_)
  · simp only [Finset.mem_filter, mem_signaturesWithVertices] at hsig
    simp only [Finset.mem_filter, mem_trihexesWithVertices, trihexVerticesCount_trihexOfSig,
      hasThreeFoldRotationalSymmetry_trihexOfSig]
    exact ⟨hsig.1, (hasThreeFoldRotationalSymmetrySig_iff_coinciding sig).mpr hsig.2⟩
  · simp only [Finset.mem_filter] at hsig₁
    rcases Quotient.exact heq with rfl | rfl | rfl
    · rfl
    · exact hsig₁.2.1.symm
    · exact hsig₁.2.2.symm
  · simp only [Finset.mem_filter, mem_trihexesWithVertices] at hT
    obtain ⟨hV, h3⟩ := hT
    refine Quotient.inductionOn T (fun sig hV' h3' ↦ ?_) hV h3
    refine ⟨sig, ?_, rfl⟩
    simp only [Finset.mem_filter, mem_signaturesWithVertices]
    exact ⟨hV', (hasThreeFoldRotationalSymmetrySig_iff_coinciding sig).mp h3'⟩

theorem muCount_eq_selfMirrorSigCount (V : ℕ) :
    muCount V = selfMirrorSigCount V := by
  classical
  change ((trihexesWithVertices V).filter HasMirrorSymmetry).card =
    ((signaturesWithVertices V).filter selfMirrorSig).card
  symm
  refine Finset.card_bij (fun sig _ ↦ trihexOfSig sig)
    (fun sig hsig ↦ ?_) (fun sig₁ hsig₁ sig₂ hsig₂ heq ↦ ?_) (fun T hT ↦ ?_)
  · simp only [Finset.mem_filter, mem_signaturesWithVertices] at hsig
    simp only [Finset.mem_filter, mem_trihexesWithVertices, trihexVerticesCount_trihexOfSig,
      hasMirrorSymmetry_trihexOfSig]
    exact ⟨hsig.1, hasMirrorSymmetrySig_of_selfMirrorSig hsig.2⟩
  · simp only [Finset.mem_filter] at hsig₁ hsig₂
    have hm := hasMirrorSymmetrySig_of_selfMirrorSig hsig₁.2
    exact (@trihex_mirrorSymmetry_unique_selfMirror (trihexOfSig sig₁) hm).unique
      ⟨rfl, hsig₁.2⟩ ⟨heq.symm, hsig₂.2⟩
  · simp only [Finset.mem_filter, mem_trihexesWithVertices] at hT
    obtain ⟨sig, hsig_eq, hself⟩ := (trihex_mirrorSymmetry_unique_selfMirror hT.2).exists
    refine ⟨sig, ?_, hsig_eq⟩
    simp only [Finset.mem_filter, mem_signaturesWithVertices]
    exact ⟨by rw [← trihexVerticesCount_trihexOfSig, hsig_eq]; exact hT.1, hself⟩

theorem nuCount_eq_coincidingSelfMirrorSigCount (V : ℕ) :
    nuCount V = coincidingSelfMirrorSigCount V := by
  classical
  change ((trihexesWithVertices V).filter fun T ↦
      HasMirrorSymmetry T ∧ HasThreeFoldRotationalSymmetry T).card =
    ((signaturesWithVertices V).filter fun sig ↦ coincidingSig sig ∧ selfMirrorSig sig).card
  symm
  refine Finset.card_bij (fun sig _ ↦ trihexOfSig sig)
    (fun sig hsig ↦ ?_) (fun sig₁ hsig₁ sig₂ hsig₂ heq ↦ ?_) (fun T hT ↦ ?_)
  · simp only [Finset.mem_filter, mem_signaturesWithVertices] at hsig
    simp only [Finset.mem_filter, mem_trihexesWithVertices, trihexVerticesCount_trihexOfSig,
      hasMirrorSymmetry_trihexOfSig, hasThreeFoldRotationalSymmetry_trihexOfSig]
    exact ⟨hsig.1, hasMirrorSymmetrySig_of_selfMirrorSig hsig.2.2,
      (hasThreeFoldRotationalSymmetrySig_iff_coinciding sig).mpr hsig.2.1⟩
  · simp only [Finset.mem_filter] at hsig₁ hsig₂
    have hm := hasMirrorSymmetrySig_of_selfMirrorSig hsig₁.2.2
    exact (@trihex_mirrorSymmetry_unique_selfMirror (trihexOfSig sig₁) hm).unique
      ⟨rfl, hsig₁.2.2⟩ ⟨heq.symm, hsig₂.2.2⟩
  · simp only [Finset.mem_filter, mem_trihexesWithVertices] at hT
    obtain ⟨sig, hsig_eq, hself⟩ := (trihex_mirrorSymmetry_unique_selfMirror hT.2.1).exists
    have hcoinc : coincidingSig sig := by
      apply (hasThreeFoldRotationalSymmetrySig_iff_coinciding sig).mp
      change HasThreeFoldRotationalSymmetry (trihexOfSig sig)
      rw [hsig_eq]; exact hT.2.2
    refine ⟨sig, ?_, hsig_eq⟩
    simp only [Finset.mem_filter, mem_signaturesWithVertices]
    exact ⟨by rw [← trihexVerticesCount_trihexOfSig, hsig_eq]; exact hT.1, hcoinc, hself⟩

/-- Every trihex `T` has `1` representative signature if `HasThreeFoldRotationalSymmetry T` and
`3` distinct representative signatures otherwise, yielding `3 * trihexCount V = σ(V) + 2 * δ(V)`. -/
theorem three_mul_trihexCount_eq (V : ℕ) :
    3 * trihexCount V = sigmaCount V + 2 * deltaCount V := by
  classical
  rw [deltaCount_eq_coincidingSigCount]
  have hmaps : ∀ sig ∈ signaturesWithVertices V, trihexOfSig sig ∈ trihexesWithVertices V :=
    fun sig hsig ↦ Finset.mem_image_of_mem _ hsig
  have hfib : ∀ T ∈ trihexesWithVertices V,
      ((signaturesWithVertices V).filter fun sig ↦ trihexOfSig sig = T).card =
        if HasThreeFoldRotationalSymmetry T then 1 else 3 := by
    intro T hT
    rw [mem_trihexesWithVertices] at hT
    refine Quotient.inductionOn T (fun sig hV ↦ ?_) hT
    change ((signaturesWithVertices V).filter fun s ↦ trihexOfSig s = trihexOfSig sig).card =
      if HasThreeFoldRotationalSymmetrySig sig then 1 else 3
    rw [hasThreeFoldRotationalSymmetrySig_iff_coinciding]
    split_ifs with hc
    · have hset : (signaturesWithVertices V).filter (fun s ↦ trihexOfSig s = trihexOfSig sig) =
          {sig} := by
        ext s; simp only [Finset.mem_filter, mem_signaturesWithVertices, Finset.mem_singleton]
        constructor
        · rintro ⟨_, heq⟩
          rcases sigEquiv_symm (Quotient.exact heq) with h | h | h
          · exact h
          · exact h.trans hc.1
          · exact h.trans hc.2
        · rintro rfl; exact ⟨hV, rfl⟩
      rw [hset, Finset.card_singleton]
    · have hset : (signaturesWithVertices V).filter (fun s ↦ trihexOfSig s = trihexOfSig sig) =
          {sig, rot1 sig, rot2 sig} := by
        ext s; simp only [Finset.mem_filter, mem_signaturesWithVertices, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨_, heq⟩; exact sigEquiv_symm (Quotient.exact heq)
        · rintro (rfl | rfl | rfl)
          · exact ⟨hV, rfl⟩
          · exact ⟨by rw [verticesCount_rot1]; exact hV,
              Quotient.sound (sigEquiv_symm (Or.inr (Or.inl rfl)))⟩
          · exact ⟨by rw [verticesCount_rot2]; exact hV,
              Quotient.sound (sigEquiv_symm (Or.inr (Or.inr rfl)))⟩
      obtain ⟨hne1, hne2, hne12⟩ := pairwise_distinct_of_not_coincidingSig hc
      rw [hset, Finset.card_insert_of_notMem, Finset.card_pair hne12]
      simp [hne1, hne2]
  have hsum : sigmaCount V = ∑ T ∈ trihexesWithVertices V,
      if HasThreeFoldRotationalSymmetry T then 1 else 3 := by
    change (signaturesWithVertices V).card = _
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    exact Finset.sum_congr rfl hfib
  have hsplit : ∑ T ∈ trihexesWithVertices V,
      (if HasThreeFoldRotationalSymmetry T then 1 else 3) +
        2 * ((trihexesWithVertices V).filter HasThreeFoldRotationalSymmetry).card =
      3 * (trihexesWithVertices V).card := by
    have h1 : ∀ T ∈ trihexesWithVertices V,
        (if HasThreeFoldRotationalSymmetry T then 1 else 3) +
          (if HasThreeFoldRotationalSymmetry T then 2 else 0) = 3 := by
      intro T _; split_ifs <;> rfl
    have h2 : ∑ T ∈ trihexesWithVertices V,
        (if HasThreeFoldRotationalSymmetry T then 2 else 0) =
        2 * ((trihexesWithVertices V).filter HasThreeFoldRotationalSymmetry).card := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_comm]
    rw [← h2, ← Finset.sum_add_distrib, Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul,
      mul_comm]
  have hd : ((trihexesWithVertices V).filter HasThreeFoldRotationalSymmetry).card =
      coincidingSigCount V := by
    rw [← deltaCount_eq_coincidingSigCount]; rfl
  rw [hsum, ← hd, trihexCount]; omega

/-! ### Vanishing for Non-Multiples of `4` (`main.tex:352, 384, 524`) -/

private lemma trihexesWithVertices_eq_empty_of_not_four_dvd {V : ℕ} (h : ¬ 4 ∣ V) :
    trihexesWithVertices V = ∅ := by
  classical
  have hs : signaturesWithVertices V = ∅ :=
    Finset.card_eq_zero.mp (sigmaCount_eq_zero_of_not_four_dvd h)
  change (signaturesWithVertices V).image trihexOfSig = ∅
  rw [hs, Finset.image_empty]

/-- If `4` does not divide `V`, there are no trihexes with `V` vertices (`α(V) = 0`). -/
theorem trihexCount_eq_zero_of_not_four_dvd {V : ℕ} (h : ¬ 4 ∣ V) : trihexCount V = 0 := by
  rw [trihexCount, trihexesWithVertices_eq_empty_of_not_four_dvd h, Finset.card_empty]

/-- If `4` does not divide `V`, there are no trihexes with `V` vertices and 3-fold rotational
symmetry (`δ(V) = 0`). -/
theorem deltaCount_eq_zero_of_not_four_dvd {V : ℕ} (h : ¬ 4 ∣ V) : deltaCount V = 0 := by
  have h3 := three_mul_trihexCount_eq V
  rw [trihexCount_eq_zero_of_not_four_dvd h, sigmaCount_eq_zero_of_not_four_dvd h] at h3
  omega

/-- If `4` does not divide `V`, there are no trihexes with `V` vertices and mirror symmetry
(`μ(V) = 0`). -/
theorem muCount_eq_zero_of_not_four_dvd {V : ℕ} (h : ¬ 4 ∣ V) : muCount V = 0 := by
  classical
  exact Nat.eq_zero_of_le_zero
    ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
      (trihexCount_eq_zero_of_not_four_dvd h))

/-- If `4` does not divide `V`, there are no trihexes with `V` vertices having both mirror
symmetry and 3-fold rotational symmetry (`ν(V) = 0`). -/
theorem nuCount_eq_zero_of_not_four_dvd {V : ℕ} (h : ¬ 4 ∣ V) : nuCount V = 0 := by
  classical
  exact Nat.eq_zero_of_le_zero
    ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
      (trihexCount_eq_zero_of_not_four_dvd h))

/-- If `4` does not divide `V`, there are no unoriented trihex graph isomorphism classes with `V`
vertices (`γ(V) = 0`). -/
theorem gammaCount_eq_zero_of_not_four_dvd {V : ℕ} (h : ¬ 4 ∣ V) : gammaCount V = 0 := by
  classical
  exact Nat.eq_zero_of_le_zero
    (Finset.card_image_le.trans_eq (trihexCount_eq_zero_of_not_four_dvd h))

/-! ### Section 5 (`sec-(3,6)-fullereneCounts`): Theorem 5.1 (`thm-delta`) and Theorem 5.2 -/

/-- **Theorem 5.1 (`thm-delta`), vanishing case**: If `N ≥ 1` has a prime factor `q ≡ 2 (mod 3)`
appearing to an odd power, then `δ(4N) = 0`. -/
theorem deltaCount_eq_zero_of_odd_mod_three_eq_two {N : ℕ} (hN : 1 ≤ N)
    (h : ∃ q ∈ N.primeFactors, q % 3 = 2 ∧ Odd (N.factorization q)) :
    deltaCount (4 * N) = 0 := by
  rw [deltaCount_eq_coincidingSigCount]
  exact coincidingSigCount_eq_zero_of_odd_mod_three_eq_two hN h

/-- **Theorem 5.1 (`thm-delta`), positive case**: If `N ≥ 1` has even exponent at every prime
factor `q ≡ 2 (mod 3)`, then `δ(4N) = ∏_{p ∣ N, p ≡ 1 (mod 3)} (v_p(N) + 1)`. -/
theorem deltaCount_eq_prod {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ q ∈ N.primeFactors, q % 3 = 2 → Even (N.factorization q)) :
    deltaCount (4 * N) =
      ∏ p ∈ N.primeFactors.filter (fun p ↦ p % 3 = 1), (N.factorization p + 1) := by
  rw [deltaCount_eq_coincidingSigCount]
  exact coincidingSigCount_eq_prod hN h

/-- **Theorem 5.2 (`thm-$(3,6)$-fullereneCount`), odd `q ≡ 2 (mod 3)` exponent case**: When
`N ≥ 1` has at least one prime factor `q ≡ 2 (mod 3)` with odd exponent,
`3 * trihexCount (4N) = σ(4N)`. -/
theorem trihexCount_eq_of_odd_mod_three_eq_two {N : ℕ} (hN : 1 ≤ N)
    (h : ∃ q ∈ N.primeFactors, q % 3 = 2 ∧ Odd (N.factorization q)) :
    3 * trihexCount (4 * N) =
      ∏ p ∈ N.primeFactors, (p ^ (N.factorization p + 1) - 1) / (p - 1) := by
  rw [three_mul_trihexCount_eq, deltaCount_eq_zero_of_odd_mod_three_eq_two hN h,
    sigmaCount_prime_factorization hN]; ring

/-- **Theorem 5.2 (`thm-$(3,6)$-fullereneCount`), even `q ≡ 2 (mod 3)` exponent case**: When
`N ≥ 1` has even exponent at every prime factor `q ≡ 2 (mod 3)`,
`3 * trihexCount (4N) = σ(4N) + 2 * δ(4N)`. -/
theorem trihexCount_eq_of_even_mod_three_eq_two {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ q ∈ N.primeFactors, q % 3 = 2 → Even (N.factorization q)) :
    3 * trihexCount (4 * N) =
      (∏ p ∈ N.primeFactors, (p ^ (N.factorization p + 1) - 1) / (p - 1)) +
        2 * (∏ p ∈ N.primeFactors.filter (fun p ↦ p % 3 = 1), (N.factorization p + 1)) := by
  rw [three_mul_trihexCount_eq, sigmaCount_prime_factorization hN, deltaCount_eq_prod hN h]

private lemma primeFactors_split_three (N : ℕ) :
    N.primeFactors =
      (if 3 ∈ N.primeFactors then {3} else ∅) ∪
      N.primeFactors.filter (fun p ↦ p % 3 = 1) ∪
      N.primeFactors.filter (fun q ↦ q % 3 = 2) := by
  ext p
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · intro hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    rcases eq_or_ne p 3 with rfl | hp3
    · exact Or.inl (Or.inl (by simp [hp]))
    · have hne0 : p % 3 ≠ 0 := fun h0 ↦ by
        rcases hprime.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h1 | h3
        · omega
        · exact hp3 h3.symm
      rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h1 | h2
      · exact Or.inl (Or.inr ⟨hp, h1⟩)
      · exact Or.inr ⟨hp, h2⟩
  · rintro ((h3 | ⟨hp, _⟩) | ⟨hp, _⟩)
    · split_ifs at h3 with hmem
      · rw [Finset.mem_singleton] at h3; exact h3 ▸ hmem
      · simp at h3
    · exact hp
    · exact hp

private lemma sigmaCount_eq_split_three {N : ℕ} (hN : 1 ≤ N) :
    sigmaCount (4 * N) =
      ((3 ^ (N.factorization 3 + 1) - 1) / 2) *
        (∏ p ∈ N.primeFactors.filter (fun p ↦ p % 3 = 1),
          (p ^ (N.factorization p + 1) - 1) / (p - 1)) *
        (∏ q ∈ N.primeFactors.filter (fun q ↦ q % 3 = 2),
          (q ^ (N.factorization q + 1) - 1) / (q - 1)) := by
  rw [sigmaCount_prime_factorization hN]
  set f : ℕ → ℕ := fun p ↦ (p ^ (N.factorization p + 1) - 1) / (p - 1)
  set S3 := if 3 ∈ N.primeFactors then {3} else (∅ : Finset ℕ)
  set P1 := N.primeFactors.filter (fun p ↦ p % 3 = 1)
  set P2 := N.primeFactors.filter (fun q ↦ q % 3 = 2)
  have hd31 : Disjoint S3 P1 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    have hmod := (Finset.mem_filter.mp hp2).2
    dsimp [S3] at hp1; split_ifs at hp1 <;> simp at hp1; omega
  have hd312 : Disjoint (S3 ∪ P1) P2 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    have hmod := (Finset.mem_filter.mp hp2).2
    simp only [Finset.mem_union] at hp1
    rcases hp1 with h3 | hpP1
    · dsimp [S3] at h3; split_ifs at h3 <;> simp at h3; omega
    · have := (Finset.mem_filter.mp hpP1).2; omega
  rw [primeFactors_split_three N, Finset.prod_union hd312, Finset.prod_union hd31]
  have hS3 : ∏ p ∈ S3, f p = (3 ^ (N.factorization 3 + 1) - 1) / 2 := by
    dsimp [S3, f]; split_ifs with h3
    · simp
    · have h0 : N.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd ↦
        h3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, hd, by omega⟩)
      simp [h0]
  rw [hS3]

/-- **Theorem 5.2 (`thm-$(3,6)$-fullereneCount`), split-prime odd `q ≡ 2 (mod 3)` exponent case**:
explicit `3 ^ y * ∏ p_i * ∏ q_j` product form when some `q ≡ 2 (mod 3)` (including `2`) has odd
exponent. -/
theorem trihexCount_eq_split_of_odd_mod_three_eq_two {N : ℕ} (hN : 1 ≤ N)
    (h : ∃ q ∈ N.primeFactors, q % 3 = 2 ∧ Odd (N.factorization q)) :
    3 * trihexCount (4 * N) =
      ((3 ^ (N.factorization 3 + 1) - 1) / 2) *
        (∏ p ∈ N.primeFactors.filter (fun p ↦ p % 3 = 1),
          (p ^ (N.factorization p + 1) - 1) / (p - 1)) *
        (∏ q ∈ N.primeFactors.filter (fun q ↦ q % 3 = 2),
          (q ^ (N.factorization q + 1) - 1) / (q - 1)) := by
  rw [three_mul_trihexCount_eq, deltaCount_eq_zero_of_odd_mod_three_eq_two hN h,
    mul_zero, add_zero, sigmaCount_eq_split_three hN]

/-- **Theorem 5.2 (`thm-$(3,6)$-fullereneCount`), split-prime even `q ≡ 2 (mod 3)` exponent case**:
explicit `3 ^ y * ∏ p_i * ∏ q_j` product form when all `q ≡ 2 (mod 3)` (including `2`) have even
exponent. -/
theorem trihexCount_eq_split_of_even_mod_three_eq_two {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ q ∈ N.primeFactors, q % 3 = 2 → Even (N.factorization q)) :
    3 * trihexCount (4 * N) =
      ((3 ^ (N.factorization 3 + 1) - 1) / 2) *
        (∏ p ∈ N.primeFactors.filter (fun p ↦ p % 3 = 1),
          (p ^ (N.factorization p + 1) - 1) / (p - 1)) *
        (∏ q ∈ N.primeFactors.filter (fun q ↦ q % 3 = 2),
          (q ^ (N.factorization q + 1) - 1) / (q - 1)) +
        2 * (∏ p ∈ N.primeFactors.filter (fun p ↦ p % 3 = 1), (N.factorization p + 1)) := by
  rw [three_mul_trihexCount_eq, deltaCount_eq_prod hN h, sigmaCount_eq_split_three hN]

/-! ### Section 7 (`sec-mirrorCounts`): Proposition 7.2 (`prop-nu`) and Proposition 7.3 -/

/-- **Proposition 7.2 (`prop-nu`), count `1` characterization**: For `N ≥ 1`, `ν(4N) = 1` if and
only if every prime factor `p ≠ 3` of `N` appears to an even power. -/
theorem nuCount_eq_one_iff {N : ℕ} (hN : 1 ≤ N) :
    nuCount (4 * N) = 1 ↔
      ∀ p ∈ N.primeFactors.erase 3, Even (N.factorization p) := by
  rw [nuCount_eq_coincidingSelfMirrorSigCount]
  exact coincidingSelfMirrorSigCount_eq_one_iff hN

/-- **Proposition 7.2 (`prop-nu`), count `0` characterization**: For `N ≥ 1`, `ν(4N) = 0` if and
only if at least one prime factor `p ≠ 3` of `N` appears to an odd power. -/
theorem nuCount_eq_zero_iff {N : ℕ} (hN : 1 ≤ N) :
    nuCount (4 * N) = 0 ↔
      ∃ p ∈ N.primeFactors.erase 3, Odd (N.factorization p) := by
  rw [nuCount_eq_coincidingSelfMirrorSigCount]
  exact coincidingSelfMirrorSigCount_eq_zero_iff hN

/-- **Proposition 7.2 (`prop-nu`), explicit signature form**: A trihex `T : Trihex` has both
mirror symmetry and 3-fold rotational symmetry iff `T` is represented by `(m - 1, m - 1, 0)`
or `(3m - 1, m - 1, m)` for some `m ≥ 1`. -/
theorem trihex_mirror_and_threeFold_iff (T : Trihex) :
    (HasMirrorSymmetry T ∧ HasThreeFoldRotationalSymmetry T) ↔
      (∃ m : ℕ, 1 ≤ m ∧ T = trihexOfSig ⟨m - 1, m - 1, 0, Nat.zero_le _⟩) ∨
      (∃ m : ℕ, 1 ≤ m ∧ T = trihexOfSig ⟨3 * m - 1, m - 1, m, by omega⟩) := by
  constructor
  · rintro ⟨hm, h3⟩
    obtain ⟨sig, rfl, hself⟩ := (trihex_mirrorSymmetry_unique_selfMirror hm).exists
    have hcoinc : coincidingSig sig :=
      (hasThreeFoldRotationalSymmetrySig_iff_coinciding sig).mp h3
    rcases (coincidingSig_and_selfMirrorSig_iff sig).mp ⟨hcoinc, hself⟩ with
      ⟨m, hm1, hs, hb, hf⟩ | ⟨m, hm1, hs, hb, hf⟩
    · exact Or.inl ⟨m, hm1, congrArg trihexOfSig (Signature.ext hs hb hf)⟩
    · exact Or.inr ⟨m, hm1, congrArg trihexOfSig (Signature.ext hs hb hf)⟩
  · rintro (⟨m, hm1, rfl⟩ | ⟨m, hm1, rfl⟩)
    · have hcs := (coincidingSig_and_selfMirrorSig_iff ⟨m - 1, m - 1, 0, Nat.zero_le _⟩).mpr
        (Or.inl ⟨m, hm1, rfl, rfl, rfl⟩)
      exact ⟨hasMirrorSymmetrySig_of_selfMirrorSig hcs.2,
        (hasThreeFoldRotationalSymmetrySig_iff_coinciding _).mpr hcs.1⟩
    · have hcs := (coincidingSig_and_selfMirrorSig_iff ⟨3 * m - 1, m - 1, m, by omega⟩).mpr
        (Or.inr ⟨m, hm1, rfl, rfl, rfl⟩)
      exact ⟨hasMirrorSymmetrySig_of_selfMirrorSig hcs.2,
        (hasThreeFoldRotationalSymmetrySig_iff_coinciding _).mpr hcs.1⟩

/-- **Proposition 7.3 (`prop-mu`), odd case (`x = 0`)**: If `N ≥ 1` has `N.factorization 2 = 0`,
then `μ(4N) = ∏_{p ∣ N, p ≠ 2} (v_p(N) + 1)`. -/
theorem muCount_eq_prod_of_two_factorization_zero {N : ℕ} (hN : 1 ≤ N)
    (hw : N.factorization 2 = 0) :
    muCount (4 * N) = ∏ p ∈ N.primeFactors.erase 2, (N.factorization p + 1) := by
  rw [muCount_eq_selfMirrorSigCount]
  exact selfMirrorSigCount_eq_prod_of_two_factorization_zero hN hw

/-- **Proposition 7.3 (`prop-mu`), even case (`x > 0`)**: If `N ≥ 1` has `x = N.factorization 2`
positive, then `μ(4N) = (2x - 1) * ∏_{p ∣ N, p ≠ 2} (v_p(N) + 1)`. -/
theorem muCount_eq_prod_of_two_factorization_pos {N : ℕ} (hN : 1 ≤ N)
    (hw : 0 < N.factorization 2) :
    muCount (4 * N) =
      (2 * N.factorization 2 - 1) * ∏ p ∈ N.primeFactors.erase 2, (N.factorization p + 1) := by
  rw [muCount_eq_selfMirrorSigCount]
  exact selfMirrorSigCount_eq_prod_of_two_factorization_pos hN hw

/-! ### Section 8 (`sec-(3,6)-fullereneGraphs`): Lemma 8.1 and Corollary 8.3 -/

private lemma unoriented_fiber_card
    [DecidableEq UnorientedTrihex] [DecidablePred HasMirrorSymmetry]
    (S : Finset Trihex) (hclosed : ∀ T ∈ S, trihexMirror T ∈ S) (U : UnorientedTrihex)
    (hU : U ∈ S.image unorientedTrihexOfTrihex) :
    (S.filter fun T ↦ unorientedTrihexOfTrihex T = U).card =
      if ∃ T ∈ S, unorientedTrihexOfTrihex T = U ∧ HasMirrorSymmetry T then 1 else 2 := by
  classical
  obtain ⟨T₀, hT₀S, hU_eq⟩ := Finset.mem_image.mp hU
  rw [← hU_eq]
  by_cases hm : HasMirrorSymmetry T₀
  · have hcond : ∃ T ∈ S, unorientedTrihexOfTrihex T = unorientedTrihexOfTrihex T₀ ∧
        HasMirrorSymmetry T := ⟨T₀, hT₀S, rfl, hm⟩
    simp only [hcond, ↓reduceIte]
    have hset : S.filter (fun T ↦ unorientedTrihexOfTrihex T = unorientedTrihexOfTrihex T₀) =
        {T₀} := by
      ext T; simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, heq⟩
        rcases (Quotient.exact heq : ChiralPairRel T T₀) with h | h
        · exact h.symm
        · calc T = trihexMirror (trihexMirror T) := (trihexMirror_involutive T).symm
            _ = trihexMirror T₀ := congrArg trihexMirror h.symm
            _ = T₀ := (trihexMirror_eq_self_iff T₀).mpr hm
      · rintro rfl; exact ⟨hT₀S, rfl⟩
    rw [hset, Finset.card_singleton]
  · have hcond : ¬ ∃ T ∈ S, unorientedTrihexOfTrihex T = unorientedTrihexOfTrihex T₀ ∧
        HasMirrorSymmetry T := by
      rintro ⟨T, _, heq, hmT⟩
      rcases (Quotient.exact heq : ChiralPairRel T T₀) with h | h
      · exact hm (h ▸ hmT)
      · exact hm ((h.trans ((trihexMirror_eq_self_iff T).mpr hmT)) ▸ hmT)
    simp only [hcond, ↓reduceIte]
    have hne : T₀ ≠ trihexMirror T₀ := fun h ↦ hm ((trihexMirror_eq_self_iff T₀).mp h.symm)
    have hset : S.filter (fun T ↦ unorientedTrihexOfTrihex T = unorientedTrihexOfTrihex T₀) =
        {T₀, trihexMirror T₀} := by
      ext T; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, heq⟩; exact chiralPairRel_equivalence.symm (Quotient.exact heq)
      · rintro (rfl | rfl)
        · exact ⟨hT₀S, rfl⟩
        · exact ⟨hclosed T₀ hT₀S, Quotient.sound (Or.inr (trihexMirror_involutive T₀).symm)⟩
    rw [hset, Finset.card_pair hne]

private lemma two_mul_image_unoriented_card
    [DecidableEq UnorientedTrihex] [DecidablePred HasMirrorSymmetry]
    (S : Finset Trihex) (hclosed : ∀ T ∈ S, trihexMirror T ∈ S) :
    2 * (S.image unorientedTrihexOfTrihex).card =
      S.card + (S.filter HasMirrorSymmetry).card := by
  let img := S.image unorientedTrihexOfTrihex
  change 2 * img.card = S.card + (S.filter HasMirrorSymmetry).card
  have hmaps : ∀ T ∈ S, unorientedTrihexOfTrihex T ∈ img :=
    fun T hT ↦ Finset.mem_image_of_mem _ hT
  have hcardS : S.card = ∑ U ∈ img,
      if ∃ T ∈ S, unorientedTrihexOfTrihex T = U ∧ HasMirrorSymmetry T then 1 else 2 := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    exact Finset.sum_congr rfl fun U hU ↦ unoriented_fiber_card S hclosed U hU
  have hbij_mir : (S.filter HasMirrorSymmetry).card =
      (img.filter fun U ↦ ∃ T ∈ S, unorientedTrihexOfTrihex T = U ∧ HasMirrorSymmetry T).card := by
    refine Finset.card_bij (fun T _ ↦ unorientedTrihexOfTrihex T)
      (fun T hT ↦ ?_) (fun T₁ hT₁ T₂ _ heq ↦ ?_) (fun U hU ↦ ?_)
    · simp only [Finset.mem_filter] at hT
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hT.1, ⟨T, hT.1, rfl, hT.2⟩⟩
    · simp only [Finset.mem_filter] at hT₁
      rcases Quotient.exact heq with rfl | rfl
      · rfl
      · exact ((trihexMirror_eq_self_iff T₁).mpr hT₁.2).symm
    · obtain ⟨_, T, hTS, hTU, hmT⟩ := Finset.mem_filter.mp hU
      exact ⟨T, Finset.mem_filter.mpr ⟨hTS, hmT⟩, hTU⟩
  rw [hcardS, hbij_mir]
  have hsum_add : (∑ U ∈ img,
      if ∃ T ∈ S, unorientedTrihexOfTrihex T = U ∧ HasMirrorSymmetry T then 1 else 2) +
      (img.filter fun U ↦ ∃ T ∈ S, unorientedTrihexOfTrihex T = U ∧ HasMirrorSymmetry T).card =
      2 * img.card := by
    have h1 : ∀ U ∈ img,
        (if ∃ T ∈ S, unorientedTrihexOfTrihex T = U ∧ HasMirrorSymmetry T then 1 else 2) +
          (if ∃ T ∈ S, unorientedTrihexOfTrihex T = U ∧ HasMirrorSymmetry T then 1 else 0) = 2 := by
      intro U _; split_ifs <;> rfl
    have h2 : ∑ U ∈ img,
        (if ∃ T ∈ S, unorientedTrihexOfTrihex T = U ∧ HasMirrorSymmetry T then 1 else 0) =
        (img.filter fun U ↦
          ∃ T ∈ S, unorientedTrihexOfTrihex T = U ∧ HasMirrorSymmetry T).card := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul,
        mul_one]
    rw [← h2, ← Finset.sum_add_distrib, Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul,
      mul_comm]
  omega

/-- **Lemma 8.1 (`lem-$(3,6)$-fullereneGraphCount`), two-step relation**:
`2 * γ(V) = trihexCount V + μ(V)`. -/
theorem two_mul_gammaCount_eq (V : ℕ) :
    2 * gammaCount V = trihexCount V + muCount V := by
  classical
  refine two_mul_image_unoriented_card (trihexesWithVertices V) fun T hT ↦ ?_
  rw [mem_trihexesWithVertices] at hT ⊢
  rw [trihexVerticesCount_trihexMirror]
  exact hT

/-- **Lemma 8.1 (`lem-$(3,6)$-fullereneGraphCount`)**:
`6 * γ(V) = σ(V) + 2 * δ(V) + 3 * μ(V)`. -/
theorem six_mul_gammaCount_eq (V : ℕ) :
    6 * gammaCount V = sigmaCount V + 2 * deltaCount V + 3 * muCount V := by
  have h1 := two_mul_gammaCount_eq V
  have h2 := three_mul_trihexCount_eq V
  omega

/-- **Corollary 8.3 (`cor-graphIsoWith3FoldSymm`), linear relation**:
`2 * threeFoldRotationalUnorientedCount V = δ(V) + ν(V)`. -/
theorem two_mul_threeFoldRotationalUnorientedCount_eq (V : ℕ) :
    2 * threeFoldRotationalUnorientedCount V = deltaCount V + nuCount V := by
  classical
  have h := two_mul_image_unoriented_card
    ((trihexesWithVertices V).filter HasThreeFoldRotationalSymmetry) fun T hT ↦ by
      simp only [Finset.mem_filter, mem_trihexesWithVertices] at hT ⊢
      refine ⟨by rw [trihexVerticesCount_trihexMirror]; exact hT.1, ?_⟩
      refine Quotient.inductionOn T (fun sig h3 ↦ ?_) hT.2
      change HasThreeFoldRotationalSymmetrySig (mirrorSig sig)
      rw [hasThreeFoldRotationalSymmetrySig_iff_coinciding, coincidingSig_iff_rot1]
      have hrot : rot1 (mirrorSig sig) = mirrorSig (rot2 sig) := by
        rw [← mirrorSig_involutive (rot1 (mirrorSig sig)), mirrorSig_rot1, mirrorSig_involutive]
      have hc : coincidingSig sig := (hasThreeFoldRotationalSymmetrySig_iff_coinciding sig).mp h3
      rw [hrot, hc.2]
  have hfilt : (((trihexesWithVertices V).filter HasThreeFoldRotationalSymmetry).filter
      HasMirrorSymmetry).card = nuCount V := by
    dsimp [nuCount]; congr 1; ext T
    simp only [Finset.mem_filter]; tauto
  rw [hfilt] at h; exact h

/-- **Corollary 8.3 (`cor-graphIsoWith3FoldSymm`), case 1**: If some prime factor `q ≡ 2 (mod 3)`
of `N ≥ 1` has odd exponent, then `threeFoldRotationalUnorientedCount (4N) = 0`. -/
theorem threeFoldRotationalUnorientedCount_eq_zero {N : ℕ} (hN : 1 ≤ N)
    (h : ∃ q ∈ N.primeFactors, q % 3 = 2 ∧ Odd (N.factorization q)) :
    threeFoldRotationalUnorientedCount (4 * N) = 0 := by
  have hlin := two_mul_threeFoldRotationalUnorientedCount_eq (4 * N)
  have hd0 := deltaCount_eq_zero_of_odd_mod_three_eq_two hN h
  obtain ⟨q, hq_mem, hq_mod, hq_odd⟩ := h
  have hq3 : q ≠ 3 := fun h3 ↦ by omega
  have hnu0 := (nuCount_eq_zero_iff hN).mpr ⟨q, Finset.mem_erase.mpr ⟨hq3, hq_mem⟩, hq_odd⟩
  omega

/-- **Corollary 8.3 (`cor-graphIsoWith3FoldSymm`), case 2**: If all prime factors `q ≡ 2 (mod 3)`
of `N ≥ 1` have even exponent and at least one prime factor `p ≡ 1 (mod 3)` has odd exponent,
then `2 * threeFoldRotationalUnorientedCount (4N) = ∏_{p ∣ N, p ≡ 1 (mod 3)} (v_p(N) + 1)`. -/
theorem two_mul_threeFoldRotationalUnorientedCount_odd {N : ℕ} (hN : 1 ≤ N)
    (heven2 : ∀ q ∈ N.primeFactors, q % 3 = 2 → Even (N.factorization q))
    (hodd1 : ∃ p ∈ N.primeFactors, p % 3 = 1 ∧ Odd (N.factorization p)) :
    2 * threeFoldRotationalUnorientedCount (4 * N) =
      ∏ p ∈ N.primeFactors.filter (fun p ↦ p % 3 = 1), (N.factorization p + 1) := by
  obtain ⟨p, hp_mem, hp_mod, hp_odd⟩ := hodd1
  have hp3 : p ≠ 3 := fun h3 ↦ by omega
  rw [two_mul_threeFoldRotationalUnorientedCount_eq, deltaCount_eq_prod hN heven2,
    (nuCount_eq_zero_iff hN).mpr ⟨p, Finset.mem_erase.mpr ⟨hp3, hp_mem⟩, hp_odd⟩, add_zero]

/-- **Corollary 8.3 (`cor-graphIsoWith3FoldSymm`), case 3**: If all prime factors `p ≠ 3` of
`N ≥ 1` have even exponent, then
`2 * threeFoldRotationalUnorientedCount (4N) = (∏_{p ∣ N, p ≡ 1 (mod 3)} (v_p(N) + 1)) + 1`. -/
theorem two_mul_threeFoldRotationalUnorientedCount_even {N : ℕ} (hN : 1 ≤ N)
    (heven : ∀ p ∈ N.primeFactors.erase 3, Even (N.factorization p)) :
    2 * threeFoldRotationalUnorientedCount (4 * N) =
      (∏ p ∈ N.primeFactors.filter (fun p ↦ p % 3 = 1), (N.factorization p + 1)) + 1 := by
  have heven2 : ∀ q ∈ N.primeFactors, q % 3 = 2 → Even (N.factorization q) := fun q hq hmod ↦
    heven q (Finset.mem_erase.mpr ⟨by omega, hq⟩)
  rw [two_mul_threeFoldRotationalUnorientedCount_eq, deltaCount_eq_prod hN heven2,
    (nuCount_eq_one_iff hN).mpr heven]

/-! ### Theorem 8.2 (`thm-gamma`) — Four Prime-Factorization Cases -/

private lemma mem_ite_singleton_empty {x p : ℕ} {S : Finset ℕ} :
    x ∈ (if p ∈ S then ({p} : Finset ℕ) else ∅) ↔ x ∈ S ∧ x = p := by
  split_ifs with hp
  · simp only [Finset.mem_singleton]
    exact ⟨fun h ↦ ⟨h ▸ hp, h⟩, fun h ↦ h.2⟩
  · simp only [Finset.notMem_empty, false_iff, not_and]
    exact fun h hx ↦ hp (hx ▸ h)

private lemma primeFactors_partition_three_mod (N : ℕ) :
    N.primeFactors =
      (if 2 ∈ N.primeFactors then {2} else ∅) ∪
      (if 3 ∈ N.primeFactors then {3} else ∅) ∪
      N.primeFactors.filter (fun p ↦ p % 3 = 1) ∪
      N.primeFactors.filter (fun q ↦ 2 < q ∧ q % 3 = 2) := by
  ext p
  simp only [Finset.mem_union, mem_ite_singleton_empty, Finset.mem_filter]
  constructor
  · intro hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    rcases eq_or_ne p 2 with rfl | hp2
    · exact Or.inl (Or.inl (Or.inl ⟨hp, rfl⟩))
    · rcases eq_or_ne p 3 with rfl | hp3
      · exact Or.inl (Or.inl (Or.inr ⟨hp, rfl⟩))
      · have hne0 : p % 3 ≠ 0 := fun h0 ↦ by
          rcases hprime.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h1 | h3
          · omega
          · exact hp3 h3.symm
        have hgt2 : 2 < p := by have := hprime.two_le; omega
        rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h1 | h2
        · exact Or.inl (Or.inr ⟨hp, h1⟩)
        · exact Or.inr ⟨hp, hgt2, h2⟩
  · rintro (((⟨hp, rfl⟩ | ⟨hp, rfl⟩) | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp

private lemma primeFactors_erase_two_partition (N : ℕ) :
    N.primeFactors.erase 2 =
      (if 3 ∈ N.primeFactors then {3} else ∅) ∪
      N.primeFactors.filter (fun p ↦ p % 3 = 1) ∪
      N.primeFactors.filter (fun q ↦ 2 < q ∧ q % 3 = 2) := by
  ext p
  simp only [Finset.mem_erase, Finset.mem_union, mem_ite_singleton_empty, Finset.mem_filter]
  constructor
  · rintro ⟨hp2, hp⟩
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    rcases eq_or_ne p 3 with rfl | hp3
    · exact Or.inl (Or.inl ⟨hp, rfl⟩)
    · have hne0 : p % 3 ≠ 0 := fun h0 ↦ by
        rcases hprime.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h1 | h3
        · omega
        · exact hp3 h3.symm
      have hgt2 : 2 < p := by have := hprime.two_le; omega
      rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h1 | h2
      · exact Or.inl (Or.inr ⟨hp, h1⟩)
      · exact Or.inr ⟨hp, hgt2, h2⟩
  · rintro ((⟨hp, rfl⟩ | ⟨hp, _⟩) | ⟨hp, _, _⟩)
    · exact ⟨by decide, hp⟩
    · exact ⟨fun h ↦ by subst h; omega, hp⟩
    · exact ⟨by omega, hp⟩

private lemma two_sigmaCount_eq_split {N : ℕ} (hN : 1 ≤ N) :
    2 * sigmaCount (4 * N) =
      (2 ^ (N.factorization 2 + 1) - 1) * (3 ^ (N.factorization 3 + 1) - 1) *
        (∏ p ∈ N.primeFactors.filter (fun p ↦ p % 3 = 1),
          (p ^ (N.factorization p + 1) - 1) / (p - 1)) *
        (∏ q ∈ N.primeFactors.filter (fun q ↦ 2 < q ∧ q % 3 = 2),
          (q ^ (N.factorization q + 1) - 1) / (q - 1)) := by
  rw [sigmaCount_prime_factorization hN]
  set f : ℕ → ℕ := fun p ↦ (p ^ (N.factorization p + 1) - 1) / (p - 1)
  set S2 := if 2 ∈ N.primeFactors then {2} else (∅ : Finset ℕ)
  set S3 := if 3 ∈ N.primeFactors then {3} else (∅ : Finset ℕ)
  set P1 := N.primeFactors.filter (fun p ↦ p % 3 = 1)
  set P2 := N.primeFactors.filter (fun q ↦ 2 < q ∧ q % 3 = 2)
  have hpart : N.primeFactors = S2 ∪ S3 ∪ P1 ∪ P2 := primeFactors_partition_three_mod N
  have hd12 : Disjoint S2 S3 := by
    dsimp [S2, S3]; split_ifs <;> simp
  have hd123 : Disjoint (S2 ∪ S3) P1 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    have hmod := (Finset.mem_filter.mp hp2).2
    dsimp [S2, S3] at hp1; split_ifs at hp1 <;> simp at hp1 <;> omega
  have hd1234 : Disjoint (S2 ∪ S3 ∪ P1) P2 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    obtain ⟨_, hgt2, hmod⟩ := Finset.mem_filter.mp hp2
    simp only [Finset.mem_union] at hp1
    rcases hp1 with ((h2 | h3) | hpP1)
    · dsimp [S2] at h2; split_ifs at h2 <;> simp at h2; omega
    · dsimp [S3] at h3; split_ifs at h3 <;> simp at h3; omega
    · have := (Finset.mem_filter.mp hpP1).2; omega
  rw [hpart, Finset.prod_union hd1234, Finset.prod_union hd123, Finset.prod_union hd12]
  have hS2 : ∏ p ∈ S2, f p = 2 ^ (N.factorization 2 + 1) - 1 := by
    dsimp [S2, f]; split_ifs with h2
    · simp
    · have h0 : N.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd ↦
        h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, by omega⟩)
      simp [h0]
  have hS3 : 2 * ∏ p ∈ S3, f p = 3 ^ (N.factorization 3 + 1) - 1 := by
    dsimp [S3, f]; split_ifs with h3
    · simp only [Finset.prod_singleton, show 3 - 1 = 2 by rfl]
      exact Nat.mul_div_cancel' (even_iff_two_dvd.mp
        (Nat.Odd.sub_odd (Odd.pow (by decide)) (by decide)))
    · have h0 : N.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd ↦
        h3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, hd, by omega⟩)
      simp [h0]
  rw [hS2, ← mul_assoc 2, ← mul_assoc 2, mul_left_comm 2, hS3]

private lemma mu_prod_erase_two_split (N : ℕ) :
    (∏ p ∈ N.primeFactors.erase 2, (N.factorization p + 1)) =
      (N.factorization 3 + 1) *
        (∏ p ∈ N.primeFactors.filter (fun p ↦ p % 3 = 1), (N.factorization p + 1)) *
        (∏ q ∈ N.primeFactors.filter (fun q ↦ 2 < q ∧ q % 3 = 2), (N.factorization q + 1)) := by
  set S3 := if 3 ∈ N.primeFactors then {3} else (∅ : Finset ℕ)
  set P1 := N.primeFactors.filter (fun p ↦ p % 3 = 1)
  set P2 := N.primeFactors.filter (fun q ↦ 2 < q ∧ q % 3 = 2)
  have hd31 : Disjoint S3 P1 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    have hmod := (Finset.mem_filter.mp hp2).2
    dsimp [S3] at hp1; split_ifs at hp1 <;> simp at hp1; omega
  have hd312 : Disjoint (S3 ∪ P1) P2 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    obtain ⟨_, hgt2, hmod⟩ := Finset.mem_filter.mp hp2
    simp only [Finset.mem_union] at hp1
    rcases hp1 with (h3 | hpP1)
    · dsimp [S3] at h3; split_ifs at h3 <;> simp at h3; omega
    · have := (Finset.mem_filter.mp hpP1).2; omega
  rw [primeFactors_erase_two_partition N, Finset.prod_union hd312, Finset.prod_union hd31]
  have hS3 : ∏ p ∈ S3, (N.factorization p + 1) = N.factorization 3 + 1 := by
    dsimp [S3]; split_ifs with h3
    · simp
    · have h0 : N.factorization 3 = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      simp [h0]
  rw [hS3]

private lemma even_mod_three_eq_two_iff_of_two_zero {N : ℕ} (hw : N.factorization 2 = 0) :
    (∀ q ∈ N.primeFactors, q % 3 = 2 → Even (N.factorization q)) ↔
      (∀ q ∈ N.primeFactors.filter (fun q ↦ 2 < q ∧ q % 3 = 2), Even (N.factorization q)) := by
  constructor
  · intro h q hq
    obtain ⟨hqN, _, hmod⟩ := Finset.mem_filter.mp hq
    exact h q hqN hmod
  · intro h q hqN hmod
    rcases eq_or_ne q 2 with rfl | hq2
    · rw [hw]; exact Even.zero
    · have hgt2 : 2 < q := by have := (Nat.prime_of_mem_primeFactors hqN).two_le; omega
      exact h q (Finset.mem_filter.mpr ⟨hqN, hgt2, hmod⟩)

/-- **Theorem 8.2 (`thm-gamma`), Case 1**: `x = v₂(N) = 0` and all `q ≡ 2 (mod 3)` have even
exponent. -/
theorem thm_gamma_case1 {N : ℕ} (hN : 1 ≤ N)
    (ha : N.factorization 2 = 0)
    (heven : ∀ q ∈ N.primeFactors.filter (fun q ↦ 2 < q ∧ q % 3 = 2), Even (N.factorization q)) :
    12 * gammaCount (4 * N) =
      (3 ^ (N.factorization 3 + 1) - 1) *
        (∏ p ∈ N.primeFactors.filter (fun p ↦ p % 3 = 1),
          (p ^ (N.factorization p + 1) - 1) / (p - 1)) *
        (∏ q ∈ N.primeFactors.filter (fun q ↦ 2 < q ∧ q % 3 = 2),
          (q ^ (N.factorization q + 1) - 1) / (q - 1)) +
      4 * (∏ p ∈ N.primeFactors.filter (fun p ↦ p % 3 = 1), (N.factorization p + 1)) +
      6 * (N.factorization 3 + 1) *
        (∏ p ∈ N.primeFactors.filter (fun p ↦ p % 3 = 1), (N.factorization p + 1)) *
        (∏ q ∈ N.primeFactors.filter (fun q ↦ 2 < q ∧ q % 3 = 2), (N.factorization q + 1)) := by
  have heven_all := (even_mod_three_eq_two_iff_of_two_zero ha).mpr heven
  have h1 := six_mul_gammaCount_eq (4 * N)
  have h2 := two_sigmaCount_eq_split hN
  rw [ha, zero_add, pow_one, show 2 - 1 = 1 by rfl, one_mul] at h2
  have hd := deltaCount_eq_prod hN heven_all
  have hm := muCount_eq_prod_of_two_factorization_zero hN ha
  rw [mu_prod_erase_two_split] at hm
  linarith

/-- **Theorem 8.2 (`thm-gamma`), Case 2**: `x = v₂(N) > 0`, `x` is even, and all `q ≡ 2 (mod 3)`
(`q > 2`) have even exponent. -/
theorem thm_gamma_case2 {N : ℕ} (hN : 1 ≤ N)
    (ha_pos : 0 < N.factorization 2) (ha_even : Even (N.factorization 2))
    (heven : ∀ q ∈ N.primeFactors.filter (fun q ↦ 2 < q ∧ q % 3 = 2), Even (N.factorization q)) :
    12 * gammaCount (4 * N) =
      (2 ^ (N.factorization 2 + 1) - 1) * (3 ^ (N.factorization 3 + 1) - 1) *
        (∏ p ∈ N.primeFactors.filter (fun p ↦ p % 3 = 1),
          (p ^ (N.factorization p + 1) - 1) / (p - 1)) *
        (∏ q ∈ N.primeFactors.filter (fun q ↦ 2 < q ∧ q % 3 = 2),
          (q ^ (N.factorization q + 1) - 1) / (q - 1)) +
      4 * (∏ p ∈ N.primeFactors.filter (fun p ↦ p % 3 = 1), (N.factorization p + 1)) +
      6 * (2 * N.factorization 2 - 1) * (N.factorization 3 + 1) *
        (∏ p ∈ N.primeFactors.filter (fun p ↦ p % 3 = 1), (N.factorization p + 1)) *
        (∏ q ∈ N.primeFactors.filter (fun q ↦ 2 < q ∧ q % 3 = 2), (N.factorization q + 1)) := by
  have heven_all : ∀ q ∈ N.primeFactors, q % 3 = 2 → Even (N.factorization q) := by
    intro q hqN hmod
    rcases eq_or_ne q 2 with rfl | hq2
    · exact ha_even
    · have hgt2 : 2 < q := by have := (Nat.prime_of_mem_primeFactors hqN).two_le; omega
      exact heven q (Finset.mem_filter.mpr ⟨hqN, hgt2, hmod⟩)
  have h1 := six_mul_gammaCount_eq (4 * N)
  have h2 := two_sigmaCount_eq_split hN
  have hd := deltaCount_eq_prod hN heven_all
  have hm := muCount_eq_prod_of_two_factorization_pos hN ha_pos
  rw [mu_prod_erase_two_split] at hm
  linarith

/-- **Theorem 8.2 (`thm-gamma`), Case 3**: `x = v₂(N) = 0` and some `q ≡ 2 (mod 3)` (`q > 2`) has
odd exponent. -/
theorem thm_gamma_case3 {N : ℕ} (hN : 1 ≤ N)
    (ha : N.factorization 2 = 0)
    (hodd : ∃ q ∈ N.primeFactors.filter (fun q ↦ 2 < q ∧ q % 3 = 2), Odd (N.factorization q)) :
    12 * gammaCount (4 * N) =
      (3 ^ (N.factorization 3 + 1) - 1) *
        (∏ p ∈ N.primeFactors.filter (fun p ↦ p % 3 = 1),
          (p ^ (N.factorization p + 1) - 1) / (p - 1)) *
        (∏ q ∈ N.primeFactors.filter (fun q ↦ 2 < q ∧ q % 3 = 2),
          (q ^ (N.factorization q + 1) - 1) / (q - 1)) +
      6 * (N.factorization 3 + 1) *
        (∏ p ∈ N.primeFactors.filter (fun p ↦ p % 3 = 1), (N.factorization p + 1)) *
        (∏ q ∈ N.primeFactors.filter (fun q ↦ 2 < q ∧ q % 3 = 2), (N.factorization q + 1)) := by
  obtain ⟨q, hq, hq_odd⟩ := hodd
  obtain ⟨hqN, _, hmod⟩ := Finset.mem_filter.mp hq
  have h1 := six_mul_gammaCount_eq (4 * N)
  have h2 := two_sigmaCount_eq_split hN
  rw [ha, zero_add, pow_one, show 2 - 1 = 1 by rfl, one_mul] at h2
  have hd := deltaCount_eq_zero_of_odd_mod_three_eq_two hN ⟨q, hqN, hmod, hq_odd⟩
  have hm := muCount_eq_prod_of_two_factorization_zero hN ha
  rw [mu_prod_erase_two_split] at hm
  linarith

/-- **Theorem 8.2 (`thm-gamma`), Case 4**: `x = v₂(N) > 0` and either `x` is odd or some
`q ≡ 2 (mod 3)` (`q > 2`) has odd exponent. -/
theorem thm_gamma_case4 {N : ℕ} (hN : 1 ≤ N)
    (ha_pos : 0 < N.factorization 2)
    (hodd : Odd (N.factorization 2) ∨
      ∃ q ∈ N.primeFactors.filter (fun q ↦ 2 < q ∧ q % 3 = 2), Odd (N.factorization q)) :
    12 * gammaCount (4 * N) =
      (2 ^ (N.factorization 2 + 1) - 1) * (3 ^ (N.factorization 3 + 1) - 1) *
        (∏ p ∈ N.primeFactors.filter (fun p ↦ p % 3 = 1),
          (p ^ (N.factorization p + 1) - 1) / (p - 1)) *
        (∏ q ∈ N.primeFactors.filter (fun q ↦ 2 < q ∧ q % 3 = 2),
          (q ^ (N.factorization q + 1) - 1) / (q - 1)) +
      6 * (2 * N.factorization 2 - 1) * (N.factorization 3 + 1) *
        (∏ p ∈ N.primeFactors.filter (fun p ↦ p % 3 = 1), (N.factorization p + 1)) *
        (∏ q ∈ N.primeFactors.filter (fun q ↦ 2 < q ∧ q % 3 = 2), (N.factorization q + 1)) := by
  have hodd_all : ∃ q ∈ N.primeFactors, q % 3 = 2 ∧ Odd (N.factorization q) := by
    rcases hodd with ha_odd | ⟨q, hq, hq_odd⟩
    · refine ⟨2, Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, by omega⟩, rfl, ha_odd⟩
      exact Nat.dvd_of_factorization_pos ha_pos.ne'
    · obtain ⟨hqN, _, hmod⟩ := Finset.mem_filter.mp hq
      exact ⟨q, hqN, hmod, hq_odd⟩
  have h1 := six_mul_gammaCount_eq (4 * N)
  have h2 := two_sigmaCount_eq_split hN
  have hd := deltaCount_eq_zero_of_odd_mod_three_eq_two hN hodd_all
  have hm := muCount_eq_prod_of_two_factorization_pos hN ha_pos
  rw [mu_prod_erase_two_split] at hm
  linarith

/-! ### Section 9 (`sec-examples`): Tables 1, 2, and 3 -/

/-- **Table 1 (`table-sample1`)**: sample computation for
`V = 4 * 3 * 5 ^ 2 * 7 ^ 2 * 13 = 191,100` vertices. -/
theorem table1_sample_V191100 :
    sigmaCount 191100 = 98952 ∧ deltaCount 191100 = 6 ∧ trihexCount 191100 = 32988 ∧
      muCount 191100 = 36 ∧ nuCount 191100 = 0 ∧ gammaCount 191100 = 16512 := by
  have hV : (191100 : ℕ) = 4 * 47775 := by norm_num
  have hN : 1 ≤ (47775 : ℕ) := by norm_num
  have hN_eq : (47775 : ℕ) = 3 * 5 ^ 2 * 7 ^ 2 * 13 := by norm_num
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have hp5 : Nat.Prime 5 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hpf : (47775 : ℕ).primeFactors = {3, 5, 7, 13} := by
    rw [hN_eq, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_pow 5 (by norm_num), Nat.primeFactors_pow 7 (by norm_num),
      hp3.primeFactors, hp5.primeFactors, hp7.primeFactors, hp13.primeFactors]
    decide
  have hfac (r : ℕ) : (47775 : ℕ).factorization r =
      (if 3 = r then 1 else 0) + 2 * (if 5 = r then 1 else 0) +
        2 * (if 7 = r then 1 else 0) + (if 13 = r then 1 else 0) := by
    rw [hN_eq, Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_pow, Nat.factorization_pow,
      hp3.factorization, hp5.factorization, hp7.factorization, hp13.factorization]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_apply]
  have hf2 : (47775 : ℕ).factorization 2 = 0 := by rw [hfac]; decide
  have hf3 : (47775 : ℕ).factorization 3 = 1 := by rw [hfac]; decide
  have hf5 : (47775 : ℕ).factorization 5 = 2 := by rw [hfac]; decide
  have hf7 : (47775 : ℕ).factorization 7 = 2 := by rw [hfac]; decide
  have hf13 : (47775 : ℕ).factorization 13 = 1 := by rw [hfac]; decide
  have hsigma : sigmaCount 191100 = 98952 := by
    rw [hV, sigmaCount_prime_factorization hN, hpf,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton, hf3, hf5, hf7, hf13]
    norm_num
  have heven2 : ∀ q ∈ (47775 : ℕ).primeFactors, q % 3 = 2 →
      Even ((47775 : ℕ).factorization q) := by
    rw [hpf]; intro q hq hmod
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · omega
    · rw [hf5]; decide
    · omega
    · omega
  have hdelta : deltaCount 191100 = 6 := by
    rw [hV, deltaCount_eq_prod hN heven2, hpf,
      show (({3, 5, 7, 13} : Finset ℕ).filter fun p ↦ p % 3 = 1) = {7, 13} by decide,
      Finset.prod_pair (by decide), hf7, hf13]
    norm_num
  have htri : trihexCount 191100 = 32988 := by
    have h3 := three_mul_trihexCount_eq 191100
    omega
  have hmu : muCount 191100 = 36 := by
    rw [hV, muCount_eq_prod_of_two_factorization_zero hN hf2, hpf,
      show ({3, 5, 7, 13} : Finset ℕ).erase 2 = {3, 5, 7, 13} by decide,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton, hf3, hf5, hf7, hf13]
    norm_num
  have hnu : nuCount 191100 = 0 := by
    rw [hV, nuCount_eq_zero_iff hN, hpf]
    exact ⟨13, by decide, by rw [hf13]; decide⟩
  have hgamma : gammaCount 191100 = 16512 := by
    have h6 := six_mul_gammaCount_eq 191100
    omega
  exact ⟨hsigma, hdelta, htri, hmu, hnu, hgamma⟩

/-- **Table 2 (`table-sample2`)**: sample computation for
`V = 4 * 2 ^ 2 * 5 ^ 2 * 11 ^ 2 = 48,400` vertices. -/
theorem table2_sample_V48400 :
    sigmaCount 48400 = 28861 ∧ deltaCount 48400 = 1 ∧ trihexCount 48400 = 9621 ∧
      muCount 48400 = 27 ∧ nuCount 48400 = 1 ∧ gammaCount 48400 = 4824 := by
  have hV : (48400 : ℕ) = 4 * 12100 := by norm_num
  have hN : 1 ≤ (12100 : ℕ) := by norm_num
  have hN_eq : (12100 : ℕ) = 2 ^ 2 * 5 ^ 2 * 11 ^ 2 := by norm_num
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp5 : Nat.Prime 5 := by decide
  have hp11 : Nat.Prime 11 := by decide
  have hpf : (12100 : ℕ).primeFactors = {2, 5, 11} := by
    rw [hN_eq, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_pow 2 (by norm_num), Nat.primeFactors_pow 5 (by norm_num),
      Nat.primeFactors_pow 11 (by norm_num),
      hp2.primeFactors, hp5.primeFactors, hp11.primeFactors]
    decide
  have hfac (r : ℕ) : (12100 : ℕ).factorization r =
      2 * (if 2 = r then 1 else 0) + 2 * (if 5 = r then 1 else 0) +
        2 * (if 11 = r then 1 else 0) := by
    rw [hN_eq, Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow,
      hp2.factorization, hp5.factorization, hp11.factorization]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_apply]
  have hf2 : (12100 : ℕ).factorization 2 = 2 := by rw [hfac]; decide
  have hf5 : (12100 : ℕ).factorization 5 = 2 := by rw [hfac]; decide
  have hf11 : (12100 : ℕ).factorization 11 = 2 := by rw [hfac]; decide
  have hsigma : sigmaCount 48400 = 28861 := by
    rw [hV, sigmaCount_prime_factorization hN, hpf,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton, hf2, hf5, hf11]
    norm_num
  have heven2 : ∀ q ∈ (12100 : ℕ).primeFactors, q % 3 = 2 →
      Even ((12100 : ℕ).factorization q) := by
    rw [hpf]; intro q hq _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · rw [hf2]; decide
    · rw [hf5]; decide
    · rw [hf11]; decide
  have hdelta : deltaCount 48400 = 1 := by
    rw [hV, deltaCount_eq_prod hN heven2, hpf,
      show (({2, 5, 11} : Finset ℕ).filter fun p ↦ p % 3 = 1) = ∅ by decide,
      Finset.prod_empty]
  have htri : trihexCount 48400 = 9621 := by
    have h3 := three_mul_trihexCount_eq 48400
    omega
  have hmu : muCount 48400 = 27 := by
    rw [hV, muCount_eq_prod_of_two_factorization_pos hN (by rw [hf2]; norm_num), hpf,
      show ({2, 5, 11} : Finset ℕ).erase 2 = {5, 11} by decide,
      Finset.prod_pair (by decide), hf2, hf5, hf11]
    norm_num
  have hnu : nuCount 48400 = 1 := by
    rw [hV, nuCount_eq_one_iff hN, hpf]
    intro p hp
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with ⟨_, rfl | rfl | rfl⟩
    · rw [hf2]; decide
    · rw [hf5]; decide
    · rw [hf11]; decide
  have hgamma : gammaCount 48400 = 4824 := by
    have h6 := six_mul_gammaCount_eq 48400
    omega
  exact ⟨hsigma, hdelta, htri, hmu, hnu, hgamma⟩

private def sigmaEval (N : ℕ) : ℕ :=
  ((List.range (N + 1)).filter fun d ↦ decide (1 ≤ d ∧ d ∣ N)).sum

private def omegaEval (t : ℕ) : ℕ :=
  ((List.range t).filter fun g ↦ decide ((g ^ 2 + g + 1) % t = 0)).length

private def deltaEval (N : ℕ) : ℕ :=
  (((List.range (N + 1)).filter fun m ↦ decide (1 ≤ m ∧ m ^ 2 ∣ N)).map
    fun m ↦ omegaEval (N / m ^ 2)).sum

private def muEval (N : ℕ) : ℕ :=
  (((List.range (N + 1)).filter fun A ↦ decide (1 ≤ A ∧ A ∣ N)).map
    fun A ↦ if A % 2 = 1 then 1 else if (N / A) % 2 = 0 then 2 else 0).sum

private lemma list_sum_map_filter_range {n : ℕ} (p : ℕ → Prop) [DecidablePred p] (f : ℕ → ℕ) :
    (((List.range n).filter fun x ↦ decide (p x)).map f).sum =
      ∑ x ∈ (Finset.range n).filter p, f x := by
  have hnd : ((List.range n).filter fun x ↦ decide (p x)).Nodup :=
    List.Nodup.filter _ List.nodup_range
  rw [← List.sum_toFinset _ hnd]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x
  simp [List.mem_toFinset, List.mem_range]

private lemma divisors_eq_filter_range {N : ℕ} (hN : 1 ≤ N) :
    N.divisors = (Finset.range (N + 1)).filter fun d ↦ 1 ≤ d ∧ d ∣ N := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hd, _⟩
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hd), Nat.pos_of_dvd_of_pos hd (by omega), hd⟩
  · rintro ⟨_, _, hd⟩
    exact ⟨hd, by omega⟩

private lemma sigmaCount_eq_sigmaEval {N : ℕ} (hN : 1 ≤ N) :
    sigmaCount (4 * N) = sigmaEval N := by
  rw [sigmaCount_four_mul hN, ArithmeticFunction.sigma_one_apply, divisors_eq_filter_range hN,
    sigmaEval]
  simpa using (list_sum_map_filter_range (n := N + 1) (fun d ↦ 1 ≤ d ∧ d ∣ N) id).symm

private lemma omega_eq_omegaEval {t : ℕ} (ht : 1 ≤ t) :
    omega t = omegaEval t := by
  rw [omega_eq_card_range t ht, omegaEval]
  have hnd : ((List.range t).filter fun g ↦ decide ((g ^ 2 + g + 1) % t = 0)).Nodup :=
    List.Nodup.filter _ List.nodup_range
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext g
  simp [List.mem_toFinset, List.mem_range]

private lemma deltaCount_eq_deltaEval {N : ℕ} (hN : 1 ≤ N) :
    deltaCount (4 * N) = deltaEval N := by
  rw [deltaCount_eq_coincidingSigCount, coincidingSigCount_four_mul_eq_sum hN, deltaEval,
    list_sum_map_filter_range]
  have hset : N.divisors.filter (fun m ↦ m ^ 2 ∣ N) =
      (Finset.range (N + 1)).filter fun m ↦ 1 ≤ m ∧ m ^ 2 ∣ N := by
    ext m
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_range]
    constructor
    · rintro ⟨⟨hd, _⟩, hm2⟩
      exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hd),
        Nat.pos_of_dvd_of_pos hd (by omega), hm2⟩
    · rintro ⟨_, _, hm2⟩
      exact ⟨⟨dvd_trans ⟨m, sq m⟩ hm2, by omega⟩, hm2⟩
  rw [hset]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm2 : m ^ 2 ∣ N := (Finset.mem_filter.mp hm).2.2
  have hpos : 1 ≤ N / m ^ 2 := Nat.div_pos (Nat.le_of_dvd (by omega) hm2) (by
    have := (Finset.mem_filter.mp hm).2.1; positivity)
  exact omega_eq_omegaEval hpos

private lemma muCount_eq_muEval {N : ℕ} (hN : 1 ≤ N) :
    muCount (4 * N) = muEval N := by
  rw [muCount_eq_selfMirrorSigCount, selfMirrorSigCount_four_mul_eq_sum_mod hN,
    divisors_eq_filter_range hN, muEval, list_sum_map_filter_range]

private def checkTable3Row (entry : ℕ × ℕ × ℕ) : Bool :=
  let V := entry.1
  let T := entry.2.1
  let G := entry.2.2
  let N := V / 4
  decide (4 ≤ V ∧ V % 4 = 0 ∧
    3 * T = sigmaEval N + 2 * deltaEval N ∧
    6 * G = sigmaEval N + 2 * deltaEval N + 3 * muEval N)

/-- All 120 tabulated rows `(V, trihexCount V, gammaCount V)` for `V = 4, 8, ..., 480` from
Table 3 (`table:bigCounts`) of `arXiv:2501.09170v3`. -/
def table3Entries : List (ℕ × ℕ × ℕ) :=
  [ (4, 1, 1), (8, 1, 1), (12, 2, 2), (16, 3, 3), (20, 2, 2),
    (24, 4, 3), (28, 4, 3), (32, 5, 5), (36, 5, 4), (40, 6, 4),
    (44, 4, 3), (48, 10, 8), (52, 6, 4), (56, 8, 5), (60, 8, 6),
    (64, 11, 9), (68, 6, 4), (72, 13, 8), (76, 8, 5), (80, 14, 10),
    (84, 12, 8), (88, 12, 7), (92, 8, 5), (96, 20, 15), (100, 11, 7),
    (104, 14, 8), (108, 14, 9), (112, 20, 13), (116, 10, 6), (120, 24, 14),
    (124, 12, 7), (128, 21, 15), (132, 16, 10), (136, 18, 10), (140, 16, 10),
    (144, 31, 20), (148, 14, 8), (152, 20, 11), (156, 20, 12), (160, 30, 20),
    (164, 14, 8), (168, 32, 18), (172, 16, 9), (176, 28, 17), (180, 26, 16),
    (184, 24, 13), (188, 16, 9), (192, 42, 28), (196, 21, 12), (200, 31, 17),
    (204, 24, 14), (208, 34, 20), (212, 18, 10), (216, 40, 22), (220, 24, 14),
    (224, 40, 25), (228, 28, 16), (232, 30, 16), (236, 20, 11), (240, 56, 34),
    (244, 22, 12), (248, 32, 17), (252, 36, 21), (256, 43, 27), (260, 28, 16),
    (264, 48, 26), (268, 24, 13), (272, 42, 24), (276, 32, 18), (280, 48, 26),
    (284, 24, 13), (288, 65, 40), (292, 26, 14), (296, 38, 20), (300, 42, 24),
    (304, 48, 27), (308, 32, 18), (312, 56, 30), (316, 28, 15), (320, 62, 38),
    (324, 41, 23), (328, 42, 22), (332, 28, 15), (336, 76, 44), (340, 36, 20),
    (344, 44, 23), (348, 40, 22), (352, 60, 35), (356, 30, 16), (360, 78, 42),
    (364, 40, 22), (368, 56, 31), (372, 44, 24), (376, 48, 25), (380, 40, 22),
    (384, 84, 51), (388, 34, 18), (392, 57, 30), (396, 52, 29), (400, 73, 41),
    (404, 34, 18), (408, 72, 38), (412, 36, 19), (416, 70, 40), (420, 64, 36),
    (424, 54, 28), (428, 36, 19), (432, 94, 53), (436, 38, 20), (440, 72, 38),
    (444, 52, 28), (448, 84, 49), (452, 38, 20), (456, 80, 42), (460, 48, 26),
    (464, 70, 38), (468, 62, 34), (472, 60, 31), (476, 48, 26), (480, 120, 70) ]

/-- `table3Entries` enumerates every multiple of `4` from `V = 4` through `V = 480` (all 120
rows). -/
theorem table3Entries_vertices :
    table3Entries.map Prod.fst = (List.range 120).map fun k ↦ 4 * (k + 1) := by
  decide

private theorem table3Entries_check : table3Entries.all checkTable3Row = true := by
  decide

/-- **Table 3 (`table:bigCounts`)**: complete verification of all 120 tabulated counts
`(trihexCount V, gammaCount V)` for `V = 4, 8, ..., 480`. -/
theorem table3_all :
    ∀ entry ∈ table3Entries,
      trihexCount entry.1 = entry.2.1 ∧ gammaCount entry.1 = entry.2.2 := by
  intro entry hmem
  have hchk : checkTable3Row entry = true := List.all_eq_true.mp table3Entries_check entry hmem
  simp only [checkTable3Row, decide_eq_true_eq] at hchk
  rcases hchk with ⟨hV4, hmod, hT, hG⟩
  set N := entry.1 / 4
  have hN : 1 ≤ N := by omega
  have hV : entry.1 = 4 * N := by omega
  have h3 := three_mul_trihexCount_eq (4 * N)
  have h6 := six_mul_gammaCount_eq (4 * N)
  rw [sigmaCount_eq_sigmaEval hN, deltaCount_eq_deltaEval hN] at h3
  rw [sigmaCount_eq_sigmaEval hN, deltaCount_eq_deltaEval hN, muCount_eq_muEval hN] at h6
  rw [hV]
  exact ⟨by omega, by omega⟩

/-- Table 3 (`table:bigCounts`) verification for `V = 4`: `1` trihex and `1` graph isomorphism
class. -/
theorem table3_V4 : trihexCount 4 = 1 ∧ gammaCount 4 = 1 :=
  table3_all (4, 1, 1) (by decide)

/-- Table 3 (`table:bigCounts`) verification for `V = 24`: `4` trihexes and `3` graph isomorphism
classes. -/
theorem table3_V24 : trihexCount 24 = 4 ∧ gammaCount 24 = 3 :=
  table3_all (24, 4, 3) (by decide)

/-- Table 3 (`table:bigCounts`) verification for `V = 480`: `120` trihexes and `70` graph
isomorphism classes. -/
theorem table3_V480 : trihexCount 480 = 120 ∧ gammaCount 480 = 70 :=
  table3_all (480, 120, 70) (by decide)

end Papers.arxiv_2501_09170

end
